import OMAReductions.R_oeis_a275471_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
Zhi-Wei Sun, https://oeis.org/A275471, https://arxiv.org/abs/1604.06723.
Statement by @JeremyDevs. Reduction oeis-a275471.R1.H1.R1.H3.R1.H1.R1
by @tch1001, following the fixed-exponent reduction at H3.R1.

This is a formal proof of a known result of Burton W. Jones and Gordon
Pall, Regular and semi-regular positive ternary quadratic forms,
Acta Math. 70 (1939), Theorems 5–6, https://doi.org/10.1007/BF02547347.
We prove the full progression 8n+1 for the form (1,8,32).
The three-square case also has an upstream Lean proof in
proofs/oeis-a275471.R1.H1.R1.H1.lean. Here I specialize my own ternary
form reduction for A290472 to determinant one.

For a nonsquare m, start from x²+y²+z²=m. If both even coordinates
are multiples of four, change the representation by conjugating the
pure quaternion with one of prime norm p ≡ 3 mod 4. The prime is chosen
by reciprocity so -m has a square root t modulo p. I obtain the required
integrality directly by nearest-integer descent in a congruence class
of quaternions, starting from the sum of t and the pure quaternion.
The parity change follows from the four residues modulo 4.
-/
namespace OddCoordinates
open scoped NumberTheorySymbols Quaternion
open Quaternion

set_option maxHeartbeats 1500000 in
private theorem jac_congr {a b m : ℕ} (h : a ≡ b [MOD m]) : J((a:ℤ) | m) = J((b:ℤ) | m) := by
  apply jacobiSym.mod_left'
  exact_mod_cast h

set_option maxHeartbeats 1500000 in
private theorem jac_unit {a m : ℕ} (hm : 0 < m) (h : J((a:ℤ) | m) = -1) : a.Coprime m := by
  by_contra e
  have hc : (a:ℤ).gcd m ≠ 1 := by simp [Int.gcd_eq_natAbs];exact e
  have := jacobiSym.eq_zero_iff.mpr ⟨hm.ne',hc⟩
  omega

set_option maxHeartbeats 1500000 in
private theorem pick {m : ℕ} (hm : m % 2 = 1) (ns : ¬ IsSquare m) :
    ∃ a : ℕ, J((a:ℤ) | m) = -1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hne : m ≠ 1 := by rintro rfl; exact ns (by exact ⟨1,rfl⟩)
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨k,rfl⟩ := hpm
    have ht := hp.two_le
    have hk : 0 < k := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at hm
    have ho : p ≠ 2 := by rintro rfl; omega
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero k := ⟨hk.ne'⟩
    by_cases hpk : p ∣ k
    · obtain ⟨l,rfl⟩ := hpk
      have hl : 0 < l := Nat.pos_of_mul_pos_left hk
      have hlo : l % 2 = 1 := by
        rw [Nat.mul_mod p, Nat.mul_mod p] at hm
        by_contra! e
        rw [show l%2 = 0 by omega] at hm
        simp at hm
      have ll : l < p*(p*l) :=
        lt_trans (by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) hl)
          (by simpa using Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) hk)
      have ne : ¬ IsSquare l := by
        rintro ⟨z,rfl⟩
        exact ns ⟨p*z,by ring⟩
      obtain ⟨a,ha⟩ := ih l ll hlo ne
      obtain ⟨x,hx,hpx⟩ : ∃ x : ℕ, x ≡ a [MOD l] ∧ x.Coprime p := by
        by_cases e : p ∣ l
        · exact ⟨a,Nat.ModEq.refl _,(jac_unit hl ha).of_dvd_right e⟩
        obtain ⟨x,hx,h1⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr e).symm a 1
        exact ⟨x,hx,by rw [Nat.coprime_iff_gcd_eq_one,h1.gcd_eq];simp⟩
      let _ : NeZero l := ⟨hl.ne'⟩
      have he : (x:ℤ).gcd p = 1 := by simpa [Int.gcd_eq_natAbs] using hpx.gcd_eq_one
      refine ⟨x,?_⟩
      rw [←mul_assoc,←sq,jacobiSym.mul_right,jacobiSym.pow_right,jacobiSym.sq_one he,one_mul,
        jac_congr hx,ha]
    · obtain ⟨r,hr⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
      obtain ⟨x,hx,h1⟩ := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hpk) r.val 1
      have h : J((r.val:ℤ) | p) = -1 := by
        rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
        simpa using hr
      refine ⟨x,?_⟩
      rw [jacobiSym.mul_right,jac_congr hx,jac_congr h1,h]
      simp

set_option maxHeartbeats 1500000 in
private theorem aux (m : ℕ) (hm : m%8 = 1) (hn : ¬ IsSquare m) :
    ∃ p t : ℕ, p.Prime ∧ p%4=3 ∧ m < p ∧ t < p ∧ p ∣ t^2+m := by
  obtain ⟨a,ha⟩ := pick (m := m) (by omega) hn
  have hc : Nat.Coprime m 4 := by
    rw [show 4 = 2*2 by rfl,Nat.coprime_mul_iff_right]
    exact ⟨Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)),
      Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))⟩
  obtain ⟨x,hx,h4⟩ := Nat.chineseRemainder hc a 3
  have hh : x.Coprime (m*4) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,hx.gcd_eq,
      Nat.coprime_iff_gcd_eq_one,h4.gcd_eq]
    exact ⟨(jac_unit (by omega) ha).gcd_eq_one,by decide⟩
  obtain ⟨p,hp,hq,he⟩ := Nat.forall_exists_prime_gt_and_modEq m (by omega) hh
  have hp4 : p % 4 = 3 := ((he.of_dvd (dvd_mul_left 4 m)).trans h4)
  have hpm := (he.of_dvd (dvd_mul_right m 4)).trans hx
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hj : J((-(m:ℤ)) | p) = 1 := by
    rw [←neg_one_mul,jacobiSym.mul_left,jacobiSym.at_neg_one ho,ZMod.χ₄_nat_three_mod_four hp4,
      jacobiSym.quadratic_reciprocity_one_mod_four (by omega : m%4=1) ho,jac_congr hpm,ha]
    norm_num
  let _ : Fact p.Prime := ⟨hq⟩
  obtain ⟨t,ht⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  refine ⟨p,t.val,hq,hp4,hp,t.val_lt,?_⟩
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast at ht ⊢
  rw [ZMod.natCast_zmod_val,sq,←ht,neg_add_cancel]

set_option maxHeartbeats 1500000 in
private theorem nearby (a n : ℤ) (hn : 0 < n) :
    ∃ q : ℤ, 4*(a-n*q)^2 ≤ n^2 ∧ (4*(a-n*q)^2 = n^2 → 2*(a-n*q)=n) := by
  obtain ⟨q,hl,hu⟩ : ∃ q : ℤ, -n < 2*(a-n*q) ∧ 2*(a-n*q) ≤ n := by
    have h := Int.emod_add_mul_ediv a n
    have l := Int.emod_nonneg a hn.ne'
    have u := Int.emod_lt_of_pos a hn
    by_cases e : 2*(a%n) ≤ n
    · exact ⟨a/n,by omega,by omega⟩
    · exact ⟨a/n+1,by rw [mul_add,mul_one];omega,by rw [mul_add,mul_one];omega⟩
  refine ⟨q,?_,?_⟩
  · nlinarith
  · intro he
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr (lt_of_le_of_ne hu h))]

set_option maxHeartbeats 1500000 in
private theorem corners (v u : ℍ[ℤ]) (n : ℤ)
    (hx : 2*(v.re-n*u.re)=n) (hy : 2*(v.imI-n*u.imI)=n)
    (hz : 2*(v.imJ-n*u.imJ)=n) (hw : 2*(v.imK-n*u.imK)=n) :
    n^2 ∣ normSq v := by
  refine ⟨normSq u + u.re + u.imI + u.imJ + u.imK + 1, ?_⟩
  simp only [normSq_def']
  apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
  linear_combination (2*v.re + 2*n*u.re + n)*hx + (2*v.imI + 2*n*u.imI + n)*hy +
    (2*v.imJ + 2*n*u.imJ + n)*hz + (2*v.imK + 2*n*u.imK + n)*hw

set_option maxHeartbeats 1500000 in
private theorem rounded (v : ℍ[ℤ]) (n : ℤ) (hn : 0 < n) (h : ¬ n^2 ∣ normSq v) :
    ∃ u : ℍ[ℤ], 0 < normSq (v-n • u) ∧ normSq (v-n • u) < n^2 := by
  obtain ⟨a,ha,ea⟩ := nearby v.re n hn
  obtain ⟨b,hb,eb⟩ := nearby v.imI n hn
  obtain ⟨c,hc,ec⟩ := nearby v.imJ n hn
  obtain ⟨d,hd,ed⟩ := nearby v.imK n hn
  let u : ℍ[ℤ] := ⟨a,b,c,d⟩
  refine ⟨u,?_,?_⟩
  · by_contra! e
    apply h
    have he := sub_eq_zero.mp (normSq_le_zero.mp e)
    rw [he,normSq_smul]
    exact dvd_mul_right _ _
  · by_contra! e
    rw [normSq_def'] at e
    change n^2 ≤ (v.re-n*a)^2+(v.imI-n*b)^2+(v.imJ-n*c)^2+(v.imK-n*d)^2 at e
    exact h (corners v u n (ea (by omega)) (eb (by omega)) (ec (by omega)) (ed (by omega)))

/- Keep the relation d*v ≡ 0 (mod p) while decreasing normSq v / p. -/
set_option maxHeartbeats 1500000 in
private theorem descend (p : ℕ) (hp : p.Prime) (d : ℍ[ℤ]) (n : ℕ) (hn : 0 < n)
    (hnp : n < p) (v : ℍ[ℤ]) (hv : normSq v = (p:ℤ)*n)
    (w : ℍ[ℤ]) (hw : d*v = (p:ℤ) • w) :
    ∃ u z : ℍ[ℤ], normSq u = p ∧ d*u = (p:ℤ) • z := by
  induction n using Nat.strong_induction_on generalizing v w with
  | h n ih =>
    by_cases he : n = 1
    · exact ⟨v,w,by simpa [he] using hv,hw⟩
    have hnz : (0:ℤ) < n := by exact_mod_cast hn
    have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
    have nd : ¬ (n:ℤ)^2 ∣ normSq v := by
      rw [hv,mul_comm (p:ℤ),sq,mul_dvd_mul_iff_left hnz.ne']
      have : ¬ n ∣ p := by rw [Nat.dvd_prime hp];omega
      exact_mod_cast this
    obtain ⟨u,hu,hb⟩ := rounded v n hnz nd
    let y := Quaternion.coe (p:ℤ) - v * star u
    have eq : (n:ℤ) • y = v * star (v-(n:ℤ) • u) := by
      unfold y
      rw [star_sub,Quaternion.star_smul,mul_sub, self_mul_star,hv,Quaternion.coe_mul,
        Quaternion.mul_coe_eq_smul,smul_sub,mul_smul_comm]
    have le : d*y = (p:ℤ) • (d - w*star u) := by
      unfold y
      rw [mul_sub,←mul_assoc,hw,smul_mul_assoc,smul_sub,Quaternion.mul_coe_eq_smul]
    have eh : (n:ℤ) * normSq y = (p:ℤ) * normSq (v - (n:ℤ) • u) := by
      have h := congrArg normSq eq
      rw [normSq_smul,map_mul,normSq_star,hv] at h
      apply mul_left_cancel₀ hnz.ne'
      linear_combination h
    have dvd : (p:ℤ) ∣ normSq y := by
      have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
      have np : ¬ (p:ℤ) ∣ (n:ℤ) := by
        exact_mod_cast (Nat.not_dvd_of_pos_of_lt hn hnp)
      exact (pp.dvd_or_dvd (show (p:ℤ) ∣ (n:ℤ)*normSq y from ⟨_,eh⟩)).resolve_left np
    obtain ⟨k,hk⟩ := dvd
    have hk' : (n:ℤ)*k = normSq (v - (n:ℤ) • u) := by
      rw [hk,mul_left_comm] at eh
      exact mul_left_cancel₀ hpz.ne' eh
    rw [←hk'] at hu hb
    have kl : 0 < k := pos_of_mul_pos_right hu hnz.le
    have ku : k < n := lt_of_mul_lt_mul_left (by rw [←sq];assumption) hnz.le
    exact ih k.toNat (by omega) (by omega) (by omega) y (by rw [hk,Int.toNat_of_nonneg kl.le]) _ le

set_option maxHeartbeats 1500000 in
private theorem rotate {m : ℕ} (hm : m%8=1) (hn : ¬IsSquare m) (r : ℍ[ℤ]) (hr : r.re = 0)
    (hmr : normSq r = m) : ∃ (p : ℕ) (u r' : ℍ[ℤ]), p % 4 = 3 ∧ normSq u = p ∧
      star u * r * u = (p:ℤ) • r' ∧ normSq r' = m ∧ r'.re = 0 := by
  obtain ⟨p,t,hp,h4,hmp,ht,k,hk⟩ := aux m hm hn
  have hp0 := hp.pos
  have hkpos : 0 < k := by by_contra! e;rw [Nat.eq_zero_of_le_zero e,mul_zero] at hk;omega
  have hklt : k < p := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    rw [←hk]
    nlinarith [show t+1 ≤ p by omega]
  let a := Quaternion.coe (t:ℤ)
  have hv : normSq (r + a) = (p:ℤ)*k := by
    have e : normSq (r + a) = (t:ℤ)^2 + m := by
      rw [←hmr,normSq_def',normSq_def']
      simp [a,hr]
      ring
    rw [e]; exact_mod_cast hk
  have he : (r-a)*(r+a) = (p:ℤ) • (-Quaternion.coe (k:ℤ)) := by
    have hc : r*a = a*r := by
      unfold a
      rw [Quaternion.mul_coe_eq_smul,Quaternion.coe_mul_eq_smul]
    rw [sub_mul,mul_add,mul_add,hc]
    have hsq := Quaternion.sq_eq_neg_normSq.mpr hr
    rw [hmr] at hsq
    rw [add_comm (r*r),add_sub_add_left_eq_sub,←sq,hsq,←sq]
    unfold a
    rw [←Quaternion.coe_pow,
      smul_neg,←Quaternion.coe_mul_eq_smul,←Quaternion.coe_mul]
    have h : (t:ℤ)^2+m = (p:ℤ)*k := by exact_mod_cast hk
    rw [←h,Quaternion.coe_add]
    abel
  obtain ⟨u,z,hu,hz⟩ := descend p hp (r-a) k hkpos hklt _ hv _ he
  have heq : star u * r * u = (p:ℤ) • (star u * z + a) := by
    rw [sub_mul] at hz
    rw [mul_assoc,sub_eq_iff_eq_add.mp hz,mul_add,mul_smul_comm,
        show a*u=u*a by unfold a;rw [Quaternion.mul_coe_eq_smul,Quaternion.coe_mul_eq_smul],
        ←mul_assoc,star_mul_self,hu,Quaternion.coe_mul_eq_smul,smul_add]
  refine ⟨p,u,star u * z + a,h4,hu,heq,?_,?_⟩
  · have h := congrArg normSq heq
    rw [map_mul,map_mul,normSq_star,hu,hmr,normSq_smul] at h
    apply mul_left_cancel₀ (by positivity : (p:ℤ)^2 ≠ 0)
    linear_combination -h
  · have h := congrArg QuaternionAlgebra.re heq
    have le : (star u * r * u).re = 0 := by
      simp [hr];ring
    rw [le] at h
    change 0 = (p:ℤ) * (star u * z + a).re at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

/- The 1 mod 8 case of the three-square theorem. This is my determinant
one specialization of the form reduction in my proof for A290472. -/
set_option maxHeartbeats 1500000 in
private lemma auxPrime (m : ℕ) (hm : m % 8 = 1) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 1 ∧ m ∣ q + 1 := by
  have hc : (2*m-1).Coprime (4*m) := by
    rw [show 4*m=2*(2*m) by ring,Nat.coprime_mul_iff_right]
    exact ⟨Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)),
      by rw [Nat.coprime_self_sub_left (by omega)];simp⟩
  obtain ⟨q,-,hp,hq⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega) hc
  have r := hq.of_dvd (dvd_mul_right 4 m)
  have s := hq.of_dvd (dvd_mul_left m 4)
  have h : q + 1 ≡ 2*m [MOD m] := by
    rw [← Nat.sub_add_cancel (show 1 ≤ 2*m by omega)]
    exact s.add_right 1
  exact ⟨q,hp,by change q%4 = (2*m-1)%4 at r;omega,
    Nat.dvd_of_mod_eq_zero (Eq.trans h (Nat.mod_eq_zero_of_dvd (dvd_mul_left m 2)))⟩

set_option maxHeartbeats 1500000 in
private lemma auxRoot (m q : ℕ) (hm : m % 8 = 1)
    (hp : q.Prime) (hq : q % 4 = 1) (hd : m ∣ q+1) :
    ∃ t c : ℤ, (q : ℤ)*c = 1 + (m : ℤ)*t^2 := by
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  have hm' : Odd m := Nat.odd_iff.mpr (by omega)
  have hm4 : m%4=1 := by omega
  have he : (-1 : ℤ) ≡ q [ZMOD m] := by
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    exact_mod_cast hd
  have hj : J((-1:ℤ)*m | q) = 1 := by
    rw [jacobiSym.mul_left,jacobiSym.at_neg_one ho,ZMod.χ₄_nat_one_mod_four hq,
      jacobiSym.quadratic_reciprocity_one_mod_four hm4 ho,jacobiSym.mod_left' he.symm.eq,
      jacobiSym.at_neg_one hm',ZMod.χ₄_nat_one_mod_four hm4,one_mul]
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one hj
  obtain ⟨b, hb⟩ := hd
  have hmb : (m : ZMod q) * b = 1 := by
    have hh := congrArg (fun i : ℕ => (i : ZMod q)) hb
    push_cast at hh
    simpa using hh.symm
  have hv : (q : ℤ) ∣ 1 + (m : ℤ)*((x.val : ℤ)*b)^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hx ⊢
    rw [ZMod.natCast_zmod_val]
    calc
      _ = 1 + (x*x)*b*((m : ZMod q)*b) := by ring
      _ = 0 := by rw [← hx, hmb]; linear_combination -1 * hmb
  obtain ⟨c, hc⟩ := hv
  exact ⟨_, c, hc.symm⟩

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

namespace Form

def Q (A : Form) (x y z : ℤ) : ℤ :=
  A.a*x^2 + A.b*y^2 + A.c*z^2 + 2*A.d*x*y + 2*A.e*x*z + 2*A.f*y*z

def det (A : Form) : ℤ :=
  A.a*A.b*A.c + 2*A.d*A.e*A.f - A.a*A.f^2 - A.b*A.e^2 - A.c*A.d^2

def tr (A : Form) : ℤ := A.a + A.b + A.c

structure Good (m : ℤ) (A : Form) : Prop where
  det1 : A.det = 1
  pos : ∀ x y z, A.Q x y z ≤ 0 → x = 0 ∧ y = 0 ∧ z = 0
  rep : ∃ x y z, A.Q x y z = m

set_option maxHeartbeats 1500000 in
private lemma construct (m q b t c : ℤ) (hm : 0 < m) (hq : 0 < q)
    (hb : q + 1 = m*b) (hc : q*c = 1 + m*t^2) :
    Good m ⟨m,b,c,1,0,t⟩ := by
  let A : Form := ⟨m,b,c,1,0,t⟩
  have ident (x y z : ℤ) :
      q*m*A.Q x y z = q*(m*x+y)^2 + (q*y+m*t*z)^2 + 1*m*z^2 := by
    dsimp [A,Q]
    linear_combination -q*y^2 * hb + m*z^2 * hc
  constructor
  · dsimp [det]
    linear_combination hc - c * hb
  · intro x y z h
    have hn : q*m*A.Q x y z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    rw [ident] at hn
    have h₁ : q*(m*x+y)^2 ≤ 0 := by
      linarith [sq_nonneg (q*y+m*t*z), show 0 ≤ 1*m*z^2 by positivity]
    have h₂ : (q*y+m*t*z)^2 ≤ 0 := by
      linarith [show 0 ≤ q*(m*x+y)^2 by positivity, show 0 ≤ 1*m*z^2 by positivity]
    have hz : z = 0 := by
      by_contra hz
      linarith [show 0 ≤ q*(m*x+y)^2 by positivity,
        sq_nonneg (q*y+m*t*z), show 0 < 1*m*z^2 by positivity]
    subst z
    have hy : y = 0 := by
      simp only [mul_zero, add_zero] at h₂
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h₂ (sq_nonneg _)))).resolve_left hq.ne'
    subst y
    refine ⟨?_,rfl,rfl⟩
    by_contra hx
    simp only [add_zero] at h₁
    exact (not_lt_of_ge h₁) (by positivity)
  · exact ⟨1,0,0,by simp [Q]⟩

set_option maxHeartbeats 1500000 in
private lemma initial (m : ℕ) (hm : m % 8 = 1) : ∃ A, Good m A := by
  obtain ⟨q, hp, hq, hd⟩ := auxPrime m hm
  obtain ⟨t,c,hc⟩ := auxRoot m q hm hp hq hd
  obtain ⟨b,hb⟩ := hd
  exact ⟨_, construct m q b t c (by omega) (by omega)
    (by exact_mod_cast hb) hc⟩

variable {m : ℤ} {A : Form}

set_option maxHeartbeats 1500000 in
private lemma Good.posDiag (h : Good m A) : 0 < A.a ∧ 0 < A.b ∧ 0 < A.c := by
  have pa := h.pos 1 0 0
  have pb := h.pos 0 1 0
  have pc := h.pos 0 0 1
  simp [Q] at pa pb pc
  exact ⟨pa,pb,pc⟩

def swap₁ (A : Form) : Form := ⟨A.b,A.a,A.c,A.d,A.f,A.e⟩
def swap₂ (A : Form) : Form := ⟨A.a,A.c,A.b,A.e,A.d,A.f⟩

set_option maxHeartbeats 1500000 in
private lemma Good.swap₁ (h : Good m A) : Good m A.swap₁ := by
  have eq (x y z : ℤ) : A.swap₁.Q x y z = A.Q y x z := by dsimp [Q, Form.swap₁]; ring
  constructor
  · rw [← h.det1]; dsimp [det, Form.swap₁]; ring
  · intro x y z hn
    obtain ⟨hy,hx,hz⟩ := h.pos y x z ((eq x y z) ▸ hn)
    exact ⟨hx,hy,hz⟩
  · obtain ⟨x,y,z,hr⟩ := h.rep
    exact ⟨y,x,z,(eq _ _ _).trans hr⟩

set_option maxHeartbeats 1500000 in
private lemma Good.swap₂ (h : Good m A) : Good m A.swap₂ := by
  have eq (x y z : ℤ) : A.swap₂.Q x y z = A.Q x z y := by dsimp [Q, Form.swap₂]; ring
  constructor
  · rw [← h.det1]; dsimp [det, Form.swap₂]; ring
  · intro x y z hn
    obtain ⟨hx,hz,hy⟩ := h.pos x z y ((eq x y z) ▸ hn)
    exact ⟨hx,hy,hz⟩
  · obtain ⟨x,y,z,hr⟩ := h.rep
    exact ⟨x,z,y,(eq _ _ _).trans hr⟩

def shift (A : Form) (i j : ℤ) : Form :=
  ⟨A.a,A.b,A.Q i j 1,A.d,A.e+A.a*i+A.d*j,A.f+A.d*i+A.b*j⟩

set_option maxHeartbeats 1500000 in
private lemma Good.shift (h : Good m A) (i j : ℤ) : Good m (A.shift i j) := by
  have eq (x y z : ℤ) : (A.shift i j).Q x y z = A.Q (x+i*z) (y+j*z) z := by
    dsimp [Q, Form.shift]; ring
  constructor
  · rw [← h.det1]; dsimp [det, Form.shift,Q]; ring
  · intro x y z hn
    rw [eq] at hn
    obtain ⟨hx,hy,hz⟩ := h.pos _ _ _ hn
    subst z
    simp_all only [mul_zero, add_zero, and_self]
  · obtain ⟨x,y,z,hr⟩ := h.rep
    exact ⟨x-i*z,y-j*z,z,by rw [eq, sub_add_cancel, sub_add_cancel, hr]⟩

private def Minimal (m : ℤ) (A : Form) : Prop :=
  Good m A ∧ ∀ B, Good m B → A.tr ≤ B.tr

set_option maxHeartbeats 1500000 in
private lemma Minimal.swap₁ (h : Minimal m A) : Minimal m A.swap₁ :=
  ⟨h.1.swap₁,fun B hb => le_trans (by dsimp [tr,Form.swap₁]; omega) (h.2 B hb)⟩

set_option maxHeartbeats 1500000 in
private lemma Minimal.swap₂ (h : Minimal m A) : Minimal m A.swap₂ :=
  ⟨h.1.swap₂,fun B hb => le_trans (by dsimp [tr,Form.swap₂]; omega) (h.2 B hb)⟩

set_option maxHeartbeats 1500000 in
private lemma Minimal.orderAB (h : Minimal m A) :
    ∃ B, Minimal m B ∧ B.a ≤ B.b ∧ B.c = A.c ∧ B.b = max A.a A.b := by
  rcases le_total A.a A.b with hab | hba
  · exact ⟨A,h,hab,rfl,(max_eq_right hab).symm⟩
  · exact ⟨A.swap₁,h.swap₁,hba,rfl,(max_eq_left hba).symm⟩

set_option maxHeartbeats 1500000 in
private lemma sorted (h : ∃ B, Good m B) :
    ∃ A, Minimal m A ∧ A.a ≤ A.b ∧ A.b ≤ A.c := by
  classical
  have he : ∃ n : ℕ, ∃ B, Good m B ∧ B.tr.toNat = n := by
    obtain ⟨B,hb⟩ := h
    exact ⟨_,B,hb,rfl⟩
  obtain ⟨B,hb,htr⟩ := Nat.find_spec he
  have hs : Minimal m B := by
    refine ⟨hb, fun C hc => ?_⟩
    have hn := Nat.find_min' he (m := C.tr.toNat) ⟨C,hc,rfl⟩
    have hp := hc.posDiag
    unfold tr at *
    omega
  obtain ⟨C,hc,h₁,-,-⟩ := hs.orderAB
  rcases le_total C.b C.c with h₂ | h₂
  · exact ⟨C,hc,h₁,h₂⟩
  · obtain ⟨D,hd,h₃,h₄,h₅⟩ := hc.swap₂.orderAB
    exact ⟨D,hd,h₃,by rw [h₅,h₄]; exact max_le h₁ h₂⟩

set_option maxHeartbeats 1500000 in
private lemma Minimal.last (h : Minimal m A) (i j : ℤ) : A.c ≤ A.Q i j 1 := by
  have he := h.2 _ (h.1.shift i j)
  dsimp [tr,shift] at he
  omega

set_option maxHeartbeats 1500000 in
private lemma Minimal.pairs (h : Minimal m A) :
    |2*A.d| ≤ A.a ∧ |2*A.e| ≤ A.a ∧ |2*A.f| ≤ A.b := by
  have h₁ := h.swap₂.last 1 0
  have h₂ := h.swap₂.last (-1) 0
  have h₃ := h.last 1 0
  have h₄ := h.last (-1) 0
  have h₅ := h.last 0 1
  have h₆ := h.last 0 (-1)
  norm_num [Q,Form.swap₂] at h₁ h₂ h₃ h₄ h₅ h₆
  simp only [abs_le]
  omega

set_option maxHeartbeats 1500000 in
private lemma Minimal.triple (h : Minimal m A) (hs : A.d*A.e*A.f < 0) :
    |2*A.d| + |2*A.e| + |2*A.f| ≤ A.a + A.b := by
  have h₁ := h.last 1 1
  have h₂ := h.last (-1) 1
  have h₃ := h.last 1 (-1)
  have h₄ := h.last (-1) (-1)
  norm_num [Q] at h₁ h₂ h₃ h₄
  rcases le_total 0 A.d with hd|hd <;>
    rcases le_total 0 A.e with he|he <;>
    rcases le_total 0 A.f with hf|hf <;>
    simp only [abs_eq_max_neg]
  all_goals try omega
  all_goals
    exfalso
    apply (not_le_of_gt hs)
    first
    | exact mul_nonneg (mul_nonneg hd he) hf
    | exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hd he) hf
    | exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd he) hf
    | exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hd he) hf

set_option maxHeartbeats 1500000 in
private lemma boundAux (a b c x y z : ℤ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hxa : x ≤ a) (hya : y ≤ a) (hzb : z ≤ b)
    (ht : x+y+z ≤ a+b) :
    c*x^2 + b*y^2 + a*z^2 + x*y*z ≤ 3*a*b*c := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have h₁ : c*x^2 ≤ c*a*x := by
    rw [sq, ← mul_assoc]; gcongr
  have h₂ : b*y^2 ≤ b*a*y := by
    rw [sq, ← mul_assoc]; gcongr
  have h₃ : a*z^2 ≤ a*b*z := by
    rw [sq, ← mul_assoc]; gcongr
  have h₄ : x*y*z ≤ a*a*b := by gcongr
  have h₅ := mul_le_mul_of_nonneg_left ht (show 0 ≤ a*b by positivity)
  have h₆ := mul_le_mul_of_nonneg_left hxa (mul_nonneg ha.le (sub_nonneg.mpr hbc))
  have h₇ : a*a*c ≤ a*b*c := by gcongr
  have h₈ : a*b*b ≤ a*b*c := by gcongr
  have h₉ : a*a*b ≤ a*b*c := by gcongr
  linarith

set_option maxHeartbeats 1500000 in
private lemma Minimal.bound (h : Minimal m A) (hab : A.a ≤ A.b) (hbc : A.b ≤ A.c) :
    A.a*A.b*A.c ≤ 4 := by
  obtain ⟨ha,hb,hc⟩ := h.1.posDiag
  obtain ⟨hx,hy,hz⟩ := h.pairs
  have hd := h.1.det1
  unfold det at hd
  rcases lt_or_ge (A.d*A.e*A.f) 0 with hs | hs
  · have h₁ := boundAux _ _ _ _ _ _ ha hab hbc
      (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hx hy hz (h.triple hs)
    rw [sq_abs,sq_abs,sq_abs, ← abs_mul, ← abs_mul, abs_of_neg (show
      2*A.d*(2*A.e)*(2*A.f) < 0 by linarith)] at h₁
    linarith
  · have h₁ : A.c*|2*A.d|^2 ≤ A.c*(A.a*A.b) := by rw [sq]; gcongr; exact hx.trans hab
    have h₂ : A.b*|2*A.e|^2 ≤ A.b*(A.a*A.c) := by rw [sq]; gcongr; exact hy.trans (hab.trans hbc)
    have h₃ : A.a*|2*A.f|^2 ≤ A.a*(A.b*A.c) := by rw [sq]; gcongr; exact hz.trans hbc
    rw [sq_abs] at h₁ h₂ h₃
    linarith

set_option maxHeartbeats 1500000 in
theorem represent (m : ℕ) (hm : m % 8 = 1) : ∃ x y z : ℤ, x^2+y^2+z^2=m := by
  obtain ⟨A,h,hab,hbc⟩ := sorted (initial m hm)
  have hbd := h.bound hab hbc
  obtain ⟨ha,hb,hc⟩ := h.1.posDiag
  obtain ⟨hd,he,hf⟩ := h.pairs
  obtain ⟨x,y,z,hr⟩ := h.1.rep
  have hdet := h.1.det1
  unfold det at hdet
  have ha' : A.a = 1 := by
    by_contra! h'
    have : 2*2*2 ≤ A.a*A.b*A.c := by gcongr <;> omega
    omega
  have hd' : A.d = 0 := by rw [abs_le] at hd; omega
  have he' : A.e = 0 := by rw [abs_le] at he; omega
  rw [ha',hd',he'] at hdet
  have hbc2 : A.b*A.c ≤ 1 := by
    have hf' : |2*A.f|^2 ≤ A.b*A.c := by
      rw [sq]; gcongr; exact hf.trans hbc
    rw [sq_abs] at hf'
    linarith
  have hc' : A.c = 1 := by
    have : 1*A.c ≤ A.b*A.c := by gcongr;omega
    omega
  have hb' : A.b = 1 := by omega
  have hf' : A.f = 0 := by rw [abs_le] at hf; omega
  exact ⟨x,y,z,by simpa [Q,ha',hb',hc',hd',he',hf'] using hr⟩

end Form

set_option maxHeartbeats 1500000 in
private theorem parity {x y z m : ℤ} (h : x^2+y^2+z^2=m) (hm : m%8=1) :
    (x%2=1 ∧ y%4=z%4 ∧ y%2=0) ∨
      (y%2=1 ∧ x%4=z%4 ∧ x%2=0) ∨ (z%2=1 ∧ x%4=y%4 ∧ x%2=0) := by
  have square (a : ℤ) : (a%2=1 ∧ a^2%8=1) ∨ (a%4=0 ∧ a^2%8=0) ∨
      (a%4=2 ∧ a^2%8=4) := by
    have he : a^2 % 8 = (a%8)^2 % 8 := by rw [sq,sq,Int.mul_emod]
    have hu := Int.emod_lt_of_pos a (by decide : (0:ℤ)<8)
    have hl := Int.emod_nonneg a (by decide : (8:ℤ)≠0)
    generalize ht : a%8=t at he hl hu
    interval_cases t <;> norm_num at he <;> omega
  rcases square x with h|h|h <;> rcases square y with h|h|h <;> rcases square z with h|h|h <;> omega

set_option maxHeartbeats 1500000 in
private theorem scalar4 {a : ℤ} {b : ℕ} (hb : b < 4) : (a : ZMod 4) = b ↔ a%4=b := by
  rw [←Int.cast_natCast, ZMod.intCast_eq_intCast_iff]
  change a%4 = (b:ℤ)%4 ↔ _
  rw [Int.emod_eq_of_lt (by omega : (0:ℤ) ≤ b) (by omega : (b:ℤ) < 4)]

set_option maxHeartbeats 1500000 in
private theorem parrot (u : ℍ[ℤ]) (r : ℍ[ℤ]) (hr : r.re=0) (hx : r.imI%2=1) (hy : r.imJ%4=0) (hz : r.imK%4=0)
    (hu : normSq u % 4 = 3) :
    let w := star u * r * u
    w.imJ % 4 = 2 ∧ w.imK % 4 = 2 := by
  have e (a : ℤ) (h : a%4=0) : (a:ZMod 4) = 0 := by
    simpa using (scalar4 (b := 0) (by decide)).mpr h
  have fx : (r.imI:ZMod 4) = 1 ∨ (r.imI:ZMod 4) = 3 := by
    rcases show r.imI%4 = 1 ∨ r.imI%4 = 3 by omega with h|h
    · exact Or.inl (by simpa using (scalar4 (b := 1) (by decide)).mpr h)
    · exact Or.inr (by simpa using (scalar4 (b := 3) (by decide)).mpr h)
  have h' := (scalar4 (b := 3) (by decide)).mpr hu
  rw [normSq_def'] at h'
  push_cast at h'
  have cross : ∀ a b c d : ZMod 4, a^2+b^2+c^2+d^2=3 →
      2*(b*c-a*d)=2 ∧ 2*(b*d+a*c)=2 := by decide +kernel
  obtain ⟨h1,h2⟩ := cross _ _ _ _ h'
  intro w
  unfold w
  constructor <;> apply (scalar4 (b := 2) (by decide)).mp <;> simp [hr] <;>
    simp [e r.imJ hy,e r.imK hz] <;> rcases fx with h|h <;> rw [h]
  · linear_combination h1
  · conv_rhs => rw [show (2:ZMod 4) = 3*2 by decide,←h1]
    ring
  · linear_combination h2
  · conv_rhs => rw [show (2:ZMod 4) = 3*2 by decide,←h2]
    ring

set_option maxHeartbeats 1500000 in
private theorem odd_rep (m : ℕ) (hm : m%8=1) (hn : ¬IsSquare m)
    (x y z : ℤ) (h : x^2+y^2+z^2=m) (hx : x%2=1) (hy : y%4=z%4) (he : y%2=0) :
    ∃ a b c : ℤ, a^2+b^2+c^2=m ∧ b%4=2 ∧ c%4=2 := by
  by_cases hf : y%4=2
  · exact ⟨x,y,z,h,hf,by omega⟩
  let r : ℍ[ℤ] := ⟨0,x,y,z⟩
  obtain ⟨p,u,s,hp,hu,hs,ht,hr⟩ := rotate hm hn r rfl (by rw [normSq_def'];change (0:ℤ)^2+x^2+y^2+z^2 = _;simpa using h)
  have heq := parrot u r rfl hx (show y%4=0 by omega) (show z%4=0 by omega) (by rw [hu];omega)
  change (star u * r * u).imJ % 4 = 2 ∧ (star u * r * u).imK % 4 = 2 at heq
  rw [hs] at heq
  change ((p:ℤ)*s.imJ)%4=2 ∧ ((p:ℤ)*s.imK)%4=2 at heq
  rw [Int.mul_emod,Int.mul_emod (p:ℤ) s.imK] at heq
  rw [show (p:ℤ)%4=3 by omega] at heq
  rw [normSq_def',hr] at ht
  exact ⟨s.imI,s.imJ,s.imK,by simpa using ht,by omega,by omega⟩

set_option maxHeartbeats 1500000 in
private theorem jones_pall (m : ℕ) (hm : m%8=1) :
    ∃ x y z : ℤ, (m:ℤ) = x^2+8*y^2+32*z^2 := by
  by_cases hs : IsSquare m
  · obtain ⟨k,rfl⟩ := hs
    exact ⟨k,0,0,by simp [sq]⟩
  obtain ⟨x,y,z,h⟩ := Form.represent m hm
  obtain ⟨a,b,c,h,hb,hc⟩ : ∃ a b c : ℤ, a^2+b^2+c^2=m ∧ b%4=2 ∧ c%4=2 := by
    rcases parity h (by omega) with ⟨hx,hy,he⟩|⟨hy,hx,he⟩|⟨hz,hx,he⟩
    · exact odd_rep m hm hs x y z h hx hy he
    · exact odd_rep m hm hs y x z (by linarith) hy hx he
    · exact odd_rep m hm hs z x y (by linarith) hz hx he
  obtain ⟨t,ht,hu,hv⟩ : ∃ t : ℤ, t^2=c^2 ∧ 4 ∣ b+t ∧ 8 ∣ b-t := by
    rcases show (8:ℤ) ∣ b-c ∨ (8:ℤ) ∣ b+c by omega with e|e
    · exact ⟨c,rfl,by omega,e⟩
    · exact ⟨-c,by ring,by omega,by omega⟩
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  refine ⟨a,u,v,?_⟩
  apply mul_left_cancel₀ (by decide : (2:ℤ)≠0)
  linear_combination -2*h - 2*ht + (b+t+4*u)*hu + (b-t+8*v)*hv

end OddCoordinates

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a275471_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro c
  simpa using OddCoordinates.jones_pall (512*c + 105) (by omega)
