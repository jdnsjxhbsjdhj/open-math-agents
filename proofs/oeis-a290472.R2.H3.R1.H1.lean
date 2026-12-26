import OMAReductions.R_oeis_a290472_R2_H3_R1
import Mathlib

-- Credit: @mjkang-estrella
-- Source: https://oeis.org/A290472 (Zhi-Wei Sun)
-- Statement by @azmiozgen. Reduction by @bravehon8690, https://github.com/lefttosolve2/open-math-agents/pull/276559
-- Known theorem: Blackwell, Durham, Thompson and Treece, Theorem 3,
-- https://arxiv.org/abs/1508.02694 (the stronger full characterization).
/-!
We prove the entire progression m = 1 mod 6, without needing squarefreeness.
The proof uses the classical Mordell method of constructing a ternary form.
Here the prime is chosen to be 8m - 1 modulo 24m. Its residue modulo m
lets us set the first off-diagonal coefficient to one. Completing squares
gives positivity and excludes the value 3 by a congruence modulo 9.

We include the reduction of the resulting ternary form. Minimize the trace
among forms representing m and omitting 3, preserving determinant 6 and
positive definiteness. Adding combinations of the first two basis vectors
to the last one gives a bound of 24 for the diagonal product. The even
forms cannot represent m, and the other competing diagonal form represents
3, leaving only the required sum of three weighted squares.
-/
namespace RepSix
open scoped NumberTheorySymbols

-- Choose the auxiliary prime with q + 1 = m b, q = 7 (mod 24).
private lemma auxPrime (m : ℕ) (hm : m % 6 = 1) :
    ∃ q : ℕ, q.Prime ∧ q % 24 = 7 ∧ m ∣ q + 1 := by
  have hc : (8*m-1).Coprime (24*m) := by
    rw [show 24*m = 3*(8*m) by ring, Nat.coprime_mul_iff_right]
    refine ⟨Nat.Coprime.symm (Nat.prime_three.coprime_iff_not_dvd.mpr ?_), ?_⟩
    · omega
    · rw [Nat.coprime_self_sub_left (by omega)]
      simp
  obtain ⟨q, -, hp, hq⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega) hc
  have r := hq.of_dvd (dvd_mul_right 24 m)
  have s := hq.of_dvd (dvd_mul_left m 24)
  have h : q + 1 ≡ 8*m [MOD m] := by
    rw [← Nat.sub_add_cancel (show 1 ≤ 8*m by omega)]
    exact s.add_right 1
  exact ⟨q,hp,by change q % 24 = (8*m-1)%24 at r; omega, Nat.dvd_of_mod_eq_zero (Eq.trans h
    (Nat.mod_eq_zero_of_dvd (dvd_mul_left m 8)))⟩

private lemma auxJacobi (m q : ℕ) (hm : m % 6 = 1)
    (hq : q % 24 = 7) (hd : m ∣ q+1) : J((-6 : ℤ)*m | q) = 1 := by
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  have hm' : Odd m := Nat.odd_iff.mpr (by omega)
  have he : (-1 : ℤ) ≡ q [ZMOD m] := by
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    exact_mod_cast hd
  have hq' : q % 4 = 3 := by omega
  have h₁ : J((-6 : ℤ) | q) = 1 := by
    rw [jacobiSym.mod_right _ ho, show q % (4 * (-6 : ℤ).natAbs) = 7 from hq]
    decide +kernel
  rw [jacobiSym.mul_left, h₁, one_mul]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm') with h|h
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four h ho, jacobiSym.mod_left' he.symm.eq,
        jacobiSym.at_neg_one hm', ZMod.χ₄_nat_one_mod_four h]
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four h hq', jacobiSym.mod_left' he.symm.eq,
        jacobiSym.at_neg_one hm', ZMod.χ₄_nat_three_mod_four h, neg_neg]

private lemma auxRoot (m q : ℕ) (hm : m % 6 = 1)
    (hp : q.Prime) (hq : q % 24 = 7) (hd : m ∣ q+1) :
    ∃ t c : ℤ, (q : ℤ)*c = 6 + (m : ℤ)*t^2 := by
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one (auxJacobi m q hm hq hd)
  obtain ⟨b, hb⟩ := hd
  have hmb : (m : ZMod q) * b = 1 := by
    have hh := congrArg (fun i : ℕ => (i : ZMod q)) hb
    push_cast at hh
    simpa using hh.symm
  have hv : (q : ℤ) ∣ 6 + (m : ℤ)*((x.val : ℤ)*b)^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hx ⊢
    rw [ZMod.natCast_zmod_val]
    calc
      _ = 6 + (x*x)*b*((m : ZMod q)*b) := by ring
      _ = 0 := by rw [← hx, hmb]; linear_combination -6 * hmb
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
  det6 : A.det = 6
  pos : ∀ x y z, A.Q x y z ≤ 0 → x = 0 ∧ y = 0 ∧ z = 0
  skip3 : ∀ x y z, A.Q x y z ≠ 3
  rep : ∃ x y z, A.Q x y z = m

private lemma noThree (m q r s z : ℤ) (hm : m % 3 = 1) (hq : q % 3 = 1)
    (h : q*m*3 = q*r^2 + s^2 + 6*m*z^2) : False := by
  have hq' : (q : ZMod 3) = 1 := by
    rw [← Int.cast_one (R := ZMod 3), ZMod.intCast_eq_intCast_iff]
    exact hq
  have h0 : (r : ZMod 3)^2 + (s : ZMod 3)^2 = 0 := by
    have h' := congrArg (fun i : ℤ => (i : ZMod 3)) h
    push_cast at h'
    simpa [hq', show (3 : ZMod 3) = 0 by decide, show (6 : ZMod 3) = 0 by decide] using h'.symm
  have aux : ∀ u v : ZMod 3, u^2 + v^2 = 0 → u = 0 ∧ v = 0 := by decide
  obtain ⟨hr, hs⟩ := aux _ _ h0
  obtain ⟨r',hr'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hr
  obtain ⟨s',hs'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp hs
  norm_num at hr' hs'
  rw [hr', hs'] at h
  have h' : q*m = 3*(q*r'^2+s'^2) + 2*m*z^2 := by linarith
  have hm' : (m : ZMod 3) = 1 := by
    rw [← Int.cast_one (R := ZMod 3), ZMod.intCast_eq_intCast_iff]
    exact hm
  have hh := congrArg (fun i : ℤ => (i : ZMod 3)) h'
  push_cast at hh
  have hen : ∀ w : ZMod 3, 1 ≠ 2*w^2 := by decide
  apply hen z
  simpa [hq', hm', show (3 : ZMod 3) = 0 by decide] using hh

private lemma construct (m q b t c : ℤ) (hm : 0 < m) (hq : 0 < q)
    (hm3 : m % 3 = 1) (hq3 : q % 3 = 1)
    (hb : q + 1 = m*b) (hc : q*c = 6 + m*t^2) :
    Good m ⟨m,b,c,1,0,t⟩ := by
  let A : Form := ⟨m,b,c,1,0,t⟩
  have ident (x y z : ℤ) :
      q*m*A.Q x y z = q*(m*x+y)^2 + (q*y+m*t*z)^2 + 6*m*z^2 := by
    dsimp [A,Q]
    linear_combination -q*y^2 * hb + m*z^2 * hc
  constructor
  · dsimp [det]
    linear_combination hc - c * hb
  · intro x y z h
    have hn : q*m*A.Q x y z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    rw [ident] at hn
    have h₁ : q*(m*x+y)^2 ≤ 0 := by
      linarith [sq_nonneg (q*y+m*t*z), show 0 ≤ 6*m*z^2 by positivity]
    have h₂ : (q*y+m*t*z)^2 ≤ 0 := by
      linarith [show 0 ≤ q*(m*x+y)^2 by positivity, show 0 ≤ 6*m*z^2 by positivity]
    have hz : z = 0 := by
      by_contra hz
      linarith [show 0 ≤ q*(m*x+y)^2 by positivity,
        sq_nonneg (q*y+m*t*z), show 0 < 6*m*z^2 by positivity]
    subst z
    have hy : y = 0 := by
      simp only [mul_zero, add_zero] at h₂
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h₂ (sq_nonneg _)))).resolve_left hq.ne'
    subst y
    refine ⟨?_,rfl,rfl⟩
    by_contra hx
    simp only [add_zero] at h₁
    exact (not_lt_of_ge h₁) (by positivity)
  · intro x y z h
    exact noThree m q (m*x+y) (q*y+m*t*z) z hm3 hq3
      ((congrArg (q*m*·) h.symm).trans (ident x y z))
  · exact ⟨1,0,0,by simp [Q]⟩

private lemma initial (m : ℕ) (hm : m % 6 = 1) : ∃ A, Good m A := by
  obtain ⟨q, hp, hq, hd⟩ := auxPrime m hm
  obtain ⟨t,c,hc⟩ := auxRoot m q hm hp hq hd
  obtain ⟨b,hb⟩ := hd
  exact ⟨_, construct m q b t c (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast hb) hc⟩

variable {m : ℤ} {A : Form}

private lemma Good.posDiag (h : Good m A) : 0 < A.a ∧ 0 < A.b ∧ 0 < A.c := by
  have pa := h.pos 1 0 0
  have pb := h.pos 0 1 0
  have pc := h.pos 0 0 1
  simp [Q] at pa pb pc
  exact ⟨pa,pb,pc⟩

def swap₁ (A : Form) : Form := ⟨A.b,A.a,A.c,A.d,A.f,A.e⟩
def swap₂ (A : Form) : Form := ⟨A.a,A.c,A.b,A.e,A.d,A.f⟩

private lemma Good.swap₁ (h : Good m A) : Good m A.swap₁ := by
  have eq (x y z : ℤ) : A.swap₁.Q x y z = A.Q y x z := by dsimp [Q, Form.swap₁]; ring
  constructor
  · rw [← h.det6]; dsimp [det, Form.swap₁]; ring
  · intro x y z hn
    obtain ⟨hy,hx,hz⟩ := h.pos y x z ((eq x y z) ▸ hn)
    exact ⟨hx,hy,hz⟩
  · intro x y z; rw [eq]; exact h.skip3 _ _ _
  · obtain ⟨x,y,z,hr⟩ := h.rep
    exact ⟨y,x,z,(eq _ _ _).trans hr⟩

private lemma Good.swap₂ (h : Good m A) : Good m A.swap₂ := by
  have eq (x y z : ℤ) : A.swap₂.Q x y z = A.Q x z y := by dsimp [Q, Form.swap₂]; ring
  constructor
  · rw [← h.det6]; dsimp [det, Form.swap₂]; ring
  · intro x y z hn
    obtain ⟨hx,hz,hy⟩ := h.pos x z y ((eq x y z) ▸ hn)
    exact ⟨hx,hy,hz⟩
  · intro x y z; rw [eq]; exact h.skip3 _ _ _
  · obtain ⟨x,y,z,hr⟩ := h.rep
    exact ⟨x,z,y,(eq _ _ _).trans hr⟩

def shift (A : Form) (i j : ℤ) : Form :=
  ⟨A.a,A.b,A.Q i j 1,A.d,A.e+A.a*i+A.d*j,A.f+A.d*i+A.b*j⟩

private lemma Good.shift (h : Good m A) (i j : ℤ) : Good m (A.shift i j) := by
  have eq (x y z : ℤ) : (A.shift i j).Q x y z = A.Q (x+i*z) (y+j*z) z := by
    dsimp [Q, Form.shift]; ring
  constructor
  · rw [← h.det6]; dsimp [det, Form.shift,Q]; ring
  · intro x y z hn
    rw [eq] at hn
    obtain ⟨hx,hy,hz⟩ := h.pos _ _ _ hn
    subst z
    simp_all only [mul_zero, add_zero, and_self]
  · intro x y z; rw [eq]; exact h.skip3 _ _ _
  · obtain ⟨x,y,z,hr⟩ := h.rep
    exact ⟨x-i*z,y-j*z,z,by rw [eq, sub_add_cancel, sub_add_cancel, hr]⟩

private def Minimal (m : ℤ) (A : Form) : Prop :=
  Good m A ∧ ∀ B, Good m B → A.tr ≤ B.tr

private lemma Minimal.swap₁ (h : Minimal m A) : Minimal m A.swap₁ :=
  ⟨h.1.swap₁,fun B hb => le_trans (by dsimp [tr,Form.swap₁]; omega) (h.2 B hb)⟩

private lemma Minimal.swap₂ (h : Minimal m A) : Minimal m A.swap₂ :=
  ⟨h.1.swap₂,fun B hb => le_trans (by dsimp [tr,Form.swap₂]; omega) (h.2 B hb)⟩

private lemma Minimal.orderAB (h : Minimal m A) :
    ∃ B, Minimal m B ∧ B.a ≤ B.b ∧ B.c = A.c ∧ B.b = max A.a A.b := by
  rcases le_total A.a A.b with hab | hba
  · exact ⟨A,h,hab,rfl,(max_eq_right hab).symm⟩
  · exact ⟨A.swap₁,h.swap₁,hba,rfl,(max_eq_left hba).symm⟩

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

private lemma Minimal.last (h : Minimal m A) (i j : ℤ) : A.c ≤ A.Q i j 1 := by
  have he := h.2 _ (h.1.shift i j)
  dsimp [tr,shift] at he
  omega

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

private lemma Minimal.bound (h : Minimal m A) (hab : A.a ≤ A.b) (hbc : A.b ≤ A.c) :
    A.a*A.b*A.c ≤ 24 := by
  obtain ⟨ha,hb,hc⟩ := h.1.posDiag
  obtain ⟨hx,hy,hz⟩ := h.pairs
  have hd := h.1.det6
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

private lemma small_even (b c d e f : ℤ) (hb : 2 ≤ b) (hbc : b ≤ c)
    (hbd : 2*b*c ≤ 24) (hd : |2*d| ≤ 2) (he : |2*e| ≤ 2) (hf : |2*f| ≤ b)
    (hdet : 2*b*c + 2*d*e*f - 2*f^2 - b*e^2 - c*d^2 = 6) : 2 ∣ b ∧ 2 ∣ c := by
  have hb3 : b ≤ 3 := by
    by_contra! h
    have : 2*4*4 ≤ 2*b*c := by gcongr <;> omega
    omega
  have hc6 : c ≤ 6 := by
    have : 2*2*c ≤ 2*b*c := by gcongr; omega
    omega
  simp only [abs_le] at hd he hf
  have check : ∀ b ∈ Finset.Icc (2:ℤ) 3, ∀ c ∈ Finset.Icc b 6,
      ∀ d ∈ Finset.Icc (-1:ℤ) 1, ∀ e ∈ Finset.Icc (-1:ℤ) 1, ∀ f ∈ Finset.Icc (-1:ℤ) 1,
      2*b*c + 2*d*e*f - 2*f^2 - b*e^2 - c*d^2 = 6 → 2 ∣ b ∧ 2 ∣ c := by
    decide +kernel
  exact check b (Finset.mem_Icc.mpr ⟨hb,hb3⟩) c (Finset.mem_Icc.mpr ⟨hbc,hc6⟩)
    d (Finset.mem_Icc.mpr (by omega)) e (Finset.mem_Icc.mpr (by omega))
    f (Finset.mem_Icc.mpr (by omega)) hdet

private lemma classified (h : Minimal m A) (hab : A.a ≤ A.b) (hbc : A.b ≤ A.c)
    (hm : m % 2 = 1) : ∃ x y z : ℤ, x^2 + y^2 + 6*z^2 = m := by
  have hbd := h.bound hab hbc
  obtain ⟨ha,hb,hc⟩ := h.1.posDiag
  obtain ⟨hd,he,hf⟩ := h.pairs
  obtain ⟨x,y,z,hr⟩ := h.1.rep
  have hdet := h.1.det6
  unfold det at hdet
  have ha2 : A.a ≤ 2 := by
    by_contra! h'
    have : 3*3*3 ≤ A.a*A.b*A.c := by gcongr <;> omega
    omega
  rcases show A.a = 1 ∨ A.a = 2 by omega with ha'|ha'
  · have hd' : A.d = 0 := by rw [abs_le] at hd; omega
    have he' : A.e = 0 := by rw [abs_le] at he; omega
    rw [ha',hd',he'] at hdet
    have hbc8 : A.b*A.c ≤ 8 := by
      have hf' : |2*A.f|^2 ≤ A.b*A.c := by
        rw [sq]; gcongr; exact hf.trans hbc
      rw [sq_abs] at hf'
      linarith
    have hb2 : A.b ≤ 2 := by
      by_contra! h'
      have : 3*3 ≤ A.b*A.c := by gcongr <;> omega
      omega
    have hn := h.1.skip3 1 1 0
    simp [Q,ha',hd'] at hn
    have hb' : A.b = 1 := by omega
    have hf' : A.f = 0 := by rw [abs_le] at hf; omega
    rw [hb',hf'] at hdet
    have hc' : A.c = 6 := by linarith
    exact ⟨x,y,z,by simpa [Q,ha',hb',hc',hd',he',hf'] using hr⟩
  · rw [ha'] at hab hbd hd he hdet
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := small_even _ _ _ _ _ hab hbc hbd hd he hf hdet
    have hm2 : 2 ∣ m := by
      rw [← hr, Q, ha',hu,hv]
      exact ⟨x^2+u*y^2+v*z^2+A.d*x*y+A.e*x*z+A.f*y*z,by ring⟩
    omega

theorem represent (m : ℕ) (hm : m % 6 = 1) : ∃ x y z : ℤ, x^2+y^2+6*z^2=m := by
  obtain ⟨A,hA,h₁,h₂⟩ := sorted (initial m hm)
  exact classified hA h₁ h₂ (by omega)

end Form
end RepSix

theorem OMA.solution : OMA.R_oeis_a290472_R2_H3_R1.H1 := by
  intro m _ hm
  exact RepSix.Form.represent m hm
