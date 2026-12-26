import OMAReductions.R_oeis_a024206_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common factors and a residue obstruction for A024206

Reduction oeis-a024206.R2.H2.R1 of step oeis-a024206.R2.H2.
Credit: @kimihiro64. Builds on R2 by @Pixelstorm44.

If 2m+1 = uv with 1 < u < v, remove the common divisor g from
(u²-1)/4 and (v²-1)/4. Write the coprime quotients as c and e.
The remaining part H of the primorial is both c+e u² and e+c v².
Thus -ce is a square modulo H. Every small prime failing this test
divides g, and their entire product M satisfies 4ce M² < p#.
If ce is a square, every small prime 3 mod 4 must divide g.
-/

namespace OMA.R_oeis_a024206_R2_H2_R1
open Finset

lemma minus_one {l c e H z : ℕ} (prime : l.Prime) (div : l ∣ H)
    (cop : Nat.Coprime H (c*e)) (root : H ∣ z^2+c*e)
    (sq : IsSquare (c*e)) : l % 4 ≠ 3 := by
  let : Fact l.Prime := ⟨prime⟩
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp sq
  have nz : (w : ZMod l) ≠ 0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff w l).mp h
    have : l ∣ c*e := by rw [hw]; exact dvd_pow dv (by decide : 2 ≠ 0)
    exact (prime.coprime_iff_not_dvd.mp (cop.of_dvd_left div)) this
  have zero := (ZMod.natCast_eq_zero_iff _ l).mpr (div.trans root)
  rw [hw,Nat.cast_add,Nat.cast_pow,Nat.cast_pow] at zero
  apply ZMod.exists_sq_eq_neg_one_iff.mp
  refine (isSquare_iff_exists_sq _).mpr ⟨(z : ZMod l) / w,?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ nz), neg_mul, one_mul]
  exact (eq_neg_of_add_eq_zero_left zero).symm

lemma charge {p g H c e : ℕ} (pg : 0 < g) (pc : 0 < c) (pe : 0 < e)
    (fac : primorial p = g*H) (eq : H = c+e+4*g*c*e)
    (S : Finset ℕ) (mem : ∀ l ∈ S, l.Prime ∧ l ≤ p ∧ ¬ l ∣ H) :
    (∏ l ∈ S, l) ∣ g ∧ 4*c*e*(∏ l ∈ S, l)^2 < primorial p := by
  have divides : (∏ l ∈ S, l) ∣ g := by
    apply prod_primes_dvd _ (fun l h => (mem l h).1.prime)
    intro l h
    obtain ⟨hl,le,nd⟩ := mem l h
    have dv := hl.dvd_primorial_iff.mpr le
    rw [fac] at dv
    exact (hl.dvd_mul.mp dv).resolve_right nd
  refine ⟨divides,?_⟩
  have le := Nat.pow_le_pow_left (Nat.le_of_dvd pg divides) 2
  calc
    _ ≤ 4*c*e*g^2 := Nat.mul_le_mul_left _ le
    _ = g*(4*g*c*e) := by ring
    _ < g*H := Nat.mul_lt_mul_of_pos_left (by omega) pg
    _ = _ := fac.symm

lemma quarter {u : ℕ} (hu : 1 < u) (odd : Odd u) :
    ∃ A : ℕ, 0 < A ∧ 2 ∣ A ∧ u^2 = 4*A+1 := by
  obtain ⟨k,rfl⟩ := odd
  have pos : 0 < k := by omega
  exact ⟨k*(k+1), Nat.mul_pos pos (by omega), even_iff_two_dvd.mp (Nat.even_mul_succ_self k),
    by ring⟩

lemma normalize {p u v : ℕ} (lo : 1 < u) (lt : u < v)
    (ou : Odd u) (ov : Odd v) (prod : (u*v)^2 = 4*primorial p+1) :
    ∃ g H c e : ℕ, 0 < g ∧ 2 ∣ g ∧ 0 < c ∧ c < e ∧ c.Coprime e ∧
      u^2 = 4*g*c+1 ∧ v^2 = 4*g*e+1 ∧ primorial p = g*H ∧
      H = c+e+4*g*c*e ∧ H = c+e*u^2 ∧ H = e+c*v^2 ∧
      g.Coprime H ∧ H.Coprime (c*e) ∧ H ∣ (e*u)^2 + c*e := by
  obtain ⟨A,hA,a,au⟩ := quarter lo ou
  obtain ⟨B,hB,b,bv⟩ := quarter (lo.trans lt) ov
  let g := A.gcd B
  let c := A/g
  let e := B/g
  let H := c+e+4*g*c*e
  have pg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have ac : g*c = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have be : g*e = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have pc : 0 < c := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at ac
    omega
  have ce : c < e := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    rw [ac,be]
    nlinarith
  have rel : c.Coprime e := Nat.coprime_div_gcd_div_gcd pg
  have lhs : u^2 = 4*g*c+1 := by rw [mul_assoc,ac,au]
  have rhs : v^2 = 4*g*e+1 := by rw [mul_assoc,be,bv]
  have fac : primorial p = g*H := by
    rw [mul_pow,lhs,rhs] at prod
    have h : (4*g*c+1)*(4*g*e+1) = 4*(g*H)+1 := by unfold H; ring
    omega
  have first : H = c+e*u^2 := by rw [lhs]; unfold H; ring
  have second : H = e+c*v^2 := by rw [rhs]; unfold H; ring
  have gh : g.Coprime H := (Nat.squarefree_mul_iff.mp (show Squarefree (g*H) by rw [← fac]; exact squarefree_primorial p)).1
  have hc : H.Coprime (c*e) := by
    apply Nat.coprime_of_dvd
    intro l hl dh mul
    rcases hl.dvd_mul.mp mul with dc|de
    · rw [second] at dh
      exact hl.not_dvd_one (rel.gcd_eq_one ▸ Nat.dvd_gcd dc
        ((Nat.dvd_add_left (dvd_mul_of_dvd_left dc _)).mp dh))
    · rw [first] at dh
      exact hl.not_dvd_one (rel.gcd_eq_one ▸ Nat.dvd_gcd
        ((Nat.dvd_add_left (dvd_mul_of_dvd_left de _)).mp dh) de)
  refine ⟨g,H,c,e,pg,Nat.dvd_gcd a b,pc,ce,rel,lhs,rhs,fac,rfl,first,second,gh,hc,?_⟩
  exact ⟨e,by rw [first]; ring⟩

/-- A square product forces every prime 3 modulo 4 into the common part. -/
def H1 : Prop := ∀ p u v g H c e : ℕ, p.Prime → u.Prime → p < u → u < v →
    (∃ s : ℕ, s.Prime ∧ u < s ∧ s ∣ v) →
    0 < g → 2 ∣ g → 0 < c → c < e → c.Coprime e →
    u^2 = 4*g*c+1 → v^2 = 4*g*e+1 → primorial p = g*H →
    H = c+e+4*g*c*e → H = c+e*u^2 → H = e+c*v^2 →
    g.Coprime H → H.Coprime (c*e) → H ∣ (e*u)^2+c*e →
    IsSquare (c*e) →
    (∀ S : Finset ℕ, (∀ l ∈ S, l.Prime ∧ l ≤ p ∧ l % 4 = 3) →
      (∏ l ∈ S, l) ∣ g ∧ 4*c*e*(∏ l ∈ S, l)^2 < primorial p) → False

/-- In the other case the forced primes depend on the product ce. -/
def H2 : Prop := ∀ p u v g H c e : ℕ, p.Prime → u.Prime → p < u → u < v →
    (∃ s : ℕ, s.Prime ∧ u < s ∧ s ∣ v) →
    0 < g → 2 ∣ g → 0 < c → c < e → c.Coprime e →
    u^2 = 4*g*c+1 → v^2 = 4*g*e+1 → primorial p = g*H →
    H = c+e+4*g*c*e → H = c+e*u^2 → H = e+c*v^2 →
    g.Coprime H → H.Coprime (c*e) → H ∣ (e*u)^2+c*e →
    ¬ IsSquare (c*e) →
    (∀ S : Finset ℕ, (∀ l ∈ S, l.Prime ∧ l ≤ p ∧ ∀ z : ℕ, ¬ l ∣ z^2+c*e) →
      (∏ l ∈ S, l) ∣ g ∧ 4*c*e*(∏ l ∈ S, l)^2 < primorial p) → False

lemma ordered {p m r s : ℕ} (h1 : H1) (h2 : H2) (hp : p.Prime)
    (hm : m*(m+1) = primorial p) (hr : r.Prime) (hs : s.Prime)
    (pr : p < r) (rs : r < s) (rd : r ∣ 2*m+1) (sd : s ∣ 2*m+1) : False := by
  obtain ⟨v,hv⟩ := rd
  have sv : s ∣ v := by
    rw [hv] at sd
    exact (hs.dvd_mul.mp sd).resolve_left
      (fun h => rs.not_ge (Nat.le_of_dvd hr.pos h))
  have odd : Odd (r*v) := hv ▸ (show Odd (2*m+1) from ⟨m,rfl⟩)
  obtain ⟨ro,vo⟩ := Nat.odd_mul.mp odd
  have rv := rs.trans_le (Nat.le_of_dvd vo.pos sv)
  have disc : (r*v)^2 = 4*primorial p+1 := by rw [← hv,← hm]; ring
  obtain ⟨g,H,c,e,pg,two,pc,ce,rel,lhs,rhs,fac,eq,fst,snd,gh,hc,root⟩ :=
    normalize hr.one_lt rv ro vo disc
  have big : ∃ w : ℕ, w.Prime ∧ r < w ∧ w ∣ v := ⟨s,hs,rs,sv⟩
  by_cases sq : IsSquare (c*e)
  · apply h1 p r v g H c e hp hr pr rv big pg two pc ce rel lhs rhs fac eq fst snd gh hc root sq
    intro S hS
    apply charge pg pc (pc.trans ce) fac eq S
    intro l hl
    obtain ⟨prime,le,mod⟩ := hS l hl
    exact ⟨prime,le,fun dv => minus_one prime dv hc root sq mod⟩
  · apply h2 p r v g H c e hp hr pr rv big pg two pc ce rel lhs rhs fac eq fst snd gh hc root sq
    intro S hS
    apply charge pg pc (pc.trans ce) fac eq S
    intro l hl
    obtain ⟨prime,le,bad⟩ := hS l hl
    exact ⟨prime,le,fun dv => bad (e*r) (dv.trans root)⟩

theorem main : H1 → H2 → OMA.R_oeis_a024206_R2.H2 := by
  intro h1 h2 p m r s hp hm hr hs pr ps rd sd
  rcases lt_trichotomy r s with h|h|h
  · exact (ordered h1 h2 hp hm hr hs pr h rd sd).elim
  · exact h
  · exact (ordered h1 h2 hp hm hs hr ps h sd rd).elim

end OMA.R_oeis_a024206_R2_H2_R1
