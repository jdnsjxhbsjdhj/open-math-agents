import OMAReductions.R_oeis_a351871_R1_H2_R3
import Mathlib

/-!
# Parity obstruction for arithmetic returns in the gcd recurrence

Reduction oeis-a351871.R1.H2.R3.H2.R1. Credit: @MonMothma1ABY.

Robert Gerbicz's conjecture is recorded in https://oeis.org/A351871
(Sudharsan Rajendiran). The mixed branch is from @neurofoo. We use
@yxchen-leo's ray_segment, ray_det_shift, normalized_halves and other
lemmas in #269536. The factor condition follows @sashaMSU's observation
in desk note 2519375. @survexman pointed out short (1,2) returns in
note 2529189. Here the forced second such return gives a contradiction.

For any hypothetical progression, follow slopes (a,b) and actual values
(x,y) at every phase, allowing the gcd word to vary between laps.
A bounded gcd must divide the slope sum. At a proportional pair, opposite
slope parities force a short transition to (1,2) which cannot be repeated.
Thus both slopes there are odd, and every term has parity opposite its
slope. The slope pair (1,1) is excluded by an integer descent.

The remaining hypotheses start two steps later. The first bounded gcd
g gives a=gm+1, b=gc-1, T=gn with g even and m odd. Thus the parity
of c is independent of the lap. Both residual problems remain open.
-/

namespace OMA.R_oeis_a351871_R1_H2_R3_H2_R1

open OMA.S_oeis_a351871 OMA.R_oeis_a351871_R1_H2_R3

/-- After the first two transitions the new pair is even, even.
Here the normalized scale n is necessarily odd. -/
def H1 : Prop :=
  ∀ a b t d N : ℕ, 1 < a → 1 < b → a.Coprime b →
    a%2=1 → b%2=1 → 0 < t → t%2=0 → 0 < d → d%2=0 → 0 < N →
    (∀ p : ℕ, p.Prime → p ∣ b → p ∣ d) →
    (∀ q : ℕ, q ∣ b*(a+b) → q.Coprime d → q ∣ b+1) →
    (∀ k : ℕ,
      let T := t+k*d
      let g := (b*T).gcd (T+a+b)
      ∃ c m n : ℕ, g%2=0 ∧ 1 < c ∧ c%2=1 ∧ g*c=b+1 ∧
        a=g*m+1 ∧ m%2=1 ∧ T=g*n ∧ n%2=1 ∧
        st (T+a+b) (g+(c*T+c+m)) N = (a*(T+d),b*(T+d))) → False

/-- After the first two transitions the new pair is even, odd. -/
def H2 : Prop :=
  ∀ a b t d N : ℕ, 1 < a → 1 < b → a.Coprime b →
    a%2=1 → b%2=1 → 0 < t → t%2=0 → 0 < d → d%2=0 → 0 < N →
    (∀ p : ℕ, p.Prime → p ∣ b → p ∣ d) →
    (∀ q : ℕ, q ∣ b*(a+b) → q.Coprime d → q ∣ b+1) →
    (∀ k : ℕ,
      let T := t+k*d
      let g := (b*T).gcd (T+a+b)
      ∃ c m n : ℕ, g%2=0 ∧ 1 < c ∧ c%2=0 ∧ g*c=b+1 ∧
        a=g*m+1 ∧ m%2=1 ∧ T=g*n ∧
        st (T+a+b) (g+(c*T+c+m)) N = (a*(T+d),b*(T+d))) → False


lemma laps {a b t d P : ℕ}
    (ret : ∀ k : ℕ, st (a*(t+k*d)) (b*(t+k*d)) P =
      (a*(t+(k+1)*d),b*(t+(k+1)*d))) (k l : ℕ) :
    st (a*(t+k*d)) (b*(t+k*d)) (l*P) =
      (a*(t+(k+l)*d),b*(t+(k+l)*d)) := by
  induction l with
  | zero => simp [st]
  | succ l ih =>
    rw [Nat.succ_mul,state_add,ih]
    exact ret (k+l)

/-- A return along an entire arithmetic progression forces a primitive
integer slope pair at every phase. A divisibility failure would rescale
the growing parameter by at most half, contradicting ray_segment. -/
lemma orbit {A B t d P : ℕ} (ha : 0 < A) (hb : 0 < B) (hab : A.Coprime B)
    (ht : 0 < t) (hd : 0 < d) (hp : 0 < P)
    (ret : ∀ k : ℕ, st (A*(t+k*d)) (B*(t+k*d)) P =
      (A*(t+(k+1)*d),B*(t+(k+1)*d))) :
    ∃ R : ℕ → ℕ → ℕ → ℕ → Prop, R A B (A*t) (B*t) ∧
    ∀ a b x y, R a b x y →
      0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < x ∧ 0 < y ∧
      (let g := x.gcd y
       let z := g+(x+y)/g
       (a*y=b*x → R b 1 y z) ∧
       (a*y≠b*x → ∃ c : ℕ, 0 < c ∧ g*c=a+b ∧ R b c y z)) := by
  let R := fun a b x y : ℕ =>
    0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < x ∧ 0 < y ∧
    ∀ N : ℕ, ∃ n ≥ N, ∀ M : ℕ, ∃ z > M, (∀ i ≤ M, 0 < i → i ∣ z) ∧
      ∃ u ≥ z, st (a*z+x) (b*z+y) n = (A*u,B*u)
  refine ⟨R,⟨ha,hb,hab,Nat.mul_pos ha ht,Nat.mul_pos hb ht,?_⟩,?_⟩
  · intro N
    refine ⟨N*P,Nat.le_mul_of_pos_right _ hp,?_⟩
    intro M
    let k := (M+1)*M.factorial
    have hk : M < k := Nat.le_mul_of_pos_right _ (Nat.factorial_pos M)
    refine ⟨k*d,lt_of_lt_of_le hk (Nat.le_mul_of_pos_right _ hd),?_,t+(k+N)*d,
      by rw [Nat.add_mul]; omega,?_⟩
    · exact fun i hi pi => dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (Nat.dvd_factorial pi hi) _) _
    · rw [← Nat.mul_add,← Nat.mul_add,Nat.add_comm (k*d)]
      exact laps ret k N
  intro a b x y h
  obtain ⟨pa,pb,cp,px,py,H⟩ := h
  let g := x.gcd y
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ px
  have pz : 0 < g+(x+y)/g := Nat.add_pos_left pg _
  refine ⟨pa,pb,cp,px,py,?_,?_⟩
  · intro eq
    obtain ⟨k,rfl,rfl⟩ := ray_zero pa cp eq
    have pk : 0 < k := Nat.pos_of_mul_pos_left px
    refine ⟨pb,by decide,Nat.coprime_one_right _,py,pz,?_⟩
    intro N
    obtain ⟨n,hn,h⟩ := H (N+1)
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨n,by omega,?_⟩
      intro M
      obtain ⟨z,hz,div,u,hu,e⟩ := h M
      refine ⟨z,hz,div,u,hu,?_⟩
      rw [proportional_step cp (Nat.add_pos_right _ px)] at e
      rw [Nat.gcd_mul_right, cp.gcd_eq_one,Nat.one_mul k,← Nat.add_mul,
        Nat.mul_div_cancel _ pk,← Nat.add_assoc k a b]
      exact e
  intro ne
  let D := a*y+b*x
  have shifted (z : ℕ) (hz : ∀ i ≤ D, 0 < i → i ∣ z) :
      (a*z+x).gcd (b*z+y)=g := by
    simpa [g] using ray_det_shift (t:=0) ne (by simpa using px) hz
  have div : g ∣ a+b := by
    by_contra bad
    obtain ⟨n,hn,h⟩ := H 1
    cases n with
    | zero => omega
    | succ n =>
      let j := (b*g).gcd (a+b)
      have pj : 0 < j := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos pb pg)
      obtain ⟨K,hK⟩ := ray_segment n (b*g/j) ((a+b)/j) y (g+(x+y)/g) A B
        (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos pb pg) (Nat.gcd_dvd_left _ _)) pj)
        (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) pj)
        (Nat.coprime_div_gcd_div_gcd pj) ha hab
      obtain ⟨z,hz,dz,u,hu,e⟩ := h (D+g+2*K)
      have ez := shifted z (fun i hi => dz i (by omega))
      rw [divided_step ez pg, Nat.mod_eq_zero_of_dvd (dz g (by omega) pg),
        Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.zero_add] at e
      have half : 2*(j*(z/g)) ≤ z := by
        rw [← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (normalized_halves cp pg bad)).trans (Nat.mul_div_le _ _)
      rcases hK (j*(z/g)) u (Nat.add_pos_right _ py) (Nat.add_pos_right _ pz) e with h'|h' <;> omega
  have pc := Nat.div_pos (Nat.le_of_dvd (by omega) div) pg
  have cp' : b.Coprime ((a+b)/g) := by
    apply Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd div)
    show b.gcd (a+b) = 1
    rw [Nat.gcd_add_self_right,cp.symm.gcd_eq_one]
  refine ⟨_,pc,Nat.mul_div_cancel' div,pb,pc,cp',py,pz,?_⟩
  intro N
  obtain ⟨n,hn,h⟩ := H (N+1)
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨n,by omega,?_⟩
    intro M
    obtain ⟨z,hz,dz,u,hu,e⟩ := h (M+D)
    rw [constant_step (shifted z (fun i hi => dz i (by omega))) pg div] at e
    exact ⟨z,by omega,fun i hi => dz i (by omega),u,hu,e⟩

lemma lap_first {a b T : ℕ} (cp : a.Coprime b) (ht : 0<T) (n : ℕ) :
    st (a*T) (b*T) (n+1) = st (b*T) (T+a+b) n := by
  rw [state_first,Nat.gcd_mul_right, cp.gcd_eq_one,Nat.one_mul,← Nat.add_mul,
      Nat.mul_div_cancel _ ht,← Nat.add_assoc]

lemma long_lap {a b t d P : ℕ} (pa : 1 < a) (cp : a.Coprime b)
    (pt : 0 < t) (pd : 0 < d) (pp : 0 < P)
    (ret : ∀ k : ℕ, st (a*(t+k*d)) (b*(t+k*d)) P =
      (a*(t+(k+1)*d),b*(t+(k+1)*d))) : 2 < P := by
  by_contra bad
  have r0 := ret 0
  have r1 := ret 1
  simp only [zero_mul,zero_add,add_zero,one_mul] at r0 r1
  have pt' : 0 < t+d := by omega
  rcases (show P=1 ∨ P=2 by omega) with p|p
  · rw [p,lap_first cp pt 0] at r0
    rw [p,lap_first cp pt' 0] at r1
    have e0 : b*t = a*(t+d) := congrArg Prod.fst r0
    have e1 : b*(t+d) = a*(t+(1+1)*d) := congrArg Prod.fst r1
    have eb : b=a := Nat.eq_of_mul_eq_mul_right pd (by nlinarith only [e0,e1])
    rw [eb] at e0
    exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by omega : t<t+d) (by omega : 0<a))) e0
  · rw [p,lap_first cp pt 1] at r0
    rw [p,lap_first cp pt' 1] at r1
    have e0 : t+a+b = a*(t+d) := congrArg Prod.fst r0
    have e1 : t+d+a+b = a*(t+(1+1)*d) := congrArg Prod.fst r1
    nlinarith only [e0,e1,Nat.mul_lt_mul_of_pos_right pa pd]


lemma one_impossible (a b g : ℕ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hd : g ∣ b + 1) (odd : g % 2 = 1) (eq : g ^ 2 = b * (a + b)) : False := by
  have cop : Nat.Coprime b g :=
    Nat.Coprime.of_dvd_right hd (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b))
  have db : b ∣ g ^ 2 := ⟨a + b, eq⟩
  have b1 := (cop.pow_right 2).eq_one_of_dvd db
  have bound := Nat.le_of_dvd (by omega : 0 < b + 1) hd
  have g1 : g = 1 := by omega
  subst b g
  omega

lemma two_only (a b g h c : ℕ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (hh : 0 < h) (hc : 0 < c) (ec : g * c = b + 1) (hd : g ∣ a + b)
    (eq : g ^ 2 = b * (a + b) + g * c * h ^ 2) :
    a = 1 ∧ g = b + 1 ∧ c = 1 ∧ h = 1 := by
  have low := Nat.le_of_dvd (by omega : 0 < a + b) hd
  have high : g ≤ b + 1 := ec ▸ Nat.le_mul_of_pos_right g hc
  have h1 : 1 ≤ h ^ 2 := Nat.one_le_pow 2 h hh
  have gs : (b + 1) * g ≤ g * g := by
    rw [← sq, eq, ec]
    nlinarith [Nat.mul_le_mul_left b low, Nat.mul_le_mul_left (b + 1) h1]
  have geq := le_antisymm high (Nat.le_of_mul_le_mul_right gs hg)
  have c1 : c = 1 := Nat.eq_of_mul_eq_mul_left hg (by simpa only [mul_one] using ec.trans geq.symm)
  rw [ec, geq] at eq
  have a1 : a = 1 := by
    by_contra! ne
    nlinarith [Nat.mul_le_mul_left (b + 1) h1, Nat.mul_le_mul_left b (show 2 ≤ a by omega)]
  subst a
  have hs : h ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos b) (by nlinarith)
  exact ⟨rfl, geq, c1, by nlinarith⟩


/-- Following @sashaMSU's observation about factors avoiding d, a divisor
of b(a+b) coprime to d can be forced into the first gcd. -/
lemma good_factor {a b t d q : ℕ}
    (first : ∀ k : ℕ, (b*(t+k*d)).gcd (t+k*d+a+b) ∣ b+1)
    (hq : q ∣ b*(a+b)) (cop : q.Coprime d) : q ∣ b+1 := by
  by_cases zero : q = 0
  · subst q
    have hd : d = 1 := by simpa using cop
    have hb : b = 0 := by
      rw [zero_dvd_iff, Nat.mul_eq_zero] at hq
      omega
    have bad := first 2
    simp only [hd, hb, Nat.zero_mul, Nat.mul_one, Nat.add_zero, Nat.gcd_zero_left] at bad
    have := Nat.le_of_dvd (by decide : 0 < 0 + 1) bad
    omega
  have : NeZero q := ⟨zero⟩
  let k := ((d : ZMod q)⁻¹ * (-(t + a + b : ZMod q))).val
  have hs : q ∣ t + k*d + a + b := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.mul_comm k d]
    simp only [k, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      ← mul_assoc, ZMod.coe_mul_inv_eq_one d cop.symm]
    ring
  have hm : q ∣ b*(t+k*d) := by
    apply (Nat.dvd_add_iff_left hq).mpr
    rw [← Nat.mul_add, ← Nat.add_assoc (t + k*d)]
    exact dvd_mul_of_dvd_right hs _
  exact (Nat.dvd_gcd hm hs).trans (first k)

lemma prime_support {a b t d : ℕ}
    (first : ∀ k : ℕ, (b*(t+k*d)).gcd (t+k*d+a+b) ∣ b+1)
    {p : ℕ} (pp : Nat.Prime p) (pb : p ∣ b) : p ∣ d := by
  by_contra bad
  have h := good_factor first (dvd_mul_of_dvd_left pb (a+b)) (pp.coprime_iff_not_dvd.mpr bad)
  exact pp.not_dvd_one ((Nat.dvd_add_iff_right pb).mpr h)


lemma odd_gcd_step {x y : ℕ} (h : (x + y) % 2 = 1) :
    x.gcd y % 2 = 1 ∧ (x.gcd y + (x + y) / (x.gcd y)) % 2 = 0 := by
  have hd : x.gcd y ∣ x + y :=
    dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
  have hm : (x.gcd y * ((x + y) / (x.gcd y))) % 2 = 1 := by
    rw [Nat.mul_div_cancel' hd, h]
  rw [Nat.mul_mod] at hm
  have hg : x.gcd y % 2 = 1 := by
    by_contra bad
    rw [show x.gcd y % 2 = 0 by omega, zero_mul] at hm
    contradiction
  rw [hg, one_mul, Nat.mod_mod] at hm
  omega

lemma odd_slope_step {a b g c : ℕ} (hg : g % 2 = 1) (hc : g * c = a + b) :
    c % 2 = (a + b) % 2 := by
  rw [← hc, Nat.mul_mod, hg, one_mul, Nat.mod_mod]

section

variable (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ a b x y, R a b x y →
      0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < x ∧ 0 < y ∧
      (let g := x.gcd y
       let z := g+(x+y)/g
       (a*y=b*x → R b 1 y z) ∧
       (a*y≠b*x → ∃ c : ℕ, 0 < c ∧ g*c=a+b ∧ R b c y z)))

include hR

lemma even_even {a b x y : ℕ} (h : R a b x y) (hx : x % 2 = 0) (hy : y % 2 = 0)
    (ne : a * y ≠ b * x) : a % 2 = 1 ∧ b % 2 = 1 := by
  obtain ⟨_, _, cop, _, _, _, step⟩ := hR a b x y h
  obtain ⟨c, _, hc, _⟩ := step ne
  have hg : 2 ∣ x.gcd y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)
  have hab : 2 ∣ a + b := hg.trans ⟨c, hc.symm⟩
  by_contra bad
  have ha : 2 ∣ a := by omega
  have hb : 2 ∣ b := by omega
  have dv := Nat.dvd_gcd ha hb
  rw [cop.gcd_eq_one] at dv
  omega

end

section

variable (R : ℕ → ℕ → ℕ → ℕ → Prop)
    (hR : ∀ a b x y, R a b x y →
      0 < a ∧ 0 < b ∧ a.Coprime b ∧ 0 < x ∧ 0 < y ∧
      (let g := x.gcd y
       let z := g+(x+y)/g
       (a*y=b*x → R b 1 y z) ∧
       (a*y≠b*x → ∃ c : ℕ, 0 < c ∧ g*c=a+b ∧ R b c y z)))

include hR


lemma ray_next {a b t : ℕ} (h : R a b (a*t) (b*t)) :
    R b 1 (b*t) (t+a+b) := by
  obtain ⟨_,_,cp,px,_,go,_⟩ := hR _ _ _ _ h
  have ht := Nat.pos_of_mul_pos_left px
  have hn := go (by ring)
  rw [Nat.gcd_mul_right,cp.gcd_eq_one,Nat.one_mul,← Nat.add_mul,
    Nat.mul_div_cancel _ ht,← Nat.add_assoc] at hn
  exact hn

/-- From a ray with opposite slope parities the first possible new ray
is (1,2), reached after two nonproportional transitions. -/
lemma forced {a b t : ℕ} (h : R a b (a*t) (b*t)) (mix : (a+b)%2=1) :
    a=1 ∧ (b+1) ∣ t ∧ R 1 2 (t+b+2) (2*(t+b+2)) := by
  obtain ⟨pa,pb,_,_,_,_⟩ := hR _ _ _ _ h
  let x := b*t
  let y := t+a+b
  let g := x.gcd y
  let z := g+(x+y)/g
  have h1 : R b 1 x y := ray_next R hR h
  have ne : b*y≠1*x := by
    dsimp [x,y]
    rw [one_mul]
    exact ne_of_gt (Nat.mul_lt_mul_of_pos_left (by omega) pb)
  obtain ⟨_,_,_,px,py,_,start⟩ := hR _ _ _ _ h1
  obtain ⟨c,pc,ec,h2⟩ := start ne
  change g*c=b+1 at ec
  change R 1 c y z at h2
  have dg : g ∣ b+1 := ⟨c,ec.symm⟩
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ px
  have dt : g ∣ t := by
    have cp : Nat.Coprime b g :=
      Nat.Coprime.of_dvd_right dg (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b))
    exact cp.symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_left x y)
  have ds : g ∣ a+b := by
    apply (Nat.dvd_add_iff_right dt).mpr
    rw [← Nat.add_assoc]
    exact Nat.gcd_dvd_right x y
  have xyodd : (x+y)%2=1 := by
    have e : x%2=b%2*(t%2)%2 := Nat.mul_mod _ _ _
    by_cases et : t%2=0
    · rw [et,Nat.mul_zero] at e
      dsimp only [y]
      omega
    have ey : y%2=0 := by dsimp [y]; omega
    rw [show t%2=1 by omega,Nat.mul_one,Nat.mod_mod] at e
    by_contra bad
    have := (even_even R hR h1 (by omega) ey ne).1
    omega
  obtain ⟨og,ez⟩ := odd_gcd_step xyodd
  change g%2=1 at og
  change z%2=0 at ez
  have gz : g*z=g^2+x+y := by
    have dvd : g ∣ x+y := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    dsimp only [z]
    rw [Nat.mul_add,Nat.mul_div_cancel' dvd,sq,Nat.add_assoc]
  have rel : g*z+b*(a+b)=g^2+g*c*y := by
    rw [gz,ec]
    dsimp [x,y]
    ring
  have ne2 : 1*z≠c*y := by
    intro p
    rw [one_mul] at p
    apply one_impossible a b g pa pb pg dg og
    rw [p,← Nat.mul_assoc] at rel
    omega
  have oy : y%2=1 := by
    by_contra bad
    have i := (even_even R hR h2 (by omega) ez ne2).2
    have j := odd_slope_step og ec
    have ex : x%2=1 := by omega
    rw [show x%2=b%2*(t%2)%2 from Nat.mul_mod _ _ _,show b%2=0 by omega,zero_mul] at ex
    contradiction
  let q := y.gcd z
  let w := q+(y+z)/q
  have pq : 0 < q := Nat.gcd_pos_of_pos_left _ py
  obtain ⟨oq,ew⟩ := odd_gcd_step (x:=y) (y:=z) (by omega)
  obtain ⟨_,_,_,_,_,_,go⟩ := hR _ _ _ _ h2
  obtain ⟨d,_,ed,h3⟩ := go ne2
  change R c d z w at h3
  change q*d=1+c at ed
  have eq : c*w=d*z := by
    by_contra bad
    obtain ⟨i,j⟩ := even_even R hR h3 ez ew bad
    have := odd_slope_step oq ed
    omega
  have qw : q*w=q^2+y+z := by
    have dvd : q ∣ y+z := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    dsimp only [w]
    rw [Nat.mul_add,Nat.mul_div_cancel' dvd,sq,Nat.add_assoc (q*q) y z]
  have zw : z=c*q^2+c*y := by
    have p : c*(q*w)=q*d*z := by rw [mul_left_comm,eq,mul_assoc]
    rw [qw,ed] at p
    nlinarith only [p]
  have E : g^2=b*(a+b)+g*c*q^2 := by
    rw [zw] at rel
    nlinarith only [rel]
  obtain ⟨rfl,ge,rfl,qe⟩ := two_only a b g q c pa pb pg pq pc ec ds E
  have de : d=2 := by rw [qe,one_mul] at ed; exact ed
  have ze : z=t+b+2 := by rw [qe] at zw; dsimp only [y] at zw; omega
  rw [one_mul,de] at eq
  rw [de,eq,ze] at h3
  exact ⟨rfl,ge ▸ dt,h3⟩

lemma proportional_parity (a b x y : ℕ) (h : R a b x y) (mix : ¬(Odd x ∧ Odd y))
    (eq : a*y=b*x) : a%2=1 ∧ b%2=1 ∧ x%2=0 ∧ y%2=0 := by
  obtain ⟨pa,_,cp,_⟩ := hR _ _ _ _ h
  obtain ⟨t,rfl,rfl⟩ := ray_zero pa cp eq
  have same : (a+b)%2=0 := by
    by_contra n
    obtain ⟨_,_,h1⟩ := forced R hR h (by omega)
    have next (u : ℕ) (r : R 1 2 u (2*u)) : 3 ∣ u ∧ R 1 2 (u+2+2) (2*(u+2+2)) := by
      exact (forced R hR (a:=1) (b:=2) (t:=u) (by simpa using r) (by decide)).2
    obtain ⟨d,k⟩ := next _ h1
    have := (next _ k).1
    omega
  have oa : a%2=1 := by
    by_contra bad
    have dd : 2 ∣ a.gcd b := Nat.dvd_gcd (by omega) (by omega)
    rw [cp.gcd_eq_one] at dd
    omega
  have ob : b%2=1 := by omega
  have et : t%2=0 := by
    by_contra nt
    have ot : Odd t := Nat.odd_iff.mpr (by omega)
    exact mix ⟨(Nat.odd_iff.mpr oa).mul ot,(Nat.odd_iff.mpr ob).mul ot⟩
  refine ⟨oa,ob,?_,?_⟩ <;> rw [Nat.mul_mod,et,mul_zero] <;> rfl

lemma complementary {a b x y : ℕ} (h : R a b x y) (mix : ¬(Odd x ∧ Odd y))
    (prop : ∀ a b x y, R a b x y → ¬(Odd x ∧ Odd y) → a*y=b*x →
      a%2=1 ∧ b%2=1 ∧ x%2=0 ∧ y%2=0) :
    (a+x)%2=1 ∧ (b+y)%2=1 := by
  have ee {A B X Y : ℕ} (r : R A B X Y) (hx : X % 2 = 0) (hy : Y % 2 = 0) :
      (A + X) % 2 = 1 ∧ (B + Y) % 2 = 1 := by
    by_cases eq : A * Y = B * X
    · obtain ⟨ha, hb, _, _⟩ := prop A B X Y r (by simp only [Nat.odd_iff]; omega) eq
      omega
    · obtain ⟨ha, hb⟩ := even_even R hR r hx hy eq
      omega
  -- For opposite parities, the next value is even and the new slope
  -- is congruent to the sum of the previous two slopes.
  have back {A B X Y : ℕ} (r : R A B X Y) (hs : (X + Y) % 2 = 1)
      (next : ∀ C Z, R B C Y Z → Z % 2 = 0 → (B + Y) % 2 = 1 ∧ (C + Z) % 2 = 1) :
      (A + X) % 2 = 1 ∧ (B + Y) % 2 = 1 := by
    have ne : A * Y ≠ B * X := by
      intro eq
      obtain ⟨_, _, hx, hy⟩ := prop A B X Y r (by simp only [Nat.odd_iff]; omega) eq
      omega
    obtain ⟨_, _, _, _, _, _, step⟩ := hR A B X Y r
    obtain ⟨C, _, hc, r'⟩ := step ne
    obtain ⟨hg, hz⟩ := odd_gcd_step hs
    have hc' := odd_slope_step hg hc
    obtain ⟨hb, hcz⟩ := next C _ r' hz
    omega
  -- An odd-even pair reaches an even-even pair in one step.
  have oe {A B X Y : ℕ} (r : R A B X Y) (hx : X % 2 = 1) (hy : Y % 2 = 0) :
      (A + X) % 2 = 1 ∧ (B + Y) % 2 = 1 := by
    exact back r (by omega) (fun _ _ r' hz => ee r' hy hz)
  simp only [Nat.odd_iff] at mix
  by_cases hy : y % 2 = 0
  · by_cases hx : x % 2 = 0
    · exact ee h hx hy
    · exact oe h (by omega) hy
  · exact back h (by omega) (fun _ _ r' hz => oe r' (by omega) hz)


/-- The slope pair (1,1) would force an endless run of gcd two.
The nonzero quantity |3(y-x)-4| would halve at each step. -/
lemma no_ones {x y : ℕ} (h : R 1 1 x y) (hx : x%2=0) (hy : y%2=0) : False := by
  suffices aux : ∀ N x y : ℕ, R 1 1 x y → x%2=0 → y%2=0 →
      Nat.dist (3*y) (3*x+4) ≤ N → False from aux _ _ _ h hx hy le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro x y h hx hy bd
    have hr : R 1 1 y (2+(x+y)/2) := by
      by_cases eq : y=x
      · subst y
        have r : R 1 1 (1*x) (1*x) := by simpa using h
        have go := ray_next R hR r
        rw [one_mul] at go
        rw [show 2+(x+x)/2=x+1+1 by omega]
        exact go
      obtain ⟨_,_,_,px,_,_,go⟩ := hR _ _ _ _ h
      obtain ⟨c,pc,ec,hr⟩ := go (by omega)
      have pg := Nat.gcd_pos_of_pos_left y px
      have ge : 2 ∣ x.gcd y := Nat.dvd_gcd (by omega) (by omega)
      have lim := Nat.le_mul_of_pos_right (x.gcd y) pc
      have eg : x.gcd y=2 := by omega
      rw [eg] at ec hr
      rw [show c=1 by omega] at hr
      exact hr
    let z := 2+(x+y)/2
    have ez : z%2=0 := by
      have i := (complementary R hR hr (by rw [Nat.odd_iff]; omega)
        (proportional_parity R hR)).2
      dsimp only [z]
      omega
    refine ih (Nat.dist (3*z) (3*y+4)) ?_ y z hr hy ez le_rfl
    have ezz : 2*z=x+y+4 := by dsimp [z]; omega
    clear * - bd ezz
    simp only [Nat.dist] at bd ⊢
    omega

/-- The very first bounded gcd fixes the two-adic valuation of a-1.
In the odd c case it also fixes that of the starting scale. -/
lemma block_data {a b t : ℕ} (h : R a b (a*t) (b*t))
    (hm : ¬(Odd (a*t) ∧ Odd (b*t))) :
    let g := (b*t).gcd (t+a+b)
    a%2=1 ∧ b%2=1 ∧ t%2=0 ∧ g%2=0 ∧
      ∃ c m n : ℕ, 1 < c ∧ g*c=b+1 ∧ a=g*m+1 ∧ m%2=1 ∧
        t=g*n ∧ (c%2=1 → n%2=1) := by
  obtain ⟨oa,ob,_,eb⟩ := proportional_parity R hR _ _ _ _ h hm (by ring)
  have et : t%2=0 := by rw [Nat.mul_mod,ob,one_mul,Nat.mod_mod] at eb; exact eb
  obtain ⟨pa,pb,_,_,_,_⟩ := hR _ _ _ _ h
  let x := b*t
  let y := t+a+b
  let g := x.gcd y
  let z := g+(x+y)/g
  have ey : y%2=0 := by dsimp [y]; omega
  have eg : g%2=0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero eb) (Nat.dvd_of_mod_eq_zero ey))
  have h1 : R b 1 x y := ray_next R hR h
  have ne : b*y≠1*x := by
    dsimp [x,y]
    rw [one_mul]
    exact ne_of_gt (Nat.mul_lt_mul_of_pos_left (by omega) pb)
  obtain ⟨_,_,_,px,_,_,start⟩ := hR _ _ _ _ h1
  obtain ⟨c,pc,ec,h2⟩ := start ne
  change g*c=b+1 at ec
  change R 1 c y z at h2
  have dg : g ∣ b+1 := ⟨c,ec.symm⟩
  have pg : 0 < g := Nat.gcd_pos_of_pos_left _ px
  have dt : g ∣ t := by
    have cp : Nat.Coprime b g :=
      Nat.Coprime.of_dvd_right dg (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b))
    exact cp.symm.dvd_of_dvd_mul_left (Nat.gcd_dvd_left x y)
  have ds : g ∣ a+b := by
    apply (Nat.dvd_add_iff_right dt).mpr
    rw [← Nat.add_assoc]
    exact Nat.gcd_dvd_right x y
  have da : g ∣ a-1 := by
    rw [show a-1=a+b-(b+1) by omega]
    exact Nat.dvd_sub ds dg
  obtain ⟨m,em⟩ := da
  obtain ⟨n,en⟩ := dt
  have am : a=g*m+1 := by omega
  have fe : x+y=g*(c*t+c+m) := by
    dsimp [x,y]
    rw [mul_add g, mul_add g,← mul_assoc,ec,add_mul,one_mul]
    omega
  have ez : z=g+(c*t+c+m) := by
    dsimp only [z]
    rw [fe,Nat.mul_div_cancel_left _ pg]
  have cz := (complementary R hR h2 (by rw [Nat.odd_iff]; omega)
    (proportional_parity R hR)).2
  have ct : (c*t)%2=0 := by rw [Nat.mul_mod,et,mul_zero]; rfl
  have om : m%2=1 := by omega
  have gt : 1 < c := by
    by_contra no
    have cc : c=1 := by omega
    rw [cc] at h2 cz
    exact no_ones R hR h2 ey (by omega)
  refine ⟨oa,ob,et,eg,c,m,n,gt,ec,am,om,en,?_⟩
  intro oc
  by_contra bad
  have xx : x=g*(b*n) := by dsimp [x]; rw [en]; ring
  have yy : y=g*(n+m+c) := by
    dsimp [y]
    rw [mul_add g,mul_add g,ec]
    omega
  have divx : g*2 ∣ x := by
    rw [xx]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (by omega : 2 ∣ n) _)
  have divy : g*2 ∣ y := by rw [yy]; exact mul_dvd_mul_left _ (by omega : 2 ∣ n+m+c)
  have dd : g*2 ∣ g := Nat.dvd_gcd divx divy
  have := Nat.le_of_dvd pg dd
  omega

end

/-- The parity of c is independent of the lap, since both possible
first gcds differ from a-1 by an odd multiplicative factor. -/
lemma fixed_parity {a b g G c C m M : ℕ} (pg : 0<g)
    (g1 : g*c=b+1) (g2 : a=g*m+1) (o : m%2=1)
    (G1 : G*C=b+1) (G2 : a=G*M+1) (O : M%2=1) : c%2=C%2 := by
  have E : c*M=m*C := by
    apply Nat.eq_of_mul_eq_mul_left pg
    have e : g*m=G*M := by omega
    rw [← mul_assoc,← mul_assoc,g1,e,← G1]
    ring
  have z := congrArg (fun t : ℕ => t%2) E
  rwa [Nat.mul_mod c,Nat.mul_mod m,O,o,mul_one,one_mul,Nat.mod_mod,Nat.mod_mod] at z

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R3.H2 := by
  intro hEE hEO a b t d P pa pb cp pt pd pp hm ret
  let T := fun k : ℕ => t+k*d
  let G := fun k : ℕ => (b*T k).gcd (T k+a+b)
  have zero : T 0=t := by simp [T]
  have positive (k : ℕ) : 0 < T k := Nat.add_pos_left pt _
  have valid (k : ℕ) :
      a%2=1 ∧ b%2=1 ∧ T k%2=0 ∧ G k%2=0 ∧
      ∃ c m n : ℕ, 1 < c ∧ G k*c=b+1 ∧ a=G k*m+1 ∧ m%2=1 ∧
        T k=G k*n ∧ (c%2=1 → n%2=1) := by
    have mix : ¬(Odd (a*T k) ∧ Odd (b*T k)) := by
      have e : st (a*t) (b*t) (k*P) = (a*T k,b*T k) := by
        simpa only [T,zero_mul,add_zero,zero_add] using laps ret 0 k
      rw [term_pair] at e
      have mi := preserves_mixed hm (k*P)
      rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2] at mi
      exact mi
    have r (i : ℕ) : st (a*(T k+i*d)) (b*(T k+i*d)) P =
        (a*(T k+(i+1)*d),b*(T k+(i+1)*d)) := by
      dsimp only [T]
      rw [add_assoc t,← add_mul, add_assoc t,← add_mul,← add_assoc k i]
      exact ret (k+i)
    obtain ⟨R,h,hR⟩ := orbit pa pb cp (positive k) pd pp r
    exact block_data R hR h mix
  obtain ⟨oa,ob,et,_,C,M,_,pc,g1,g2,om,_⟩ := valid 0
  rw [zero] at et
  have ed : d%2=0 := by
    have h := (valid 1).2.2.1
    simp only [T,one_mul] at h
    omega
  have pg : 0 < G 0 := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos pb (positive 0))
  have la : 1 < a := by have := Nat.mul_pos pg (show 0<M by omega); omega
  have lb : 1 < b := by
    have ge : 2 ≤ G 0 := by have := (valid 0).2.2.2.1; omega
    have := Nat.mul_le_mul ge pc
    omega
  have first (k : ℕ) : (b*(t+k*d)).gcd (t+k*d+a+b) ∣ b+1 := by
    obtain ⟨_,_,_,_,c,_,_,_,e,_⟩ := valid k
    exact ⟨c,e.symm⟩
  have len := long_lap la cp pt pd pp ret
  obtain ⟨N,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ P by omega)
  rw [Nat.add_comm 2] at ret len
  have suffix (k c m : ℕ) (ec : G k*c=b+1) (em : a=G k*m+1) :
      st (T k+a+b) (G k+(c*T k+c+m)) N = (a*(T k+d),b*(T k+d)) := by
    have r := ret k
    rw [Nat.succ_mul,← Nat.add_assoc t,lap_first cp (positive k),state_first] at r
    have e : b*T k+(T k+a+b)=G k*(c*T k+c+m) := by
      rw [mul_add (G k),mul_add (G k),← mul_assoc,ec,add_mul,one_mul]
      omega
    have pgk : 0 < G k := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos pb (positive k))
    rw [e,Nat.mul_div_cancel_left _ pgk] at r
    exact r
  rcases (show C%2=1 ∨ C%2=0 by omega) with oc|oc
  · apply hEE a b t d N la lb cp oa ob pt et pd ed (by omega)
      (fun _ => prime_support first) (fun _ => good_factor first)
    intro k
    obtain ⟨_,_,_,eg,c,m,n,hc,ec,em,o,en,hn⟩ := valid k
    have oc' := (fixed_parity pg g1 g2 om ec em o).symm.trans oc
    exact ⟨c,m,n,eg,hc,oc',ec,em,o,en,hn oc',suffix k c m ec em⟩
  · apply hEO a b t d N la lb cp oa ob pt et pd ed (by omega)
      (fun _ => prime_support first) (fun _ => good_factor first)
    intro k
    obtain ⟨_,_,_,eg,c,m,n,hc,ec,em,o,en,_⟩ := valid k
    have oc' := (fixed_parity pg g1 g2 om ec em o).symm.trans oc
    exact ⟨c,m,n,eg,hc,oc',ec,em,o,en,suffix k c m ec em⟩

end OMA.R_oeis_a351871_R1_H2_R3_H2_R1
