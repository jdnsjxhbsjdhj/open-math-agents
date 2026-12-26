import OMAReductions.R_oeis_a269363_R2

/-!
# Connectivity of the odd fibbinary product graph

The carry argument and small descent follow @IvanTrendafilov, desk notes
#2902378 on A269361 and #2902646 on A269363. The arithmetic of odd parts
is from the parent reduction. See also the independent submission #324556
by @IvanTrendafilov.

We use a simultaneous induction on all odd n. Its representative is n
when n is 3 modulo 4 and 3n otherwise. Multiplying both ends of a
two-edge walk by any odd factor is possible by repeating the products
at separated binary positions. In particular passing from q to 3q
keeps the same representative or multiplies it by nine, which costs at
most two edges since one and nine are themselves fibbinary.
-/

namespace FibbinaryBase

open OMA.S_oeis_a269363

/- The small descent of @IvanTrendafilov, board note #2902646.
The witness search needs just the 65 possible predecessors up to 259. -/
set_option maxHeartbeats 500000 in
private theorem table :
    ∀ i : Fin 155, i.val ≠ 0 → i.val ≠ 8 →
      ∃ j : Fin 65, j.val < i.val ∧
        let t := (4 * j.val + 3) * (4 * i.val + 3)
        t &&& (2 * t) = 0 := by
  decide +kernel

theorem small (n : ℕ) (hn : n ≤ 620) (hr : n % 4 = 3) :
    Relation.ReflTransGen
      (fun p q : ℕ => IsFibbinary (p*q) ∧ p%4=3 ∧ q%4=3) 3 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h3 : n = 3
    · subst n
      exact .refl
    by_cases h35 : n = 35
    · subst n
      obtain ⟨a, b, c⟩ := OMA.R_oeis_a269363_R2.path_to_thirtyfive
      exact .tail (.tail (.single ⟨a, rfl, rfl⟩) ⟨b, rfl, rfl⟩) ⟨c, rfl, rfl⟩
    obtain ⟨j, hj, bits⟩ :=
      table ⟨n / 4, by omega⟩ (by simp; omega) (by simp; omega)
    change j.val < n / 4 at hj
    let m := 4 * j.val + 3
    change m * (4 * (n / 4) + 3) &&& (2 * (m * (4 * (n / 4) + 3))) = 0 at bits
    rw [show 4 * (n / 4) + 3 = n by omega] at bits
    have hlt : m < n := by unfold m; omega
    have hm : m % 4 = 3 := by unfold m; omega
    exact (ih m hlt (by omega) hm).tail
      ⟨OMA.R_oeis_a269363_R2.fib_of_zero_and bits, hm, hr⟩

end FibbinaryBase

/-!
For two odd multipliers four apart, appending bits to the two factors
acts on their difference by an affine transformation. The inverse
transformation permutes a finite interval of differences. This permits
a decrement on a smaller interval, producing the common neighbour.
See also @IvanTrendafilov's desk note #2902378 on A269361.
-/

namespace FibbinaryCarry

open OMA.S_oeis_a269363 OMA.R_oeis_a269363_R2

private lemma mulFour {a : ℕ} (ha : IsFibbinary a) : IsFibbinary (4*a) := by
  rw [show 4*a=2*(2*a) by omega]
  exact fib_double (fib_double ha)

private lemma mulFourAdd {a : ℕ} (ha : IsFibbinary a) : IsFibbinary (4*a+1) := by
  intro i hi
  cases i with
  | zero =>
    have := hi.2
    rw [Nat.testBit_succ,show (4*a+1)/2=2*a by omega,Nat.testBit_zero] at this
    simp at this
  | succ i =>
    rw [Nat.testBit_succ,Nat.testBit_succ (4*a+1),show (4*a+1)/2=2*a by omega] at hi
    exact fib_double ha i hi

private def P (n m : ℕ) (c : ℤ) : Prop :=
  ∃ a b : ℕ, IsFibbinary a ∧ IsFibbinary b ∧ (n : ℤ)*a+c=(m : ℤ)*b

variable {n m : ℕ} {c : ℤ}

private lemma twice (h : P n m c) : P n m (2*c) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨2*a,2*b,fib_double ha,fib_double hb,?_⟩
  push_cast
  linear_combination 2*e

private lemma leftOne (h : P n m c) : P n m (4*c-n) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨4*a+1,4*b,mulFourAdd ha,mulFour hb,?_⟩
  push_cast
  linear_combination 4*e

private lemma rightOne (h : P n m c) : P n m (4*c+m) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨4*a,4*b+1,mulFour ha,mulFourAdd hb,?_⟩
  push_cast
  linear_combination 4*e

private lemma bothOne (eq : n=m+4) (h : P n m (c+1)) : P n m (4*c) := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  refine ⟨4*a+1,4*b+1,mulFourAdd ha,mulFourAdd hb,?_⟩
  subst n
  push_cast at e ⊢
  linear_combination 4*e

private def turn (n m : ℕ) (z : ℤ) : ℤ :=
  if z % 2 = 0 then z/2
  else if (z-m) % 4 = 0 then (z-m)/4 else (z+n)/4

private def Inside (n m : ℕ) (z : ℤ) : Prop := -(m : ℤ) ≤ 3*z ∧ 3*z ≤ n

private lemma turn_back (eq : n=m+4) (odd : m%2=1)
    (h : P n m (turn n m c)) : P n m c := by
  unfold turn at h
  split_ifs at h
  · have := twice h
    rwa [show 2*(c/2)=c by omega] at this
  · have := rightOne h
    rwa [show 4*((c-m)/4)+m=c by omega] at this
  · have := leftOne h
    rwa [show 4*((c+n)/4)-n=c by omega] at this

private lemma turn_in (eq : n=m+4) (odd : m%2=1)
    (hi : Inside n m c) : Inside n m (turn n m c) := by
  unfold turn Inside at *
  split_ifs <;> constructor <;> omega

private lemma turn_inj (eq : n=m+4) (odd : m%2=1) (good : n%6≠5)
    {x y : ℤ} (hx : Inside n m x) (hy : Inside n m y)
    (h : turn n m x = turn n m y) : x = y := by
  unfold Inside at hx hy
  unfold turn at h
  split_ifs at h <;> omega

/-- Failure is invariant under the carry map. Injectivity makes its
restriction to the finite set of failures onto. -/
private lemma turn_fwd (eq : n=m+4) (odd : m%2=1) (good : n%6≠5)
    (hi : Inside n m c) (hp : P n m c) : P n m (turn n m c) := by
  let bad := {z : ℤ | Inside n m z ∧ ¬ P n m z}
  have finite : bad.Finite := by
    refine (Set.finite_Icc (-(m : ℤ)) (n : ℤ)).subset ?_
    intro z hz
    have h : Inside n m z := hz.1
    unfold Inside at h
    exact ⟨by omega,by omega⟩
  have maps : Set.MapsTo (turn n m) bad bad := fun _ hz =>
    ⟨turn_in eq odd hz.1,fun h => hz.2 (turn_back eq odd h)⟩
  have inj : Set.InjOn (turn n m) bad :=
    fun _ hx _ hy h => turn_inj eq odd good hx.1 hy.1 h
  have onto := ((finite.injOn_iff_bijOn_of_mapsTo maps).mp inj).surjOn
  by_contra badc
  obtain ⟨z,hz,h⟩ := onto (show turn n m c ∈ bad from ⟨turn_in eq odd hi,badc⟩)
  exact hz.2 ((turn_inj eq odd good hz.1 hi h).symm ▸ hp)

private lemma decrement (eq : n=m+4) (odd : m%2=1) (good : n%6≠5)
    (lo : -(m : ℤ) ≤ 12*c) (hi : 12*c ≤ n) (h : P n m (c+1)) : P n m c := by
  have h₂ := turn_fwd eq odd good (by unfold Inside; omega) (bothOne eq h)
  rw [show turn n m (4*c)=2*c by unfold turn; split_ifs <;> omega] at h₂
  have h₁ := turn_fwd eq odd good (by unfold Inside; omega) h₂
  rwa [show turn n m (2*c)=c by unfold turn; split_ifs <;> omega] at h₁

private lemma retreat (eq : n=m+4) (odd : m%2=1) (good : n%6≠5)
    (h : P n m c) (hi : 12*c ≤ n) (k : ℕ) (lo : -(m : ℤ) ≤ 12*(c-k)) :
    P n m (c-k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply decrement eq odd good lo (by omega)
    rw [show c-(k.succ : ℤ)+1=c-(k : ℤ) by omega]
    exact ih (by omega)

private lemma carry_one (eq : n=m+4) (hm : 200 < m) (odd : m%2=1) (good : n%6≠5) :
    P n m 1 := by
  have h₀ : P n m 0 := by
    have z : IsFibbinary 0 := fun i => by simp
    exact ⟨0,0,z,z,by simp⟩
  have h := retreat eq odd good h₀ (by omega) (m/16) (by omega)
  have t := rightOne (twice (twice h))
  rw [show 4*(2*(2*(0-((m/16:ℕ):ℤ))))+(m:ℤ)=((m%16:ℕ):ℤ) by omega] at t
  have ht := retreat eq odd good t (by omega) (m%16-1) (by omega)
  rwa [show ((m%16:ℕ):ℤ)-((m%16-1:ℕ):ℤ)=1 by omega] at ht

/-- Two sufficiently large odd integers four apart have a common
fibbinary-product neighbour away from the exceptional residue. -/
theorem shared {n m : ℕ} (eq : n = m + 4) (hm : 200 < m)
    (odd : m % 2 = 1) (good : n % 6 ≠ 5) :
    ∃ v : ℕ, 0 < v ∧ IsFibbinary (m*v) ∧ IsFibbinary (n*v) := by
  obtain ⟨a,b,ha,hb,e⟩ := carry_one eq hm odd good
  have rel : n*a+1=m*b := by exact_mod_cast e
  have lt : a < b := by
    by_contra! ge
    have hle := Nat.mul_le_mul (show m ≤ n by omega) ge
    omega
  have l : m*(b-a)=4*a+1 := by
    rw [Nat.mul_sub,← rel,eq,add_mul]
    omega
  have r : n*(b-a)=4*b+1 := by
    rw [eq,add_mul,l,Nat.mul_sub]
    omega
  exact ⟨b-a,by omega,l.symm ▸ mulFourAdd ha,r.symm ▸ mulFourAdd hb⟩

end FibbinaryCarry

namespace FibbinaryScale
open OMA.S_oeis_a269363 OMA.R_oeis_a269363_R2

/-- Concatenation with a zero bit between the two strings. -/
private lemma separate {b x k : ℕ} (hb : IsFibbinary b) (hx : IsFibbinary x)
    (h : b < 2^k) : IsFibbinary (2^(k+1)*x+b) := by
  have h' : b < 2^(k+1) := by rw [pow_succ]; omega
  intro j hbad
  simp only [Nat.testBit_two_pow_mul_add x h'] at hbad
  by_cases hj : j < k
  · rw [if_pos (show j < k+1 by omega),if_pos (show j+1 < k+1 by omega)] at hbad
    exact hb j hbad
  by_cases he : j = k
  · subst j
    rw [if_pos (show k < k+1 by omega),Nat.testBit_lt_two_pow h] at hbad
    exact Bool.false_ne_true hbad.1
  rw [if_neg (show ¬j < k+1 by omega),if_neg (show ¬j+1 < k+1 by omega),
    show j+1-(k+1)=j-(k+1)+1 by omega] at hbad
  exact hx _ hbad

private def repunit (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^(k+1) * repunit k n + 1

private lemma fib_repeated {b k : ℕ} (hb : IsFibbinary b) (h : b < 2^k) (n : ℕ) :
    IsFibbinary (b*repunit k n) := by
  induction n with
  | zero =>
    rw [repunit,mul_zero]
    exact fib_of_zero_and rfl
  | succ n ih =>
    rw [repunit, mul_add, mul_one, mul_left_comm]
    exact separate hb ih h

/-- Repeat two given strings in common, widely spaced positions so the
repetition factor is divisible by an arbitrary prescribed odd number. -/
private lemma multiple (t a b : ℕ) (ht : t%2=1) (ha : IsFibbinary a) (hb : IsFibbinary b) :
    ∃ w : ℕ, 0 < w ∧ IsFibbinary (a*(t*w)) ∧ IsFibbinary (b*(t*w)) := by
  let k := t.totient * (a+b+2) - 1
  have hφ := Nat.totient_pos.mpr (show 0 < t by omega)
  have big : a+b+2 ≤ t.totient * (a+b+2) := Nat.le_mul_of_pos_left _ hφ
  have h : k+1 = t.totient * (a+b+2) := by unfold k; omega
  have bound := Nat.lt_two_pow_self (n:=k)
  have hm : 2^(k+1) ≡ 1 [MOD t] := by
    rw [h, pow_mul]
    have co : Nat.Coprime 2 t := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ht)
    simpa using (Nat.ModEq.pow_totient co).pow (a+b+2)
  have key (n : ℕ) : repunit k n ≡ n [MOD t] := by
    induction n with
    | zero => exact Nat.ModEq.refl _
    | succ n ih =>
      rw [repunit]
      simpa only [one_mul] using (hm.mul ih).add (Nat.ModEq.refl 1)
  have dvd : t ∣ repunit k t := by
    apply Nat.dvd_of_mod_eq_zero
    exact Eq.trans (key t) (Nat.mod_self t)
  obtain ⟨w,hw⟩ := dvd
  have ha' : a < 2^k := by omega
  have hb' : b < 2^k := by omega
  refine ⟨w, ?_, by rw [← hw]; exact fib_repeated ha ha' t,
    by rw [← hw]; exact fib_repeated hb hb' t⟩
  have pos : 0 < repunit k t := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    rw [hu,repunit]
    omega
  rw [hw] at pos
  exact Nat.pos_of_mul_pos_left pos

private abbrev Reach := Relation.ReflTransGen
  (fun p q : ℕ => IsFibbinary (p*q) ∧ p%4=3 ∧ q%4=3)

/-- A common multiplier can be enlarged to accommodate an odd scaling.
Its odd part gives the intermediate vertex. -/
private lemma scale {x y z t : ℕ} (ht : t%2=1) (hz : 0 < z)
    (hx : IsFibbinary (x*z)) (hy : IsFibbinary (y*z))
    (rx : (t*x)%4=3) (ry : (t*y)%4=3) : Reach (t*x) (t*y) := by
  obtain ⟨w,hw,fx,fy⟩ := multiple t _ _ ht hx hy
  rw [show x*z*(t*w)=t*x*(z*w) by ring] at fx
  rw [show y*z*(t*w)=t*y*(z*w) by ring] at fy
  have xodd := oddPart_of_odd (m:=t*x) (by omega)
  have yodd := oddPart_of_odd (m:=t*y) (by omega)
  have hmid := oddPart_step (show t*x ≠ 0 by omega) (Nat.mul_pos hz hw).ne'
    (by rwa [xodd]) fx
  have px := fib_odd_core fx
  have py := fib_odd_core fy
  rw [oddPart_mul, xodd] at px
  rw [oddPart_mul, yodd, mul_comm] at py
  exact (Relation.ReflTransGen.single ⟨px,rx,hmid⟩).tail ⟨py,hmid,ry⟩

/-- Work on both odd residue classes using just one path predicate. -/
private def representative (n : ℕ) : ℕ := if n%4=3 then n else 3*n

private lemma represented {n : ℕ} (h : n%2=1) :
    representative n % 4 = 3 := by
  unfold representative
  split <;> omega

private lemma lifted {x y z : ℕ} (hx : x%2=1) (hxy : x%4=y%4)
    (hz : 0<z) (fx : IsFibbinary (x*z)) (fy : IsFibbinary (y*z)) :
    Reach (representative x) (representative y) := by
  unfold representative
  rw [hxy]
  split
  · simpa only [one_mul] using scale (t:=1) (by decide) hz fx fy
      (by rw [one_mul]; omega) (by rw [one_mul]; omega)
  · exact scale (t:=3) (by decide) hz fx fy (by omega) (by omega)

/-- Passing from q to 3q either leaves the representative fixed, or
multiplies it by nine. A scaled copy of the pair 1,9 handles the latter. -/
private lemma triple {q : ℕ} (hq : q%2=1) :
    Reach (representative q) (representative (3*q)) := by
  by_cases h : q%4=3
  · rw [representative, if_pos h, representative, if_neg (show ¬(3*q)%4=3 by omega)]
    have a : IsFibbinary (1*1) := fib_of_zero_and (by decide)
    have b : IsFibbinary (9*1) := fib_of_zero_and (by decide)
    have p := scale hq (by decide : 0<1) a b (by omega) (by omega)
    rwa [mul_one,show q*9=3*(3*q) by omega] at p
  · rw [representative, if_neg h, representative, if_pos (show (3*q)%4=3 by omega)]

/-- Induct on the unscaled odd number. In the exceptional class,
the upper neighbour is 3q with q smaller than the original number. -/
private lemma all_odd
    (base : ∀ n, n ≤ 620 → n%4=3 → Reach 3 n)
    (shared : ∀ {n m : ℕ}, n = m + 4 → 200 < m → m%2=1 → n%6≠5 →
      ∃ v, 0 < v ∧ IsFibbinary (m*v) ∧ IsFibbinary (n*v))
    (n : ℕ) (hn : n%2=1) : Reach 3 (representative n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 204
    · exact base _ (by unfold representative; split <;> omega) (represented hn)
    by_cases exc : n%6=5
    · let q := (n+4)/3
      have e : 3*q = n+4 := by unfold q; omega
      have oq : q%2=1 := by omega
      have pre := (ih q (by omega) oq).trans (triple oq)
      rw [e] at pre
      obtain ⟨v,hv,fx,fy⟩ := shared (n:=n+4) (m:=n) rfl (by omega) hn (by omega)
      exact pre.trans (lifted (by omega) (by omega) hv fy fx)
    · obtain ⟨v,hv,fx,fy⟩ := shared (n:=n) (m:=n-4) (by omega) (by omega)
        (by omega) exc
      exact (ih (n-4) (by omega) (by omega)).trans
        (lifted (by omega) (by omega) hv fx fy)

private lemma backwards {x y : ℕ} (h : Reach x y) : Reach y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.head ⟨by rw [mul_comm]; exact e.1,e.2.2,e.2.1⟩

theorem finish
    (base : ∀ n, n ≤ 620 → n%4=3 → Reach 3 n)
    (shared : ∀ {n m : ℕ}, n = m + 4 → 200 < m → m%2=1 → n%6≠5 →
      ∃ v, 0 < v ∧ IsFibbinary (m*v) ∧ IsFibbinary (n*v)) : H1 := by
  have one (n : ℕ) (h : n%4=3) : Reach 3 n := by
    simpa only [representative,if_pos h] using all_odd base shared n (by omega)
  intro x y hx hy
  exact (backwards (one x hx)).trans (one y hy)

end FibbinaryScale

theorem OMA.solution : OMA.R_oeis_a269363_R2.H1 :=
  FibbinaryScale.finish FibbinaryBase.small FibbinaryCarry.shared
