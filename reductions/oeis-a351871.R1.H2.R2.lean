import OMAReductions.R_oeis_a351871_R1

/-!
# Periodic gcds force arithmetic progressions in mixed A351871 orbits

For the shift by a period of the gcds, differences satisfy a homogeneous
integer recurrence. The determinant of successive period translates
contracts at every nonunit gcd, and vanishes. Their coordinate gcd
stabilizes, giving agreement up to sign. Twice the original period thus
gives arithmetic progressions on all residue classes simultaneously.

A positive orbit with no further coprime pairs is bounded: distinct terms
with a nonunit gcd preserve any common odd upper bound, while an equal pair
forces a coprime pair within two steps. Under a uniform bound M at least
16, four more terms avoid M. Descent reaches the finite check of the
225 positive pairs with both entries at most 15. Thus every positive orbit
has infinitely many adjacent coprime pairs, for arbitrary starting parity.

When every residue class of a mixed affine tail moves, its displacement is positive and even.
At a phase with nonproportional inputs the gcd is bounded by a fixed determinant,
so the slope equation eventually fixes it. Two proportional phases cannot be consecutive.
These observations rule out odd coordinate gcds and the periodicity of the slopes
propagates evenness to every phase. At a proportional moving phase the gcd grows
linearly over periods, excluding that case on any tail with periodic gcds.

Source: https://oeis.org/A351871 and Robert Gerbicz's September 2022 conjecture.
-/


namespace OMA.DetShrink

/-- An integer divisible along a tail by an unbounded product must vanish. -/
theorem all_zero (W : Nat → Int) (g : Nat → Nat)
    (positive : ∀ n, 0 < g n)
    (recurrence : ∀ n, W n = -(g n : Int) * W (n+1))
    (often : ∀ n, ∃ m, n ≤ m ∧ 2 ≤ g m) : ∀ n, W n = 0 := by
  have weight (n : Nat) : (W n).natAbs = g n * (W (n+1)).natAbs := by
    have h := congrArg Int.natAbs (recurrence n)
    rw [Int.natAbs_mul, Int.natAbs_neg] at h
    exact h
  have decreases (n : Nat) : (W (n+1)).natAbs ≤ (W n).natAbs := by
    have h := Nat.mul_le_mul_right (W (n+1)).natAbs (positive n)
    simpa only [Nat.one_mul, ← weight] using h
  have tail (n m : Nat) (h : n ≤ m) :
      (W m).natAbs ≤ (W n).natAbs ∧ (W n ≠ 0 → W m ≠ 0) := by
    induction h with
    | refl => exact ⟨Nat.le_refl _, id⟩
    | @step m h ih =>
      refine ⟨Nat.le_trans (decreases m) ih.1, ?_⟩
      intro hn hz
      apply ih.2 hn
      simpa only [hz, Int.mul_zero] using recurrence m
  suffices descent : ∀ b n, (W n).natAbs = b → W n = 0 by
    exact fun n => descent _ n rfl
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro n hn
    apply Classical.byContradiction
    intro bad
    have ⟨m, hm, hg⟩ := often n
    have hpos : 0 < (W (m+1)).natAbs := by
      apply Int.natAbs_pos.mpr
      exact (tail n (m+1) (by omega)).2 bad
    have hmul := Nat.mul_le_mul_right (W (m+1)).natAbs hg
    rw [← weight, Nat.two_mul] at hmul
    have hle := (tail n m hm).1
    have hlt : (W (m+1)).natAbs < b := by omega
    exact (tail n (m+1) (by omega)).2 bad (ih _ hlt _ rfl)

end OMA.DetShrink

namespace OMA.A351871

/-- Collinear integer vectors with equal coordinate gcd agree up to a common sign. -/
theorem same_direction_of_gcd {a b c d : Int}
    (hd : a * d = b * c) (hg : Int.gcd a b = Int.gcd c d) :
    (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) := by
  by_cases hz : Int.gcd a b = 0
  · obtain ⟨ha, hb⟩ := Int.gcd_eq_zero_iff.mp hz
    obtain ⟨hc, he⟩ := Int.gcd_eq_zero_iff.mp (hg ▸ hz)
    exact Or.inl ⟨hc.trans ha.symm, he.trans hb.symm⟩
  have pos : 0 < Int.gcd a b := by omega
  have abs₁ : c.natAbs = a.natAbs := by
    apply Nat.eq_of_mul_eq_mul_right pos
    calc
      c.natAbs * Int.gcd a b = Int.gcd (c * a) (c * b) := (Int.gcd_mul_left ..).symm
      _ = Int.gcd (a * c) (a * d) := by rw [Int.mul_comm c a, Int.mul_comm c b, hd]
      _ = a.natAbs * Int.gcd a b := by rw [Int.gcd_mul_left, ← hg]
  by_cases ha : a = 0
  · have hc : c = 0 := Int.natAbs_eq_zero.mp (by simpa [ha] using abs₁)
    subst a; subst c
    have hb : d.natAbs = b.natAbs := by simpa using hg.symm
    rcases Int.natAbs_eq_natAbs_iff.mp hb with e | e
    · exact Or.inl ⟨rfl, e⟩
    · exact Or.inr ⟨rfl, e⟩
  rcases Int.natAbs_eq_natAbs_iff.mp abs₁ with hc | hc
  · exact Or.inl ⟨hc, Int.eq_of_mul_eq_mul_left ha (hd.trans (by rw [hc, Int.mul_comm b a]))⟩
  · exact Or.inr ⟨hc, Int.eq_of_mul_eq_mul_left ha
      (hd.trans (by rw [hc, Int.mul_neg, Int.mul_comm b a, Int.mul_neg]))⟩

/-- The later coordinate gcd divides the earlier one at every signed recurrence step. -/
theorem difference_gcd_dvd {a b c g : Int} (h : a = g * c - b) :
    Int.gcd b c ∣ Int.gcd a b := by
  apply Int.dvd_gcd
  · rw [h]
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (Int.gcd_dvd_right b c))
      (Int.gcd_dvd_left b c)
  · exact Int.gcd_dvd_left b c

end OMA.A351871
namespace OMA.A351871Affine

private theorem determinant_bound (a b d e k : Nat) (ne : a*e ≠ b*d) :
    (a+k*d).gcd (b+k*e) ≤ a*e+b*d+1 := by
  let x := a+k*d
  let y := b+k*e
  have hx := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left x y) e
  have hy := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right x y) d
  have balance : x*e+b*d = y*d+a*e := by dsimp [x,y]; grind
  by_cases lt : a*e < b*d
  · have div := Nat.dvd_sub hy hx
    rw [show y*d-x*e = b*d-a*e by omega] at div
    have := Nat.le_of_dvd (show 0 < b*d-a*e by omega) div
    change x.gcd y ≤ _
    omega
  · have div := Nat.dvd_sub hx hy
    rw [show x*e-y*d = a*e-b*d by omega] at div
    have := Nat.le_of_dvd (show 0 < a*e-b*d by omega) div
    change x.gcd y ≤ _
    omega

/-- Along two proportional affine progressions the gcd is itself affine. -/
theorem proportional_gcd {a b d e : Nat} (hd : 0<d) (prop : a*e=b*d) (k : Nat) :
    (a+k*d).gcd (b+k*e) = a.gcd b + k*(d.gcd e) := by
  have scaled (t : Nat) : d*((a+t*d).gcd (b+t*e)) = (a+t*d)*(d.gcd e) := by
    rw [←Nat.gcd_mul_left,←Nat.gcd_mul_left]
    congr 1 <;> grind
  have initial := scaled 0
  simp only [Nat.zero_mul,Nat.add_zero] at initial
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [scaled,Nat.mul_add,initial]
  grind

private theorem regular_slope {a b c d e f : Nat} (ne : a*e ≠ b*d)
    (rec : ∀ k, let x := a+k*d; let y := b+k*e;
      c+k*f = x.gcd y + (x+y)/x.gcd y) :
    ∃ K, ∀ k ≥ K, ((a+k*d).gcd (b+k*e))*f = d+e := by
  let C := a*e+b*d+1
  refine ⟨C*c+C*C+a+b+1, ?_⟩
  intro k hk
  let x := a+k*d
  let y := b+k*e
  let g := x.gcd y
  have cap : g ≤ C := determinant_bound a b d e k ne
  have exactDiv : ((x+y)/g)*g = x+y :=
    Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))
  have mult : g*c+k*(g*f) = g*g + a+b+k*(d+e) := by
    have eq := congrArg (· * g) (rec k)
    change (c+k*f)*g = (g+(x+y)/g)*g at eq
    simp only [Nat.add_mul, exactDiv] at eq
    dsimp only [x,y] at eq
    grind
  have cap₁ := Nat.mul_le_mul_right c cap
  have cap₂ := Nat.mul_le_mul cap cap
  change g*f = d+e
  by_cases hi : g*f < d+e
  · have cmp := Nat.mul_le_mul_left k (show g*f+1 ≤ d+e by omega)
    rw [Nat.mul_add, Nat.mul_one] at cmp
    omega
  by_cases lo : d+e < g*f
  · have cmp := Nat.mul_le_mul_left k (show d+e+1 ≤ g*f by omega)
    rw [Nat.mul_add, Nat.mul_one] at cmp
    omega
  omega

private theorem proportional_slope {a b c d e f : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (prop : a*e=b*d)
    (rec : ∀ k, let x := a+k*d; let y := b+k*e;
      c+k*f = x.gcd y + (x+y)/x.gcd y) :
    f=d.gcd e ∧ b*f ≠ c*e := by
  let C := a.gcd b
  let H := d.gcd e
  have Hp : 0<H := Nat.gcd_pos_of_pos_left _ hd
  have Cp : 0<C := Nat.gcd_pos_of_pos_left _ ha
  have cross₁ : a*H = d*C := by
    change a*(d.gcd e) = d*(a.gcd b)
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, prop, Nat.mul_comm d a, Nat.mul_comm d b]
  have cross₂ : b*H = e*C := by
    change b*(d.gcd e) = e*(a.gcd b)
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← prop, Nat.mul_comm e a, Nat.mul_comm e b]
  obtain ⟨u, du⟩ := Nat.gcd_dvd_left d e
  obtain ⟨v, ev⟩ := Nat.gcd_dvd_right d e
  change d=H*u at du
  change e=H*v at ev
  have au : a=C*u := Nat.eq_of_mul_eq_mul_right Hp (by rw [du] at cross₁; grind)
  have bv : b=C*v := Nat.eq_of_mul_eq_mul_right Hp (by rw [ev] at cross₂; grind)
  have cop : u.gcd v=1 := by
    have eq : H=H*(u.gcd v) := by
      calc H = d.gcd e := rfl
           _ = H*(u.gcd v) := by rw [du,ev,Nat.gcd_mul_left]
    exact Nat.eq_of_mul_eq_mul_left Hp (by rw [Nat.mul_one, ← eq])
  have val (k : Nat) : c+k*f = (C+k*H)+(u+v) := by
    let s := C+k*H
    have sp : 0<s := by dsimp [s]; omega
    have xp : a+k*d = s*u := by dsimp [s]; rw [au,du]; grind
    have yp : b+k*e = s*v := by dsimp [s]; rw [bv,ev]; grind
    have h := rec k
    dsimp only at h
    rw [xp,yp,Nat.gcd_mul_left,cop,Nat.mul_one,←Nat.mul_add,Nat.mul_div_cancel_left _ sp] at h
    exact h
  have z := val 0
  have o := val 1
  simp only [Nat.zero_mul,Nat.one_mul,Nat.add_zero] at z o
  have fH : f=H := by omega
  refine ⟨fH, ?_⟩
  have vp : 0<v := by cases v with
    | zero => simp at ev; omega
    | succ => omega
  have bound := Nat.mul_lt_mul_of_pos_right (show C<c by omega) he
  rw [fH,cross₂,Nat.mul_comm e C]
  omega

private theorem gcd_even_iff (x y : Nat) :
    (x.gcd y)%2=0 ↔ x%2=0 ∧ y%2=0 := by
  constructor
  · intro h
    have dv := Nat.dvd_of_mod_eq_zero h
    exact ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dv (Nat.gcd_dvd_left x y)),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans dv (Nat.gcd_dvd_right x y))⟩
  · intro ⟨x0,y0⟩
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero x0) (Nat.dvd_of_mod_eq_zero y0))

private theorem regular_parity {a b c d e f : Nat} (hf : 0<f) (ne : a*e ≠ b*d)
    (odd : (d.gcd e)%2=1)
    (mixed : ∀ k, (a+k*d)%2=0 ∨ (b+k*e)%2=0)
    (rec : ∀ k, let x := a+k*d; let y := b+k*e;
      c+k*f = x.gcd y + (x+y)/x.gcd y) :
    d%2=1 ∧ e%2=1 ∧ f%2=0 := by
  obtain ⟨K, choose⟩ := regular_slope ne rec
  let x := a+K*d
  let y := b+K*e
  have p : (x.gcd y)*f = d+e := choose K (by omega)
  have p' := choose (K+1) (by omega)
  rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc] at p'
  have same : x.gcd y = (x+d).gcd (y+e) :=
    Nat.eq_of_mul_eq_mul_right hf (p.trans p'.symm)
  have noBoth : ¬(d%2=0 ∧ e%2=0) := fun h => by
    have := (gcd_even_iff d e).2 h
    omega
  have go : (x.gcd y)%2=1 := by
    by_cases ee : (x.gcd y)%2=0
    · have t0 := (gcd_even_iff x y).1 ee
      have t1 := (gcd_even_iff (x+d) (y+e)).1 (same ▸ ee)
      omega
    · omega
  have xx : ¬(x%2=0 ∧ y%2=0) := fun h => by
    have := (gcd_even_iff x y).2 h
    omega
  have yy : ¬((x+d)%2=0 ∧ (y+e)%2=0) := fun h => by
    have := (gcd_even_iff (x+d) (y+e)).2 h
    omega
  have m : x%2=0 ∨ y%2=0 := mixed K
  have m' := mixed (K+1)
  rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,←Nat.add_assoc] at m'
  change (x+d)%2=0 ∨ (y+e)%2=0 at m'
  have de : d%2=1 ∧ e%2=1 := by omega
  have at2 := congrArg (· % 2) p
  change (x.gcd y*f)%2=(d+e)%2 at at2
  rw [Nat.mul_mod,go,Nat.one_mul,Nat.add_mod,de.1,de.2] at at2
  exact ⟨de.1,de.2,by omega⟩

/-- In a mixed positive affine orbit, some pair of adjoining slopes has even gcd. -/
theorem even_slope_gcd (A D : Nat → Nat) (posA : ∀ n, 0<A n) (posD : ∀ n, 0<D n)
    (mixed : ∀ n k, (A n+k*D n)%2=0 ∨ (A (n+1)+k*D (n+1))%2=0)
    (rec : ∀ n k, let x := A n+k*D n; let y := A (n+1)+k*D (n+1);
      A (n+2)+k*D (n+2) = x.gcd y + (x+y)/x.gcd y) :
    ∃ n, ((D n).gcd (D (n+1)))%2=0 := by
  apply Classical.byContradiction
  intro absent
  have odd (n : Nat) : ((D n).gcd (D (n+1)))%2=1 := by
    have avoid : ((D n).gcd (D (n+1)))%2≠0 := fun h => absent ⟨n,h⟩
    omega
  let prop (n : Nat) := A n*D (n+1)=A (n+1)*D n
  have big (n : Nat) (h : prop n) : D (n+2)=(D n).gcd (D (n+1)) ∧ ¬prop (n+1) :=
    proportional_slope (posA n) (posD n) (posD (n+1)) h (rec n)
  have small (n : Nat) (h : ¬prop n) :
      D n%2=1 ∧ D (n+1)%2=1 ∧ D (n+2)%2=0 :=
    regular_parity (posD (n+2)) h (odd n) (mixed n) (rec n)
  obtain ⟨n,hn⟩ : ∃ n, ¬prop n := by
    by_cases p : prop 0
    · exact ⟨1,(big 0 p).2⟩
    · exact ⟨0,p⟩
  have u := (small n hn).2.2
  by_cases p : prop (n+1)
  · have v := (small (n+2) (big (n+1) p).2).1
    omega
  · have v := (small (n+1) p).2.1
    change D (n+2)%2=1 at v
    omega

private theorem gcd_shrinks {a b c d e f : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (rec : ∀ k, let x := a+k*d; let y := b+k*e;
      c+k*f = x.gcd y + (x+y)/x.gcd y) : e.gcd f ∣ d.gcd e := by
  by_cases eq : a*e=b*d
  · rw [← (proportional_slope ha hd he eq rec).1]
    exact Nat.gcd_dvd_right e f
  obtain ⟨K, choose⟩ := regular_slope eq rec
  have atK := choose K (by omega)
  have dv := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right e f) ((a+K*d).gcd (b+K*e))
  rw [atK] at dv
  have both := Nat.dvd_sub dv (Nat.gcd_dvd_left e f)
  exact Nat.dvd_gcd (by simpa using both) (Nat.gcd_dvd_left e f)

theorem all_slopes_even (A D : Nat → Nat) {Q : Nat} (hQ : 0<Q) (period : ∀ n, D (n+Q)=D n)
    (posA : ∀ n, 0<A n) (posD : ∀ n, 0<D n)
    (mixed : ∀ n k, (A n+k*D n)%2=0 ∨ (A (n+1)+k*D (n+1))%2=0)
    (rec : ∀ n k, let x := A n+k*D n; let y := A (n+1)+k*D (n+1);
      A (n+2)+k*D (n+2) = x.gcd y + (x+y)/x.gcd y) :
    ∀ n, D n%2=0 := by
  let H (n : Nat) := (D n).gcd (D (n+1))
  have step (n : Nat) : H (n+1) ∣ H n :=
    gcd_shrinks (posA n) (posD n) (posD (n+1)) (rec n)
  have chain {n m : Nat} (le : n ≤ m) : H m ∣ H n := by
    induction le with
    | refl => exact Nat.dvd_refl _
    | @step k _ ih => exact Nat.dvd_trans (step k) ih
  have repeated (n k : Nat) : H (n+k*Q)=H n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      change (D (n+k*Q+Q)).gcd (D (n+k*Q+Q+1))=_
      rw [show n+k*Q+Q+1=n+k*Q+1+Q by omega, period,period]
      exact ih
  obtain ⟨j, hj⟩ := even_slope_gcd A D posA posD mixed rec
  intro n
  have bound := Nat.mul_le_mul_left n hQ
  have dv := chain (show n ≤ j+n*Q by omega)
  rw [repeated] at dv
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hj)
    (Nat.dvd_trans dv (Nat.gcd_dvd_left (D n) (D (n+1)))))

private theorem affine_nat (v : Nat → Nat) (flat : ∀ k, v (k+2)+v k=2*v (k+1)) :
    v 0 ≤ v 1 ∧ ∀ k, v k=v 0+k*(v 1-v 0) := by
  have step (k : Nat) : v (k+1)+v 0=v k+v 1 := by
    induction k with
    | zero => exact Nat.add_comm _ _
    | succ k ih =>
      have h := flat k
      change v (k+2)+v 0=v (k+1)+v 1
      omega
  have telesc (k : Nat) : v k+k*v 0=v 0+k*v 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      have h := step k
      omega
  have le : v 0 ≤ v 1 := by
    by_cases lo : v 1 < v 0
    · let k := v 0+1
      have h := telesc k
      have cmp := Nat.mul_le_mul_left k (show v 1+1 ≤ v 0 by omega)
      rw [Nat.mul_add, Nat.mul_one] at cmp
      dsimp only [k] at h cmp
      omega
    · omega
  refine ⟨le,?_⟩
  intro k
  have eq := telesc k
  have add : k*(v 1-v 0)+k*v 0=k*v 1 := by
    rw [←Nat.mul_add,Nat.sub_add_cancel le]
  omega

theorem affine_ray (a : Nat → Nat) {K Q n : Nat} (hn : K ≤ n)
    (flat : ∀ j ≥ K, a (j+Q+Q)+a j=2*a (j+Q)) :
    a n ≤ a (n+Q) ∧ ∀ k, a (n+k*Q)=a n+k*(a (n+Q)-a n) := by
  let v (k : Nat) := a (n+k*Q)
  have eq (k : Nat) : v (k+2)+v k=2*v (k+1) := by
    dsimp only [v]
    rw [Nat.add_mul,Nat.add_mul]
    simpa only [Nat.one_mul,Nat.two_mul,Nat.add_assoc] using flat (n+k*Q) (by omega)
  simpa only [v,Nat.zero_mul,Nat.add_zero,Nat.one_mul] using affine_nat v eq

/-- Every strictly moving residue class in a wholly escaping mixed affine tail
has an even displacement over one period. -/
theorem orbit_displacement_positive_even (a : Nat → Nat) {K Q : Nat} (hQ : 0<Q)
    (positive : ∀ n, 0<a n) (mixed : ∀ n, a n%2=0 ∨ a (n+1)%2=0)
    (next : ∀ n, a (n+2)=(a n).gcd (a (n+1))+(a n+a (n+1))/(a n).gcd (a (n+1)))
    (flat : ∀ n ≥ K, a (n+Q+Q)+a n=2*a (n+Q))
    (moving : ∀ n ≥ K, a (n+Q)≠a n) :
    ∀ n ≥ K, 0 < a (n+Q)-a n ∧ (a (n+Q)-a n)%2=0 := by
  let A (n : Nat) := a (K+n)
  let D (n : Nat) := a (K+n+Q)-a (K+n)
  have progress (n : Nat) : a (K+n) ≤ a (K+n+Q) ∧
      ∀ k, a (K+n+k*Q) = A n+k*D n := by
    exact affine_ray a (show K ≤ K+n by omega) flat
  have posD (n : Nat) : 0<D n := by
    have := (progress n).1
    have different := moving (K+n) (by omega)
    dsimp [D]; omega
  have periodic (n : Nat) : D (n+Q)=D n := by
    have h := flat (K+n) (by omega)
    dsimp only [D]
    rw [←Nat.add_assoc K n Q]
    omega
  have mix (n k : Nat) : (A n+k*D n)%2=0 ∨ (A (n+1)+k*D (n+1))%2=0 := by
    rw [←(progress n).2,←(progress (n+1)).2]
    have h := mixed (K+n+k*Q)
    rwa [show K+n+k*Q+1=K+(n+1)+k*Q by omega] at h
  have rule (n k : Nat) : let x := A n+k*D n; let y := A (n+1)+k*D (n+1);
      A (n+2)+k*D (n+2) = x.gcd y + (x+y)/x.gcd y := by
    dsimp only
    rw [←(progress n).2,←(progress (n+1)).2,←(progress (n+2)).2]
    exact (by simpa only [show K+n+k*Q+1=K+(n+1)+k*Q by omega,
      show K+n+k*Q+2=K+(n+2)+k*Q by omega] using next (K+n+k*Q))
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨posD j, all_slopes_even A D hQ periodic (fun i => positive (K+i)) posD mix rule j⟩

end OMA.A351871Affine

namespace OMA.R_oeis_a351871_R1_H2_R2
open OMA.S_oeis_a351871

private theorem step (x y n : Nat) :
    let a := term x y
    let g := (a n).gcd (a (n+1))
    a (n+2) = g + (a n+a (n+1))/g := rfl

private theorem multiplied (x y n : Nat) :
    let a := term x y
    let g := (a n).gcd (a (n+1))
    g*a (n+2) = g*g+a n+a (n+1) := by
  dsimp only
  rw [step x y n, Nat.mul_add]
  have hd := Nat.dvd_add (Nat.gcd_dvd_left (term x y n) (term x y (n+1)))
    (Nat.gcd_dvd_right (term x y n) (term x y (n+1)))
  have h := Nat.div_mul_cancel hd
  grind

private theorem term_pos {x y : Nat} (hx : 0 < x) (hy : 0 < y) (n : Nat) :
    0 < term x y n ∧ 0 < term x y (n+1) := by
  induction n with
  | zero => exact ⟨hx,hy⟩
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    rw [step]
    exact Nat.add_pos_left (Nat.gcd_pos_of_pos_left _ ih.1) _

private theorem mixed_parity {x y : Nat} (mixed : ¬(Odd x ∧ Odd y)) (n : Nat) :
    term x y n % 2 = 0 ∨ term x y (n+1) % 2 = 0 := by
  induction n with
  | zero =>
    change x%2=0 ∨ y%2=0
    by_cases hx : x%2=0
    · exact Or.inl hx
    by_cases hy : y%2=0
    · exact Or.inr hy
    exact False.elim (mixed ⟨⟨x/2, by omega⟩,⟨y/2, by omega⟩⟩)
  | succ n ih =>
    let a := term x y n
    let b := term x y (n+1)
    let c := term x y (n+2)
    let g := a.gcd b
    change b%2=0 ∨ c%2=0
    change a%2=0 ∨ b%2=0 at ih
    by_cases h : b%2=0
    · exact Or.inl h
    have ha : a%2=0 := ih.resolve_right h
    have hg : g%2=1 := by
      obtain ⟨l,hl⟩ := Nat.gcd_dvd_right a b
      change b=g*l at hl
      have hmod := congrArg (fun t : Nat => t%2) hl
      rw [Nat.mul_mod] at hmod
      by_cases z : g%2=0
      · simp [z] at hmod
        contradiction
      · omega
    have he : g*c = g*g+a+b := multiplied x y n
    have hmod := congrArg (fun t : Nat => t%2) he
    rw [Nat.mul_mod, Nat.add_mod, Nat.add_mod (g*g), Nat.mul_mod g g, hg, ha] at hmod
    simp at hmod
    exact Or.inr (by omega)

private theorem mixed_often {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (mixed : ¬(Odd x ∧ Odd y)) (n : Nat) :
    ∃ m ≥ n, 2 ≤ (term x y m).gcd (term x y (m+1)) := by
  let a := term x y
  have no : ∀ j, (a j).gcd (a (j+1))=1 → a (j+2)=1+a j+a (j+1) := by
    intro j hj
    have h := step x y j
    change a (j+2) = (a j).gcd (a (j+1)) + (a j+a (j+1))/(a j).gcd (a (j+1)) at h
    simpa [hj, Nat.add_assoc] using h
  have both (j : Nat) (h : a j%2=0 ∧ a (j+1)%2=0) :
      2 ≤ (a j).gcd (a (j+1)) := by
    have hdiv := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero h.2)
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (term_pos hx hy j).1) hdiv
  apply Classical.byContradiction
  intro h
  have one (j : Nat) (hj : n ≤ j) : (a j).gcd (a (j+1))=1 := by
    have u : ¬2 ≤ (a j).gcd (a (j+1)) := fun hh => h ⟨j,hj,hh⟩
    have v := Nat.gcd_pos_of_pos_left (a (j+1)) (term_pos hx hy j).1
    change 0 < (a j).gcd (a (j+1)) at v
    omega
  have h0 := no n (one _ (by omega))
  have h1 := no (n+1) (one _ (by omega))
  have m := mixed_parity mixed n
  change a n%2=0 ∨ a (n+1)%2=0 at m
  have nn (j : Nat) (hj : n ≤ j) : ¬(a j%2=0 ∧ a (j+1)%2=0) :=
    fun e => by have := both j e; have := one j hj; omega
  have q0 := nn n (by omega)
  have q1 := nn (n+1) (by omega)
  have q2 := nn (n+2) (by omega)
  change a (n+3)=1+a (n+1)+a (n+2) at h1
  change ¬(a (n+1)%2=0 ∧ a (n+2)%2=0) at q1
  change ¬(a (n+2)%2=0 ∧ a (n+3)%2=0) at q2
  rcases m with ea | eb
  · by_cases eb : a (n+1)%2=0
    · exact q0 ⟨ea,eb⟩
    · apply q2
      omega
  · apply q1
    omega

/-- Two translates of an integer solution of the difference recurrence have zero
determinant if nonunit coefficients recur. After the coordinate gcd stabilizes,
the translates differ by a single sign. -/
private theorem periodic_displacement (d : Nat → Int) (g : Nat → Nat) (P : Nat)
    (pos : ∀ n, 0 < g n) (per : ∀ n, g (n+P)=g n)
    (rec : ∀ n, (g n : Int)*d (n+2)=d n+d (n+1))
    (often : ∀ n, ∃ m ≥ n, 2 ≤ g m) :
    ∃ N, ∀ n ≥ N, d (n+P+P) = d n := by
  let w := fun n => d n * d (n+P+1) - d (n+1)*d (n+P)
  have det (n : Nat) : w n = -(g n : Int)*w (n+1) := by
    have v := rec n
    have v' := rec (n+P)
    rw [per] at v'
    dsimp only [w]
    rw [show n+1+P=n+P+1 by omega]
    grind
  have zero := OMA.DetShrink.all_zero w g pos det often
  let c := fun n => Int.gcd (d n) (d (n+1))
  have dec (n : Nat) : c (n+1) ≤ c n := by
    have div : c (n+1) ∣ c n := OMA.A351871.difference_gcd_dvd (g := (g n : Int)) (by
      change d n = (g n : Int)*d (n+2)-d (n+1)
      have h := rec n
      omega)
    by_cases h : c n=0
    · obtain ⟨u,v⟩ := Int.gcd_eq_zero_iff.mp h
      have k := rec n
      rw [u,v,Int.zero_add] at k
      have z := (Int.mul_eq_zero.mp k).resolve_left (by have := pos n; omega)
      change Int.gcd (d (n+1)) (d (n+2)) ≤ _
      simp [z,v]
    · exact Nat.le_of_dvd (by omega) div
  have low (i m : Nat) (h : i ≤ m) : c m ≤ c i := by
    induction h with
    | refl => exact Nat.le_refl _
    | @step m _ ih => exact Nat.le_trans (dec m) ih
  have minimum (b : Nat) : ∀ i, c i=b → ∃ j, ∀ m, c j ≤ c m := by
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro i hi
      by_cases h : ∃ m, c m < b
      · obtain ⟨m,hm⟩ := h
        exact ih _ hm m rfl
      · exact ⟨i,fun m => by have hh : ¬c m < b := fun e => h ⟨m,e⟩; omega⟩
  obtain ⟨N,min⟩ := minimum _ 0 rfl
  have same : c N = c (N+P) := Nat.le_antisymm (min _) (low _ _ (by omega))
  have aligned := OMA.A351871.same_direction_of_gcd (show d N * d (N+P+1)=d (N+1)*d (N+P) by
    have z := zero N; dsimp only [w] at z; omega) same
  have signed : ∃ s : Int, s*s=1 ∧ d (N+P)=s*d N ∧ d (N+P+1)=s*d (N+1) := by
    rcases aligned with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨1,by decide,by simpa using l,by simpa using r⟩
    · exact ⟨-1,by decide,by simpa using l,by simpa using r⟩
  obtain ⟨s,sq,l,r⟩ := signed
  have signs (j : Nat) (hj : N ≤ j) : d (j+P)=s*d j ∧ d (j+P+1)=s*d (j+1) := by
    induction hj with
    | refl => exact ⟨l,r⟩
    | @step j _ ih =>
      rw [show j+1+P=j+P+1 by omega]
      refine ⟨ih.2,?_⟩
      apply Int.eq_of_mul_eq_mul_left (show (g j : Int)≠0 by have := pos j; omega)
      have main := rec (j+P)
      rw [per,ih.1,ih.2] at main
      have other := rec j
      grind
  exact ⟨N,fun n hn => by
    rw [(signs (n+P) (by omega)).1,(signs n hn).1,←Int.mul_assoc,sq,Int.one_mul]⟩

/-- If consecutive gcds repeat with period P on a mixed-start tail, the terms
on each residue class modulo 2P eventually form an arithmetic progression. -/
theorem periodic_gcd_affine {x y K P : Nat} (hx : 0 < x) (hy : 0 < y)
    (mixed : ¬(Odd x ∧ Odd y))
    (repeats : ∀ n ≥ K, (term x y (n+P)).gcd (term x y (n+P+1)) =
      (term x y n).gcd (term x y (n+1))) :
    ∃ N, ∀ n ≥ N, term x y (n+2*P+2*P) + term x y n = 2*term x y (n+2*P) := by
  let a := fun i => term x y (K+i)
  let g := fun i => (a i).gcd (a (i+1))
  let d := fun i => (a (i+P) : Int) - a i
  have pos (i : Nat) : 0 < g i := Nat.gcd_pos_of_pos_left _ (term_pos hx hy (K+i)).1
  have per (i : Nat) : g (i+P) = g i := by
    dsimp [g,a]
    simpa only [Nat.add_assoc] using repeats (K+i) (by omega)
  have hits (i : Nat) : ∃ j ≥ i, 2 ≤ g j := by
    obtain ⟨m,hm,hh⟩ := mixed_often hx hy mixed (K+i)
    refine ⟨m-K,by omega,?_⟩
    dsimp [g,a]
    simpa only [←Nat.add_assoc,show K+(m-K)=m by omega] using hh
  have eqn (i : Nat) : (g i : Int)*a (i+2) =
      (g i : Int)*g i + a i+a (i+1) := by
    have he := congrArg (fun k : Nat => (k : Int)) (multiplied x y (K+i))
    dsimp only [a,g]
    simpa only [Int.natCast_add,Int.natCast_mul,Nat.add_assoc,Int.add_assoc] using he
  have lin (i : Nat) : (g i : Int)*d (i+2)=d i+d (i+1) := by
    have e := eqn i
    have ep := eqn (i+P)
    rw [per] at ep
    dsimp only [d]
    rw [show i+2+P=i+P+2 by omega,show i+1+P=i+P+1 by omega]
    grind
  obtain ⟨N,periodic⟩ := periodic_displacement d g P pos per lin hits
  refine ⟨K+N,?_⟩
  intro n hn
  let i := n-K
  have hi : N ≤ i := by dsimp [i]; omega
  have u := periodic i hi
  have v := periodic (i+P) (by omega)
  dsimp only [d] at u v
  have aff : a (i+P+P+P+P) + a i = 2*a (i+P+P) := by omega
  dsimp only [a] at aff
  have ki : K+i=n := by dsimp [i]; omega
  simpa only [Nat.two_mul,←Nat.add_assoc,ki] using aff

private theorem no_units_step_bound {a b K : Nat}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (haK : a ≤ 2*K+1) (hbK : b ≤ 2*K+1) (hg : 2 ≤ a.gcd b) :
    a.gcd b + (a+b)/a.gcd b ≤ 2*K+1 := by
  let g := a.gcd b
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left a b
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right a b
  change a = g*u at hu
  change b = g*v at hv
  change 2 ≤ g at hg
  have gp : 0 < g := by omega
  have u0 : 0 < u := by
    cases u with
    | zero => simp at hu; omega
    | succ => omega
  have v0 : 0 < v := by
    cases v with
    | zero => simp at hv; omega
    | succ => omega
  have uv : u ≠ v := fun h => hab (hu.trans ((congrArg (g * ·) h).trans hv.symm))
  change g + (a+b)/g ≤ 2*K+1
  rw [hu, hv, ← Nat.mul_add, Nat.mul_div_cancel_left _ gp]
  by_cases g2 : g = 2
  · rw [g2] at hu hv ⊢
    omega
  have estimate {s t : Nat} (hs : 0 < s) (hst : s < t) : g+(s+t) ≤ g*t := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 3 ≤ g by omega)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    rw [hi,hj]
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  by_cases h : u < v
  · exact Nat.le_trans (estimate u0 h) (by simpa only [← hv] using hbK)
  · rw [Nat.add_comm u v]
    exact Nat.le_trans (estimate (t := u) v0 (by omega)) (by simpa only [← hu] using haK)

private theorem no_units_distinct {x y T : Nat} (hx : 0 < x) (hy : 0 < y)
    (hn : ∀ n ≥ T, 2 ≤ (term x y n).gcd (term x y (n+1)))
    (n : Nat) (later : T ≤ n) : term x y n ≠ term x y (n+1) := by
  let a := term x y
  intro eq
  let z := a n
  have h₁ : a (n+1) = z := eq.symm
  have zpos : 0 < z := (term_pos hx hy n).1
  have h₂ : a (n+2) = z+2 := by
    have h := step x y n
    change a (n+2) = z.gcd (a (n+1)) + (z+a (n+1))/(z.gcd (a (n+1))) at h
    rw [h₁,Nat.gcd_self,show z+z=z*2 by omega,Nat.mul_div_cancel_left _ zpos] at h
    exact h
  have gg : z.gcd (z+2) = 2 := by
    have hh := hn (n+1) (by omega)
    change 2 ≤ (a (n+1)).gcd (a (n+2)) at hh
    rw [h₁,h₂] at hh
    have small : z.gcd (z+2) ≤ 2 := by
      rw [Nat.add_comm z 2, Nat.gcd_add_self_right]
      exact Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
    omega
  have h₃ : a (n+3) = z+3 := by
    have h := step x y (n+1)
    change a (n+3) = (a (n+1)).gcd (a (n+2)) +
      (a (n+1) + a (n+2)) / ((a (n+1)).gcd (a (n+2))) at h
    rw [h₁,h₂,gg] at h
    omega
  have bad := hn (n+2) (by omega)
  change 2 ≤ (a (n+2)).gcd (a (n+3)) at bad
  rw [h₂,h₃,show z+3 = 1+(z+2) by omega,Nat.gcd_add_self_right] at bad
  simp at bad

/-- A tail without coprime pairs is bounded, independently of initial parity. -/
theorem bounded_of_no_units {x y T : Nat} (hx : 0 < x) (hy : 0 < y)
    (hn : ∀ n ≥ T, 2 ≤ (term x y n).gcd (term x y (n+1))) :
    ∃ B : Nat, ∀ n ≥ T, term x y n ≤ B := by
  let a := term x y
  have distinct := no_units_distinct hx hy hn
  let K := a T + a (T+1)
  refine ⟨2*K+1, ?_⟩
  have pair (i : Nat) : a (T+i) ≤ 2*K+1 ∧ a (T+i+1) ≤ 2*K+1 := by
    induction i with
    | zero => dsimp [K]; omega
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have next := no_units_step_bound (term_pos hx hy (T+i)).1
        (term_pos hx hy (T+i)).2 (distinct (T+i) (by omega)) ih.1 ih.2 (hn (T+i) (by omega))
      change term x y (T+i+2) ≤ 2*K+1
      rw [step]
      exact next
  intro n hnT
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hnT
  exact (pair i).1

private theorem no_units_fresh {x y T : Nat} (hx : 0 < x) (hy : 0 < y)
    (hn : ∀ n ≥ T, 2 ≤ (term x y n).gcd (term x y (n+1)))
    (n : Nat) (later : T ≤ n) :
    term x y (n+2) ≠ term x y n ∧ term x y (n+2) ≠ term x y (n+1) := by
  let a := term x y
  refine ⟨?_, Ne.symm (no_units_distinct hx hy hn (n+1) (by omega))⟩
  intro same
  have next := step x y (n+1)
  change a (n+3) = (a (n+1)).gcd (a (n+2)) +
    (a (n+1) + a (n+2)) / ((a (n+1)).gcd (a (n+2))) at next
  change a (n+2) = a n at same
  rw [same, Nat.gcd_comm (a (n+1)) (a n), Nat.add_comm (a (n+1)) (a n)] at next
  exact no_units_distinct hx hy hn (n+2) (by omega) ((step x y n).trans next.symm)

private theorem no_units_large {a b M : Nat} (ha : 0 < a) (hb : 0 < b)
    (ab : a ≠ b) (hga : 2 ≤ a.gcd b) (aM : a ≤ M) (bM : b ≤ M)
    (big : 16 ≤ M) (freshA : a.gcd b+(a+b)/a.gcd b ≠ a)
    (freshB : a.gcd b+(a+b)/a.gcd b ≠ b) :
    let c := a.gcd b+(a+b)/a.gcd b
    ((M-1 ≤ c ∧ c%2 = 0) → False) ∧ (c=M → a=M-1 ∨ b=M-1) := by
  let g := a.gcd b
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left a b
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right a b
  change a = g*u at hu
  change b = g*v at hv
  change 2 ≤ g at hga
  have gp : 0 < g := by omega
  have u0 : 0 < u := by cases u <;> simp_all
  have v0 : 0 < v := by cases v <;> simp_all
  have uv : u ≠ v := fun h => ab (hu.trans ((congrArg (g * ·) h).trans hv.symm))
  have emit : a.gcd b + (a+b)/a.gcd b = g+(u+v) := by
    change g+(a+b)/g = _
    rw [hu,hv,← Nat.mul_add,Nat.mul_div_cancel_left _ gp]
  dsimp only
  rw [emit] at freshA freshB ⊢
  by_cases g2 : g = 2
  · rw [g2] at hu hv freshA freshB ⊢
    omega
  have estimate {s t : Nat} (hs : 0 < s) (hst : s < t) (htM : g*t ≤ M) :
      g+(s+t)+2 ≤ M := by
    have via (h : g+(s+t)+2 ≤ g*t) := Nat.le_trans h htM
    by_cases four : 4 ≤ t
    · apply via
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 3 ≤ g by omega)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le four
      rw [hi,hj]
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    by_cases five : 5 ≤ g
    · apply via
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le five
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
      rw [hi,hj]
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    omega
  by_cases h : u < v
  · have bound := estimate u0 h (show g*v ≤ M from hv ▸ bM)
    omega
  · have bound := estimate v0 (show v<u by omega) (show g*u ≤ M from hu ▸ aM)
    omega

private theorem small_unit (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ux : x ≤ 15) (uy : y ≤ 15) :
    ∃ n, (term x y n).gcd (term x y (n+1)) = 1 := by
  have cert : ∀ a b : Fin 15, ∃ i : Fin 7,
      (term (a.val+1) (b.val+1) i.val).gcd
        (term (a.val+1) (b.val+1) (i.val+1)) = 1 := by decide
  obtain ⟨i, h⟩ := cert ⟨x-1, by omega⟩ ⟨y-1, by omega⟩
  exact ⟨i.val, by simpa only [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy] using h⟩

private theorem reseed (x y K t : Nat) :
    st (term x y K) (term x y (K+1)) t = st x y (K+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show K+(t+1)=(K+t)+1 by omega]
    simp only [st,ih]

/-- Coprime consecutive terms occur arbitrarily late in every positive orbit. -/
theorem coprime_pairs_recur (x y : Nat) (hx : 0 < x) (hy : 0 < y) (T : Nat) :
    ∃ n ≥ T, (term x y n).gcd (term x y (n+1)) = 1 := by
  let a := term x y
  apply Classical.byContradiction
  intro absent
  have nonunit (n : Nat) (ht : T ≤ n) : 2 ≤ (a n).gcd (a (n+1)) := by
    have h : (a n).gcd (a (n+1)) ≠ 1 := fun e => absent ⟨n,ht,e⟩
    have hh : 0 < (a n).gcd (a (n+1)) := Nat.gcd_pos_of_pos_left _ (term_pos hx hy n).1
    omega
  have distinct (n : Nat) (ht : T ≤ n) : a n ≠ a (n+1) :=
    no_units_distinct hx hy nonunit n ht
  have contradiction_at (B : Nat) : ∀ K, T ≤ K → (∀ n ≥ K, a n ≤ B) → False := by
    induction B using Nat.strongRecOn with
    | ind B ih =>
      intro K hK all
      by_cases low : B ≤ 15
      · obtain ⟨t,hit⟩ := small_unit (a K) (a (K+1)) (term_pos hx hy K).1
          (term_pos hx hy K).2 (by have := all K (by omega); omega)
          (by have := all (K+1) (by omega); omega)
        change (st (a K) (a (K+1)) t).1.gcd (st (a K) (a (K+1)) t).2 = 1 at hit
        rw [reseed] at hit
        have bad := nonunit (K+t) (by omega)
        change 2 ≤ (st x y (K+t)).1.gcd (st x y (K+t)).2 at bad
        omega
      have localBounds (n : Nat) (hk : K ≤ n) :
          (B-1 ≤ a (n+2) ∧ a (n+2)%2=0 → False) ∧
          (a (n+2)=B → a n=B-1 ∨ a (n+1)=B-1) := by
        have eqn := step x y n
        change a (n+2) = (a n).gcd (a (n+1)) + (a n+a (n+1))/(a n).gcd (a (n+1)) at eqn
        have h := no_units_large (M:=B) (term_pos hx hy n).1 (term_pos hx hy n).2
          (distinct n (by omega)) (nonunit n (by omega)) (all n hk) (all (n+1) (by omega))
          (by omega) (eqn ▸ (no_units_fresh hx hy nonunit n (by omega)).1)
          (eqn ▸ (no_units_fresh hx hy nonunit n (by omega)).2)
        rw [eqn]
        exact h
      apply ih (B-1) (by omega) (K+4) (by omega)
      intro m hm
      have below := all m (by omega)
      by_cases top : a m=B
      · let z := m-4
        have hz : K ≤ z := by dsimp [z]; omega
        have target : z+2+2=m := by dsimp [z]; omega
        have him := localBounds (z+2) (by omega)
        rw [target] at him
        have isOdd : B%2=1 := by
          have stop := him.1
          rw [top] at stop
          by_cases even : B%2=0
          · exact False.elim (stop ⟨by omega,even⟩)
          · omega
        have e0 := (localBounds z hz).1
        have e1 := (localBounds (z+1) (by omega)).1
        change (B-1 ≤ a (z+2+1) ∧ a (z+2+1)%2=0 → False) at e1
        rcases him.2 top with b | b
        · exact False.elim (e0 ⟨by omega,by omega⟩)
        · exact False.elim (e1 ⟨by omega,by omega⟩)
      · omega
  obtain ⟨B,hB⟩ := bounded_of_no_units hx hy nonunit
  exact contradiction_at B T (by omega) hB

/-- Every phase of a moving affine tail in a mixed positive orbit has a positive even displacement. -/
theorem mixed_affine_positive_even {x y K Q : Nat} (hx : 0<x) (hy : 0<y) (mixed : ¬(Odd x ∧ Odd y))
    (hQ : 0<Q) (flat : ∀ n ≥ K, term x y (n+Q+Q)+term x y n = 2*term x y (n+Q))
    (moving : ∀ n ≥ K, term x y (n+Q) ≠ term x y n) :
    ∀ n ≥ K, 0 < term x y (n+Q)-term x y n ∧ (term x y (n+Q)-term x y n)%2=0 :=
  OMA.A351871Affine.orbit_displacement_positive_even (term x y) hQ
    (fun n => (term_pos hx hy n).1) (mixed_parity mixed) (step x y) flat moving

/-- A moving proportional phase in an affine orbit has arbitrarily large consecutive gcds. -/
theorem proportional_phase_unbounded {x y K Q n : Nat} (hn : K ≤ n)
    (flat : ∀ j ≥ K, term x y (j+Q+Q)+term x y j = 2*term x y (j+Q))
    (moving : term x y n < term x y (n+Q))
    (prop : term x y n * term x y (n+1+Q) = term x y (n+1) * term x y (n+Q))
    (B : Nat) : ∃ k, B < (term x y (n+k*Q)).gcd (term x y (n+k*Q+1)) := by
  let a := term x y
  let d := a (n+Q)-a n
  let e := a (n+1+Q)-a (n+1)
  have p := OMA.A351871Affine.affine_ray a hn flat
  have p' := OMA.A351871Affine.affine_ray a (show K ≤ n+1 by omega) flat
  have hd : 0<d := Nat.sub_pos_of_lt moving
  have eqd : a (n+Q) = a n+d := by dsimp only [d]; omega
  have eqe : a (n+1+Q) = a (n+1)+e := by dsimp only [e]; omega
  change a n * a (n+1+Q) = a (n+1) * a (n+Q) at prop
  rw [eqd,eqe] at prop
  have cross : a n*e=a (n+1)*d := by grind
  have hp : 0<d.gcd e := Nat.gcd_pos_of_pos_left _ hd
  have bound := Nat.mul_le_mul_left (B+1) hp
  refine ⟨B+1,?_⟩
  change B < (a (n+(B+1)*Q)).gcd (a (n+(B+1)*Q+1))
  rw [show n+(B+1)*Q+1=n+1+(B+1)*Q by omega,p.2,p'.2]
  change B < (a n+(B+1)*d).gcd (a (n+1)+(B+1)*e)
  rw [OMA.A351871Affine.proportional_gcd hd cross]
  omega

/-- The sequence of consecutive gcds eventually repeats for mixed, coprime initial pairs. -/
def H1 : Prop := ∀ x y : Nat, 0 < x → 0 < y → ¬(Odd x ∧ Odd y) →
  x.gcd y = 1 →
  ∃ K P : Nat, 0 < P ∧ ∀ n ≥ K,
    (term x y (n+P)).gcd (term x y (n+P+1)) = (term x y n).gcd (term x y (n+1))

/-- No mixed positive affine tail has nonproportional successive period translates
at every phase and positive even displacements at every phase. -/
def H2 : Prop := ∀ x y K Q : Nat, 0 < x → 0 < y → ¬(Odd x ∧ Odd y) → 0 < Q →
  (∀ n ≥ K, term x y n * term x y (n+1+Q) ≠ term x y (n+1) * term x y (n+Q)) →
  (∀ n ≥ K, term x y (n+Q+Q)+term x y n = 2*term x y (n+Q)) →
  ¬ (∀ n ≥ K, 0 < term x y (n+Q)-term x y n ∧ (term x y (n+Q)-term x y n)%2=0)

theorem main : H1 → H2 → OMA.R_oeis_a351871_R1.H2 := by
  intro periods flat x y hx hy mixed
  obtain ⟨i,_,unit⟩ := coprime_pairs_recur x y hx hy 0
  let u := term x y i
  let v := term x y (i+1)
  have stillMixed : ¬(Odd u ∧ Odd v) := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have h := mixed_parity mixed i
    change u%2=0 ∨ v%2=0 at h
    omega
  obtain ⟨K,P,hP,r⟩ := periods u v (term_pos hx hy i).1 (term_pos hx hy i).2 stillMixed unit
  have shifted (t : Nat) : term u v t = term x y (i+t) := congrArg Prod.fst (reseed x y i t)
  have rep (n : Nat) (hn : i+K ≤ n) :
      (term x y (n+P)).gcd (term x y (n+P+1)) = (term x y n).gcd (term x y (n+1)) := by
    have e := r (n-i) (by omega)
    simp only [shifted,←Nat.add_assoc,show i+(n-i)=n by omega] at e
    exact e
  obtain ⟨N,aff⟩ := periodic_gcd_affine hx hy mixed rep
  let Q := 2*P
  have hQ : 0 < Q := by dsimp [Q]; omega
  let T := max N (i+K)
  have affT (n : Nat) (hn : T ≤ n) : term x y (n+Q+Q)+term x y n=2*term x y (n+Q) :=
    aff n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have repT (n : Nat) (hn : T ≤ n) : (term x y (n+Q)).gcd (term x y (n+Q+1)) = (term x y n).gcd (term x y (n+1)) := by
    have h := Nat.le_trans (Nat.le_max_right N (i+K)) hn
    have r1 := rep n h
    have r2 := rep (n+P) (by omega)
    simpa only [Q,Nat.two_mul,Nat.add_assoc] using r2.trans r1
  have stationary : ∃ j ≥ T, term x y (j+Q)=term x y j := by
    apply Classical.byContradiction
    intro absent
    have moving (n : Nat) (hn : T ≤ n) : term x y (n+Q) ≠ term x y n :=
      fun eq => absent ⟨n,hn,eq⟩
    have ev := mixed_affine_positive_even hx hy mixed hQ affT moving
    apply flat x y T Q hx hy mixed hQ _ affT ev
    intro n hn prop
    let g (j : Nat) := (term x y j).gcd (term x y (j+1))
    have fixed (k : Nat) : g (n+k*Q)=g n := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul,←Nat.add_assoc]
        exact (repT (n+k*Q) (by omega)).trans ih
    obtain ⟨k,large⟩ := proportional_phase_unbounded hn affT (Nat.lt_of_sub_pos (ev n hn).1) prop (g n)
    change g n < g (n+k*Q) at large
    rw [fixed] at large
    omega
  obtain ⟨j,hj,zero⟩ := stationary
  have values (t : Nat) : term x y (j+t*Q)=term x y j ∧
      term x y (j+t*Q+Q)=term x y j := by
    induction t with
    | zero => simpa using zero
    | succ t ih =>
      rw [Nat.succ_mul,←Nat.add_assoc]
      have e := affT (j+t*Q) (by omega)
      change term x y (j+t*Q+Q+Q)+term x y (j+t*Q) = 2*term x y (j+t*Q+Q) at e
      exact ⟨ih.2, by omega⟩
  refine ⟨term x y j,fun t => ⟨j+t*Q,?_,Nat.le_of_eq (values t).1⟩⟩
  have := Nat.mul_le_mul_left t hQ
  omega

end OMA.R_oeis_a351871_R1_H2_R2
