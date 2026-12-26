import OMAReductions.R_oeis_a373444_R1_H2_R1_H2_R1

-- Step oeis-a373444.R1.H2.R1.H2.R1.H1
-- Credit: @YhuiYin

/-!
A373444, the simple-root class modulo three.
Choose X = 2^a so that the square root of 40n+9 lies between 240X and 480X.
Work simultaneously with two binary roots and two lifts at 3, keeping the
same root modulo 5. The four indices are reduced modulo 1440X. Their grid
positions floor((10k-3)/X) have paired differences and a reflected sum.
For each of 24 bands a kernel-checked bit mask guarantees a window for one
root. Shifting by the period of the corresponding practical modulus gives
a heptagonal number below n with the necessary bound on the cofactor.
-/

open OMA.S_oeis_a373444 OMA.R_oeis_a373444_R1_H2_R1
open OMA.R_oeis_a373444_R1_H2_R1_H2_R1

namespace HSeven

lemma hept_double (k : ℕ) : 2 * polygonal k + 3*k = 5*k^2 := by
  by_cases h : k = 0
  · simp [h, polygonal]
  have he : 2 ∣ k*(5*k-3) := by
    rcases Nat.even_or_odd k with e | e
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp e) _
    · obtain ⟨r, hr⟩ := e
      exact dvd_mul_of_dvd_right (by omega) _
  unfold polygonal
  rw [Nat.mul_div_cancel' he]
  have hs := congrArg (fun u : ℕ => k * u) (Nat.sub_add_cancel (by omega : 3 ≤ 5*k))
  nlinarith only [hs]

lemma hept_congr_double {m i j : ℕ} (h : i ≡ j [MOD m]) :
    2 * polygonal i ≡ 2 * polygonal j [MOD m] := by
  apply (h.mul_left 3).add_right_cancel
  rw [hept_double, hept_double]
  exact (h.pow 2).mul_left 5

lemma hept_congr {m i j : ℕ} (h : i ≡ j [MOD 2*m]) :
    polygonal i ≡ polygonal j [MOD m] :=
  Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0) (hept_congr_double h)

lemma hept_reflect {m i j : ℕ} (h : 5*(i+j) ≡ 3 [MOD 2*m]) :
    polygonal i ≡ polygonal j [MOD m] := by
  have hi : 2*polygonal i + 5*i*j ≡ 0 [MOD 2*m] := by
    apply Nat.ModEq.add_right_cancel' (3*i)
    rw [show 2*polygonal i + 5*i*j + 3*i = 5*(i+j)*i by
      nlinarith only [hept_double i], zero_add]
    exact h.mul_right i
  have hj : 2*polygonal j + 5*i*j ≡ 0 [MOD 2*m] := by
    apply Nat.ModEq.add_right_cancel' (3*j)
    rw [show 2*polygonal j + 5*i*j + 3*j = 5*(i+j)*j by
      nlinarith only [hept_double j], zero_add]
    exact h.mul_right j
  exact Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ) ≠ 0)
    (Nat.ModEq.add_right_cancel' (5*i*j) (hi.trans hj.symm))

lemma hept_oddmod {m i j : ℕ} (h2 : Nat.Coprime m 2) (h : i ≡ j [MOD m]) :
    polygonal i ≡ polygonal j [MOD m] :=
  Nat.ModEq.cancel_left_of_coprime h2 (hept_congr_double h)

private lemma roots_nine (n : ℕ) (hn : n%3=1) :
    ∃ u v : ℕ, polygonal u ≡ n [MOD 9] ∧ polygonal v ≡ n [MOD 9] ∧
      ¬ u ≡ v [MOD 3] ∧ 5*(u+v) ≡ 3 [MOD 9] := by
  have h : n%9=1 ∨ n%9=4 ∨ n%9=7 := by omega
  rcases h with h|h|h
  · refine ⟨1,5,?_,?_,by decide,by decide⟩ <;> unfold Nat.ModEq <;> rw [h] <;> decide
  · refine ⟨7,8,?_,?_,by decide,by decide⟩ <;> unfold Nat.ModEq <;> rw [h] <;> decide
  · refine ⟨4,2,?_,?_,by decide,by decide⟩ <;> unfold Nat.ModEq <;> rw [h] <;> decide

private lemma roots_two_five (n a : ℕ) :
    let x := 2^a
    ∃ i j : ℕ, polygonal i ≡ n [MOD 5*x] ∧ polygonal j ≡ n [MOD 5*x] ∧
      5*(i+j) ≡ 3 [MOD 2*x] := by
  intro x
  obtain ⟨t,_,ht⟩ := root_even a 1 n
  let i := 2*t
  have hi : polygonal i ≡ n [MOD 5*x] := by
    rw [mul_comm 5 x]
    exact ht.symm
  have hx : 0 < x := by unfold x; positivity
  have co : Nat.Coprime 5 (2*x) := (by decide : Nat.Coprime 5 2).mul_right
    ((by decide : Nat.Coprime 5 2).pow_right a)
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime co (by omega)
  have hb' : 5*b ≡ 1 [MOD 2*x] := by
    unfold Nat.ModEq
    rw [hb, Nat.mod_eq_of_lt (by omega : 1 < 2*x)]
  let c := 3*b+(2*x-1)*i
  have hc : 5*(i+c) ≡ 3 [MOD 2*x] := by
    have h : i + c = 3*b+i*(2*x) := by
      dsimp only [c]
      nlinarith only [congrArg (fun z => z*i) (Nat.sub_add_cancel (by omega : 1 ≤ 2*x))]
    rw [h, mul_add, ← mul_assoc 5 i, Nat.add_mul_modulus_modEq_iff]
    rw [show 5*(3*b) = 5*b*3 by ring]
    simpa only [one_mul] using hb'.mul_right 3
  let j := Nat.chineseRemainder co i c
  have hij : 5*(i+j.val) ≡ 3 [MOD 2*x] :=
    ((j.property.2.add_left i).mul_left 5).trans hc
  refine ⟨i,j.val,hi,Nat.ModEq.trans ?_ hi,hij⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 5 2).pow_right a)).mp
    ⟨hept_oddmod (by decide) j.property.1, (hept_reflect hij).symm⟩

def ThreeGood (n x k : ℕ) : Prop :=
  k < 90*x ∧ polygonal k ≡ n [MOD 45*x]

/-- Two roots at 9 and two at the dyadic part, with a common choice modulo 5. -/
lemma three_roots (n a : ℕ) (hn : n%3=1) :
    let x := 2^a
    ∃ k l r s : ℕ, ThreeGood n x k ∧ ThreeGood n x l ∧ ThreeGood n x r ∧ ThreeGood n x s ∧
      k ≡ l [MOD 10*x] ∧ ¬ k ≡ l [MOD 3] ∧ r ≡ s [MOD 10*x] ∧ ¬ r ≡ s [MOD 3] ∧
      5*(k+r) ≡ 3 [MOD 18*x] := by
  intro x
  obtain ⟨u,v,hu,hv,huv,hs⟩ := roots_nine n hn
  obtain ⟨i,j,hi,hj,hij⟩ := roots_two_five n a
  have c9x : Nat.Coprime 9 x := (by decide : Nat.Coprime 9 2).pow_right a
  have co : Nat.Coprime (10*x) 9 := ((by decide : Nat.Coprime 9 10).mul_right c9x).symm
  let f (z w : ℕ) := Nat.chineseRemainder co z w
  have hx : 0 < x := by unfold x; positivity
  have good (z w : ℕ) (hz : polygonal z ≡ n [MOD 5*x]) (hw : polygonal w ≡ n [MOD 9]) :
      ThreeGood n x (f z w).val := by
    constructor
    · have h := Nat.chineseRemainder_lt_mul co z w (by positivity) (by decide)
      exact h.trans_eq (by ring)
    · rw [show 45*x = 5*x*9 by ring]
      apply (Nat.modEq_and_modEq_iff_modEq_mul
        ((by decide : Nat.Coprime 9 5).mul_right c9x).symm).mp
      have h1 := (f z w).property.1.of_dvd (show 2*(5*x) ∣ 10*x from ⟨1, by ring⟩)

      exact ⟨(hept_congr h1).trans hz, (hept_oddmod (by decide) (f z w).property.2).trans hw⟩
  have diff (z w w' : ℕ) (h : ¬ w ≡ w' [MOD 3]) :
      ¬ (f z w).val ≡ (f z w').val [MOD 3] := by
    intro he
    exact h ((((f z w).property.2.of_dvd (by decide : 3 ∣ 9)).symm.trans he).trans
      ((f z w').property.2.of_dvd (by decide : 3 ∣ 9)))
  refine ⟨(f i u).val,(f i v).val,(f j v).val,(f j u).val,good i u hi hu,good i v hi hv,
    good j v hj hv,good j u hj hu, (f i u).property.1.trans (f i v).property.1.symm,
    diff i u v huv,(f j v).property.1.trans (f j u).property.1.symm,
    diff j v u (fun h => huv h.symm),?_⟩
  rw [show 18*x = 2*x*9 by ring]
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 9 2).mul_right c9x).symm).mp
  have h2 : 2*x ∣ 10*x := ⟨5, by ring⟩
  exact ⟨((((f i u).property.1.add (f j v).property.1).mul_left 5).of_dvd h2).trans hij,
    (((f i u).property.2.add (f j v).property.2).mul_left 5).trans hs⟩

end HSeven

namespace HSeven

lemma three_practical (a b e : ℕ) (ha : 2 ≤ a) : IsPractical (2^a*3^b*5^e) := by
  induction e with
  | zero => simpa using pracScale a b (by omega)
  | succ e ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    apply pracMul ih (by decide)
    have h4 : 4 ≤ 2^a := Nat.pow_le_pow_right (n := 2) (by decide) ha
    have hh : 4 ≤ 2^a*3^b*5^e := (h4.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
    have hs : 2^a*3^b*5^e ≤ ∑ d ∈ (2^a*3^b*5^e).divisors, d :=
      Finset.single_le_sum (f := fun d : ℕ => d) (fun d _ => Nat.zero_le d)
        (Nat.mem_divisors_self _ ih.1.ne')
    omega

lemma three_sigma_exact (a b e : ℕ) :
    8*(∑ d ∈ (2^a*3^b*5^e).divisors, d) =
      (2^(a+1)-1)*(3^(b+1)-1)*(5^(e+1)-1) := by
  have h23 : Nat.Coprime (2^a) (3^b) := ((by decide : Nat.Coprime 2 3).pow_left a).pow_right b
  have h235 : Nat.Coprime (2^a*3^b) (5^e) := Nat.Coprime.pow_right e
    (((by decide : Nat.Coprime 2 5).pow_left a).mul_left ((by decide : Nat.Coprime 3 5).pow_left b))
  have h2 : (∑ d ∈ (2^a).divisors, d) = 2^(a+1)-1 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    simpa using (geom_sum_mul_of_one_le (R := ℕ) (by decide : 1 ≤ 2) (a+1))
  have h3 : (∑ d ∈ (3^b).divisors, d)*2 = 3^(b+1)-1 := by
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
    exact geom_sum_mul_of_one_le (R := ℕ) (by decide : 1 ≤ 3) (b+1)
  have h5 : (∑ d ∈ (5^e).divisors, d)*4 = 5^(e+1)-1 := by
    rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)]
    exact geom_sum_mul_of_one_le (R := ℕ) (by decide : 1 ≤ 5) (e+1)
  rw [Nat.Coprime.sum_divisors_mul h235, Nat.Coprime.sum_divisors_mul h23, h2, ← h3, ← h5]
  ring

lemma three_sigma (a b e : ℕ) (ha : 7 ≤ a) :
    255*(3^(b+1)-1)*(5^(e+1)-1)*(2^a*3^b*5^e) ≤
      1024*(3^b*5^e)*(∑ d ∈ (2^a*3^b*5^e).divisors, d) := by
  have h128 : 128 ≤ 2^a := Nat.pow_le_pow_right (n := 2) (by decide) ha
  have h : 255*2^a ≤ 128*(2^(a+1)-1) := by rw [pow_succ]; omega
  calc
    _ = (255*2^a)*((3^(b+1)-1)*(5^(e+1)-1)*(3^b*5^e)) := by ring
    _ ≤ (128*(2^(a+1)-1))*((3^(b+1)-1)*(5^(e+1)-1)*(3^b*5^e)) := Nat.mul_le_mul_right _ h
    _ = 128*(3^b*5^e)*((2^(a+1)-1)*(3^(b+1)-1)*(5^(e+1)-1)) := by ring
    _ = _ := by rw [← three_sigma_exact]; ring

end HSeven

namespace HSeven

/-- The integer cell containing the scaled index. -/
def grid (X k : ℕ) := (10*k-3)/X

lemma grid_bounds {n X k : ℕ} (hX : 0 < X) (hn : n%3=1) (hk : ThreeGood n (16*X) k) :
    0 < k ∧ grid X k*X ≤ 10*k-3 ∧ 10*k-3 < (grid X k+1)*X := by
  have hk0 : 0 < k := by
    by_contra! h
    have h0 : polygonal k ≡ n [MOD 3] :=
      hk.2.of_dvd (dvd_mul_of_dvd_left (by decide : 3 ∣ 45) _)
    rw [show k = 0 by omega] at h0
    change 0 = n%3 at h0
    omega
  refine ⟨hk0, Nat.div_mul_le_self _ _, ?_⟩
  rw [mul_comm _ X]
  exact Nat.lt_mul_div_succ _ hX

lemma grid_lt {n X k : ℕ} (hk : ThreeGood n (16*X) k) : grid X k < 14400 := by
  have h := hk.1
  exact (Nat.div_lt_iff_lt_mul (show 0 < X by omega)).mpr (by omega)

lemma grid_pair_le {X k l : ℕ} (hX : 0 < X) (hk : 0 < k) (h : k ≤ l)
    (hkl : k ≡ l [MOD 10*(16*X)]) (hd : ¬ k ≡ l [MOD 3]) :
    grid X k ≡ grid X l [MOD 1600] ∧ ¬ grid X k ≡ grid X l [MOD 4800] := by
  obtain ⟨d, he⟩ := (Nat.modEq_iff_dvd' h).mp hkl
  have hc : l = k + 10*(16*X)*d := by omega
  have hg : grid X l = grid X k + 1600*d := by
    have he' : 10*l-3 = (10*k-3) + (1600*d)*X := by
      rw [hc, mul_add, add_comm (10*k), Nat.add_sub_assoc (by omega : 3 ≤ 10*k)]; ring
    unfold grid
    rw [he', Nat.add_mul_div_right _ _ hX]
  have hd' : ¬ 3 ∣ d := by
    intro h3
    apply hd
    rw [Nat.modEq_iff_dvd' h, he]
    exact dvd_mul_of_dvd_right h3 _
  rw [hg]
  constructor
  · rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  · rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    omega

lemma grid_pair {X k l : ℕ} (hX : 0 < X) (hk : 0 < k) (hl : 0 < l)
    (hkl : k ≡ l [MOD 10*(16*X)]) (hd : ¬ k ≡ l [MOD 3]) :
    grid X k ≡ grid X l [MOD 1600] ∧ ¬ grid X k ≡ grid X l [MOD 4800] := by
  rcases le_total k l with h | h
  · exact grid_pair_le hX hk h hkl hd
  · obtain ⟨hp,hp'⟩ := grid_pair_le hX hl h hkl.symm (fun e => hd e.symm)
    exact ⟨hp.symm, fun e => hp' e.symm⟩

lemma grid_reflect {n X k r : ℕ} (hx : 2 ∣ X) (hn : n%3=1)
    (hk : ThreeGood n (16*X) k) (hr : ThreeGood n (16*X) r)
    (hkr : 5*(k+r) ≡ 3 [MOD 18*(16*X)]) :
    576 ∣ grid X k + grid X r + 1 ∧ ¬ 2880 ∣ grid X k + grid X r + 1 := by
  have hX : 0 < X := by have := hk.1; omega
  have strict (j : ℕ) (hj : ThreeGood n (16*X) j) :
      0 < j ∧ grid X j*X < 10*j-3 ∧ 10*j-3 < (grid X j+1)*X := by
    obtain ⟨hj0,hlo,hhi⟩ := grid_bounds hX hn hj
    have heven : 2 ∣ grid X j*X := dvd_mul_of_dvd_right hx _
    exact ⟨hj0,by omega,hhi⟩
  obtain ⟨hk0,hklo,hkhi⟩ := strict k hk
  obtain ⟨hr0,hrlo,hrhi⟩ := strict r hr
  obtain ⟨d, he⟩ := (Nat.modEq_iff_dvd' (show 3 ≤ 5*(k+r) by omega)).mp hkr.symm
  have hd : ¬ 5 ∣ d := by
    intro h5
    have : 5 ∣ 18*(16*X)*d := dvd_mul_of_dvd_right h5 _
    omega
  have e : (10*k-3)+(10*r-3) = (576*d)*X := by
    calc
      _ = 2*(18*(16*X)*d) := by omega
      _ = _ := by ring
  have hlow : grid X k + grid X r < 576*d := by
    apply Nat.lt_of_mul_lt_mul_right (a := X)
    rw [add_mul, ← e]
    exact Nat.add_lt_add hklo hrlo
  have hhigh : 576*d < (grid X k+1)+(grid X r+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := X)
    rw [add_mul, ← e]
    exact Nat.add_lt_add hkhi hrhi
  have hsum : grid X k + grid X r + 1 = 576*d := by omega
  rw [hsum]
  exact ⟨dvd_mul_right _ _, by omega⟩

theorem grid_four (n X k l r s : ℕ) (hx : 2 ∣ X) (hn : n%3=1)
    (hk : ThreeGood n (16*X) k) (hl : ThreeGood n (16*X) l)
    (hr : ThreeGood n (16*X) r) (hs : ThreeGood n (16*X) s)
    (hkl : k ≡ l [MOD 10*(16*X)]) (hkl3 : ¬ k ≡ l [MOD 3])
    (hrs : r ≡ s [MOD 10*(16*X)]) (hrs3 : ¬ r ≡ s [MOD 3])
    (hkr : 5*(k+r) ≡ 3 [MOD 18*(16*X)]) :
    let t := grid X k
    let u := grid X l
    let v := grid X r
    let w := grid X s
    t < 14400 ∧ u < 14400 ∧ v < 14400 ∧ w < 14400 ∧
      t ≡ u [MOD 1600] ∧ ¬ t ≡ u [MOD 4800] ∧
      v ≡ w [MOD 1600] ∧ ¬ v ≡ w [MOD 4800] ∧
      576 ∣ t+v+1 ∧ ¬ 2880 ∣ t+v+1 := by
  have hX : 0 < X := by have := hk.1; omega
  have hp {j : ℕ} (h : ThreeGood n (16*X) j) := (grid_bounds hX hn h).1
  obtain ⟨p,q⟩ := grid_pair hX (hp hk) (hp hl) hkl hkl3
  obtain ⟨p',q'⟩ := grid_pair hX (hp hr) (hp hs) hrs hrs3
  exact ⟨grid_lt hk,grid_lt hl,grid_lt hr,grid_lt hs,p,q,p',q',grid_reflect hx hn hk hr hkr⟩

end HSeven

namespace FourCert

/- Each row stores (b,e,d,lo). Gate checks the bounds and the quadratic inequality
at lo, hence it suffices to use any point of the interval [lo,10*j). Intersecting
integer bit masks then checks every possible choice of the four grid points. -/
def V (b e d : ℕ) : ℕ := 5*2^(5-d)*3^b*5^e
def N (b e : ℕ) : ℕ := 255*(3^(b+1)-1)*(5^(e+1)-1)
def D (b e : ℕ) : ℕ := 1024*3^b*5^e
def Winner (j x : ℕ) : Prop :=
  ∃ b ≤ 2, ∃ e ≤ 1, ∃ d ≤ 5, ∃ z : ℕ,
    z ≡ x [MOD 2*V b e d] ∧ z < 10*j ∧
    5*D b e*(10*(j+1))^2 ≤ 5*D b e*z^2 + 2*N b e*V b e d^2

structure Row where
  b : ℕ
  e : ℕ
  d : ℕ
  lo : ℕ

def Gate (j : ℕ) (w : Row) : Prop :=
  w.b ≤ 2 ∧ w.e ≤ 1 ∧ w.d ≤ 5 ∧ 10*j ≤ 14400 ∧ 2*V w.b w.e w.d ∣ 14400 ∧
  5*D w.b w.e*(10*(j+1))^2 ≤ 5*D w.b w.e*w.lo^2 + 2*N w.b w.e*V w.b w.e w.d^2
instance (j : ℕ) (w : Row) : Decidable (Gate j w) := by unfold Gate; infer_instance

def ones (k : ℕ) := ((1 : ℕ) <<< k) - 1

/-- Copy a bit pattern into 2^k successive periods. -/
def expand (m a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => let y := expand m a k
             y ||| (y <<< (m * 2^k))

def turn (rev : Bool) (x : ℕ) := if rev then 14399-x else x

/-- Bits at positions 14400+x are shifted down to x. The reversed mask uses
the reflected interval, avoiding any per-bit reversal calculation. -/
def segment (rev : Bool) (j : ℕ) (w : Row) :=
  if Gate j w then
    let pos := if rev then 14400 - 10*j else w.lo
    let m := 2 * V w.b w.e w.d
    (expand m ((ones (10*j - w.lo)) <<< pos) 7) >>> 14400
  else 0

def hits (rev : Bool) (j : ℕ) : List Row → ℕ
  | [] => 0
  | w :: ws => segment rev j w ||| hits rev j ws

def miss (rev : Bool) (j : ℕ) (ws : List Row) :=
  (ones 14400 ^^^ hits rev j ws) &&& ones 14400

def spread (a step : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => (a <<< (step*i)) ||| (a >>> (step*i)) ||| spread a step is

/-- The allowed separations are i times the step with i not divisible by p.
The limits come from 14400 = 1600·3² = 576·5². -/
def jumps (p : ℕ) := (List.range (p*p)).filter (fun i => i % p != 0)
def twins (a : ℕ) := a &&& spread a 1600 (jumps 3)
def conflicts (j : ℕ) (ws : List Row) : ℕ :=
  twins (miss false j ws) &&& spread (twins (miss true j ws)) 576 (jumps 5)

lemma ones_spec (k i : ℕ) : (ones k).testBit i = true ↔ i < k := by
  simp only [ones, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

lemma expand_spec {m a k i : ℕ} (h : (expand m a k).testBit i = true) :
    ∃ z, a.testBit z = true ∧ z ≡ i [MOD m] := by
  induction k generalizing i with
  | zero => exact ⟨i, h, Nat.ModEq.refl i⟩
  | succ k ih =>
    simp only [expand, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle, h⟩
    · exact ih h
    obtain ⟨z, hz, he⟩ := ih h
    refine ⟨z, hz, he.trans ?_⟩
    apply (Nat.modEq_iff_dvd' (Nat.sub_le i (m * 2^k))).mpr
    rw [Nat.sub_sub_self hle]
    exact dvd_mul_right _ _

lemma segment_spec {rev : Bool} {j x : ℕ} {w : Row} (hx : x < 14400)
    (h : (segment rev j w).testBit x = true) : Winner j (turn rev x) := by
  unfold segment at h
  split at h
  next hg =>
    obtain ⟨hb, he, hd, htop, hdiv, hnum⟩ := hg
    simp only [Nat.testBit_shiftRight] at h
    obtain ⟨y, hy, hym⟩ := expand_spec h
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ones_spec] at hy
    have hv : y ≡ x [MOD 2 * V w.b w.e w.d] := by
      have hdx := (Nat.modEq_zero_iff_dvd.mpr hdiv).add_right x
      rw [Nat.zero_add] at hdx
      exact hym.trans hdx
    have hbounds : w.lo ≤ turn rev y ∧ turn rev y < 10*j ∧ y < 14400 := by
      cases rev <;> simp only [turn, Bool.false_eq_true, if_true, if_false] at hy ⊢ <;> omega
    obtain ⟨hlo, hhi, hy'⟩ := hbounds
    refine ⟨w.b, hb, w.e, he, w.d, hd, turn rev y, ?_, hhi, ?_⟩
    · cases rev
      · exact hv
      · exact Nat.ModEq.sub_left (show y ≤ 14399 by omega) (show x ≤ 14399 by omega) hv
    · exact hnum.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo 2)) _)
  next => simp at h

lemma hit_spec {rev : Bool} {j x : ℕ} {ws : List Row} (hx : x < 14400)
    (h : (hits rev j ws).testBit x = true) : Winner j (turn rev x) := by
  induction ws with
  | nil => simp [hits] at h
  | cons w ws ih =>
    rw [hits, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (segment_spec hx) ih

lemma missed {rev : Bool} {j x : ℕ} (ws : List Row) (hx : x < 14400)
    (h : ¬ Winner j (turn rev x)) : (miss rev j ws).testBit x = true := by
  have hf : (hits rev j ws).testBit x = false := by
    cases he : (hits rev j ws).testBit x with
    | false => rfl
    | true => exact (h (hit_spec hx he)).elim
  rw [miss, Nat.testBit_and, Nat.testBit_xor, (ones_spec _ _).mpr hx, hf]
  rfl

lemma spread_spec {a step i x y : ℕ} {is : List ℕ} (hi : i ∈ is)
    (he : x = y + step * i ∨ y = x + step * i)
    (hy : a.testBit y = true) : (spread a step is).testBit x = true := by
  induction is with
  | nil => simp at hi
  | cons u us ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hi with rfl | hi
    · left
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases he with he | he
      · left
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, by rwa [he, Nat.add_sub_cancel]⟩
      · right
        rw [Nat.testBit_shiftRight, Nat.add_comm, ← he]
        exact hy
    · exact Or.inr (ih hi)

lemma near_spec {a step p x y : ℕ}
    (hx : x < step * (p*p)) (hy : y < step * (p*p))
    (h1 : x ≡ y [MOD step]) (h2 : ¬ x ≡ y [MOD step*p])
    (h : a.testBit y = true) : (spread a step (jumps p)).testBit x = true := by
  have hw {u v : ℕ} (hu : u < step * (p*p)) (hvu : v ≤ u)
      (he : v ≡ u [MOD step]) (hne : ¬ v ≡ u [MOD step*p]) :
      ∃ i ∈ jumps p, u = v + step * i := by
    obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hvu).mp he
    have hi' : i < p*p := Nat.lt_of_mul_lt_mul_left (hi ▸ (Nat.sub_le u v).trans_lt hu)
    have hmod : i % p ≠ 0 := by
      intro hz
      apply hne
      rw [Nat.modEq_iff_dvd' hvu, hi]
      exact Nat.mul_dvd_mul_left step (Nat.dvd_of_mod_eq_zero hz)
    exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi', by simpa using hmod⟩, by omega⟩
  rcases le_total x y with hxy | hyx
  · obtain ⟨i, hi, he⟩ := hw hy hxy h1 h2
    exact spread_spec hi (Or.inr he) h
  · obtain ⟨i, hi, he⟩ := hw hx hyx h1.symm (fun h' => h2 h'.symm)
    exact spread_spec hi (Or.inl he) h

lemma twins_spec {a x y : ℕ} (hx : x < 14400) (hy : y < 14400)
    (h1 : x ≡ y [MOD 1600]) (h2 : ¬ x ≡ y [MOD 4800])
    (h : a.testBit x = true) (h' : a.testBit y = true) :
    (twins a).testBit x = true := by
  rw [twins, Nat.testBit_and, Bool.and_eq_true]
  exact ⟨h, near_spec hx hy h1 h2 h'⟩

/-- Trial intervals. Invalid rows are ignored by Gate. Completeness of the
coverage is checked separately in verified. -/
private def windows : ℕ → List Row
  | 24 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,37⟩, ⟨1,1,2,0⟩, ⟨1,1,3,0⟩, ⟨2,0,2,0⟩, ⟨2,0,3,159⟩, ⟨2,1,4,0⟩, ⟨2,1,5,0⟩]
  | 25 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,80⟩, ⟨1,1,2,0⟩, ⟨1,1,3,0⟩, ⟨2,0,2,0⟩, ⟨2,0,3,175⟩, ⟨2,1,4,0⟩, ⟨2,1,5,0⟩]
  | 26 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,109⟩, ⟨1,1,2,0⟩, ⟨1,1,3,0⟩, ⟨2,0,2,0⟩, ⟨2,0,3,189⟩, ⟨2,1,4,0⟩, ⟨2,1,5,55⟩]
  | 27 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,132⟩, ⟨1,1,2,0⟩, ⟨1,1,3,0⟩, ⟨2,0,2,0⟩, ⟨2,0,3,203⟩, ⟨2,1,4,0⟩, ⟨2,1,5,93⟩]
  | 28 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,152⟩, ⟨1,1,2,0⟩, ⟨1,1,3,0⟩, ⟨2,0,2,0⟩, ⟨2,0,3,217⟩, ⟨2,1,4,0⟩, ⟨2,1,5,120⟩]
  | 29 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,170⟩, ⟨1,1,2,0⟩, ⟨1,1,3,0⟩, ⟨2,0,2,0⟩, ⟨2,0,3,230⟩, ⟨2,1,4,0⟩, ⟨2,1,5,142⟩]
  | 30 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,187⟩, ⟨1,1,2,0⟩, ⟨1,1,3,0⟩, ⟨2,0,2,0⟩, ⟨2,0,3,243⟩, ⟨2,1,4,0⟩, ⟨2,1,5,162⟩]
  | 31 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,203⟩, ⟨1,1,2,0⟩, ⟨1,1,3,0⟩, ⟨2,0,2,0⟩, ⟨2,0,3,256⟩, ⟨2,1,4,0⟩, ⟨2,1,5,181⟩]
  | 32 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,219⟩, ⟨1,1,2,0⟩, ⟨1,1,3,0⟩, ⟨2,0,2,0⟩, ⟨2,0,3,268⟩, ⟨2,1,4,0⟩, ⟨2,1,5,198⟩]
  | 33 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,234⟩, ⟨1,1,2,0⟩, ⟨1,1,3,30⟩, ⟨2,0,2,0⟩, ⟨2,0,3,280⟩, ⟨2,1,4,0⟩, ⟨2,1,5,214⟩]
  | 34 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,248⟩, ⟨1,1,2,0⟩, ⟨1,1,3,89⟩, ⟨2,0,2,0⟩, ⟨2,0,3,292⟩, ⟨2,1,4,0⟩, ⟨2,1,5,230⟩]
  | 35 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,262⟩, ⟨1,1,2,0⟩, ⟨1,1,3,122⟩, ⟨2,0,2,0⟩, ⟨2,0,3,304⟩, ⟨2,1,4,0⟩, ⟨2,1,5,245⟩]
  | 36 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,276⟩, ⟨1,1,2,0⟩, ⟨1,1,3,149⟩, ⟨2,0,2,0⟩, ⟨2,0,3,316⟩, ⟨2,1,4,0⟩, ⟨2,1,5,259⟩]
  | 37 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,289⟩, ⟨1,1,2,0⟩, ⟨1,1,3,173⟩, ⟨2,0,2,0⟩, ⟨2,0,3,328⟩, ⟨2,1,4,0⟩, ⟨2,1,5,273⟩]
  | 38 => [⟨0,1,1,0⟩, ⟨1,0,0,0⟩, ⟨1,0,1,302⟩, ⟨1,1,2,0⟩, ⟨1,1,3,194⟩, ⟨2,0,2,55⟩, ⟨2,0,3,339⟩, ⟨2,1,4,0⟩, ⟨2,1,5,287⟩]
  | 39 => [⟨0,1,1,84⟩, ⟨1,0,0,0⟩, ⟨1,0,1,315⟩, ⟨1,1,2,0⟩, ⟨1,1,3,213⟩, ⟨2,0,2,105⟩, ⟨2,0,3,351⟩, ⟨2,1,4,0⟩, ⟨2,1,5,301⟩]
  | 40 => [⟨0,1,1,123⟩, ⟨1,0,0,0⟩, ⟨1,0,1,327⟩, ⟨1,1,2,0⟩, ⟨1,1,3,231⟩, ⟨2,0,2,138⟩, ⟨2,0,3,362⟩, ⟨2,1,4,0⟩, ⟨2,1,5,314⟩]
  | 41 => [⟨0,1,1,153⟩, ⟨1,0,0,0⟩, ⟨1,0,1,340⟩, ⟨1,1,2,0⟩, ⟨1,1,3,249⟩, ⟨2,0,2,165⟩, ⟨2,0,3,373⟩, ⟨2,1,4,0⟩, ⟨2,1,5,327⟩]
  | 42 => [⟨0,1,1,179⟩, ⟨1,0,0,0⟩, ⟨1,0,1,352⟩, ⟨1,1,2,0⟩, ⟨1,1,3,265⟩, ⟨2,0,2,190⟩, ⟨2,0,3,385⟩, ⟨2,1,4,0⟩, ⟨2,1,5,340⟩]
  | 43 => [⟨0,1,1,202⟩, ⟨1,0,0,0⟩, ⟨1,0,1,364⟩, ⟨1,1,2,0⟩, ⟨1,1,3,281⟩, ⟨2,0,2,211⟩, ⟨2,0,3,396⟩, ⟨2,1,4,0⟩, ⟨2,1,5,352⟩]
  | 44 => [⟨0,1,1,223⟩, ⟨1,0,0,0⟩, ⟨1,0,1,376⟩, ⟨1,1,2,0⟩, ⟨1,1,3,297⟩, ⟨2,0,2,231⟩, ⟨2,0,3,407⟩, ⟨2,1,4,0⟩, ⟨2,1,5,365⟩]
  | 45 => [⟨0,1,1,243⟩, ⟨1,0,0,0⟩, ⟨1,0,1,388⟩, ⟨1,1,2,0⟩, ⟨1,1,3,312⟩, ⟨2,0,2,250⟩, ⟨2,0,3,418⟩, ⟨2,1,4,0⟩, ⟨2,1,5,377⟩]
  | 46 => [⟨0,1,1,261⟩, ⟨1,0,0,0⟩, ⟨1,0,1,400⟩, ⟨1,1,2,0⟩, ⟨1,1,3,326⟩, ⟨2,0,2,268⟩, ⟨2,0,3,429⟩, ⟨2,1,4,0⟩, ⟨2,1,5,389⟩]
  | 47 => [⟨0,1,1,279⟩, ⟨1,0,0,0⟩, ⟨1,0,1,412⟩, ⟨1,1,2,0⟩, ⟨1,1,3,341⟩, ⟨2,0,2,285⟩, ⟨2,0,3,440⟩, ⟨2,1,4,0⟩, ⟨2,1,5,401⟩]
  | _ => []

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem verified : ∀ u : Fin 24, conflicts (24+u.val) (windows (24+u.val)) = 0 := by
  decide +kernel

/-- The two distinct lifts in each of the two reflected families cannot all miss. -/
theorem four_roots {j t l r s : ℕ} (hj : 24 ≤ j) (hj' : j < 48)
    (ht : t < 14400) (hl : l < 14400) (hr : r < 14400) (hs : s < 14400)
    (htl : t ≡ l [MOD 1600]) (hntl : ¬ t ≡ l [MOD 4800])
    (hrs : r ≡ s [MOD 1600]) (hnrs : ¬ r ≡ s [MOD 4800])
    (htt : 576 ∣ t+r+1) (hntt : ¬ 2880 ∣ t+r+1) :
    ∃ x : ℕ, (x=t ∨ x=l ∨ x=r ∨ x=s) ∧
      ∃ b ≤ 2, ∃ e ≤ 1, ∃ d ≤ 5, ∃ z : ℕ,
        z ≡ x [MOD 2 * V b e d] ∧ z < 10*j ∧
        5 * D b e * (10*(j+1))^2 ≤ 5 * D b e * z^2 + 2 * N b e * V b e d^2 := by
  by_contra bad
  have none (x : ℕ) (h : x=t ∨ x=l ∨ x=r ∨ x=s) : ¬ Winner j x := fun hw => bad ⟨x,h,hw⟩
  let ws := windows j
  have cert : conflicts j ws = 0 := by
    have h := verified ⟨j-24, by omega⟩
    change conflicts (24+(j-24)) (windows (24+(j-24))) = 0 at h
    rwa [show 24+(j-24) = j by omega] at h
  have a := twins_spec ht hl htl hntl
    (missed (j := j) (rev := false) ws ht (none t (Or.inl rfl)))
    (missed (j := j) (rev := false) ws hl (none l (Or.inr (Or.inl rfl))))
  have rr : 14399-r < 14400 := by omega
  have ss : 14399-s < 14400 := by omega
  have e1 : 14399-r ≡ 14399-s [MOD 1600] := Nat.ModEq.sub_left (by omega) (by omega) hrs
  have e2 : ¬ 14399-r ≡ 14399-s [MOD 4800] := by
    intro eq
    have h := Nat.ModEq.sub_left (Nat.sub_le 14399 r) (Nat.sub_le 14399 s) eq
    rw [Nat.sub_sub_self (by omega : r ≤ 14399), Nat.sub_sub_self (by omega : s ≤ 14399)] at h
    exact hnrs h
  have b := twins_spec rr ss e1 e2
    (missed (j := j) (rev := true) ws rr (by
      change ¬ Winner j (14399-(14399-r))
      rw [Nat.sub_sub_self (by omega : r ≤ 14399)]
      exact none r (Or.inr (Or.inr (Or.inl rfl)))))
    (missed (j := j) (rev := true) ws ss (by
      change ¬ Winner j (14399-(14399-s))
      rw [Nat.sub_sub_self (by omega : s ≤ 14399)]
      exact none s (Or.inr (Or.inr (Or.inr rfl)))))
  have e3 : t ≡ 14399-r [MOD 576] := by unfold Nat.ModEq; omega
  have e4 : ¬ t ≡ 14399-r [MOD 2880] := by unfold Nat.ModEq; omega
  have boom : (conflicts j ws).testBit t = true := by
    rw [conflicts, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨a, near_spec ht rr e3 e4 b⟩
  rw [cert, Nat.zero_testBit] at boom
  contradiction

end FourCert

namespace HSeven

lemma poly_double (k : ℕ) : 2 * polygonal k + 3*k = 5*k*k := by
  have h : 2 ∣ k*(5*k-3) := by
    rcases Nat.even_or_odd k with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  unfold polygonal
  rw [Nat.mul_div_cancel' h]
  by_cases h0 : k = 0
  · simp [h0]
  · nlinarith only [congrArg (fun u => k*u) (Nat.sub_add_cancel (by omega : 3 ≤ 5*k))]

lemma poly_square {k : ℕ} (hk : 0 < k) : 40*polygonal k + 9 = (10*k-3)^2 := by
  have e := Nat.sub_add_cancel (by omega : 3 ≤ 10*k)
  nlinarith only [poly_double k, congrArg (fun z : ℕ => z^2) e, e]

lemma poly_period {k l m : ℕ} (h : k ≡ l [MOD 2*m]) :
    polygonal k ≡ polygonal l [MOD m] := by
  apply Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
  apply (h.mul_left 3).add_right_cancel
  rw [poly_double,poly_double]
  exact (h.mul_left 5).mul h

lemma shift_index {k v V X t z : ℕ} (hk : 0 < k) (hx : 0 < X)
    (hv : V*X = 10*v) (ht : t = (10*k-3)/X) (hz : z ≡ t [MOD 2*V]) :
    ∃ l : ℕ, 0 < l ∧ l ≡ k [MOD 2*v] ∧ z*X ≤ 10*l-3 ∧ 10*l-3 < (z+1)*X := by
  let u := (10*k-3)%X
  have hu : u < X := Nat.mod_lt _ hx
  have he : t*X + u + 3 = 10*k := by
    rw [ht, Nat.mul_comm _ X]
    unfold u
    rw [Nat.div_add_mod]
    omega
  have hm : z*X+u+3 ≡ 10*k [MOD 10*(2*v)] := by
    have hc := ((hz.mul_right' X).add_right u).add_right 3
    rw [he, mul_assoc 2 V X, hv, show 2*(10*v) = 10*(2*v) by ring] at hc
    exact hc
  have hd : 10 ∣ z*X+u+3 :=
    (hm.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  obtain ⟨l,hl⟩ := hd
  rw [hl] at hm
  refine ⟨l, by omega, Nat.ModEq.mul_left_cancel' (by decide : 10 ≠ 0) hm, by omega, ?_⟩
  rw [Nat.add_mul,Nat.one_mul]
  omega

lemma hit_bound {n l v V X z j D N s : ℕ} (hl : 0 < l) (hD : 0 < D)
    (hv : V*X = 10*v) (hs : N*v ≤ D*s)
    (hlow : (10*j*X)^2 ≤ 40*n+9) (hhigh : 40*n+9 ≤ (10*(j+1)*X)^2)
    (hz : z < 10*j) (hl1 : z*X ≤ 10*l-3) (hl2 : 10*l-3 < (z+1)*X)
    (hit : 5*D*(10*(j+1))^2 ≤ 5*D*z^2+2*N*V^2) :
    polygonal l < n ∧ n ≤ polygonal l + v*s := by
  have ep := poly_square hl
  have hsmall := Nat.pow_lt_pow_left (hl2.trans_le (Nat.mul_le_mul_right X hz)) (by decide : 2 ≠ 0)
  refine ⟨by omega, ?_⟩
  have htop : 5*D*(40*n+9) ≤ 5*D*(40*polygonal l+9) + 200*D*v*s := by
    calc
      _ ≤ 5*D*(10*(j+1)*X)^2 := Nat.mul_le_mul_left _ hhigh
      _ = 5*D*(10*(j+1))^2 * X^2 := by ring
      _ ≤ (5*D*z^2+2*N*V^2)* X^2 := Nat.mul_le_mul_right _ hit
      _ = 5*D*(z*X)^2 + 2*N*(V*X)^2 := by ring
      _ ≤ 5*D*(10*l-3)^2 + 2*N*(10*v)^2 := by
        rw [hv]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl1 2)) _
      _ = 5*D*(40*polygonal l+9) + 200*v*(N*v) := by rw [ep]; ring
      _ ≤ _ := by
        rw [show 200*D*v*s = 200*v*(D*s) by ring]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _
  apply Nat.le_of_mul_le_mul_left _ hD
  nlinarith only [htop]

lemma square_band (n : ℕ) (hn : 10^8 ≤ n) :
    ∃ a j : ℕ, 8 ≤ a ∧ 24 ≤ j ∧ j < 48 ∧
    (10*j*2^a)^2 ≤ 40*n+9 ∧ 40*n+9 ≤ (10*(j+1)*2^a)^2 := by
  let w := Nat.sqrt (40*n+9)
  have hw : 240*2^8 ≤ w := Nat.le_sqrt.mpr (by omega)
  let a := Nat.log 2 (w/240)
  have ha : 8 ≤ a := Nat.le_log_of_pow_le (by decide) ((Nat.le_div_iff_mul_le
    (by decide : 0 < 240)).mpr (by omega))
  have hlo : 240*2^a ≤ w := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 240)).mp
      (Nat.pow_log_le_self 2 (by omega : w/240 ≠ 0))
  have hhi : w < 480*2^a := by
    have h : w/240 < 2^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [pow_succ] at h
    omega
  let u := 10*2^a
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨a,w/u, ha, (Nat.le_div_iff_mul_le hu).mpr ?_,
    (Nat.div_lt_iff_lt_mul hu).mpr ?_, ?_, ?_⟩
  · dsimp [u]; omega
  · dsimp [u]; omega
  · rw [pow_two]
    apply Nat.le_sqrt.mp
    rw [mul_comm 10 _, mul_assoc]; exact Nat.div_mul_le_self _ _
  · have h : w < (w/u+1)*u := (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
    rw [mul_comm 10 _, mul_assoc, pow_two]
    exact le_of_lt (Nat.sqrt_lt.mp h)

end HSeven

namespace HSeven
open FourCert

lemma grid_hit {n a k j b e d z : ℕ}
    (ha : 8 ≤ a) (hn : n%3 = 1)
    (hlo : (10*j*2^a)^2 ≤ 40*n+9) (hhi : 40*n+9 ≤ (10*(j+1)*2^a)^2)
    (hk : ThreeGood n (16*2^a) k) (hb : b ≤ 2) (he : e ≤ 1) (hd : d ≤ 5)
    (hc : z ≡ grid (2^a) k [MOD 2*V b e d]) (hz : z < 10*j)
    (hh : 5*D b e*(10*(j+1))^2 ≤ 5*D b e*z^2 + 2*N b e*V b e d^2) :
    IsRepresentable n := by
  let u := a+4-d
  let v := 2^u*3^b*5^e
  have hu : 7 ≤ u := by dsimp [u]; omega
  have hv : V b e d * 2^a = 10*v := by
    have eq : 2^(5-d)*2^a = 2*2^u := by
      rw [← pow_add, ← pow_succ', show 5-d+a = u+1 by dsimp [u]; omega]
    unfold V
    dsimp [v]
    nlinarith only [congrArg (fun z => 5*3^b*5^e*z) eq]
  have hdv : v ∣ 45*(16*2^a) := by
    have h1 : 2^u ∣ 2^(a+4) := pow_dvd_pow 2 (by dsimp [u]; omega)
    have h2 : 3^b ∣ 3^2 := pow_dvd_pow 3 hb
    have h3 : 5^e ∣ 5^1 := pow_dvd_pow 5 he
    rw [show 45*(16*2^a) = 2^(a+4)*3^2*5^1 by rw [pow_add]; ring]
    exact mul_dvd_mul (mul_dvd_mul h1 h2) h3
  have hx : 0 < (2:ℕ)^a := by positivity
  obtain ⟨hk0, _, _⟩ := grid_bounds hx hn hk
  obtain ⟨l, hl, hlk, hzl, hzu⟩ := shift_index hk0 hx hv (by rfl) hc
  have hs : N b e * v ≤ D b e * (∑ u ∈ v.divisors, u) := by
    unfold D N
    rw [mul_assoc 1024]
    exact three_sigma u b e hu
  obtain ⟨hpl, hcap⟩ := hit_bound hl (by unfold D; positivity) hv hs hlo hhi hz hzl hzu hh
  have hp : polygonal l ≡ n [MOD v] := (poly_period hlk).trans (hk.2.of_dvd hdv)
  obtain ⟨c, ec⟩ := (Nat.modEq_iff_dvd' hpl.le).mp hp
  have hc0 : 0 < c := by
    by_contra! h
    rw [show c=0 by omega, mul_zero] at ec
    omega
  have hprac : IsPractical v := three_practical u b e (by omega)
  have hmul : v*c ≤ v*(∑ u ∈ v.divisors, u) := by rw [← ec]; omega
  have hcub := Nat.le_of_mul_le_mul_left hmul hprac.1
  exact ⟨v*c,l,pracMul hprac hc0 (hcub.trans (Nat.le_succ _)),by omega⟩

end HSeven

namespace HSeven

/-- All large inputs with two distinct roots modulo three. -/
theorem class_three (n : ℕ) (hn : 10^8 ≤ n) (h3 : n%3 = 1) : IsRepresentable n := by
  obtain ⟨a,j,ha,hj,hj',hlo,hhi⟩ := square_band n hn
  have hx : 2 ∣ 2^a := dvd_pow_self _ (by omega)
  have hroots := three_roots n (a+4) h3
  rw [show 2^(a+4) = 16*2^a by rw [pow_add]; ring] at hroots
  obtain ⟨k,l,r,s,hk,hl,hr,hs,hkl,hkl3,hrs,hrs3,hkr⟩ := hroots
  obtain ⟨ht,hu,hv,hw,htu,htu',hvw,hvw',htr,htr'⟩ :=
    grid_four n (2^a) k l r s hx h3 hk hl hr hs hkl hkl3 hrs hrs3 hkr
  obtain ⟨x, hx', b,hb,e,he,d,hd,z,hc,hz,hh⟩ :=
    FourCert.four_roots hj hj' ht hu hv hw htu htu' hvw hvw' htr htr'
  rcases hx' with rfl | rfl | rfl | rfl
  · exact grid_hit ha h3 hlo hhi hk hb he hd hc hz hh
  · exact grid_hit ha h3 hlo hhi hl hb he hd hc hz hh
  · exact grid_hit ha h3 hlo hhi hr hb he hd hc hz hh
  · exact grid_hit ha h3 hlo hhi hs hb he hd hc hz hh

end HSeven

theorem OMA.solution : OMA.R_oeis_a373444_R1_H2_R1_H2_R1.H1 := by
  intro n hn _ _ h3 _ _
  exact HSeven.class_three n hn h3

