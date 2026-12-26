import OMAReductions.R_mo_191889_R1_H3_R1_H2_R4
import Mathlib.NumberTheory.LucasPrimality

/-! For each possible large product of three small primes we certify the fourth roots of minus one modulo its cube. Euclidean reduction bounds the positive primitive vectors, and a prime of exact exponent one rules out each remaining sum. The lattice method follows Elkies and Goel, ANTS XV. Credit: @Oceanswave. -/

namespace PowerfulLattice

/-- Two primitive positive points in the same slope class agree when the
determinant modulus exceeds the square of the search height. -/
theorem unique_short {M t h x y u v : ℕ} (large : h*h < M)
    (xy : x ≤ h ∧ y ≤ h) (uv : u ≤ h ∧ v ≤ h) (hy : 0<y) (hv : 0<v)
    (p : x.Coprime y) (q : u.Coprime v)
    (c : x ≡ t*y [MOD M]) (d : u ≡ t*v [MOD M]) : x=u ∧ y=v := by
  have congr : x*v ≡ u*y [MOD M] := by
    calc
      x*v ≡ (t*y)*v [MOD M] := c.mul_right v
      _ = (t*v)*y := by ring
      _ ≡ u*y [MOD M] := d.symm.mul_right y
  have cross : x*v=u*y := by
    change (x*v)%M=(u*y)%M at congr
    rwa [Nat.mod_eq_of_lt ((Nat.mul_le_mul xy.1 uv.2).trans_lt large),
      Nat.mod_eq_of_lt ((Nat.mul_le_mul uv.1 xy.2).trans_lt large)] at congr
  have a : y ∣ v := p.symm.dvd_mul_left.mp (cross ▸ dvd_mul_left y u)
  have b : v ∣ y := q.symm.dvd_mul_left.mp (cross.symm ▸ dvd_mul_left v x)
  have yy := Nat.dvd_antisymm a b
  subst v
  exact ⟨Nat.eq_of_mul_eq_mul_right hy cross,rfl⟩


/-- In a primitive solution, the denominator is invertible and determines a
fourth root of minus one modulo the cube of the squarefree part. -/
theorem fourth_root_slope {M x y : ℕ} (pos : 0<M) (cop : x.Coprime y)
    (div : M ∣ x^4+y^4) : ∃ t : ℕ, t<M ∧ M ∣ t^4+1 ∧ x ≡ t*y [MOD M] := by
  have invert : y.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p prime py pm
    have ys : p ∣ y^4 := dvd_pow py (by decide)
    have xs : p ∣ x^4 := (Nat.dvd_add_iff_left ys).mpr (pm.trans div)
    exact (Nat.not_coprime_of_dvd_of_dvd prime.one_lt (prime.dvd_of_dvd_pow xs) py) cop
  letI : NeZero M := ⟨pos.ne'⟩
  let w : ZMod M := (x:ZMod M)*(y:ZMod M)⁻¹
  have inv := ZMod.coe_mul_inv_eq_one y invert
  have line : w*(y:ZMod M)=x := by
    dsimp [w];rw [mul_assoc,mul_comm _ (y:ZMod M),inv,mul_one]
  have base : (x:ZMod M)^4+(y:ZMod M)^4=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr div
  have root : w^4+1=0 := calc
    _ = ((x:ZMod M)^4+(y:ZMod M)^4)*((y:ZMod M)⁻¹)^4 := by
      dsimp [w]
      rw [mul_pow,add_mul,← mul_pow (y:ZMod M) ((y:ZMod M)⁻¹),inv,one_pow]
    _ = _ := by rw [base,zero_mul]
  refine ⟨w.val,w.val_lt,(ZMod.natCast_eq_zero_iff _ _).mp ?_,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,ZMod.natCast_zmod_val] using root
  · simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using line.symm


/-- A pair of extended Euclidean remainders with determinant equal to
the modulus generates all vectors in the congruence class. -/
theorem basis_covers {M t a b u v x y i j k : ℤ} (nz : M≠0)
    (first : a=t*u+M*i) (second : b= -t*v+M*j) (point : x=t*y+M*k)
    (det : a*v+b*u=M) :
    ∃ m n : ℤ, x=m*a+n*b ∧ y=m*u-n*v := by
  let m := k*v+j*y
  let n := u*k-i*y
  have mx : M*m=x*v+b*y := by dsimp [m];rw [point,second];ring
  have nx : M*n=u*x-a*y := by dsimp [n];rw [point,first];ring
  refine ⟨m,n,?_,?_⟩
  · apply (mul_right_inj' nz).mp
    calc M*x = x*(a*v+b*u) := by rw [det,mul_comm]
         _ = (M*m)*a+(M*n)*b := by rw [mx,nx];ring
         _ = M*(m*a+n*b) := by ring
  · apply (mul_right_inj' nz).mp
    calc M*y = y*(a*v+b*u) := by rw [det,mul_comm]
         _ = (M*m)*u-(M*n)*v := by rw [mx,nx];ring
         _ = M*(m*u-n*v) := by ring

/-- If the previous remainder and the new denominator both exceed the
height, the basis cell certifies that its box contains no positive point. -/
theorem no_short_of_straddle {a b u v H m n x y : ℤ}
    (ha : 0≤a) (hb : H<b) (hu : H<u) (hv : 0≤v) (hH : 0≤H)
    (hx : 0<x ∧ x≤H) (hy : -H≤y ∧ y≤H)
    (ex : x=m*a+n*b) (ey : y=m*u-n*v) : False := by
  by_cases mm : 0 ≤ m
  · by_cases nn : 0<n
    · have bpos : b ≤ n*b := by nlinarith [mul_nonneg (show 0 ≤ n-1 by omega) (show 0≤b by omega)]
      linarith [mul_nonneg mm ha,hx.2]
    · have mp : 0 < m := by
        by_contra! h
        have zero : m=0 := by omega
        rw [zero,zero_mul,zero_add] at ex
        linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt nn) (show 0≤b by omega),hx.1]
      have up : u ≤ m*u := by nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0≤u by omega)]
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt nn) hv,hy.2]
  · have nn : 0<n := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge mm)) ha,
        mul_nonpos_of_nonpos_of_nonneg h (show 0≤b by omega),hx.1]
    have up : m*u≤ -u := by nlinarith [mul_nonneg (show 0≤ -m-1 by omega) (show 0≤u by omega)]
    linarith [mul_nonneg nn.le hv,hy.1]

end PowerfulLattice

namespace PowerfulHensel

/-- The four residues generated by a single fourth root of -1 exhaust the
roots in any field. This factorization also identifies the branch to lift. -/
theorem four_roots {F : Type*} [Field F] {u r : F}
    (ur : u^4= -1) (rr : r^4= -1) :
    u=r ∨ u= -r ∨ u=r^3 ∨ u= -(r^3) := by
  have factor : (u-r)*(u+r)*(u-r^3)*(u+r^3)=0 := by
    linear_combination ur + (r^4-1-r^2*u^2)*rr
  rcases mul_eq_zero.mp factor with f|f
  · rcases mul_eq_zero.mp f with g|g
    · rcases mul_eq_zero.mp g with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · right;left;linear_combination h
    · right;right;left;exact sub_eq_zero.mp g
  · right;right;right;linear_combination f

/-- Reduction modulo p distinguishes fourth roots modulo p^e for odd p.
The cofactor in the fourth-power difference is a unit on each simple root. -/
theorem lift_unique {p e x y : ℕ} (prime : p.Prime) (odd : p≠2)
    (unit : ¬p∣y) (agree : x ≡ y [MOD p])
    (four : x^4 ≡ y^4 [MOD p^e]) : x ≡ y [MOD p^e] := by
  letI : Fact p.Prime := ⟨prime⟩
  have same := (ZMod.natCast_eq_natCast_iff _ _ _).mpr agree
  have yn : (y:ZMod p)≠0 := fun h => unit ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have two : (2:ZMod p)≠0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast z)
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp dv)
  have add_n : ¬p∣x+y := by
    intro d
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    rw [same,← two_mul] at z
    exact mul_ne_zero two yn z
  have square_n : ¬p∣x^2+y^2 := by
    intro d
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr d
    push_cast at z
    rw [same,← two_mul] at z
    exact mul_ne_zero two (pow_ne_zero 2 yn) z
  have inv (a : ℕ) (h : ¬p∣a) : IsUnit (a:ZMod (p^e)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((prime.coprime_iff_not_dvd.mpr h).symm.pow_right _)
  have u : IsUnit ((x:ZMod (p^e))+y) := by simpa only [Nat.cast_add] using inv _ add_n
  have v : IsUnit ((x:ZMod (p^e))^2+y^2) := by
    simpa only [Nat.cast_add,Nat.cast_pow] using inv _ square_n
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr four
  push_cast at eq
  have diff : ((x:ZMod (p^e))-y)*(x+y)*(x^2+(y:ZMod (p^e))^2)=0 := by
    linear_combination eq
  have zero := v.mul_left_eq_zero.mp diff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp (u.mul_left_eq_zero.mp zero))


/-- A single exhibited root supplies the entire certificate of roots modulo
an odd prime power. In particular testing its two signs and the two signs
of its cube accounts for every slope modulo p³. -/
theorem four_roots_prime_power {p e : ℕ} (prime : p.Prime) (odd : p≠2) (ep : 0<e)
    {u r : ZMod (p^e)} (ur : u^4= -1) (rr : r^4= -1) :
    u=r ∨ u= -r ∨ u=r^3 ∨ u= -(r^3) := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : NeZero (p^e) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let f : ZMod (p^e) →+* ZMod p := ZMod.castHom (dvd_pow (dvd_refl p) ep.ne') _
  have down (z : ZMod (p^e)) : (z.val : ZMod p)=f z := by
    calc
      (z.val : ZMod p)=f (z.val : ZMod (p^e)) := (map_natCast f z.val).symm
      _ = f z := by rw [ZMod.natCast_zmod_val]
  have reduce {v : ZMod (p^e)} (h : v^4= -1) : (f v)^4= -1 := by
    simpa only [map_pow,map_neg,map_one] using congrArg f h
  have lift {v : ZMod (p^e)} (powv : v^4= -1) (same : f u=f v) : u=v := by
    have inv : ¬p∣v.val := by
      intro div
      have vn := (ZMod.natCast_eq_zero_iff _ _).mpr div
      rw [down] at vn
      have h := reduce powv
      rw [vn] at h
      simpa using h
    have modp : u.val ≡ v.val [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp ((down _).trans (same.trans (down _).symm))
    have four : u.val^4 ≡ v.val^4 [MOD p^e] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
      simp only [Nat.cast_pow,ZMod.natCast_zmod_val,ur,powv])
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (lift_unique prime odd inv modp four)
    simpa only [ZMod.natCast_zmod_val] using eq
  have cube : (r^3)^4= -1 := by rw [← pow_mul,show 3*4=4*3 by decide,pow_mul,rr];ring
  have negative (a : ZMod (p^e)) (eq : a^4= -1) : (-a)^4= -1 := by rw [show (-a)^4=a^4 by ring,eq]
  rcases four_roots (reduce ur) (reduce rr) with a|b|c|d
  · exact Or.inl (lift rr a)
  · exact Or.inr (Or.inl (lift (negative r rr) (by simpa only [map_neg] using b)))
  · exact Or.inr (Or.inr (Or.inl (lift cube (by simpa only [map_pow] using c))))
  · exact Or.inr (Or.inr (Or.inr (lift (negative _ cube) (by simpa only [map_neg,map_pow] using d))))

end PowerfulHensel

namespace PowerfulCRT

/-- A complete residue list may be composed without retesting every integer
up to the product modulus. Values are canonical nonnegative residues. -/
def Covers (m : ℕ) (rs : List ℕ) : Prop :=
  ∀ x : ℕ, m ∣ x^4+1 → x%m ∈ rs

theorem base : Covers 1 [0] := by simp [Covers,Nat.mod_one]

def combine (m n : ℕ) (co : m.Coprime n) (as bs : List ℕ) :=
  as.flatMap fun a => bs.map fun b => (Nat.chineseRemainder co a b).val

theorem product {m n : ℕ} {as bs : List ℕ} (hm : 0 < m) (hn : 0 < n)
    (co : m.Coprime n) (A : Covers m as) (B : Covers n bs) :
    Covers (m*n) (combine m n co as bs) := by
  intro x root
  have a := A x ((dvd_mul_right m n).trans root)
  have b := B x ((dvd_mul_left n m).trans root)
  have eq := Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq x m).symm (Nat.mod_modEq x n).symm
  have lt := Nat.chineseRemainder_lt_mul co (x%m) (x%n) hm.ne' hn.ne'
  change x%(m*n)=_%(m*n) at eq
  rw [Nat.mod_eq_of_lt lt] at eq
  exact List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,eq.symm⟩⟩

def signs {m : ℕ} (r : ZMod m) : List ℕ :=
  [r.val,(-r).val,(r^3).val, (-(r^3)).val]

theorem primeCube {p : ℕ} (prime : p.Prime) (odd : p≠2) (r : ZMod (p^3))
    (valid : r^4= -1) : Covers (p^3) (signs r) := by
  letI : NeZero (p^3) := ⟨pow_ne_zero _ prime.ne_zero⟩
  intro x hx
  have zero := (ZMod.natCast_eq_zero_iff (x^4+1) (p^3)).mpr hx
  push_cast at zero
  have root : (x:ZMod (p^3))^4= -1 := by linear_combination zero
  rcases PowerfulHensel.four_roots_prime_power prime odd (by decide) root valid with h|h|h|h <;>
    have e := congrArg ZMod.val h <;> rw [ZMod.val_natCast] at e <;> simp [signs,e]

end PowerfulCRT

namespace PowerfulLattice

/-- With modulus larger than twice the squared height, the first Euclidean
remainder within the bound is the only possible primitive vector. -/
theorem only_candidate {M H a b u v x z m n : ℤ} (big : 2*H^2<M)
    (rem : 0≤a ∧ a≤H) (prev : H<b) (den : 0<u) (other : 0≤v)
    (det : a*v+b*u=M) (hx : 0<x ∧ x≤H) (hz : -H≤z ∧ z≤H)
    (cx : x=m*a+n*b) (cz : z=m*u-n*v) (cop : IsCoprime x z) : x=a ∧ z=u := by
  by_cases exceeds : H<u
  · exact (no_short_of_straddle rem.1 prev exceeds other (by omega) hx hz cx cz).elim
  have cross : M*n=u*x-a*z := by rw [←det,cx,cz];ring
  have high : u*x-a*z≤2*H^2 := by
    have ux := mul_le_mul (le_of_not_gt exceeds) hx.2 hx.1.le (show 0≤H by omega)
    have az := mul_le_mul_of_nonneg_left hz.1 rem.1
    have ah := mul_le_mul_of_nonneg_right rem.2 (show 0≤H by omega)
    nlinarith
  have low : -(2*H^2)≤u*x-a*z := by
    have az := mul_le_mul_of_nonneg_left hz.2 rem.1
    have ah := mul_le_mul_of_nonneg_right rem.2 (show 0≤H by omega)
    nlinarith [mul_nonneg den.le hx.1.le,sq_nonneg H]
  have pos : 0<M := by nlinarith [sq_nonneg H]
  have zero : n=0 := by
    by_contra! ne
    rcases (lt_or_gt_of_ne ne) with neg|posn
    · nlinarith [mul_nonneg (show 0≤ -n-1 by omega) pos.le]
    · nlinarith [mul_nonneg (show 0≤ n-1 by omega) pos.le]
  subst n
  simp only [zero_mul,add_zero,sub_zero] at cx cz
  have unit := cop.isUnit_of_dvd' (show m∣x from ⟨a,cx⟩) (show m∣z from ⟨u,cz⟩)
  obtain one|minus := Int.isUnit_iff.mp unit
  · simpa [one] using And.intro cx cz
  · rw [minus,neg_one_mul] at cx
    omega

/-- The exact coefficient bounds for all lattice vectors at smaller moduli.
The signed denominator coordinate can use either orientation of the basis. -/
theorem box_limits {M a b u v x z m n H L R : ℤ} (pos : 0<M)
    (a0 : 0<a) (u0 : 0<u) (det : a*v+b*u=M)
    (cx : x=m*a+n*b) (cz : z=m*u-n*v) (hx : 1≤x ∧ x≤H) (hz : L≤z ∧ z≤R) :
    u-a*R ≤ n*M ∧ n*M≤u*H-a*L ∧
    1-b*n ≤ m*a ∧ m*a ≤ H-b*n ∧ L+v*n ≤ m*u ∧ m*u ≤ R+v*n := by
  have cross : n*M=u*x-a*z := by rw [←det,cx,cz];ring
  rw [cross]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 u0.le, mul_le_mul_of_nonneg_left hz.2 a0.le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 u0.le, mul_le_mul_of_nonneg_left hz.1 a0.le]
  exact ⟨by nlinarith [hx.1],by nlinarith [hx.2],by nlinarith [hz.1],by nlinarith [hz.2]⟩

end PowerfulLattice

namespace PowerfulEuclid

structure Frame where
  b : ℕ
  a : ℕ
  u : ℕ
  v : ℕ
  s : ℤ
  deriving Repr, DecidableEq

def step (f : Frame) : Frame :=
  ⟨f.a,f.b%f.a,f.v+(f.b/f.a)*f.u,f.u,-f.s⟩

def stop (h : ℕ) (f : Frame) : Frame :=
  if again : h<f.a then stop h (step f) else f
termination_by f.a
decreasing_by exact Nat.mod_lt _ (by omega)

structure Valid (H M t : ℕ) (f : Frame) : Prop where
  descending : f.a<f.b
  above : H<f.b
  positive : 0<f.u
  sign : f.s=1 ∨ f.s= -1
  determinant : f.a*f.v+f.b*f.u=M
  lineA : ∃ i : ℤ, (f.a:ℤ)=(t:ℤ)*f.s*f.u+(M:ℤ)*i
  lineB : ∃ j : ℤ, (f.b:ℤ)= -(t:ℤ)*f.s*f.v+(M:ℤ)*j

theorem start {H M t : ℕ} (large : H<M) (small : t<M) :
    Valid H M t ⟨M,t,1,0,1⟩ :=
  ⟨small,large,Nat.zero_lt_one,Or.inl rfl,by simp,⟨0,by simp⟩,⟨1,by simp⟩⟩

theorem step_valid {H M t : ℕ} {f : Frame} (inv : Valid H M t f)
    (again : H<f.a) : Valid H M t (step f) := by
  have gcdstep := Nat.div_add_mod f.b f.a
  have divided : 0<f.b/f.a := Nat.div_pos inv.descending.le (by omega)
  obtain ⟨i,hi⟩ := inv.lineA
  obtain ⟨j,hj⟩ := inv.lineB
  have integral : (f.a:ℤ)*(f.b/f.a:ℕ)+(f.b%f.a:ℕ)=f.b := by exact_mod_cast gcdstep
  refine ⟨Nat.mod_lt _ (by omega),again,?_,?_,?_,?_,?_⟩
  · dsimp [step]
    have := Nat.mul_pos divided inv.positive
    omega
  · dsimp [step];rcases inv.sign with a|a <;> simp [a]
  · dsimp [step]
    calc _ = f.a*f.v+(f.a*(f.b/f.a)+f.b%f.a)*f.u := by ring
         _ = M := by rw [gcdstep,inv.determinant]
  · refine ⟨j-(f.b/f.a:ℕ)*i,?_⟩
    dsimp [step]
    try simp only [Nat.cast_add,Nat.cast_mul]
    linear_combination (norm := (push_cast; ring)) integral + hj - ((f.b/f.a:ℕ):ℤ)*hi
  · refine ⟨i,?_⟩
    dsimp [step];linear_combination hi

theorem stop_valid {H M t : ℕ} (f : Frame) (inv : Valid H M t f) :
    Valid H M t (stop H f) ∧ (stop H f).a≤H := by
  rw [stop]
  split
  next again => exact stop_valid (step f) (step_valid inv again)
  next done => exact ⟨inv,by omega⟩
termination_by f.a
decreasing_by exact Nat.mod_lt _ (by omega)

/-- The extended Euclidean algorithm constructs the required bounded
remainder basis from the modulus and a canonical modular slope. -/
theorem finite_basis {H M t : ℕ} (large : H<M) (small : t<M) :
    let f := stop H ⟨M,t,1,0,1⟩
    Valid H M t f ∧ f.a≤H := stop_valid _ (start large small)

end PowerfulEuclid

namespace PowerfulEuclid

/-- A canonical modulus slope and the terminal Euclidean basis cover every
positive primitive solution of bounded height. -/
theorem frame_for_point {M H t x y : ℕ} {f : Frame} (inv : Valid H M t f)
    (point : x ≡ t*y [MOD M]) :
    ∃ m n : ℤ, (x:ℤ)=m*f.a+n*f.b ∧ f.s*y=m*f.u-n*f.v := by
  obtain ⟨i,hi⟩ := inv.lineA
  obtain ⟨j,hj⟩ := inv.lineB
  have con := Int.natCast_modEq_iff.mpr point.symm
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp con
  push_cast at hk
  have pt : (x:ℤ)=(t*f.s)*(f.s*y)+M*k := by
    rcases inv.sign with h|h <;> simpa [h] using hk
  have nz : (M:ℤ)≠0 := by
    have pos := Nat.mul_pos (lt_of_le_of_lt (Nat.zero_le _) inv.above) inv.positive
    have det := inv.determinant
    exact_mod_cast (show M≠0 by omega)
  exact PowerfulLattice.basis_covers nz hi (by simpa [neg_mul] using hj) pt
    (by exact_mod_cast inv.determinant)

theorem large_point {M H t x y : ℕ} (large : H<M) (big : 2*H^2<M) (small : t<M)
    (point : x ≡ t*y [MOD M]) (cop : x.Coprime y) (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    let f:=stop H ⟨M,t,1,0,1⟩
    f.s=1 ∧ x=f.a ∧ y=f.u := by
  let f:=stop H ⟨M,t,1,0,1⟩
  have h : Valid H M t f ∧ f.a≤H := finite_basis large small
  obtain ⟨m,n,cx,cz⟩ := frame_for_point h.1 point
  have hz : -(H:ℤ)≤f.s*y ∧ f.s*y≤H := by
    rcases h.1.sign with s|s <;> rw [s] <;> simp only [one_mul,neg_one_mul] <;> omega
  have intcop : IsCoprime (x:ℤ) (f.s*y) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rcases h.1.sign with s|s <;> simpa [s] using cop
  have ⟨a,z⟩ := PowerfulLattice.only_candidate (M:=(M:ℤ)) (H:=(H:ℤ))
    (by exact_mod_cast big) (show (0:ℤ)≤f.a ∧ (f.a:ℤ)≤H by exact_mod_cast And.intro (Nat.zero_le _) h.2)
    (by exact_mod_cast h.1.above) (by exact_mod_cast h.1.positive) (Int.natCast_nonneg f.v)
    (by exact_mod_cast h.1.determinant) (by exact_mod_cast hx) hz cx cz intcop
  have plus : f.s=1 := h.1.sign.resolve_right (fun bad => by
    rw [bad,neg_one_mul] at z
    have := h.1.positive
    omega)
  rw [plus,one_mul] at z
  exact ⟨plus,by exact_mod_cast a,by exact_mod_cast z⟩

/-- It suffices to test the Euclidean candidate once per enumerated root. -/
theorem all_large {M H x y : ℕ} (large : H<M) (big : 2*H^2<M)
    {rs : List ℕ} (complete : PowerfulCRT.Covers M rs) (div : M∣x^4+y^4)
    (cop : x.Coprime y) (hx : 0<x ∧ x≤H) (hy : 0<y ∧ y≤H) :
    ∃ t∈rs, let f:=stop H ⟨M,t,1,0,1⟩; f.s=1 ∧ x=f.a ∧ y=f.u := by
  obtain ⟨t,lt,root,line⟩ := PowerfulLattice.fourth_root_slope
    (lt_of_le_of_lt (Nat.zero_le _) large) cop div
  have listed := complete t root
  rw [Nat.mod_eq_of_lt lt] at listed
  exact ⟨t,listed,large_point large big lt line cop hx hy⟩

end PowerfulEuclid

namespace PowerfulEuclid

def hasSimple (bad : List ℕ) (z : ℕ) : Bool :=
  bad.any fun p => decide (p∣z ∧ ¬p^2∣z)

theorem noSimple (b k : ℕ) {bad : List ℕ} (primes : ∀ p∈bad,p.Prime) :
    hasSimple bad (b^3*k^2)=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp yes
  obtain ⟨dv,no⟩ := of_decide_eq_true e
  have pr := primes p hp
  rcases pr.dvd_mul.mp dv with a|a
  · have bp := pr.dvd_of_dvd_pow a
    exact no (((pow_dvd_pow_of_dvd bp 2).trans (pow_dvd_pow b (by decide : 2≤3))).trans (dvd_mul_right _ _))
  · exact no ((pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow a) 2).trans (dvd_mul_left _ _))

def maybePowerful (D H cap : ℕ) (bad : List ℕ) (t : ℕ) : Bool :=
  let f:=stop H ⟨D^3,t,1,0,1⟩
  let z:=f.a^4+f.u^4
  decide (f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H ∧ f.a.Coprime f.u ∧ z<cap) && !hasSimple bad z

def ExcludesDivisor (D : ℕ) : Prop :=
  ∀ b k x y : ℕ, D∣b → 0<x → x<y → y≤1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → x^4+y^4<3088257489493360278725196965477359217 → False

theorem exclude_divisor {D : ℕ} {roots bad : List ℕ} (large : 1325648472<D^3)
    (big : 2*1325648472^2<D^3) (primes : ∀ p∈bad,p.Prime)
    (complete : PowerfulCRT.Covers (D^3) roots)
    (check : roots.any (maybePowerful D 1325648472 3088257489493360278725196965477359217 bad)=false) :
    ExcludesDivisor D := by
  intro b k x y Dvd xp xy yp cop eq cap
  have div : D^3∣x^4+y^4 := eq ▸ (pow_dvd_pow_of_dvd Dvd 3).trans (dvd_mul_right _ _)
  obtain ⟨t,ht,sign,ax,uy⟩ := all_large large big complete div cop
    ⟨xp,xy.le.trans yp⟩ ⟨lt_trans xp xy,yp⟩
  have clear := noSimple b k primes
  rw [←eq] at clear
  have yes : maybePowerful D 1325648472 3088257489493360278725196965477359217 bad t=true := by
    simp only [maybePowerful,←ax,←uy,clear,Bool.not_false,Bool.and_true,decide_eq_true_eq]
    exact ⟨sign,xp,xy,yp,cop,cap⟩
  have pos := List.any_eq_true.mpr ⟨t,ht,yes⟩
  rw [check] at pos
  contradiction

end PowerfulEuclid

namespace PowerfulEuclid
private theorem binary (a : ZMod 362403613095889) (n : ℕ) : npowBinRec n a=a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ,ih,pow_succ]

private theorem factor_list {q : ℕ} (qp : q.Prime) (xs : List ℕ) (allp : ∀ p∈xs,p.Prime)
    (dv : q∣xs.prod) : q∈xs := by
  induction xs with
  | nil => exact False.elim (qp.not_dvd_one (by simpa using dv))
  | cons p xs ih =>
    rw [List.prod_cons] at dv
    rcases qp.dvd_mul.mp dv with first|rest
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (allp p (by simp))).mp first))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r h => allp r (by simp [h])) rest))

theorem largeWitness : Nat.Prime 362403613095889 := by
  let fs : List ℕ := [2,2,2,2,3,7,13,23,9923,363529]
  have primes : ∀ p∈fs,p.Prime := by
    intro p hp
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num
  apply lucas_primality _ (17:ZMod 362403613095889)
  · rw [←binary]
    decide +kernel
  · intro q qp div
    have member := factor_list qp fs primes (show q∣fs.prod from div)
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at member
    rw [←binary]
    rcases member with h|h|h|h|h|h|h|h|h|h <;> subst q <;> decide +kernel
end PowerfulEuclid

namespace PowerfulEuclid.Five
open Finset
def Good (p : ℕ) : Prop := p.Prime ∧ p%8=1

private theorem five_list (l : List ℕ) (h : l.length=5) : ∃ a b c d e,l=[a,b,c,d,e] := by
  rcases l with _|⟨a,l⟩
  · simp at h
  rcases l with _|⟨b,l⟩
  · simp at h
  rcases l with _|⟨c,l⟩
  · simp at h
  rcases l with _|⟨d,l⟩
  · simp at h
  rcases l with _|⟨e,l⟩
  · simp at h
  rcases l with _|⟨f,l⟩
  · exact ⟨a,b,c,d,e,rfl⟩
  · simp at h

theorem pick {b : ℕ} (many : 5≤b.primeFactors.card) (allp : ∀ p∈b.primeFactors,p%8=1) :
    ∃ a c d e f, Good a ∧ Good c ∧ Good d ∧ Good e ∧
      a<c ∧ c<d ∧ d<e ∧ e<f ∧ a*c*d*e*f∣b := by
  obtain ⟨s,sub,size⟩ := Finset.exists_subset_card_eq many
  let l:=s.sort (·≤·)
  have len : l.length=5 := by simpa [l] using size
  obtain ⟨a,c,d,e,f,split⟩ := five_list l len
  have ordered : l.Pairwise (·≤·) := s.pairwise_sort _
  have unique : l.Nodup := s.sort_nodup _
  have lt : l.Pairwise (·<·) := by
    have pair := ordered.and unique
    exact pair.imp (fun w => lt_of_le_of_ne w.1 w.2)
  rw [split] at lt
  have ga (v : ℕ) (hv : v∈[a,c,d,e,f]) : Good v := by
    have vv : v∈s := by simpa [l] using (show v∈l from split ▸ hv)
    exact ⟨Nat.prime_of_mem_primeFactors (sub vv),allp v (sub vv)⟩
  have subdv : (∏ p∈s,p)∣b := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd b)
  have eq : (∏ p∈s,p)=l.prod := by
    have n := List.prod_toFinset id unique
    simpa [l] using n
  rw [eq,split] at subdv
  simp only [List.prod_cons,List.prod_nil,mul_one] at subdv
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq, and_true,List.Pairwise.nil] at lt
  refine ⟨a,c,d,e,f,ga a (by simp),ga c (by simp),ga d (by simp),ga e (by simp),?_,?_,?_,?_,?_⟩
  · tauto
  · tauto
  · tauto
  · tauto
  · simpa [Nat.mul_assoc] using subdv

private theorem early (i : Fin 73) (g : Good i.val) : i.val=17 ∨ i.val=41 := by
  have h : ∀ x : Fin 73,x.val.Prime → x.val%8=1 → x.val=17 ∨ x.val=41 := by decide +kernel
  exact h i g.1 g.2

theorem bound {b a c d e f : ℕ} (pos : 0<b) (bound : b≤30071232849)
    (ha : Good a) (hc : Good c) (hd : Good d) (ac : a<c) (cd : c<d) (de : d<e) (ef : e<f)
    (dv : a*c*d*e*f∣b) : e≤800 ∧ a*c*d*e*e≤30071232849 := by
  have amin : 17≤a := by
    by_contra! tiny
    obtain h|h := early ⟨a,by omega⟩ ha <;> change a=_ at h <;> omega
  have cmin : 41≤c := by
    by_contra! tiny
    obtain h|h := early ⟨c,by omega⟩ hc <;> change c=_ at h <;> omega
  have dmin : 73≤d := by
    by_contra! tiny
    obtain h|h := early ⟨d,by omega⟩ hd <;> change d=_ at h <;> omega
  have max := (Nat.le_of_dvd pos dv).trans bound
  refine ⟨?_,(Nat.mul_le_mul_left _ ef.le).trans max⟩
  by_contra! bad
  have lower := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul amin cmin) dmin)
    (show 801≤e by omega)) (show 801≤f by omega)
  omega
end PowerfulEuclid.Five

namespace PowerfulEuclid.Four
open Finset PowerfulEuclid.Five
private theorem four_list (l : List ℕ) (h : l.length=4) : ∃ a b c d,l=[a,b,c,d] := by
  rcases l with _|⟨a,l⟩
  · simp at h
  rcases l with _|⟨b,l⟩
  · simp at h
  rcases l with _|⟨c,l⟩
  · simp at h
  rcases l with _|⟨d,l⟩
  · simp at h
  rcases l with _|⟨f,l⟩
  · exact ⟨a,b,c,d,rfl⟩
  · simp at h

theorem pick {b : ℕ} (many : 4≤b.primeFactors.card) (allp : ∀ p∈b.primeFactors,p%8=1) :
    ∃ a c d e, Good a ∧ Good c ∧ Good d ∧
      a<c ∧ c<d ∧ d<e ∧ a*c*d*e∣b := by
  obtain ⟨s,sub,size⟩ := Finset.exists_subset_card_eq many
  let l:=s.sort (·≤·)
  have len : l.length=4 := by simpa [l] using size
  obtain ⟨a,c,d,e,split⟩ := four_list l len
  have ordered : l.Pairwise (·≤·) := s.pairwise_sort _
  have unique : l.Nodup := s.sort_nodup _
  have lt : l.Pairwise (·<·) := by
    have pair := ordered.and unique
    exact pair.imp (fun w => lt_of_le_of_ne w.1 w.2)
  rw [split] at lt
  have ga (v : ℕ) (hv : v∈[a,c,d,e]) : Good v := by
    have vv : v∈s := by simpa [l] using (show v∈l from split ▸ hv)
    exact ⟨Nat.prime_of_mem_primeFactors (sub vv),allp v (sub vv)⟩
  have subdv : (∏ p∈s,p)∣b := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd b)
  have eq : (∏ p∈s,p)=l.prod := by
    have n := List.prod_toFinset id unique
    simpa [l] using n
  rw [eq,split] at subdv
  simp only [List.prod_cons,List.prod_nil,mul_one] at subdv
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq, and_true,List.Pairwise.nil] at lt
  refine ⟨a,c,d,e,ga a (by simp),ga c (by simp),ga d (by simp),?_,?_,?_,?_⟩
  · tauto
  · tauto
  · tauto
  · simpa [Nat.mul_assoc] using subdv

private theorem early (i : Fin 41) (g : Good i.val) : i.val=17 := by
  have h : ∀ x : Fin 41,x.val.Prime → x.val%8=1 → x.val=17 := by decide +kernel
  exact h i g.1 g.2

theorem bounds {b a c d e : ℕ} (pos : 0<b) (cap : b≤30071232849)
    (ha : Good a) (hc : Good c) (ac : a<c) (cd : c<d) (de : d<e) (dv : a*c*d*e∣b) :
    d≤6569 ∧ a*c*d*d≤30071232849 := by
  have amin : 17≤a := by
    by_contra! small
    have := early ⟨a,by omega⟩ ha
    change a=17 at this; omega
  have cmin : 41≤c := by
    by_contra! small
    have := early ⟨c,by omega⟩ hc
    change c=17 at this;omega
  have max := (Nat.le_of_dvd pos dv).trans cap
  refine ⟨?_,(Nat.mul_le_mul_left _ de.le).trans max⟩
  by_contra! large
  have impossible := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul amin cmin)
    (show 6570≤d by omega)) (show 6570≤e by omega)
  omega

def primes : List ℕ := (List.range 6570).filter fun p => (p%8==1) && decide p.Prime
private theorem listed {x : ℕ} (good : Good x) (h : x≤6569) : x∈primes := by
  simp [primes,List.mem_range,good.1,good.2,show x<6570 by omega]

def cores (xs : List ℕ) (cap : ℕ) : List ℕ := xs.flatMap fun a =>
  if a^4>cap then [] else xs.flatMap fun b =>
    if a≥b || a*b^3>cap then [] else xs.filterMap fun c =>
      if b<c ∧ a*b*c*c≤cap then some (a*b*c) else none

theorem core_mem {a b c cap : ℕ} {xs : List ℕ} (ha : a∈xs) (hb : b∈xs) (hc : c∈xs)
    (ab : a<b) (bc : b<c) (max : a*b*c*c≤cap) : a*b*c∈cores xs cap := by
  have orig (v w x y : ℕ) (h₁ : v≤a) (h₂ : w≤b) (h₃ : x≤c) (h₄ : y≤c) : v*w*x*y≤cap :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) h₄).trans max
  have aa : a^4≤cap := by simpa only [pow_succ,pow_zero,one_mul] using orig a a a a le_rfl ab.le (ab.trans bc).le (ab.trans bc).le
  have bb : a*b^3≤cap := by simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using orig a b b b le_rfl le_rfl bc.le bc.le
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [not_lt_of_ge aa,if_false]
  apply List.mem_flatMap.mpr
  refine ⟨b,hb,?_⟩
  simp only [not_le.mpr ab,not_lt_of_ge bb,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  exact List.mem_filterMap.mpr ⟨c,hc,by simp [bc,max]⟩

theorem selected {b : ℕ} (many : 4≤b.primeFactors.card) (pos : 0<b) (cap : b≤30071232849)
    (mod8 : ∀ p∈b.primeFactors,p%8=1) : ∃ D∈cores primes 30071232849,D∣b := by
  obtain ⟨a,c,d,e,ha,hc,hd,ac,cd,de,dv⟩ := pick many mod8
  obtain ⟨small,top⟩ := bounds pos cap ha hc ac cd de dv
  exact ⟨a*c*d,core_mem (listed ha (by omega)) (listed hc (by omega)) (listed hd small) ac cd top,(dvd_mul_right _ _).trans dv⟩
end PowerfulEuclid.Four

namespace PowerfulEuclid.Four
open PowerfulEuclid.Five

def plausible (p : ℕ) := decide (2≤p ∧ p%8=1) && (List.range 82).all fun d =>
  decide (2≤d → d<p → p%d≠0)

theorem plausible_of_prime {p : ℕ} (hp : Good p) : plausible p=true := by
  apply Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hp.1.two_le,hp.2⟩,?_⟩
  apply List.all_eq_true.mpr
  intro d _; apply decide_eq_true;intro nontrivial small divides
  have dv := Nat.dvd_of_mod_eq_zero divides
  rcases (Nat.dvd_prime hp.1).mp dv with one|same <;> omega
def numbers : List ℕ := [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257, 281, 313, 337, 353, 401, 409, 433, 449, 457, 521, 569, 577, 593, 601, 617, 641, 673, 761, 769, 809, 857, 881, 929, 937, 953, 977, 1009, 1033, 1049, 1097, 1129, 1153, 1193, 1201, 1217, 1249, 1289, 1297, 1321, 1361, 1409, 1433, 1481, 1489, 1553, 1601, 1609, 1657, 1697, 1721, 1753, 1777, 1801, 1873, 1889, 1913, 1993, 2017, 2081, 2089, 2113, 2129, 2137, 2153, 2161, 2273, 2281, 2297, 2377, 2393, 2417, 2441, 2473, 2521, 2593, 2609, 2617, 2633, 2657, 2689, 2713, 2729, 2753, 2777, 2801, 2833, 2857, 2897, 2953, 2969, 3001, 3041, 3049, 3089, 3121, 3137, 3169, 3209, 3217, 3257, 3313, 3329, 3361, 3433, 3449, 3457, 3529, 3593, 3617, 3673, 3697, 3761, 3769, 3793, 3833, 3881, 3889, 3929, 4001, 4049, 4057, 4073, 4129, 4153, 4177, 4201, 4217, 4241, 4273, 4289, 4297, 4337, 4409, 4441, 4457, 4481, 4513, 4561, 4649, 4657, 4673, 4721, 4729, 4793, 4801, 4817, 4889, 4937, 4969, 4993, 5009, 5081, 5113, 5153, 5209, 5233, 5273, 5281, 5297, 5393, 5417, 5441, 5449, 5521, 5569, 5641, 5657, 5689, 5737, 5801, 5849, 5857, 5881, 5897, 5953, 6073, 6089, 6113, 6121, 6217, 6257, 6329, 6337, 6353, 6361, 6449, 6473, 6481, 6521, 6529, 6553, 6569]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private def sieve : (List.range 6570).filter plausible=numbers := by decide +kernel
theorem in_numbers {p : ℕ} (good : Good p) (small : p≤6569) : p∈numbers := by
  rw [←sieve,List.mem_filter]
  exact ⟨List.mem_range.mpr (by omega),plausible_of_prime good⟩

def fixed (a : ℕ) (xs : List ℕ) : List ℕ := xs.flatMap fun b =>
  if a≥b || a*b^3>30071232849 then [] else xs.filterMap fun c =>
    let D:=a*b*c
    if b<c ∧ D*c≤30071232849 ∧ 2*1325648472^2<D^3 then some D else none
def large := (numbers.filter (fun a => decide (a^4≤30071232849))).flatMap fun a => fixed a numbers

theorem enumerated {a b c : ℕ} (ha : Good a) (hb : Good b) (hc : Good c)
    (ab : a<b) (bc : b<c) (small : c≤6569) (cap : a*b*c*c≤30071232849)
    (big : 2*1325648472^2<(a*b*c)^3) : a*b*c∈large := by
  have mono (v w x y : ℕ) (V : v≤a) (W : w≤b) (X : x≤c) (Y : y≤c) :
      v*w*x*y≤30071232849 := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul V W) X) Y).trans cap
  have aa : a^4≤30071232849 := by simpa only [pow_succ,pow_zero,one_mul] using mono a a a a le_rfl ab.le (ab.trans bc).le (ab.trans bc).le
  have bb : a*b^3≤30071232849 := by simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using mono a b b b le_rfl le_rfl bc.le bc.le
  apply List.mem_flatMap.mpr;refine ⟨a,List.mem_filter.mpr ⟨in_numbers ha (by omega),decide_eq_true aa⟩,?_⟩
  apply List.mem_flatMap.mpr;refine ⟨b,in_numbers hb (by omega),?_⟩
  simp only [not_le.mpr ab,not_lt_of_ge bb,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  exact List.mem_filterMap.mpr ⟨c,in_numbers hc small,by simp only [if_pos (And.intro bc (And.intro cap big))]⟩
end PowerfulEuclid.Four

namespace PowerfulEuclid.Three
open PowerfulCRT

structure RootData where
  p : ℕ
  lift : ℕ
  deriving DecidableEq, Repr

def RootData.rs (z : RootData) := signs ((z.lift:ℕ) : ZMod (z.p^3))
def RootData.ok (z : RootData) : Bool := decide (z.p.Prime ∧ z.p≠2 ∧ z.p^3∣z.lift^4+1)

theorem RootData.cover (z : RootData) (h : z.ok=true) : Covers (z.p^3) z.rs := by
  obtain ⟨prime,odd,div⟩ := of_decide_eq_true h
  have zero := (ZMod.natCast_eq_zero_iff (z.lift^4+1) (z.p^3)).mpr div
  push_cast at zero
  exact primeCube prime odd _ (by linear_combination zero)

structure Triple where
  a : RootData
  b : RootData
  c : RootData
  bad : List ℕ
  deriving Repr

def Triple.d (z : Triple) := z.a.p*z.b.p*z.c.p

def compose (m n : ℕ) (A B : List ℕ) : List ℕ := if h : m.Coprime n then combine m n h A B else []
theorem compose_cover {m n : ℕ} {A B : List ℕ} (mp : 0 < m) (np : 0 < n)
    (co : m.Coprime n) (ma : Covers m A) (nb : Covers n B) : Covers (m*n) (compose m n A B) := by
  simpa only [compose,dif_pos co] using product mp np co ma nb

def Triple.rs (z : Triple) :=
  compose (z.a.p^3*z.b.p^3) (z.c.p^3) (compose (z.a.p^3) (z.b.p^3) z.a.rs z.b.rs) z.c.rs

def Triple.ok (z : Triple) : Bool :=
  z.a.ok && z.b.ok && z.c.ok && decide ((z.a.p^3).Coprime (z.b.p^3) ∧
    (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ 2*1325648472^2<z.d^3) &&
  !(z.rs.any (maybePowerful z.d 1325648472 3088257489493360278725196965477359217 z.bad))

theorem Triple.sound (z : Triple) (valid : z.ok=true) (pr : ∀ p∈z.bad,p.Prime) : ExcludesDivisor z.d := by
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,ab,ac,big⟩,checked⟩ := by
    simpa only [Triple.ok,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] using valid
  have pos {t : RootData} (h : t.ok=true) : 0<t.p^3 :=
    pow_pos ((of_decide_eq_true (p:=t.p.Prime ∧ t.p≠2 ∧ t.p^3∣t.lift^4+1) h).1.pos) _
  have vis := compose_cover (mul_pos (pos a) (pos b)) (pos c) ac
    (compose_cover (pos a) (pos b) ab (z.a.cover a) (z.b.cover b)) (z.c.cover c)
  have all : Covers (z.d^3) z.rs := by simpa only [Triple.d,mul_pow,Triple.rs] using vis
  exact exclude_divisor (roots:=z.rs) (bad:=z.bad) (by omega) big pr all checked

theorem batch {xs : List Triple} (tested : xs.all Triple.ok=true)
    (pr : ∀ z∈xs,∀ p∈z.bad,p.Prime) : ∀ z∈xs, ExcludesDivisor z.d := by
  intro z hz
  exact z.sound (List.all_eq_true.mp tested z hz) (pr z hz)
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three

private theorem fast_pow {p : ℕ} (a : ZMod p) (n : ℕ) : npowBinRec n a=a^n := by
  induction n with
  | zero => simp [npowBinRec_zero]
  | succ n ih => rw [npowBinRec_succ,ih,pow_succ]

private theorem occurs {q : ℕ} (qp : q.Prime) (fs : List ℕ) (ps : ∀ p∈fs,p.Prime) (dv : q∣fs.prod) : q∈fs := by
  induction fs with
  | nil => exact False.elim (qp.not_dvd_one (by simpa using dv))
  | cons p fs ih =>
    rw [List.prod_cons] at dv
    rcases qp.dvd_mul.mp dv with one|tail
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq qp (ps p (by simp))).mp one))
    · exact List.mem_cons_of_mem _ (ih (fun r h => ps r (by simp [h])) tail)

abbrev Simple := {p : ℕ // p.Prime}
def lucasCheck (p a : ℕ) (fs : List Simple) : Bool :=
  decide ((fs.map Subtype.val).prod=p-1 ∧ npowBinRec (p-1) (a:ZMod p)=1) &&
  fs.all (fun q => decide (npowBinRec ((p-1)/q.val) (a:ZMod p)≠1))
theorem fromLucas (p a : ℕ) (fs : List Simple) (ok : lucasCheck p a fs=true) : p.Prime := by
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨product,pow⟩ := of_decide_eq_true both
  apply lucas_primality p (a:ZMod p)
  · rwa [←fast_pow]
  · intro q prime div
    have ps : ∀ r∈fs.map Subtype.val,r.Prime := by
      intro r hr
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
      exact s.property
    have mem := occurs prime _ ps (product ▸ div)
    obtain ⟨tag,ht,rfl⟩ := List.mem_map.mp mem
    rw [←fast_pow]
    exact of_decide_eq_true (List.all_eq_true.mp all tag ht)

structure Entry where
  a : RootData
  b : RootData
  c : RootData
  factors : List Simple

def Entry.triple (z : Entry) : Triple := ⟨z.a,z.b,z.c,z.factors.map Subtype.val⟩
def Entry.good (z : Entry) := z.triple.ok
theorem Entry.decided (z : Entry) (ok : z.good=true) : ExcludesDivisor z.triple.d := by
  apply z.triple.sound ok
  intro p hp
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hp
  exact f.property

theorem entries_checked {xs : List Entry} (test : xs.all Entry.good=true) :
    ∀ z∈xs, ExcludesDivisor z.triple.d := fun z hz => z.decided (List.all_eq_true.mp test z hz)
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three

def descend (H : ℕ) : ℕ → Frame → Option Frame
  | 0, f => if f.a≤H then some f else none
  | n+1, f => if H<f.a then descend H n (step f) else some f

theorem descend_correct {H : ℕ} (n : ℕ) (f g : Frame) (hit : descend H n f=some g) :
    stop H f=g := by
  induction n generalizing f with
  | zero =>
    simp only [descend] at hit
    split at hit
    next acceptable =>
      have eq := Option.some.inj hit
      rw [stop, dif_neg (by omega),eq]
    next => contradiction
  | succ n ih =>
    simp only [descend] at hit
    split at hit
    next go => rw [stop,dif_pos go]; exact ih _ hit
    next done =>
      have eq := Option.some.inj hit
      rw [stop,dif_neg done,eq]

def frameCheck (H cap : ℕ) (bad : List ℕ) (f : Frame) : Bool :=
  if f.s=1 ∧ 0<f.a ∧ f.a<f.u ∧ f.u≤H then
    let z:=f.a^4+f.u^4
    decide (f.a.Coprime f.u ∧ z<cap) && !hasSimple bad z
  else false

theorem frame_test {D H cap : ℕ} (bad : List ℕ) (t : ℕ) :
    maybePowerful D H cap bad t=frameCheck H cap bad (stop H ⟨D^3,t,1,0,1⟩) := by
  unfold frameCheck maybePowerful
  split <;> simp_all [and_assoc]

def fastMaybe (D H cap : ℕ) (bad : List ℕ) (t : ℕ) : Bool :=
  match descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none => true
  | some f => frameCheck H cap bad f

theorem fast_clear {D H cap t : ℕ} (bad : List ℕ) (h : fastMaybe D H cap bad t=false) :
    maybePowerful D H cap bad t=false := by
  cases eq : descend H 96 ⟨D^3,t,1,0,1⟩ with
  | none => simp [fastMaybe,eq] at h
  | some f => rw [frame_test,descend_correct _ _ _ eq];simpa only [fastMaybe,eq] using h

def quick (z : Triple) : Bool :=
  z.a.ok && z.b.ok && z.c.ok && decide ((z.a.p^3).Coprime (z.b.p^3) ∧
    (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ 2*1325648472^2<z.d^3) &&
  !(z.rs.any (fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad))

theorem quick_ok (z : Triple) (h : quick z=true) : z.ok=true := by
  obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr ⟨first,?_⟩
  have clean : ∀ t∈z.rs, fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad t=false := by
    simpa using rest
  simpa using fun t ht => fast_clear z.bad (clean t ht)
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
open PowerfulCRT

def coeff (m n c : ℕ) := m*n+1-c
def goodCoeff (m n c : ℕ) : Bool :=
  let a := coeff m n c
  decide (m.Coprime n ∧ a ≡ 1 [MOD m] ∧ c ≡ 0 [MOD m] ∧ a ≡ 0 [MOD n] ∧ c ≡ 1 [MOD n])
def fusion (m n c : ℕ) (xs ys : List ℕ) :=
  xs.flatMap fun x => ys.map fun y => (x*coeff m n c+y*c)%(m*n)

theorem fusion_covers {m n c : ℕ} {xs ys : List ℕ} (rel : goodCoeff m n c=true)
    (X : Covers m xs) (Y : Covers n ys) : Covers (m*n) (fusion m n c xs ys) := by
  obtain ⟨co,am,bm,an,bn⟩ := of_decide_eq_true rel
  intro t root
  have hx := X t ((dvd_mul_right m n).trans root)
  have hy := Y t ((dvd_mul_left n m).trans root)
  refine List.mem_flatMap.mpr ⟨t%m,hx,List.mem_map.mpr ⟨t%n,hy,?_⟩⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul co).mp
  constructor
  · have h := (((Nat.mod_modEq t m).mul am).add (bm.mul_left (t%n)))
    simpa using h
  · have h := ((an.mul_left (t%m)).add ((Nat.mod_modEq t n).mul bn))
    simpa using h

structure Coded where
  row : Entry
  first : ℕ
  last : ℕ

def Coded.data (v : Coded) :=
  let z:=v.row
  fusion (z.a.p^3*z.b.p^3) (z.c.p^3) v.last
    (fusion (z.a.p^3) (z.b.p^3) v.first z.a.rs z.b.rs) z.c.rs

def Coded.accepts (v : Coded) : Bool :=
  let z:=v.row.triple
  z.a.ok && z.b.ok && z.c.ok && goodCoeff (z.a.p^3) (z.b.p^3) v.first &&
    goodCoeff (z.a.p^3*z.b.p^3) (z.c.p^3) v.last && decide (2*1325648472^2<z.d^3) &&
    !(v.data.any (fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad))

theorem Coded.sound (v : Coded) (ok : v.accepts=true) : ExcludesDivisor v.row.triple.d := by
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,first⟩,last⟩,big⟩,rest⟩ := by
    simpa only [Coded.accepts,Bool.and_eq_true] using ok
  have bigp : 2*1325648472^2<v.row.triple.d^3 := of_decide_eq_true big
  have cover := fusion_covers last (fusion_covers first (v.row.a.cover a) (v.row.b.cover b)) (v.row.c.cover c)
  apply exclude_divisor (roots:=v.data) (bad:=v.row.triple.bad) (by omega) bigp
  · intro p hp
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hp
    exact f.property
  · simpa only [Entry.triple,Triple.d,mul_pow,Coded.data] using cover
  · have clear : ∀ t∈v.data, fastMaybe v.row.triple.d 1325648472 3088257489493360278725196965477359217 v.row.triple.bad t=false := by simpa using rest
    simpa using fun t ht => fast_clear _ (clear t ht)
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
open PowerfulCRT
structure CertifiedRoot where
  v : RootData
  correct : v.ok=true
structure Core where
  a : CertifiedRoot
  b : CertifiedRoot
  c : CertifiedRoot
  first : ℕ
  last : ℕ
  factors : List Simple
def Core.entry (v : Core) : Entry := ⟨v.a.v,v.b.v,v.c.v,v.factors⟩
def Core.code (v : Core) : Coded := ⟨v.entry,v.first,v.last⟩
def Core.test (v : Core) :=
  let z:=v.entry.triple
  goodCoeff (z.a.p^3) (z.b.p^3) v.first &&
    goodCoeff (z.a.p^3*z.b.p^3) (z.c.p^3) v.last && decide (2*1325648472^2<z.d^3) &&
    !(v.code.data.any (fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad))
theorem Core.sound (v : Core) (pass : v.test=true) : ExcludesDivisor v.entry.triple.d := by
  apply v.code.sound
  obtain ⟨⟨⟨f,l⟩,big⟩,last⟩ := by simpa only [Core.test,Bool.and_eq_true] using pass
  simp only [Coded.accepts,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨v.a.correct,v.b.correct⟩,v.c.correct⟩,f⟩,l⟩,big⟩,last⟩
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def k17 : RootData := ⟨17,4514⟩
def k41 : RootData := ⟨41,22629⟩
def k73 : RootData := ⟨73,91625⟩
def k89 : RootData := ⟨89,270241⟩
def k97 : RootData := ⟨97,391944⟩
def k113 : RootData := ⟨113,823562⟩
def k137 : RootData := ⟨137,1992655⟩
def k193 : RootData := ⟨193,1048998⟩
def k233 : RootData := ⟨233,1620736⟩
def k241 : RootData := ⟨241,470221⟩
def k257 : RootData := ⟨257,2786458⟩
def k281 : RootData := ⟨281,1340430⟩
def k313 : RootData := ⟨313,17624592⟩
def k337 : RootData := ⟨337,35979553⟩
def k353 : RootData := ⟨353,12280447⟩
def k401 : RootData := ⟨401,37850836⟩
def k409 : RootData := ⟨409,61375292⟩
def k433 : RootData := ⟨433,37219735⟩
def k449 : RootData := ⟨449,64726166⟩
def k457 : RootData := ⟨457,30275086⟩
def k521 : RootData := ⟨521,7970573⟩
def k569 : RootData := ⟨569,117638182⟩
def k577 : RootData := ⟨577,41787885⟩
def k593 : RootData := ⟨593,165369709⟩
def k601 : RootData := ⟨601,35876153⟩
def k617 : RootData := ⟨617,192585305⟩
def k641 : RootData := ⟨641,148549504⟩
def k673 : RootData := ⟨673,143276925⟩
def k761 : RootData := ⟨761,111519358⟩
def k769 : RootData := ⟨769,178618110⟩
def k809 : RootData := ⟨809,208395403⟩
def k857 : RootData := ⟨857,311671858⟩
def k881 : RootData := ⟨881,19800256⟩
def k929 : RootData := ⟨929,447880861⟩
def k937 : RootData := ⟨937,54386358⟩
def k953 : RootData := ⟨953,408870199⟩
def k977 : RootData := ⟨977,561203894⟩
def k1009 : RootData := ⟨1009,774624188⟩
def k1033 : RootData := ⟨1033,239771465⟩
def k1049 : RootData := ⟨1049,503631655⟩
def k1097 : RootData := ⟨1097,32470589⟩
def k1129 : RootData := ⟨1129,1082183320⟩
def k1153 : RootData := ⟨1153,478878826⟩
def k1193 : RootData := ⟨1193,112848780⟩
def k1201 : RootData := ⟨1201,1515860508⟩
def k1217 : RootData := ⟨1217,336311035⟩
def k1249 : RootData := ⟨1249,1002032394⟩
def k1289 : RootData := ⟨1289,1369761798⟩
def k1297 : RootData := ⟨1297,1228855626⟩
def k1321 : RootData := ⟨1321,1805661319⟩
def k1361 : RootData := ⟨1361,455951446⟩
def k1409 : RootData := ⟨1409,1502178651⟩
def k1433 : RootData := ⟨1433,1962672283⟩
def k1481 : RootData := ⟨1481,1536068849⟩
def k1489 : RootData := ⟨1489,1056900737⟩
def k1553 : RootData := ⟨1553,3099759374⟩
def k1601 : RootData := ⟨1601,3032254383⟩
def k1609 : RootData := ⟨1609,356257714⟩
def k1657 : RootData := ⟨1657,424957773⟩
def k1697 : RootData := ⟨1697,4611300817⟩
def k1721 : RootData := ⟨1721,4296762418⟩
def k1753 : RootData := ⟨1753,4672292126⟩
def k1777 : RootData := ⟨1777,4614323569⟩
def k1801 : RootData := ⟨1801,3457165905⟩
def k1873 : RootData := ⟨1873,5589426984⟩
def k1889 : RootData := ⟨1889,6111234156⟩
def k1913 : RootData := ⟨1913,2948972681⟩
def k1993 : RootData := ⟨1993,4117993364⟩
def k2017 : RootData := ⟨2017,6112578572⟩
def k2081 : RootData := ⟨2081,4400142450⟩
def k2089 : RootData := ⟨2089,4895259667⟩
def k2113 : RootData := ⟨2113,5373482832⟩
def k2129 : RootData := ⟨2129,8775063953⟩
def k2137 : RootData := ⟨2137,5948775183⟩
def k2153 : RootData := ⟨2153,6059999827⟩
def k2161 : RootData := ⟨2161,381074727⟩
def k2273 : RootData := ⟨2273,7627505635⟩
def k2281 : RootData := ⟨2281,8431783856⟩
def k2297 : RootData := ⟨2297,6947844832⟩
def k2377 : RootData := ⟨2377,8977041799⟩
def k2393 : RootData := ⟨2393,10226552446⟩
def k2417 : RootData := ⟨2417,11400857277⟩
def k2441 : RootData := ⟨2441,6912542287⟩
def k2473 : RootData := ⟨2473,6855367183⟩
def k2521 : RootData := ⟨2521,12545141535⟩
def k2593 : RootData := ⟨2593,10593375407⟩
def k2609 : RootData := ⟨2609,3800158763⟩
def k2617 : RootData := ⟨2617,3771621008⟩
def k2633 : RootData := ⟨2633,11849315345⟩
def k2657 : RootData := ⟨2657,13441307987⟩
def k2689 : RootData := ⟨2689,5111284121⟩
def k2713 : RootData := ⟨2713,2601240738⟩
def k2729 : RootData := ⟨2729,6062373478⟩
def k2753 : RootData := ⟨2753,14878787002⟩
def k2777 : RootData := ⟨2777,4479009191⟩
def k2801 : RootData := ⟨2801,6457882539⟩
def k2833 : RootData := ⟨2833,17013258988⟩
def k2857 : RootData := ⟨2857,8625001090⟩
def k2897 : RootData := ⟨2897,4464890484⟩
def k2953 : RootData := ⟨2953,2195739525⟩
def k2969 : RootData := ⟨2969,19755986728⟩
def k3001 : RootData := ⟨3001,13705521274⟩
def k3041 : RootData := ⟨3041,22455941969⟩
def k3049 : RootData := ⟨3049,10392560232⟩
def k3089 : RootData := ⟨3089,13434291849⟩
def k3121 : RootData := ⟨3121,7010065331⟩
def k3137 : RootData := ⟨3137,16640208188⟩
def k3169 : RootData := ⟨3169,1669006484⟩
def k3209 : RootData := ⟨3209,8955122065⟩
def k3217 : RootData := ⟨3217,11698901012⟩
def k3257 : RootData := ⟨3257,16684867651⟩
def k3313 : RootData := ⟨3313,8560786309⟩
def k3329 : RootData := ⟨3329,1208188061⟩
def k3361 : RootData := ⟨3361,6958106859⟩
def k3433 : RootData := ⟨3433,28485576789⟩
def k3449 : RootData := ⟨3449,34400426974⟩
def k3457 : RootData := ⟨3457,14240200568⟩
def k3529 : RootData := ⟨3529,28552589788⟩
def k3593 : RootData := ⟨3593,36682792427⟩
def k3617 : RootData := ⟨3617,11090473660⟩
def k3673 : RootData := ⟨3673,30150017832⟩
def k3697 : RootData := ⟨3697,20608500730⟩
def k3761 : RootData := ⟨3761,24386488325⟩
def k3769 : RootData := ⟨3769,15672493656⟩
def k3793 : RootData := ⟨3793,26582562469⟩
def k3833 : RootData := ⟨3833,29303591659⟩
def k3881 : RootData := ⟨3881,8277840815⟩
def k3889 : RootData := ⟨3889,40397698595⟩
def k3929 : RootData := ⟨3929,13017077890⟩
def k4001 : RootData := ⟨4001,59951993338⟩
def k4049 : RootData := ⟨4049,58112628044⟩
def k4057 : RootData := ⟨4057,58377519609⟩
def k4073 : RootData := ⟨4073,42937746361⟩
def k4129 : RootData := ⟨4129,8173847628⟩
def k4153 : RootData := ⟨4153,15663043054⟩
def k4177 : RootData := ⟨4177,15423941471⟩
def k4201 : RootData := ⟨4201,16415098275⟩
def k4217 : RootData := ⟨4217,30488626871⟩
def k4241 : RootData := ⟨4241,27054002981⟩
def k4273 : RootData := ⟨4273,27007271188⟩
def k4289 : RootData := ⟨4289,34098860883⟩
def k4297 : RootData := ⟨4297,7042792602⟩
def k4337 : RootData := ⟨4337,4754155122⟩
def k4409 : RootData := ⟨4409,9258061597⟩
def k4441 : RootData := ⟨4441,46014962981⟩
def k4457 : RootData := ⟨4457,29648458307⟩
def k4481 : RootData := ⟨4481,36093871191⟩
def k4513 : RootData := ⟨4513,71149794138⟩
def k4561 : RootData := ⟨4561,68000381689⟩
def k4649 : RootData := ⟨4649,2122228783⟩
def k4657 : RootData := ⟨4657,16478757056⟩
def k4673 : RootData := ⟨4673,86218222387⟩
def k4721 : RootData := ⟨4721,89111351754⟩
def k4729 : RootData := ⟨4729,100413825589⟩
def k4793 : RootData := ⟨4793,20156226798⟩
def k4801 : RootData := ⟨4801,10526599101⟩
def k4817 : RootData := ⟨4817,33348605278⟩
def k4889 : RootData := ⟨4889,64675914480⟩
def k4937 : RootData := ⟨4937,85232491520⟩
def k4969 : RootData := ⟨4969,111139029861⟩
def k4993 : RootData := ⟨4993,6901691548⟩
def k5009 : RootData := ⟨5009,121341237805⟩
def k5081 : RootData := ⟨5081,1439352045⟩
def k5113 : RootData := ⟨5113,77472330299⟩
def k5153 : RootData := ⟨5153,5490723765⟩
def k5209 : RootData := ⟨5209,104485485372⟩
def k5233 : RootData := ⟨5233,120938186628⟩
def k5273 : RootData := ⟨5273,58689256124⟩
def k5281 : RootData := ⟨5281,137155328729⟩
def k5297 : RootData := ⟨5297,49964544367⟩
def k5393 : RootData := ⟨5393,10547931212⟩
def k5417 : RootData := ⟨5417,113867540281⟩
def k5441 : RootData := ⟨5441,112682169879⟩
def k5449 : RootData := ⟨5449,104182177374⟩
def k5521 : RootData := ⟨5521,19269607270⟩
def k5569 : RootData := ⟨5569,14799657493⟩
def k5641 : RootData := ⟨5641,133149093971⟩
def k5657 : RootData := ⟨5657,73698999393⟩
def k5689 : RootData := ⟨5689,156502627750⟩
def k5737 : RootData := ⟨5737,114121051886⟩
def k5801 : RootData := ⟨5801,55494248720⟩
def k5849 : RootData := ⟨5849,149741292136⟩
def k5857 : RootData := ⟨5857,21919236902⟩
def k5881 : RootData := ⟨5881,102399918292⟩
def k5897 : RootData := ⟨5897,102935648951⟩
def k5953 : RootData := ⟨5953,144726164019⟩
def k6073 : RootData := ⟨6073,77408552469⟩
def k6089 : RootData := ⟨6089,100989150325⟩
def k6113 : RootData := ⟨6113,29750626881⟩
def k6121 : RootData := ⟨6121,219488854206⟩
def k6217 : RootData := ⟨6217,85153056985⟩
def k6257 : RootData := ⟨6257,5841592575⟩
def k6329 : RootData := ⟨6329,213153407087⟩
def k6337 : RootData := ⟨6337,175162325628⟩
def k6353 : RootData := ⟨6353,205175796032⟩
def k6361 : RootData := ⟨6361,133510478872⟩
def k6449 : RootData := ⟨6449,248705147526⟩
def k6473 : RootData := ⟨6473,5771003241⟩
def k6481 : RootData := ⟨6481,271695153368⟩
def k6521 : RootData := ⟨6521,271804416108⟩
def k6529 : RootData := ⟨6529,157299219744⟩
def k6553 : RootData := ⟨6553,63456883695⟩
def f2 : Simple := ⟨2,by norm_num⟩
def f17 : Simple := ⟨17,by norm_num⟩
def f41 : Simple := ⟨41,by norm_num⟩
def f73 : Simple := ⟨73,by norm_num⟩
def f89 : Simple := ⟨89,by norm_num⟩
def f97 : Simple := ⟨97,by norm_num⟩
def f113 : Simple := ⟨113,by norm_num⟩
def f137 : Simple := ⟨137,by norm_num⟩
def f193 : Simple := ⟨193,by norm_num⟩
def f233 : Simple := ⟨233,by norm_num⟩
def f241 : Simple := ⟨241,by norm_num⟩
def f257 : Simple := ⟨257,by norm_num⟩
def f281 : Simple := ⟨281,by norm_num⟩
def f313 : Simple := ⟨313,by norm_num⟩
def f337 : Simple := ⟨337,by norm_num⟩
def f353 : Simple := ⟨353,by norm_num⟩
def f401 : Simple := ⟨401,by norm_num⟩
def f409 : Simple := ⟨409,by norm_num⟩
def f433 : Simple := ⟨433,by norm_num⟩
def f449 : Simple := ⟨449,by norm_num⟩
def f457 : Simple := ⟨457,by norm_num⟩
def f521 : Simple := ⟨521,by norm_num⟩
def f569 : Simple := ⟨569,by norm_num⟩
def f577 : Simple := ⟨577,by norm_num⟩
def f593 : Simple := ⟨593,by norm_num⟩
def f601 : Simple := ⟨601,by norm_num⟩
def f617 : Simple := ⟨617,by norm_num⟩
def f641 : Simple := ⟨641,by norm_num⟩
def f673 : Simple := ⟨673,by norm_num⟩
def f761 : Simple := ⟨761,by norm_num⟩
def f769 : Simple := ⟨769,by norm_num⟩
def f809 : Simple := ⟨809,by norm_num⟩
def f857 : Simple := ⟨857,by norm_num⟩
def f881 : Simple := ⟨881,by norm_num⟩
def f929 : Simple := ⟨929,by norm_num⟩
def f937 : Simple := ⟨937,by norm_num⟩
def f953 : Simple := ⟨953,by norm_num⟩
def f977 : Simple := ⟨977,by norm_num⟩
def f1009 : Simple := ⟨1009,by norm_num⟩
def f1033 : Simple := ⟨1033,by norm_num⟩
def f1049 : Simple := ⟨1049,by norm_num⟩
def f1097 : Simple := ⟨1097,by norm_num⟩
def f1129 : Simple := ⟨1129,by norm_num⟩
def f1153 : Simple := ⟨1153,by norm_num⟩
def f1193 : Simple := ⟨1193,by norm_num⟩
def f1201 : Simple := ⟨1201,by norm_num⟩
def f1217 : Simple := ⟨1217,by norm_num⟩
def f1249 : Simple := ⟨1249,by norm_num⟩
def f1289 : Simple := ⟨1289,by norm_num⟩
def f1297 : Simple := ⟨1297,by norm_num⟩
def f1321 : Simple := ⟨1321,by norm_num⟩
def f1361 : Simple := ⟨1361,by norm_num⟩
def f1409 : Simple := ⟨1409,by norm_num⟩
def f1433 : Simple := ⟨1433,by norm_num⟩
def f1481 : Simple := ⟨1481,by norm_num⟩
def f1489 : Simple := ⟨1489,by norm_num⟩
def f1553 : Simple := ⟨1553,by norm_num⟩
def f1601 : Simple := ⟨1601,by norm_num⟩
def f1657 : Simple := ⟨1657,by norm_num⟩
def f1697 : Simple := ⟨1697,by norm_num⟩
def f1721 : Simple := ⟨1721,by norm_num⟩
def f1801 : Simple := ⟨1801,by norm_num⟩
def f1889 : Simple := ⟨1889,by norm_num⟩
def f1993 : Simple := ⟨1993,by norm_num⟩
def f2017 : Simple := ⟨2017,by norm_num⟩
def f2089 : Simple := ⟨2089,by norm_num⟩
def f2113 : Simple := ⟨2113,by norm_num⟩
def f2153 : Simple := ⟨2153,by norm_num⟩
def f2161 : Simple := ⟨2161,by norm_num⟩
def f2377 : Simple := ⟨2377,by norm_num⟩
def f2393 : Simple := ⟨2393,by norm_num⟩
def f2441 : Simple := ⟨2441,by norm_num⟩
def f2473 : Simple := ⟨2473,by norm_num⟩
def f2593 : Simple := ⟨2593,by norm_num⟩
def f2617 : Simple := ⟨2617,by norm_num⟩
def f2633 : Simple := ⟨2633,by norm_num⟩
def f2753 : Simple := ⟨2753,by norm_num⟩
def f2801 : Simple := ⟨2801,by norm_num⟩
def f2833 : Simple := ⟨2833,by norm_num⟩
def f2969 : Simple := ⟨2969,by norm_num⟩
def f3041 : Simple := ⟨3041,by norm_num⟩
def f3049 : Simple := ⟨3049,by norm_num⟩
def f3169 : Simple := ⟨3169,by norm_num⟩
def f3209 : Simple := ⟨3209,by norm_num⟩
def f3257 : Simple := ⟨3257,by norm_num⟩
def f3313 : Simple := ⟨3313,by norm_num⟩
def f3329 : Simple := ⟨3329,by norm_num⟩
def f3361 : Simple := ⟨3361,by norm_num⟩
def f3433 : Simple := ⟨3433,by norm_num⟩
def f3529 : Simple := ⟨3529,by norm_num⟩
def f3617 : Simple := ⟨3617,by norm_num⟩
def f3673 : Simple := ⟨3673,by norm_num⟩
def f3769 : Simple := ⟨3769,by norm_num⟩
def f3793 : Simple := ⟨3793,by norm_num⟩
def f3881 : Simple := ⟨3881,by norm_num⟩
def f4001 : Simple := ⟨4001,by norm_num⟩
def f4073 : Simple := ⟨4073,by norm_num⟩
def f4153 : Simple := ⟨4153,by norm_num⟩
def f4177 : Simple := ⟨4177,by norm_num⟩
def f4201 : Simple := ⟨4201,by norm_num⟩
def f4241 : Simple := ⟨4241,by norm_num⟩
def f4337 : Simple := ⟨4337,by norm_num⟩
def f4409 : Simple := ⟨4409,by norm_num⟩
def f4481 : Simple := ⟨4481,by norm_num⟩
def f4649 : Simple := ⟨4649,by norm_num⟩
def f4721 : Simple := ⟨4721,by norm_num⟩
def f4729 : Simple := ⟨4729,by norm_num⟩
def f4889 : Simple := ⟨4889,by norm_num⟩
def f4937 : Simple := ⟨4937,by norm_num⟩
def f4969 : Simple := ⟨4969,by norm_num⟩
def f4993 : Simple := ⟨4993,by norm_num⟩
def f5081 : Simple := ⟨5081,by norm_num⟩
def f5209 : Simple := ⟨5209,by norm_num⟩
def f5281 : Simple := ⟨5281,by norm_num⟩
def f5441 : Simple := ⟨5441,by norm_num⟩
def f5449 : Simple := ⟨5449,by norm_num⟩
def f5521 : Simple := ⟨5521,by norm_num⟩
def f5569 : Simple := ⟨5569,by norm_num⟩
def f5641 : Simple := ⟨5641,by norm_num⟩
def f5737 : Simple := ⟨5737,by norm_num⟩
def f6257 : Simple := ⟨6257,by norm_num⟩
def f6473 : Simple := ⟨6473,by norm_num⟩
def f6481 : Simple := ⟨6481,by norm_num⟩
def f6673 : Simple := ⟨6673,by norm_num⟩
def f6793 : Simple := ⟨6793,by norm_num⟩
def f6841 : Simple := ⟨6841,by norm_num⟩
def f6857 : Simple := ⟨6857,by norm_num⟩
def f7121 : Simple := ⟨7121,by norm_num⟩
def f7129 : Simple := ⟨7129,by norm_num⟩
def f7297 : Simple := ⟨7297,by norm_num⟩
def f7321 : Simple := ⟨7321,by norm_num⟩
def f7369 : Simple := ⟨7369,by norm_num⟩
def f7537 : Simple := ⟨7537,by norm_num⟩
def f7817 : Simple := ⟨7817,by norm_num⟩
def f8009 : Simple := ⟨8009,by norm_num⟩
def f8209 : Simple := ⟨8209,by norm_num⟩
def f8273 : Simple := ⟨8273,by norm_num⟩
def f8929 : Simple := ⟨8929,by norm_num⟩
def f9001 : Simple := ⟨9001,by norm_num⟩
def f9377 : Simple := ⟨9377,by norm_num⟩
def f9689 : Simple := ⟨9689,by norm_num⟩
def f9833 : Simple := ⟨9833,by norm_num⟩
def f10193 : Simple := ⟨10193,by norm_num⟩
def f10889 : Simple := ⟨10889,by norm_num⟩
def f11057 : Simple := ⟨11057,by norm_num⟩
def f11161 : Simple := ⟨11161,by norm_num⟩
def f11393 : Simple := ⟨11393,by norm_num⟩
def f11617 : Simple := ⟨11617,by norm_num⟩
def f11681 : Simple := ⟨11681,by norm_num⟩
def f12049 : Simple := ⟨12049,by norm_num⟩
def f12113 : Simple := ⟨12113,by norm_num⟩
def f12401 : Simple := ⟨12401,by norm_num⟩
def f12457 : Simple := ⟨12457,by norm_num⟩
def f12601 : Simple := ⟨12601,by norm_num⟩
def f12889 : Simple := ⟨12889,by norm_num⟩
def f12953 : Simple := ⟨12953,by norm_num⟩
def f13001 : Simple := ⟨13001,by norm_num⟩
def f13009 : Simple := ⟨13009,by norm_num⟩
def f13313 : Simple := ⟨13313,by norm_num⟩
def f13337 : Simple := ⟨13337,by norm_num⟩
def f13913 : Simple := ⟨13913,by norm_num⟩
def f14033 : Simple := ⟨14033,by norm_num⟩
def f14057 : Simple := ⟨14057,by norm_num⟩
def f14177 : Simple := ⟨14177,by norm_num⟩
def f14249 : Simple := ⟨14249,by norm_num⟩
def f14369 : Simple := ⟨14369,by norm_num⟩
def f14489 : Simple := ⟨14489,by norm_num⟩
def f14537 : Simple := ⟨14537,by norm_num⟩
def f14561 : Simple := ⟨14561,by norm_num⟩
def f14657 : Simple := ⟨14657,by norm_num⟩
def f14753 : Simple := ⟨14753,by norm_num⟩
def f14929 : Simple := ⟨14929,by norm_num⟩
def f15137 : Simple := ⟨15137,by norm_num⟩
def f11 : Simple := ⟨11,by norm_num⟩
def f23 : Simple := ⟨23,by norm_num⟩
def f16193 : Simple := ⟨16193,fromLucas 16193 5 [f2,f2,f2,f2,f2,f2,f11,f23] (by decide +kernel)⟩
def f13 : Simple := ⟨13,by norm_num⟩
def f79 : Simple := ⟨79,by norm_num⟩
def f16433 : Simple := ⟨16433,fromLucas 16433 3 [f2,f2,f2,f2,f13,f79] (by decide +kernel)⟩
def f3 : Simple := ⟨3,by norm_num⟩
def f347 : Simple := ⟨347,by norm_num⟩
def f16657 : Simple := ⟨16657,fromLucas 16657 5 [f2,f2,f2,f2,f3,f347] (by decide +kernel)⟩
def f16729 : Simple := ⟨16729,fromLucas 16729 13 [f2,f2,f2,f3,f17,f41] (by decide +kernel)⟩
def f29 : Simple := ⟨29,by norm_num⟩
def f16937 : Simple := ⟨16937,fromLucas 16937 3 [f2,f2,f2,f29,f73] (by decide +kernel)⟩
def f59 : Simple := ⟨59,by norm_num⟩
def f16993 : Simple := ⟨16993,fromLucas 16993 10 [f2,f2,f2,f2,f2,f3,f3,f59] (by decide +kernel)⟩
def f18217 : Simple := ⟨18217,fromLucas 18217 7 [f2,f2,f2,f3,f3,f11,f23] (by decide +kernel)⟩
def f7 : Simple := ⟨7,by norm_num⟩
def f109 : Simple := ⟨109,by norm_num⟩
def f18313 : Simple := ⟨18313,fromLucas 18313 10 [f2,f2,f2,f3,f7,f109] (by decide +kernel)⟩
def f18433 : Simple := ⟨18433,fromLucas 18433 5 [f2,f2,f2,f2,f2,f2,f2,f2,f2,f2,f2,f3,f3] (by decide +kernel)⟩
def f83 : Simple := ⟨83,by norm_num⟩
def f18593 : Simple := ⟨18593,fromLucas 18593 3 [f2,f2,f2,f2,f2,f7,f83] (by decide +kernel)⟩
def f18793 : Simple := ⟨18793,fromLucas 18793 5 [f2,f2,f2,f3,f3,f3,f3,f29] (by decide +kernel)⟩
def f197 : Simple := ⟨197,by norm_num⟩
def f18913 : Simple := ⟨18913,fromLucas 18913 7 [f2,f2,f2,f2,f2,f3,f197] (by decide +kernel)⟩
def f19273 : Simple := ⟨19273,fromLucas 19273 5 [f2,f2,f2,f3,f11,f73] (by decide +kernel)⟩
def f31 : Simple := ⟨31,by norm_num⟩
def f20089 : Simple := ⟨20089,fromLucas 20089 7 [f2,f2,f2,f3,f3,f3,f3,f31] (by decide +kernel)⟩
def f37 : Simple := ⟨37,by norm_num⟩
def f20129 : Simple := ⟨20129,fromLucas 20129 3 [f2,f2,f2,f2,f2,f17,f37] (by decide +kernel)⟩
def f5 : Simple := ⟨5,by norm_num⟩
def f101 : Simple := ⟨101,by norm_num⟩
def f20201 : Simple := ⟨20201,fromLucas 20201 6 [f2,f2,f2,f5,f5,f101] (by decide +kernel)⟩
def f47 : Simple := ⟨47,by norm_num⟩
def f20681 : Simple := ⟨20681,fromLucas 20681 3 [f2,f2,f2,f5,f11,f47] (by decide +kernel)⟩
def f461 : Simple := ⟨461,by norm_num⟩
def f22129 : Simple := ⟨22129,fromLucas 22129 19 [f2,f2,f2,f2,f3,f461] (by decide +kernel)⟩
def f22409 : Simple := ⟨22409,fromLucas 22409 3 [f2,f2,f2,f2801] (by decide +kernel)⟩
def f23297 : Simple := ⟨23297,fromLucas 23297 3 [f2,f2,f2,f2,f2,f2,f2,f2,f7,f13] (by decide +kernel)⟩
def f331 : Simple := ⟨331,by norm_num⟩
def f23833 : Simple := ⟨23833,fromLucas 23833 5 [f2,f2,f2,f3,f3,f331] (by decide +kernel)⟩
def f251 : Simple := ⟨251,by norm_num⟩
def f24097 : Simple := ⟨24097,fromLucas 24097 5 [f2,f2,f2,f2,f2,f3,f251] (by decide +kernel)⟩
def f24337 : Simple := ⟨24337,fromLucas 24337 5 [f2,f2,f2,f2,f3,f3,f13,f13] (by decide +kernel)⟩
def f3137 : Simple := ⟨3137,by norm_num⟩
def f25097 : Simple := ⟨25097,fromLucas 25097 3 [f2,f2,f2,f3137] (by decide +kernel)⟩
def f131 : Simple := ⟨131,by norm_num⟩
def f25153 : Simple := ⟨25153,fromLucas 25153 10 [f2,f2,f2,f2,f2,f2,f3,f131] (by decide +kernel)⟩
def f25673 : Simple := ⟨25673,fromLucas 25673 3 [f2,f2,f2,f3209] (by decide +kernel)⟩
def f43 : Simple := ⟨43,by norm_num⟩
def f25801 : Simple := ⟨25801,fromLucas 25801 7 [f2,f2,f2,f3,f5,f5,f43] (by decide +kernel)⟩
def f19 : Simple := ⟨19,by norm_num⟩
def f25841 : Simple := ⟨25841,fromLucas 25841 3 [f2,f2,f2,f2,f5,f17,f19] (by decide +kernel)⟩
def f541 : Simple := ⟨541,by norm_num⟩
def f25969 : Simple := ⟨25969,fromLucas 25969 7 [f2,f2,f2,f2,f3,f541] (by decide +kernel)⟩
def f3347 : Simple := ⟨3347,by norm_num⟩
def f26777 : Simple := ⟨26777,fromLucas 26777 3 [f2,f2,f2,f3347] (by decide +kernel)⟩
def f26833 : Simple := ⟨26833,fromLucas 26833 5 [f2,f2,f2,f2,f3,f13,f43] (by decide +kernel)⟩
def f27529 : Simple := ⟨27529,fromLucas 27529 7 [f2,f2,f2,f3,f31,f37] (by decide +kernel)⟩
def f439 : Simple := ⟨439,by norm_num⟩
def f28097 : Simple := ⟨28097,fromLucas 28097 3 [f2,f2,f2,f2,f2,f2,f439] (by decide +kernel)⟩
def f29009 : Simple := ⟨29009,fromLucas 29009 3 [f2,f2,f2,f2,f7,f7,f37] (by decide +kernel)⟩
def f29569 : Simple := ⟨29569,fromLucas 29569 17 [f2,f2,f2,f2,f2,f2,f2,f3,f7,f11] (by decide +kernel)⟩
def f29761 : Simple := ⟨29761,fromLucas 29761 17 [f2,f2,f2,f2,f2,f2,f3,f5,f31] (by decide +kernel)⟩
def f787 : Simple := ⟨787,by norm_num⟩
def f31481 : Simple := ⟨31481,fromLucas 31481 6 [f2,f2,f2,f5,f787] (by decide +kernel)⟩
def f4007 : Simple := ⟨4007,by norm_num⟩
def f32057 : Simple := ⟨32057,fromLucas 32057 3 [f2,f2,f2,f4007] (by decide +kernel)⟩
def f2083 : Simple := ⟨2083,by norm_num⟩
def f33329 : Simple := ⟨33329,fromLucas 33329 3 [f2,f2,f2,f2,f2083] (by decide +kernel)⟩
def f34337 : Simple := ⟨34337,fromLucas 34337 3 [f2,f2,f2,f2,f2,f29,f37] (by decide +kernel)⟩
def f877 : Simple := ⟨877,by norm_num⟩
def f35081 : Simple := ⟨35081,fromLucas 35081 3 [f2,f2,f2,f5,f877] (by decide +kernel)⟩
def f311 : Simple := ⟨311,by norm_num⟩
def f37321 : Simple := ⟨37321,fromLucas 37321 23 [f2,f2,f2,f3,f5,f311] (by decide +kernel)⟩
def f503 : Simple := ⟨503,by norm_num⟩
def f40241 : Simple := ⟨40241,fromLucas 40241 3 [f2,f2,f2,f2,f5,f503] (by decide +kernel)⟩
def f317 : Simple := ⟨317,by norm_num⟩
def f40577 : Simple := ⟨40577,fromLucas 40577 3 [f2,f2,f2,f2,f2,f2,f2,f317] (by decide +kernel)⟩
def f5147 : Simple := ⟨5147,by norm_num⟩
def f41177 : Simple := ⟨41177,fromLucas 41177 3 [f2,f2,f2,f5147] (by decide +kernel)⟩
def f1777 : Simple := ⟨1777,by norm_num⟩
def f42649 : Simple := ⟨42649,fromLucas 42649 11 [f2,f2,f2,f3,f1777] (by decide +kernel)⟩
def f229 : Simple := ⟨229,by norm_num⟩
def f43969 : Simple := ⟨43969,fromLucas 43969 11 [f2,f2,f2,f2,f2,f2,f3,f229] (by decide +kernel)⟩
def f797 : Simple := ⟨797,by norm_num⟩
def f44633 : Simple := ⟨44633,fromLucas 44633 3 [f2,f2,f2,f7,f797] (by decide +kernel)⟩
def f1979 : Simple := ⟨1979,by norm_num⟩
def f47497 : Simple := ⟨47497,fromLucas 47497 5 [f2,f2,f2,f3,f1979] (by decide +kernel)⟩
def f3187 : Simple := ⟨3187,by norm_num⟩
def f50993 : Simple := ⟨50993,fromLucas 50993 3 [f2,f2,f2,f2,f3187] (by decide +kernel)⟩
def f52057 : Simple := ⟨52057,fromLucas 52057 7 [f2,f2,f2,f3,f3,f3,f241] (by decide +kernel)⟩
def f52249 : Simple := ⟨52249,fromLucas 52249 13 [f2,f2,f2,f3,f7,f311] (by decide +kernel)⟩
def f52433 : Simple := ⟨52433,fromLucas 52433 3 [f2,f2,f2,f2,f29,f113] (by decide +kernel)⟩
def f6569 : Simple := ⟨6569,by norm_num⟩
def f52553 : Simple := ⟨52553,fromLucas 52553 3 [f2,f2,f2,f6569] (by decide +kernel)⟩
def f2357 : Simple := ⟨2357,by norm_num⟩
def f56569 : Simple := ⟨56569,fromLucas 56569 11 [f2,f2,f2,f3,f2357] (by decide +kernel)⟩
def f127 : Simple := ⟨127,by norm_num⟩
def f56897 : Simple := ⟨56897,fromLucas 56897 5 [f2,f2,f2,f2,f2,f2,f7,f127] (by decide +kernel)⟩
def f3637 : Simple := ⟨3637,by norm_num⟩
def f58193 : Simple := ⟨58193,fromLucas 58193 3 [f2,f2,f2,f2,f3637] (by decide +kernel)⟩
def f643 : Simple := ⟨643,by norm_num⟩
def f61729 : Simple := ⟨61729,fromLucas 61729 7 [f2,f2,f2,f2,f2,f3,f643] (by decide +kernel)⟩
def f66601 : Simple := ⟨66601,fromLucas 66601 7 [f2,f2,f2,f3,f3,f5,f5,f37] (by decide +kernel)⟩
def f269 : Simple := ⟨269,by norm_num⟩
def f66713 : Simple := ⟨66713,fromLucas 66713 3 [f2,f2,f2,f31,f269] (by decide +kernel)⟩
def f68041 : Simple := ⟨68041,fromLucas 68041 22 [f2,f2,f2,f3,f3,f3,f3,f3,f5,f7] (by decide +kernel)⟩
def f68209 : Simple := ⟨68209,fromLucas 68209 13 [f2,f2,f2,f2,f3,f7,f7,f29] (by decide +kernel)⟩
def f69401 : Simple := ⟨69401,fromLucas 69401 6 [f2,f2,f2,f5,f5,f347] (by decide +kernel)⟩
def f70849 : Simple := ⟨70849,fromLucas 70849 17 [f2,f2,f2,f2,f2,f2,f3,f3,f3,f41] (by decide +kernel)⟩
def f72353 : Simple := ⟨72353,fromLucas 72353 3 [f2,f2,f2,f2,f2,f7,f17,f19] (by decide +kernel)⟩
def f72577 : Simple := ⟨72577,fromLucas 72577 5 [f2,f2,f2,f2,f2,f2,f2,f3,f3,f3,f3,f7] (by decide +kernel)⟩
def f4597 : Simple := ⟨4597,by norm_num⟩
def f73553 : Simple := ⟨73553,fromLucas 73553 3 [f2,f2,f2,f2,f4597] (by decide +kernel)⟩
def f9461 : Simple := ⟨9461,by norm_num⟩
def f75689 : Simple := ⟨75689,fromLucas 75689 3 [f2,f2,f2,f9461] (by decide +kernel)⟩
def f79201 : Simple := ⟨79201,fromLucas 79201 13 [f2,f2,f2,f2,f2,f3,f3,f5,f5,f11] (by decide +kernel)⟩
def f80737 : Simple := ⟨80737,fromLucas 80737 7 [f2,f2,f2,f2,f2,f3,f29,f29] (by decide +kernel)⟩
def f82793 : Simple := ⟨82793,fromLucas 82793 3 [f2,f2,f2,f79,f131] (by decide +kernel)⟩
def f84521 : Simple := ⟨84521,fromLucas 84521 3 [f2,f2,f2,f5,f2113] (by decide +kernel)⟩
def f61 : Simple := ⟨61,by norm_num⟩
def f84913 : Simple := ⟨84913,fromLucas 84913 5 [f2,f2,f2,f2,f3,f29,f61] (by decide +kernel)⟩
def f733 : Simple := ⟨733,by norm_num⟩
def f87961 : Simple := ⟨87961,fromLucas 87961 14 [f2,f2,f2,f3,f5,f733] (by decide +kernel)⟩
def f359 : Simple := ⟨359,by norm_num⟩
def f94777 : Simple := ⟨94777,fromLucas 94777 10 [f2,f2,f2,f3,f11,f359] (by decide +kernel)⟩
def f4057 : Simple := ⟨4057,by norm_num⟩
def f97369 : Simple := ⟨97369,fromLucas 97369 7 [f2,f2,f2,f3,f4057] (by decide +kernel)⟩
def f613 : Simple := ⟨613,by norm_num⟩
def f98081 : Simple := ⟨98081,fromLucas 98081 6 [f2,f2,f2,f2,f2,f5,f613] (by decide +kernel)⟩
def f419 : Simple := ⟨419,by norm_num⟩
def f103913 : Simple := ⟨103913,fromLucas 103913 3 [f2,f2,f2,f31,f419] (by decide +kernel)⟩
def f71 : Simple := ⟨71,by norm_num⟩
def f106217 : Simple := ⟨106217,fromLucas 106217 3 [f2,f2,f2,f11,f17,f71] (by decide +kernel)⟩
def f113921 : Simple := ⟨113921,fromLucas 113921 3 [f2,f2,f2,f2,f2,f2,f2,f2,f5,f89] (by decide +kernel)⟩
def f67 : Simple := ⟨67,by norm_num⟩
def f118457 : Simple := ⟨118457,fromLucas 118457 5 [f2,f2,f2,f13,f17,f67] (by decide +kernel)⟩
def f263 : Simple := ⟨263,by norm_num⟩
def f119929 : Simple := ⟨119929,fromLucas 119929 7 [f2,f2,f2,f3,f19,f263] (by decide +kernel)⟩
def f709 : Simple := ⟨709,by norm_num⟩
def f130457 : Simple := ⟨130457,fromLucas 130457 3 [f2,f2,f2,f23,f709] (by decide +kernel)⟩
def f133481 : Simple := ⟨133481,fromLucas 133481 3 [f2,f2,f2,f5,f47,f71] (by decide +kernel)⟩
def f145633 : Simple := ⟨145633,fromLucas 145633 7 [f2,f2,f2,f2,f2,f3,f37,f41] (by decide +kernel)⟩
def f160481 : Simple := ⟨160481,fromLucas 160481 3 [f2,f2,f2,f2,f2,f5,f17,f59] (by decide +kernel)⟩
def f162553 : Simple := ⟨162553,fromLucas 162553 10 [f2,f2,f2,f3,f13,f521] (by decide +kernel)⟩
def f169249 : Simple := ⟨169249,fromLucas 169249 13 [f2,f2,f2,f2,f2,f3,f41,f43] (by decide +kernel)⟩
def f169681 : Simple := ⟨169681,fromLucas 169681 22 [f2,f2,f2,f2,f3,f5,f7,f101] (by decide +kernel)⟩
def f151 : Simple := ⟨151,by norm_num⟩
def f22349 : Simple := ⟨22349,fromLucas 22349 2 [f2,f2,f37,f151] (by decide +kernel)⟩
def f178793 : Simple := ⟨178793,fromLucas 178793 3 [f2,f2,f2,f22349] (by decide +kernel)⟩
def f599 : Simple := ⟨599,by norm_num⟩
def f186889 : Simple := ⟨186889,fromLucas 186889 7 [f2,f2,f2,f3,f13,f599] (by decide +kernel)⟩
def f563 : Simple := ⟨563,by norm_num⟩
def f189169 : Simple := ⟨189169,fromLucas 189169 17 [f2,f2,f2,f2,f3,f7,f563] (by decide +kernel)⟩
def f7993 : Simple := ⟨7993,by norm_num⟩
def f191833 : Simple := ⟨191833,fromLucas 191833 5 [f2,f2,f2,f3,f7993] (by decide +kernel)⟩
def f194569 : Simple := ⟨194569,fromLucas 194569 13 [f2,f2,f2,f3,f11,f11,f67] (by decide +kernel)⟩
def f2447 : Simple := ⟨2447,by norm_num⟩
def f195761 : Simple := ⟨195761,fromLucas 195761 3 [f2,f2,f2,f2,f5,f2447] (by decide +kernel)⟩
def f196657 : Simple := ⟨196657,fromLucas 196657 7 [f2,f2,f2,f2,f3,f17,f241] (by decide +kernel)⟩
def f199921 : Simple := ⟨199921,fromLucas 199921 11 [f2,f2,f2,f2,f3,f5,f7,f7,f17] (by decide +kernel)⟩
def f207401 : Simple := ⟨207401,fromLucas 207401 3 [f2,f2,f2,f5,f5,f17,f61] (by decide +kernel)⟩
def f2389 : Simple := ⟨2389,by norm_num⟩
def f210233 : Simple := ⟨210233,fromLucas 210233 3 [f2,f2,f2,f11,f2389] (by decide +kernel)⟩
def f223 : Simple := ⟨223,by norm_num⟩
def f228353 : Simple := ⟨228353,fromLucas 228353 3 [f2,f2,f2,f2,f2,f2,f2,f2,f2,f2,f223] (by decide +kernel)⟩
def f631 : Simple := ⟨631,by norm_num⟩
def f29027 : Simple := ⟨29027,fromLucas 29027 2 [f2,f23,f631] (by decide +kernel)⟩
def f232217 : Simple := ⟨232217,fromLucas 232217 3 [f2,f2,f2,f29027] (by decide +kernel)⟩
def f239 : Simple := ⟨239,by norm_num⟩
def f235177 : Simple := ⟨235177,fromLucas 235177 5 [f2,f2,f2,f3,f41,f239] (by decide +kernel)⟩
def f241793 : Simple := ⟨241793,fromLucas 241793 3 [f2,f2,f2,f2,f2,f2,f2,f1889] (by decide +kernel)⟩
def f245521 : Simple := ⟨245521,fromLucas 245521 14 [f2,f2,f2,f2,f3,f3,f5,f11,f31] (by decide +kernel)⟩
def f260569 : Simple := ⟨260569,fromLucas 260569 17 [f2,f2,f2,f3,f3,f7,f11,f47] (by decide +kernel)⟩
def f288241 : Simple := ⟨288241,fromLucas 288241 13 [f2,f2,f2,f2,f3,f5,f1201] (by decide +kernel)⟩
def f1019 : Simple := ⟨1019,by norm_num⟩
def f293473 : Simple := ⟨293473,fromLucas 293473 5 [f2,f2,f2,f2,f2,f3,f3,f1019] (by decide +kernel)⟩
def f199 : Simple := ⟨199,by norm_num⟩
def f308849 : Simple := ⟨308849,fromLucas 308849 3 [f2,f2,f2,f2,f97,f199] (by decide +kernel)⟩
def f321329 : Simple := ⟨321329,fromLucas 321329 3 [f2,f2,f2,f2,f7,f19,f151] (by decide +kernel)⟩
def f347201 : Simple := ⟨347201,fromLucas 347201 12 [f2,f2,f2,f2,f2,f2,f5,f5,f7,f31] (by decide +kernel)⟩
def f163 : Simple := ⟨163,by norm_num⟩
def f352081 : Simple := ⟨352081,fromLucas 352081 13 [f2,f2,f2,f2,f3,f3,f3,f5,f163] (by decide +kernel)⟩
def f363889 : Simple := ⟨363889,fromLucas 363889 13 [f2,f2,f2,f2,f3,f3,f7,f19,f19] (by decide +kernel)⟩
def f379849 : Simple := ⟨379849,fromLucas 379849 11 [f2,f2,f2,f3,f7,f7,f17,f19] (by decide +kernel)⟩
def f379913 : Simple := ⟨379913,fromLucas 379913 3 [f2,f2,f2,f13,f13,f281] (by decide +kernel)⟩
def f53 : Simple := ⟨53,by norm_num⟩
def f380753 : Simple := ⟨380753,fromLucas 380753 3 [f2,f2,f2,f2,f53,f449] (by decide +kernel)⟩
def f103 : Simple := ⟨103,by norm_num⟩
def f16069 : Simple := ⟨16069,fromLucas 16069 2 [f2,f2,f3,f13,f103] (by decide +kernel)⟩
def f385657 : Simple := ⟨385657,fromLucas 385657 5 [f2,f2,f2,f3,f16069] (by decide +kernel)⟩
def f179 : Simple := ⟨179,by norm_num⟩
def f421009 : Simple := ⟨421009,fromLucas 421009 31 [f2,f2,f2,f2,f3,f7,f7,f179] (by decide +kernel)⟩
def f426073 : Simple := ⟨426073,fromLucas 426073 5 [f2,f2,f2,f3,f41,f433] (by decide +kernel)⟩
def f18289 : Simple := ⟨18289,fromLucas 18289 13 [f2,f2,f2,f2,f3,f3,f127] (by decide +kernel)⟩
def f438937 : Simple := ⟨438937,fromLucas 438937 13 [f2,f2,f2,f3,f18289] (by decide +kernel)⟩
def f473089 : Simple := ⟨473089,fromLucas 473089 29 [f2,f2,f2,f2,f2,f2,f2,f2,f2,f2,f2,f3,f7,f11] (by decide +kernel)⟩
def f473929 : Simple := ⟨473929,fromLucas 473929 19 [f2,f2,f2,f3,f7,f7,f13,f31] (by decide +kernel)⟩
def f496289 : Simple := ⟨496289,fromLucas 496289 3 [f2,f2,f2,f2,f2,f13,f1193] (by decide +kernel)⟩
def f107 : Simple := ⟨107,by norm_num⟩
def f511033 : Simple := ⟨511033,fromLucas 511033 5 [f2,f2,f2,f3,f107,f199] (by decide +kernel)⟩
def f1303 : Simple := ⟨1303,by norm_num⟩
def f521201 : Simple := ⟨521201,fromLucas 521201 3 [f2,f2,f2,f2,f5,f5,f1303] (by decide +kernel)⟩
def f526441 : Simple := ⟨526441,fromLucas 526441 13 [f2,f2,f2,f3,f5,f41,f107] (by decide +kernel)⟩
def f527489 : Simple := ⟨527489,fromLucas 527489 3 [f2,f2,f2,f2,f2,f2,f2,f13,f317] (by decide +kernel)⟩
def f533353 : Simple := ⟨533353,fromLucas 533353 10 [f2,f2,f2,f3,f71,f313] (by decide +kernel)⟩
def f1607 : Simple := ⟨1607,by norm_num⟩
def f552809 : Simple := ⟨552809,fromLucas 552809 3 [f2,f2,f2,f43,f1607] (by decide +kernel)⟩
def f277 : Simple := ⟨277,by norm_num⟩
def f582809 : Simple := ⟨582809,fromLucas 582809 3 [f2,f2,f2,f263,f277] (by decide +kernel)⟩
def f38039 : Simple := ⟨38039,fromLucas 38039 7 [f2,f7,f11,f13,f19] (by decide +kernel)⟩
def f76079 : Simple := ⟨76079,fromLucas 76079 11 [f2,f38039] (by decide +kernel)⟩
def f608633 : Simple := ⟨608633,fromLucas 608633 3 [f2,f2,f2,f76079] (by decide +kernel)⟩
def f653617 : Simple := ⟨653617,fromLucas 653617 7 [f2,f2,f2,f2,f3,f3,f3,f17,f89] (by decide +kernel)⟩
def f227 : Simple := ⟨227,by norm_num⟩
def f730033 : Simple := ⟨730033,fromLucas 730033 5 [f2,f2,f2,f2,f3,f67,f227] (by decide +kernel)⟩
def f752009 : Simple := ⟨752009,fromLucas 752009 3 [f2,f2,f2,f23,f61,f67] (by decide +kernel)⟩
def f8887 : Simple := ⟨8887,by norm_num⟩
def f782057 : Simple := ⟨782057,fromLucas 782057 3 [f2,f2,f2,f11,f8887] (by decide +kernel)⟩
def f181 : Simple := ⟨181,by norm_num⟩
def f794953 : Simple := ⟨794953,fromLucas 794953 5 [f2,f2,f2,f3,f3,f61,f181] (by decide +kernel)⟩
def f832969 : Simple := ⟨832969,fromLucas 832969 13 [f2,f2,f2,f3,f3,f23,f503] (by decide +kernel)⟩
def f907969 : Simple := ⟨907969,fromLucas 907969 7 [f2,f2,f2,f2,f2,f2,f3,f4729] (by decide +kernel)⟩
def f28559 : Simple := ⟨28559,fromLucas 28559 11 [f2,f109,f131] (by decide +kernel)⟩
def f913889 : Simple := ⟨913889,fromLucas 913889 3 [f2,f2,f2,f2,f2,f28559] (by decide +kernel)⟩
def f38447 : Simple := ⟨38447,fromLucas 38447 5 [f2,f47,f409] (by decide +kernel)⟩
def f922729 : Simple := ⟨922729,fromLucas 922729 7 [f2,f2,f2,f3,f38447] (by decide +kernel)⟩
def f943153 : Simple := ⟨943153,fromLucas 943153 5 [f2,f2,f2,f2,f3,f7,f7,f401] (by decide +kernel)⟩
def f211 : Simple := ⟨211,by norm_num⟩
def f962161 : Simple := ⟨962161,fromLucas 962161 11 [f2,f2,f2,f2,f3,f5,f19,f211] (by decide +kernel)⟩
def f970433 : Simple := ⟨970433,fromLucas 970433 3 [f2,f2,f2,f2,f2,f2,f59,f257] (by decide +kernel)⟩
def f1787 : Simple := ⟨1787,by norm_num⟩
def f1000721 : Simple := ⟨1000721,fromLucas 1000721 6 [f2,f2,f2,f2,f5,f7,f1787] (by decide +kernel)⟩
def f1029001 : Simple := ⟨1029001,fromLucas 1029001 11 [f2,f2,f2,f3,f5,f5,f5,f7,f7,f7] (by decide +kernel)⟩
def f149 : Simple := ⟨149,by norm_num⟩
def f146021 : Simple := ⟨146021,fromLucas 146021 2 [f2,f2,f5,f7,f7,f149] (by decide +kernel)⟩
def f1168169 : Simple := ⟨1168169,fromLucas 1168169 3 [f2,f2,f2,f146021] (by decide +kernel)⟩
def f1226209 : Simple := ⟨1226209,fromLucas 1226209 7 [f2,f2,f2,f2,f2,f3,f53,f241] (by decide +kernel)⟩
def f162779 : Simple := ⟨162779,fromLucas 162779 6 [f2,f7,f7,f11,f151] (by decide +kernel)⟩
def f1302233 : Simple := ⟨1302233,fromLucas 1302233 3 [f2,f2,f2,f162779] (by decide +kernel)⟩
def f167 : Simple := ⟨167,by norm_num⟩
def f54443 : Simple := ⟨54443,fromLucas 54443 2 [f2,f163,f167] (by decide +kernel)⟩
def f1306633 : Simple := ⟨1306633,fromLucas 1306633 5 [f2,f2,f2,f3,f54443] (by decide +kernel)⟩
def f2297 : Simple := ⟨2297,by norm_num⟩
def f1323073 : Simple := ⟨1323073,fromLucas 1323073 5 [f2,f2,f2,f2,f2,f2,f3,f3,f2297] (by decide +kernel)⟩
def f3943 : Simple := ⟨3943,by norm_num⟩
def f1324849 : Simple := ⟨1324849,fromLucas 1324849 26 [f2,f2,f2,f2,f3,f7,f3943] (by decide +kernel)⟩
def f2879 : Simple := ⟨2879,by norm_num⟩
def f1381921 : Simple := ⟨1381921,fromLucas 1381921 13 [f2,f2,f2,f2,f2,f3,f5,f2879] (by decide +kernel)⟩
def f1480313 : Simple := ⟨1480313,fromLucas 1480313 3 [f2,f2,f2,f31,f47,f127] (by decide +kernel)⟩
def f491 : Simple := ⟨491,by norm_num⟩
def f1496569 : Simple := ⟨1496569,fromLucas 1496569 11 [f2,f2,f2,f3,f127,f491] (by decide +kernel)⟩
def f1535353 : Simple := ⟨1535353,fromLucas 1535353 5 [f2,f2,f2,f3,f7,f13,f19,f37] (by decide +kernel)⟩
def f4273 : Simple := ⟨4273,by norm_num⟩
def f1538281 : Simple := ⟨1538281,fromLucas 1538281 14 [f2,f2,f2,f3,f3,f5,f4273] (by decide +kernel)⟩
def f1545097 : Simple := ⟨1545097,fromLucas 1545097 10 [f2,f2,f2,f3,f7,f17,f541] (by decide +kernel)⟩
def f1571761 : Simple := ⟨1571761,fromLucas 1571761 31 [f2,f2,f2,f2,f3,f3,f5,f37,f59] (by decide +kernel)⟩
def f10151 : Simple := ⟨10151,by norm_num⟩
def f1705369 : Simple := ⟨1705369,fromLucas 1705369 17 [f2,f2,f2,f3,f7,f10151] (by decide +kernel)⟩
def f4003 : Simple := ⟨4003,by norm_num⟩
def f24019 : Simple := ⟨24019,fromLucas 24019 2 [f2,f3,f4003] (by decide +kernel)⟩
def f1729369 : Simple := ⟨1729369,fromLucas 1729369 7 [f2,f2,f2,f3,f3,f24019] (by decide +kernel)⟩
def f11083 : Simple := ⟨11083,by norm_num⟩
def f1773281 : Simple := ⟨1773281,fromLucas 1773281 3 [f2,f2,f2,f2,f2,f5,f11083] (by decide +kernel)⟩
def f1803001 : Simple := ⟨1803001,fromLucas 1803001 11 [f2,f2,f2,f3,f5,f5,f5,f601] (by decide +kernel)⟩
def f1848169 : Simple := ⟨1848169,fromLucas 1848169 17 [f2,f2,f2,f3,f3,f7,f19,f193] (by decide +kernel)⟩
def f13633 : Simple := ⟨13633,by norm_num⟩
def f1854089 : Simple := ⟨1854089,fromLucas 1854089 3 [f2,f2,f2,f17,f13633] (by decide +kernel)⟩
def f1960201 : Simple := ⟨1960201,fromLucas 1960201 7 [f2,f2,f2,f3,f3,f3,f3,f5,f5,f11,f11] (by decide +kernel)⟩
def f1163 : Simple := ⟨1163,by norm_num⟩
def f2046881 : Simple := ⟨2046881,fromLucas 2046881 6 [f2,f2,f2,f2,f2,f5,f11,f1163] (by decide +kernel)⟩
def f2101249 : Simple := ⟨2101249,fromLucas 2101249 7 [f2,f2,f2,f2,f2,f2,f2,f2,f2,f2,f2,f2,f3,f3,f3,f19] (by decide +kernel)⟩
def f2158577 : Simple := ⟨2158577,fromLucas 2158577 3 [f2,f2,f2,f2,f7,f19273] (by decide +kernel)⟩
def f2777 : Simple := ⟨2777,by norm_num⟩
def f2288249 : Simple := ⟨2288249,fromLucas 2288249 3 [f2,f2,f2,f103,f2777] (by decide +kernel)⟩
def f2345017 : Simple := ⟨2345017,fromLucas 2345017 5 [f2,f2,f2,f3,f199,f491] (by decide +kernel)⟩
def f1487 : Simple := ⟨1487,by norm_num⟩
def f98143 : Simple := ⟨98143,fromLucas 98143 5 [f2,f3,f11,f1487] (by decide +kernel)⟩
def f2355433 : Simple := ⟨2355433,fromLucas 2355433 5 [f2,f2,f2,f3,f98143] (by decide +kernel)⟩
def f109063 : Simple := ⟨109063,fromLucas 109063 6 [f2,f3,f3,f73,f83] (by decide +kernel)⟩
def f2617513 : Simple := ⟨2617513,fromLucas 2617513 5 [f2,f2,f2,f3,f109063] (by decide +kernel)⟩
def f2620073 : Simple := ⟨2620073,fromLucas 2620073 5 [f2,f2,f2,f7,f13,f59,f61] (by decide +kernel)⟩
def f4639 : Simple := ⟨4639,by norm_num⟩
def f2634953 : Simple := ⟨2634953,fromLucas 2634953 3 [f2,f2,f2,f71,f4639] (by decide +kernel)⟩
def f5839 : Simple := ⟨5839,by norm_num⟩
def f2756009 : Simple := ⟨2756009,fromLucas 2756009 3 [f2,f2,f2,f59,f5839] (by decide +kernel)⟩
def f38953 : Simple := ⟨38953,fromLucas 38953 5 [f2,f2,f2,f3,f3,f541] (by decide +kernel)⟩
def f2804617 : Simple := ⟨2804617,fromLucas 2804617 5 [f2,f2,f2,f3,f3,f38953] (by decide +kernel)⟩
def f467 : Simple := ⟨467,by norm_num⟩
def f40163 : Simple := ⟨40163,fromLucas 40163 2 [f2,f43,f467] (by decide +kernel)⟩
def f2891737 : Simple := ⟨2891737,fromLucas 2891737 11 [f2,f2,f2,f3,f3,f40163] (by decide +kernel)⟩
def f3020873 : Simple := ⟨3020873,fromLucas 3020873 3 [f2,f2,f2,f29,f29,f449] (by decide +kernel)⟩
def f757 : Simple := ⟨757,by norm_num⟩
def f193793 : Simple := ⟨193793,fromLucas 193793 3 [f2,f2,f2,f2,f2,f2,f2,f2,f757] (by decide +kernel)⟩
def f387587 : Simple := ⟨387587,fromLucas 387587 2 [f2,f193793] (by decide +kernel)⟩
def f3100697 : Simple := ⟨3100697,fromLucas 3100697 3 [f2,f2,f2,f387587] (by decide +kernel)⟩
def f3295441 : Simple := ⟨3295441,fromLucas 3295441 11 [f2,f2,f2,f2,f3,f3,f5,f23,f199] (by decide +kernel)⟩
def f3534337 : Simple := ⟨3534337,fromLucas 3534337 5 [f2,f2,f2,f2,f2,f2,f2,f2,f2,f3,f3,f13,f59] (by decide +kernel)⟩
def f307 : Simple := ⟨307,by norm_num⟩
def f3696281 : Simple := ⟨3696281,fromLucas 3696281 3 [f2,f2,f2,f5,f7,f43,f307] (by decide +kernel)⟩
def f397 : Simple := ⟨397,by norm_num⟩
def f125453 : Simple := ⟨125453,fromLucas 125453 2 [f2,f2,f79,f397] (by decide +kernel)⟩
def f4014497 : Simple := ⟨4014497,fromLucas 4014497 3 [f2,f2,f2,f2,f2,f125453] (by decide +kernel)⟩
def f11159 : Simple := ⟨11159,by norm_num⟩
def f4106513 : Simple := ⟨4106513,fromLucas 4106513 3 [f2,f2,f2,f2,f23,f11159] (by decide +kernel)⟩
def f4338569 : Simple := ⟨4338569,fromLucas 4338569 3 [f2,f2,f2,f13,f13,f3209] (by decide +kernel)⟩
def f6101 : Simple := ⟨6101,by norm_num⟩
def f4441529 : Simple := ⟨4441529,fromLucas 4441529 3 [f2,f2,f2,f7,f13,f6101] (by decide +kernel)⟩
def f139 : Simple := ⟨139,by norm_num⟩
def f4723777 : Simple := ⟨4723777,fromLucas 4723777 10 [f2,f2,f2,f2,f2,f2,f3,f3,f59,f139] (by decide +kernel)⟩
def f911 : Simple := ⟨911,by norm_num⟩
def f4729913 : Simple := ⟨4729913,fromLucas 4729913 3 [f2,f2,f2,f11,f59,f911] (by decide +kernel)⟩
def f4806649 : Simple := ⟨4806649,fromLucas 4806649 23 [f2,f2,f2,f3,f3,f3,f7,f11,f17,f17] (by decide +kernel)⟩
def f14029 : Simple := ⟨14029,by norm_num⟩
def f4938209 : Simple := ⟨4938209,fromLucas 4938209 3 [f2,f2,f2,f2,f2,f11,f14029] (by decide +kernel)⟩
def f10177 : Simple := ⟨10177,by norm_num⟩
def f40709 : Simple := ⟨40709,fromLucas 40709 2 [f2,f2,f10177] (by decide +kernel)⟩
def f5210753 : Simple := ⟨5210753,fromLucas 5210753 3 [f2,f2,f2,f2,f2,f2,f2,f40709] (by decide +kernel)⟩
def f5438401 : Simple := ⟨5438401,fromLucas 5438401 21 [f2,f2,f2,f2,f2,f2,f3,f5,f5,f11,f103] (by decide +kernel)⟩
def f1973 : Simple := ⟨1973,by norm_num⟩
def f6155761 : Simple := ⟨6155761,fromLucas 6155761 7 [f2,f2,f2,f2,f3,f5,f13,f1973] (by decide +kernel)⟩
def f6211297 : Simple := ⟨6211297,fromLucas 6211297 5 [f2,f2,f2,f2,f2,f3,f3,f3,f7,f13,f79] (by decide +kernel)⟩
def f661 : Simple := ⟨661,by norm_num⟩
def f6551833 : Simple := ⟨6551833,fromLucas 6551833 5 [f2,f2,f2,f3,f7,f59,f661] (by decide +kernel)⟩
def f8263 : Simple := ⟨8263,by norm_num⟩
def f33053 : Simple := ⟨33053,fromLucas 33053 2 [f2,f2,f8263] (by decide +kernel)⟩
def f6610601 : Simple := ⟨6610601,fromLucas 6610601 3 [f2,f2,f2,f5,f5,f33053] (by decide +kernel)⟩
def f4091 : Simple := ⟨4091,by norm_num⟩
def f24547 : Simple := ⟨24547,fromLucas 24547 2 [f2,f3,f4091] (by decide +kernel)⟩
def f834599 : Simple := ⟨834599,fromLucas 834599 19 [f2,f17,f24547] (by decide +kernel)⟩
def f6676793 : Simple := ⟨6676793,fromLucas 6676793 3 [f2,f2,f2,f834599] (by decide +kernel)⟩
def f1087 : Simple := ⟨1087,by norm_num⟩
def f6808969 : Simple := ⟨6808969,fromLucas 6808969 7 [f2,f2,f2,f3,f3,f3,f29,f1087] (by decide +kernel)⟩
def f431 : Simple := ⟨431,by norm_num⟩
def f7447681 : Simple := ⟨7447681,fromLucas 7447681 7 [f2,f2,f2,f2,f2,f2,f2,f3,f3,f3,f5,f431] (by decide +kernel)⟩
def f557 : Simple := ⟨557,by norm_num⟩
def f26737 : Simple := ⟨26737,fromLucas 26737 10 [f2,f2,f2,f2,f3,f557] (by decide +kernel)⟩
def f7700257 : Simple := ⟨7700257,fromLucas 7700257 5 [f2,f2,f2,f2,f2,f3,f3,f26737] (by decide +kernel)⟩
def f15217 : Simple := ⟨15217,by norm_num⟩
def f60869 : Simple := ⟨60869,fromLucas 60869 2 [f2,f2,f15217] (by decide +kernel)⟩
def f7791233 : Simple := ⟨7791233,fromLucas 7791233 3 [f2,f2,f2,f2,f2,f2,f2,f60869] (by decide +kernel)⟩
def f2543 : Simple := ⟨2543,by norm_num⟩
def f8300353 : Simple := ⟨8300353,fromLucas 8300353 5 [f2,f2,f2,f2,f2,f2,f3,f17,f2543] (by decide +kernel)⟩
def f463 : Simple := ⟨463,by norm_num⟩
def f200017 : Simple := ⟨200017,fromLucas 200017 5 [f2,f2,f2,f2,f3,f3,f3,f463] (by decide +kernel)⟩
def f9600817 : Simple := ⟨9600817,fromLucas 9600817 5 [f2,f2,f2,f2,f3,f200017] (by decide +kernel)⟩
def f12211 : Simple := ⟨12211,by norm_num⟩
def f11429497 : Simple := ⟨11429497,fromLucas 11429497 10 [f2,f2,f2,f3,f3,f13,f12211] (by decide +kernel)⟩
def f11748689 : Simple := ⟨11748689,fromLucas 11748689 3 [f2,f2,f2,f2,f7,f19,f5521] (by decide +kernel)⟩
def f6691 : Simple := ⟨6691,by norm_num⟩
def f1472021 : Simple := ⟨1472021,fromLucas 1472021 2 [f2,f2,f5,f11,f6691] (by decide +kernel)⟩
def f11776169 : Simple := ⟨11776169,fromLucas 11776169 3 [f2,f2,f2,f1472021] (by decide +kernel)⟩
def f12359953 : Simple := ⟨12359953,fromLucas 12359953 5 [f2,f2,f2,f2,f3,f3,f3,f3,f3,f11,f17,f17] (by decide +kernel)⟩
def f12541457 : Simple := ⟨12541457,fromLucas 12541457 3 [f2,f2,f2,f2,f29,f151,f179] (by decide +kernel)⟩
def f62539 : Simple := ⟨62539,fromLucas 62539 2 [f2,f3,f7,f1489] (by decide +kernel)⟩
def f13008113 : Simple := ⟨13008113,fromLucas 13008113 3 [f2,f2,f2,f2,f13,f62539] (by decide +kernel)⟩
def f13050073 : Simple := ⟨13050073,fromLucas 13050073 5 [f2,f2,f2,f3,f3,f3,f3,f3,f7,f7,f137] (by decide +kernel)⟩
def f12659 : Simple := ⟨12659,by norm_num⟩
def f13064089 : Simple := ⟨13064089,fromLucas 13064089 14 [f2,f2,f2,f3,f43,f12659] (by decide +kernel)⟩
def f191 : Simple := ⟨191,by norm_num⟩
def f4931 : Simple := ⟨4931,by norm_num⟩
def f15069137 : Simple := ⟨15069137,fromLucas 15069137 3 [f2,f2,f2,f2,f191,f4931] (by decide +kernel)⟩
def f2939 : Simple := ⟨2939,by norm_num⟩
def f16458401 : Simple := ⟨16458401,fromLucas 16458401 3 [f2,f2,f2,f2,f2,f5,f5,f7,f2939] (by decide +kernel)⟩
def f16779001 : Simple := ⟨16779001,fromLucas 16779001 11 [f2,f2,f2,f3,f5,f5,f5,f7,f17,f47] (by decide +kernel)⟩
def f811 : Simple := ⟨811,by norm_num⟩
def f17121833 : Simple := ⟨17121833,fromLucas 17121833 5 [f2,f2,f2,f7,f13,f29,f811] (by decide +kernel)⟩
def f268921 : Simple := ⟨268921,fromLucas 268921 19 [f2,f2,f2,f3,f3,f3,f3,f5,f83] (by decide +kernel)⟩
def f19362313 : Simple := ⟨19362313,fromLucas 19362313 5 [f2,f2,f2,f3,f3,f268921] (by decide +kernel)⟩
def f2551 : Simple := ⟨2551,by norm_num⟩
def f91837 : Simple := ⟨91837,fromLucas 91837 2 [f2,f2,f3,f3,f2551] (by decide +kernel)⟩
def f25714361 : Simple := ⟨25714361,fromLucas 25714361 3 [f2,f2,f2,f5,f7,f91837] (by decide +kernel)⟩
def f1151 : Simple := ⟨1151,by norm_num⟩
def f29927 : Simple := ⟨29927,fromLucas 29927 5 [f2,f13,f1151] (by decide +kernel)⟩
def f29448169 : Simple := ⟨29448169,fromLucas 29448169 29 [f2,f2,f2,f3,f41,f29927] (by decide +kernel)⟩
def f61031 : Simple := ⟨61031,fromLucas 61031 22 [f2,f5,f17,f359] (by decide +kernel)⟩
def f488249 : Simple := ⟨488249,fromLucas 488249 3 [f2,f2,f2,f61031] (by decide +kernel)⟩
def f35153929 : Simple := ⟨35153929,fromLucas 35153929 13 [f2,f2,f2,f3,f3,f488249] (by decide +kernel)⟩
def f5107 : Simple := ⟨5107,by norm_num⟩
def f51071 : Simple := ⟨51071,fromLucas 51071 11 [f2,f5,f5107] (by decide +kernel)⟩
def f35545417 : Simple := ⟨35545417,fromLucas 35545417 5 [f2,f2,f2,f3,f29,f51071] (by decide +kernel)⟩
def f14771 : Simple := ⟨14771,by norm_num⟩
def f38640937 : Simple := ⟨38640937,fromLucas 38640937 7 [f2,f2,f2,f3,f109,f14771] (by decide +kernel)⟩
def f173 : Simple := ⟨173,by norm_num⟩
def f1753 : Simple := ⟨1753,by norm_num⟩
def f38818433 : Simple := ⟨38818433,fromLucas 38818433 3 [f2,f2,f2,f2,f2,f2,f2,f173,f1753] (by decide +kernel)⟩
def f311183 : Simple := ⟨311183,fromLucas 311183 5 [f2,f19,f19,f431] (by decide +kernel)⟩
def f47299817 : Simple := ⟨47299817,fromLucas 47299817 3 [f2,f2,f2,f19,f311183] (by decide +kernel)⟩
def f4561 : Simple := ⟨4561,by norm_num⟩
def f47799281 : Simple := ⟨47799281,fromLucas 47799281 3 [f2,f2,f2,f2,f5,f131,f4561] (by decide +kernel)⟩
def f59999 : Simple := ⟨59999,fromLucas 59999 7 [f2,f131,f229] (by decide +kernel)⟩
def f47999201 : Simple := ⟨47999201,fromLucas 47999201 6 [f2,f2,f2,f2,f2,f5,f5,f59999] (by decide +kernel)⟩
def f48865657 : Simple := ⟨48865657,fromLucas 48865657 5 [f2,f2,f2,f3,f7,f181,f1607] (by decide +kernel)⟩
def f688013 : Simple := ⟨688013,fromLucas 688013 2 [f2,f2,f13,f101,f131] (by decide +kernel)⟩
def f49536937 : Simple := ⟨49536937,fromLucas 49536937 5 [f2,f2,f2,f3,f3,f688013] (by decide +kernel)⟩
def f45677 : Simple := ⟨45677,fromLucas 45677 2 [f2,f2,f19,f601] (by decide +kernel)⟩
def f51889073 : Simple := ⟨51889073,fromLucas 51889073 3 [f2,f2,f2,f2,f71,f45677] (by decide +kernel)⟩
def f55578673 : Simple := ⟨55578673,fromLucas 55578673 7 [f2,f2,f2,f2,f3,f3,f23,f97,f173] (by decide +kernel)⟩
def f16453 : Simple := ⟨16453,fromLucas 16453 2 [f2,f2,f3,f3,f457] (by decide +kernel)⟩
def f61863281 : Simple := ⟨61863281,fromLucas 61863281 11 [f2,f2,f2,f2,f5,f47,f16453] (by decide +kernel)⟩
def f76157 : Simple := ⟨76157,fromLucas 76157 2 [f2,f2,f79,f241] (by decide +kernel)⟩
def f7920329 : Simple := ⟨7920329,fromLucas 7920329 6 [f2,f2,f2,f13,f76157] (by decide +kernel)⟩
def f63362633 : Simple := ⟨63362633,fromLucas 63362633 3 [f2,f2,f2,f7920329] (by decide +kernel)⟩
def f659 : Simple := ⟨659,by norm_num⟩
def f66664441 : Simple := ⟨66664441,fromLucas 66664441 17 [f2,f2,f2,f3,f3,f5,f281,f659] (by decide +kernel)⟩
def f4909 : Simple := ⟨4909,by norm_num⟩
def f70100521 : Simple := ⟨70100521,fromLucas 70100521 22 [f2,f2,f2,f3,f5,f7,f17,f4909] (by decide +kernel)⟩
def f70333537 : Simple := ⟨70333537,fromLucas 70333537 11 [f2,f2,f2,f2,f2,f3,f7,f13,f83,f97] (by decide +kernel)⟩
def f11971 : Simple := ⟨11971,by norm_num⟩
def f70868321 : Simple := ⟨70868321,fromLucas 70868321 3 [f2,f2,f2,f2,f2,f5,f37,f11971] (by decide +kernel)⟩
def f271 : Simple := ⟨271,by norm_num⟩
def f5531 : Simple := ⟨5531,by norm_num⟩
def f83938457 : Simple := ⟨83938457,fromLucas 83938457 3 [f2,f2,f2,f7,f271,f5531] (by decide +kernel)⟩
def f1259 : Simple := ⟨1259,by norm_num⟩
def f91494049 : Simple := ⟨91494049,fromLucas 91494049 7 [f2,f2,f2,f2,f2,f3,f757,f1259] (by decide +kernel)⟩
def f97098473 : Simple := ⟨97098473,fromLucas 97098473 3 [f2,f2,f2,f43,f277,f1019] (by decide +kernel)⟩
def f42197 : Simple := ⟨42197,fromLucas 42197 2 [f2,f2,f7,f11,f137] (by decide +kernel)⟩
def f105661289 : Simple := ⟨105661289,fromLucas 105661289 3 [f2,f2,f2,f313,f42197] (by decide +kernel)⟩
def f2689 : Simple := ⟨2689,by norm_num⟩
def f451753 : Simple := ⟨451753,fromLucas 451753 5 [f2,f2,f2,f3,f7,f2689] (by decide +kernel)⟩
def f137332913 : Simple := ⟨137332913,fromLucas 137332913 3 [f2,f2,f2,f2,f19,f451753] (by decide +kernel)⟩
def f349 : Simple := ⟨349,by norm_num⟩
def f60727 : Simple := ⟨60727,fromLucas 60727 5 [f2,f3,f29,f349] (by decide +kernel)⟩
def f147202249 : Simple := ⟨147202249,fromLucas 147202249 7 [f2,f2,f2,f3,f101,f60727] (by decide +kernel)⟩
def f3947 : Simple := ⟨3947,by norm_num⟩
def f173669 : Simple := ⟨173669,fromLucas 173669 2 [f2,f2,f11,f3947] (by decide +kernel)⟩
def f2431367 : Simple := ⟨2431367,fromLucas 2431367 5 [f2,f7,f173669] (by decide +kernel)⟩
def f194509361 : Simple := ⟨194509361,fromLucas 194509361 6 [f2,f2,f2,f2,f5,f2431367] (by decide +kernel)⟩
def f10847 : Simple := ⟨10847,by norm_num⟩
def f196807969 : Simple := ⟨196807969,fromLucas 196807969 13 [f2,f2,f2,f2,f2,f3,f3,f3,f3,f7,f10847] (by decide +kernel)⟩
def f2239 : Simple := ⟨2239,by norm_num⟩
def f89561 : Simple := ⟨89561,fromLucas 89561 3 [f2,f2,f2,f5,f2239] (by decide +kernel)⟩
def f2865953 : Simple := ⟨2865953,fromLucas 2865953 3 [f2,f2,f2,f2,f2,f89561] (by decide +kernel)⟩
def f229276241 : Simple := ⟨229276241,fromLucas 229276241 3 [f2,f2,f2,f2,f5,f2865953] (by decide +kernel)⟩
def f19013 : Simple := ⟨19013,fromLucas 19013 2 [f2,f2,f7,f7,f97] (by decide +kernel)⟩
def f374784257 : Simple := ⟨374784257,fromLucas 374784257 3 [f2,f2,f2,f2,f2,f2,f2,f2,f7,f11,f19013] (by decide +kernel)⟩
def f50741 : Simple := ⟨50741,fromLucas 50741 2 [f2,f2,f5,f43,f59] (by decide +kernel)⟩
def f101483 : Simple := ⟨101483,fromLucas 101483 2 [f2,f50741] (by decide +kernel)⟩
def f392942177 : Simple := ⟨392942177,fromLucas 392942177 6 [f2,f2,f2,f2,f2,f11,f11,f101483] (by decide +kernel)⟩
def f8719 : Simple := ⟨8719,by norm_num⟩
def f34877 : Simple := ⟨34877,fromLucas 34877 2 [f2,f2,f8719] (by decide +kernel)⟩
def f209263 : Simple := ⟨209263,fromLucas 209263 13 [f2,f3,f34877] (by decide +kernel)⟩
def f430244729 : Simple := ⟨430244729,fromLucas 430244729 3 [f2,f2,f2,f257,f209263] (by decide +kernel)⟩
def f367 : Simple := ⟨367,by norm_num⟩
def f476043041 : Simple := ⟨476043041,fromLucas 476043041 3 [f2,f2,f2,f2,f2,f5,f11,f11,f67,f367] (by decide +kernel)⟩
def f11467 : Simple := ⟨11467,by norm_num⟩
def f114671 : Simple := ⟨114671,fromLucas 114671 13 [f2,f5,f11467] (by decide +kernel)⟩
def f229343 : Simple := ⟨229343,fromLucas 229343 5 [f2,f114671] (by decide +kernel)⟩
def f5962919 : Simple := ⟨5962919,fromLucas 5962919 7 [f2,f13,f229343] (by decide +kernel)⟩
def f11925839 : Simple := ⟨11925839,fromLucas 11925839 7 [f2,f5962919] (by decide +kernel)⟩
def f572440273 : Simple := ⟨572440273,fromLucas 572440273 5 [f2,f2,f2,f2,f3,f11925839] (by decide +kernel)⟩
def f51341 : Simple := ⟨51341,fromLucas 51341 2 [f2,f2,f5,f17,f151] (by decide +kernel)⟩
def f742185497 : Simple := ⟨742185497,fromLucas 742185497 5 [f2,f2,f2,f13,f139,f51341] (by decide +kernel)⟩
def f36947 : Simple := ⟨36947,fromLucas 36947 2 [f2,f7,f7,f13,f29] (by decide +kernel)⟩
def f17441348609 : Simple := ⟨17441348609,fromLucas 17441348609 3 [f2,f2,f2,f2,f2,f2,f2,f2,f2,f2,f461,f36947] (by decide +kernel)⟩
def f558123155489 : Simple := ⟨558123155489,fromLucas 558123155489 3 [f2,f2,f2,f2,f2,f17441348609] (by decide +kernel)⟩
def f9587 : Simple := ⟨9587,by norm_num⟩
def f76697 : Simple := ⟨76697,fromLucas 76697 3 [f2,f2,f2,f9587] (by decide +kernel)⟩
def f126089869 : Simple := ⟨126089869,fromLucas 126089869 2 [f2,f2,f3,f137,f76697] (by decide +kernel)⟩
def f2773977119 : Simple := ⟨2773977119,fromLucas 2773977119 7 [f2,f11,f126089869] (by decide +kernel)⟩
def f1997263525681 : Simple := ⟨1997263525681,fromLucas 1997263525681 11 [f2,f2,f2,f2,f3,f3,f5,f2773977119] (by decide +kernel)⟩
def f907 : Simple := ⟨907,by norm_num⟩
def f2960449 : Simple := ⟨2960449,fromLucas 2960449 19 [f2,f2,f2,f2,f2,f2,f3,f17,f907] (by decide +kernel)⟩
def f171706043 : Simple := ⟨171706043,fromLucas 171706043 2 [f2,f29,f2960449] (by decide +kernel)⟩
def f2956091236289 : Simple := ⟨2956091236289,fromLucas 2956091236289 3 [f2,f2,f2,f2,f2,f2,f269,f171706043] (by decide +kernel)⟩
def f547 : Simple := ⟨547,by norm_num⟩
def f27046387 : Simple := ⟨27046387,fromLucas 27046387 2 [f2,f3,f3,f3,f3,f3,f19,f29,f101] (by decide +kernel)⟩
def f5207619538529 : Simple := ⟨5207619538529,fromLucas 5207619538529 3 [f2,f2,f2,f2,f2,f11,f547,f27046387] (by decide +kernel)⟩
def f1459 : Simple := ⟨1459,by norm_num⟩
def f81762361 : Simple := ⟨81762361,fromLucas 81762361 11 [f2,f2,f2,f3,f5,f467,f1459] (by decide +kernel)⟩
def f1798771943 : Simple := ⟨1798771943,fromLucas 1798771943 5 [f2,f11,f81762361] (by decide +kernel)⟩
def f46768070519 : Simple := ⟨46768070519,fromLucas 46768070519 7 [f2,f13,f1798771943] (by decide +kernel)⟩
def f5986313026433 : Simple := ⟨5986313026433,fromLucas 5986313026433 3 [f2,f2,f2,f2,f2,f2,f2,f46768070519] (by decide +kernel)⟩
def f26357 : Simple := ⟨26357,fromLucas 26357 2 [f2,f2,f11,f599] (by decide +kernel)⟩
def f373 : Simple := ⟨373,by norm_num⟩
def f534883 : Simple := ⟨534883,fromLucas 534883 3 [f2,f3,f239,f373] (by decide +kernel)⟩
def f10263279376169 : Simple := ⟨10263279376169,fromLucas 10263279376169 3 [f2,f2,f2,f7,f13,f26357,f534883] (by decide +kernel)⟩
def f2711 : Simple := ⟨2711,by norm_num⟩
def f168083 : Simple := ⟨168083,fromLucas 168083 2 [f2,f31,f2711] (by decide +kernel)⟩
def f10645156265089 : Simple := ⟨10645156265089,fromLucas 10645156265089 14 [f2,f2,f2,f2,f2,f2,f2,f3,f131,f1259,f168083] (by decide +kernel)⟩
def f5039 : Simple := ⟨5039,by norm_num⟩
def f19213 : Simple := ⟨19213,fromLucas 19213 5 [f2,f2,f3,f1601] (by decide +kernel)⟩
def f75127902233 : Simple := ⟨75127902233,fromLucas 75127902233 3 [f2,f2,f2,f97,f5039,f19213] (by decide +kernel)⟩
def f11419441139417 : Simple := ⟨11419441139417,fromLucas 11419441139417 3 [f2,f2,f2,f19,f75127902233] (by decide +kernel)⟩
def f2919443 : Simple := ⟨2919443,fromLucas 2919443 2 [f2,f43,f83,f409] (by decide +kernel)⟩
def f5838887 : Simple := ⟨5838887,fromLucas 5838887 5 [f2,f2919443] (by decide +kernel)⟩
def f13368715675201 : Simple := ⟨13368715675201,fromLucas 13368715675201 7 [f2,f2,f2,f2,f2,f2,f3,f3,f3,f5,f5,f53,f5838887] (by decide +kernel)⟩
def f659353 : Simple := ⟨659353,fromLucas 659353 5 [f2,f2,f2,f3,f83,f331] (by decide +kernel)⟩
def f9011 : Simple := ⟨9011,by norm_num⟩
def f72089 : Simple := ⟨72089,fromLucas 72089 3 [f2,f2,f2,f9011] (by decide +kernel)⟩
def f15970785068113 : Simple := ⟨15970785068113,fromLucas 15970785068113 5 [f2,f2,f2,f2,f3,f7,f659353,f72089] (by decide +kernel)⟩
def f222109 : Simple := ⟨222109,fromLucas 222109 2 [f2,f2,f3,f83,f223] (by decide +kernel)⟩
def f24287068319681 : Simple := ⟨24287068319681,fromLucas 24287068319681 3 [f2,f2,f2,f2,f2,f2,f5,f23,f83,f179,f222109] (by decide +kernel)⟩
def f1483 : Simple := ⟨1483,by norm_num⟩
def f35593 : Simple := ⟨35593,fromLucas 35593 5 [f2,f2,f2,f3,f1483] (by decide +kernel)⟩
def f25547198649697 : Simple := ⟨25547198649697,fromLucas 25547198649697 10 [f2,f2,f2,f2,f2,f3,f3,f53,f59,f797,f35593] (by decide +kernel)⟩
def f14891 : Simple := ⟨14891,by norm_num⟩
def f29612211150209 : Simple := ⟨29612211150209,fromLucas 29612211150209 3 [f2,f2,f2,f2,f2,f2,f2,f101,f193,f797,f14891] (by decide +kernel)⟩
def f2381 : Simple := ⟨2381,by norm_num⟩
def f908959 : Simple := ⟨908959,fromLucas 908959 3 [f2,f3,f197,f769] (by decide +kernel)⟩
def f37034327357449 : Simple := ⟨37034327357449,fromLucas 37034327357449 13 [f2,f2,f2,f3,f23,f31,f2381,f908959] (by decide +kernel)⟩
def f3917 : Simple := ⟨3917,by norm_num⟩
def f41804441962081 : Simple := ⟨41804441962081,fromLucas 41804441962081 13 [f2,f2,f2,f2,f2,f3,f5,f7,f277,f3917,f11467] (by decide +kernel)⟩
def f991 : Simple := ⟨991,by norm_num⟩
def f939469 : Simple := ⟨939469,fromLucas 939469 2 [f2,f2,f3,f79,f991] (by decide +kernel)⟩
def f18126114887 : Simple := ⟨18126114887,fromLucas 18126114887 10 [f2,f11,f877,f939469] (by decide +kernel)⟩
def f47417916544393 : Simple := ⟨47417916544393,fromLucas 47417916544393 7 [f2,f2,f2,f3,f109,f18126114887] (by decide +kernel)⟩
def f383 : Simple := ⟨383,by norm_num⟩
def f75324611 : Simple := ⟨75324611,fromLucas 75324611 2 [f2,f5,f71,f277,f383] (by decide +kernel)⟩
def f60654992358529 : Simple := ⟨60654992358529,fromLucas 60654992358529 19 [f2,f2,f2,f2,f2,f2,f2,f3,f3,f3,f233,f75324611] (by decide +kernel)⟩
def f691 : Simple := ⟨691,by norm_num⟩
def f3761 : Simple := ⟨3761,by norm_num⟩
def f6709 : Simple := ⟨6709,by norm_num⟩
def f113122765537193 : Simple := ⟨113122765537193,fromLucas 113122765537193 3 [f2,f2,f2,f691,f811,f3761,f6709] (by decide +kernel)⟩
def f13007 : Simple := ⟨13007,by norm_num⟩
def f1508813 : Simple := ⟨1508813,fromLucas 1508813 2 [f2,f2,f29,f13007] (by decide +kernel)⟩
def f120677483039369 : Simple := ⟨120677483039369,fromLucas 120677483039369 3 [f2,f2,f2,f17,f31,f61,f311,f1508813] (by decide +kernel)⟩
def f7823 : Simple := ⟨7823,by norm_num⟩
def f1399 : Simple := ⟨1399,by norm_num⟩
def f1919429 : Simple := ⟨1919429,fromLucas 1919429 2 [f2,f2,f7,f7,f7,f1399] (by decide +kernel)⟩
def f3838859 : Simple := ⟨3838859,fromLucas 3838859 2 [f2,f1919429] (by decide +kernel)⟩
def f30710873 : Simple := ⟨30710873,fromLucas 30710873 3 [f2,f2,f2,f3838859] (by decide +kernel)⟩
def f2883013913749 : Simple := ⟨2883013913749,fromLucas 2883013913749 2 [f2,f2,f3,f7823,f30710873] (by decide +kernel)⟩
def f138384667859953 : Simple := ⟨138384667859953,fromLucas 138384667859953 5 [f2,f2,f2,f2,f3,f2883013913749] (by decide +kernel)⟩
def f1823 : Simple := ⟨1823,by norm_num⟩
def f1237 : Simple := ⟨1237,by norm_num⟩
def f2107849 : Simple := ⟨2107849,fromLucas 2107849 19 [f2,f2,f2,f3,f71,f1237] (by decide +kernel)⟩
def f151337302104169 : Simple := ⟨151337302104169,fromLucas 151337302104169 7 [f2,f2,f2,f3,f3,f547,f1823,f2107849] (by decide +kernel)⟩
def f443 : Simple := ⟨443,by norm_num⟩
def f2717691593 : Simple := ⟨2717691593,fromLucas 2717691593 3 [f2,f2,f2,f7,f11,f23,f433,f443] (by decide +kernel)⟩
def f114143046907 : Simple := ⟨114143046907,fromLucas 114143046907 3 [f2,f3,f7,f2717691593] (by decide +kernel)⟩
def f160713410045057 : Simple := ⟨160713410045057,fromLucas 160713410045057 3 [f2,f2,f2,f2,f2,f2,f2,f11,f114143046907] (by decide +kernel)⟩
def f1531 : Simple := ⟨1531,by norm_num⟩
def f9463 : Simple := ⟨9463,by norm_num⟩
def f227113 : Simple := ⟨227113,fromLucas 227113 5 [f2,f2,f2,f3,f9463] (by decide +kernel)⟩
def f173326482295441 : Simple := ⟨173326482295441,fromLucas 173326482295441 11 [f2,f2,f2,f2,f3,f5,f31,f67,f1531,f227113] (by decide +kernel)⟩
def f21211 : Simple := ⟨21211,fromLucas 21211 2 [f2,f3,f5,f7,f101] (by decide +kernel)⟩
def f5345173 : Simple := ⟨5345173,fromLucas 5345173 2 [f2,f2,f3,f3,f7,f21211] (by decide +kernel)⟩
def f21380693 : Simple := ⟨21380693,fromLucas 21380693 2 [f2,f2,f5345173] (by decide +kernel)⟩
def f256568317 : Simple := ⟨256568317,fromLucas 256568317 6 [f2,f2,f3,f21380693] (by decide +kernel)⟩
def f920053984763 : Simple := ⟨920053984763,fromLucas 920053984763 2 [f2,f11,f163,f256568317] (by decide +kernel)⟩
def f176650365074497 : Simple := ⟨176650365074497,fromLucas 176650365074497 11 [f2,f2,f2,f2,f2,f2,f3,f920053984763] (by decide +kernel)⟩
def f3449 : Simple := ⟨3449,by norm_num⟩
def f289717 : Simple := ⟨289717,fromLucas 289717 2 [f2,f2,f3,f7,f3449] (by decide +kernel)⟩
def f4525091 : Simple := ⟨4525091,fromLucas 4525091 2 [f2,f5,f197,f2297] (by decide +kernel)⟩
def f188783393651569 : Simple := ⟨188783393651569,fromLucas 188783393651569 7 [f2,f2,f2,f2,f3,f3,f289717,f4525091] (by decide +kernel)⟩
def f296987 : Simple := ⟨296987,fromLucas 296987 2 [f2,f163,f911] (by decide +kernel)⟩
def f69661 : Simple := ⟨69661,fromLucas 69661 6 [f2,f2,f3,f3,f3,f3,f5,f43] (by decide +kernel)⟩
def f203242953662369 : Simple := ⟨203242953662369,fromLucas 203242953662369 3 [f2,f2,f2,f2,f2,f307,f296987,f69661] (by decide +kernel)⟩
def f18191 : Simple := ⟨18191,fromLucas 18191 29 [f2,f5,f17,f107] (by decide +kernel)⟩
def f8011 : Simple := ⟨8011,by norm_num⟩
def f203916748816897 : Simple := ⟨203916748816897,fromLucas 203916748816897 5 [f2,f2,f2,f2,f2,f2,f2,f2,f2,f3,f911,f18191,f8011] (by decide +kernel)⟩
def f293 : Simple := ⟨293,by norm_num⟩
def f3109 : Simple := ⟨3109,by norm_num⟩
def f14159 : Simple := ⟨14159,by norm_num⟩
def f28319 : Simple := ⟨28319,fromLucas 28319 7 [f2,f14159] (by decide +kernel)⟩
def f217725202181321 : Simple := ⟨217725202181321,fromLucas 217725202181321 3 [f2,f2,f2,f5,f211,f293,f3109,f28319] (by decide +kernel)⟩
def f5741 : Simple := ⟨5741,by norm_num⟩
def f2875897722647 : Simple := ⟨2875897722647,fromLucas 2875897722647 5 [f2,f13,f19,f19,f19,f53,f53,f5741] (by decide +kernel)⟩
def f230071817811761 : Simple := ⟨230071817811761,fromLucas 230071817811761 3 [f2,f2,f2,f2,f5,f2875897722647] (by decide +kernel)⟩
def f1373 : Simple := ⟨1373,by norm_num⟩
def f56893 : Simple := ⟨56893,fromLucas 56893 2 [f2,f2,f3,f11,f431] (by decide +kernel)⟩
def f4096297 : Simple := ⟨4096297,fromLucas 4096297 5 [f2,f2,f2,f3,f3,f56893] (by decide +kernel)⟩
def f139274099 : Simple := ⟨139274099,fromLucas 139274099 2 [f2,f17,f4096297] (by decide +kernel)⟩
def f255474379470473 : Simple := ⟨255474379470473,fromLucas 255474379470473 3 [f2,f2,f2,f167,f1373,f139274099] (by decide +kernel)⟩
def f499 : Simple := ⟨499,by norm_num⟩
def f305449 : Simple := ⟨305449,fromLucas 305449 17 [f2,f2,f2,f3,f11,f13,f89] (by decide +kernel)⟩
def f271610748882001 : Simple := ⟨271610748882001,fromLucas 271610748882001 23 [f2,f2,f2,f2,f3,f3,f3,f3,f5,f5,f5,f11,f499,f305449] (by decide +kernel)⟩
def f138883 : Simple := ⟨138883,fromLucas 138883 3 [f2,f3,f79,f293] (by decide +kernel)⟩
def f13332769 : Simple := ⟨13332769,fromLucas 13332769 11 [f2,f2,f2,f2,f2,f3,f138883] (by decide +kernel)⟩
def f53331077 : Simple := ⟨53331077,fromLucas 53331077 2 [f2,f2,f13332769] (by decide +kernel)⟩
def f314759163156769 : Simple := ⟨314759163156769,fromLucas 314759163156769 17 [f2,f2,f2,f2,f2,f3,f3,f3,f3,f3,f3,f11,f23,f53331077] (by decide +kernel)⟩
def f39209 : Simple := ⟨39209,fromLucas 39209 3 [f2,f2,f2,f13,f13,f29] (by decide +kernel)⟩
def f548927 : Simple := ⟨548927,fromLucas 548927 5 [f2,f7,f39209] (by decide +kernel)⟩
def f314921097420913 : Simple := ⟨314921097420913,fromLucas 314921097420913 5 [f2,f2,f2,f2,f3,f3,f29,f37,f47,f79,f548927] (by decide +kernel)⟩
def f18773 : Simple := ⟨18773,fromLucas 18773 2 [f2,f2,f13,f19,f19] (by decide +kernel)⟩
def f157 : Simple := ⟨157,by norm_num⟩
def f4444357 : Simple := ⟨4444357,fromLucas 4444357 5 [f2,f2,f3,f7,f157,f337] (by decide +kernel)⟩
def f378456233727097 : Simple := ⟨378456233727097,fromLucas 378456233727097 10 [f2,f2,f2,f3,f3,f3,f3,f7,f18773,f4444357] (by decide +kernel)⟩
def f142973 : Simple := ⟨142973,fromLucas 142973 2 [f2,f2,f31,f1153] (by decide +kernel)⟩
def f241711 : Simple := ⟨241711,fromLucas 241711 3 [f2,f3,f5,f7,f1151] (by decide +kernel)⟩
def f2900533 : Simple := ⟨2900533,fromLucas 2900533 2 [f2,f2,f3,f241711] (by decide +kernel)⟩
def f527495734662649 : Simple := ⟨527495734662649,fromLucas 527495734662649 23 [f2,f2,f2,f3,f53,f142973,f2900533] (by decide +kernel)⟩
def f283 : Simple := ⟨283,by norm_num⟩
def f1047667 : Simple := ⟨1047667,fromLucas 1047667 2 [f2,f3,f283,f617] (by decide +kernel)⟩
def f59009 : Simple := ⟨59009,fromLucas 59009 3 [f2,f2,f2,f2,f2,f2,f2,f461] (by decide +kernel)⟩
def f708109 : Simple := ⟨708109,fromLucas 708109 2 [f2,f2,f3,f59009] (by decide +kernel)⟩
def f7418624317031 : Simple := ⟨7418624317031,fromLucas 7418624317031 7 [f2,f5,f1047667,f708109] (by decide +kernel)⟩
def f534140950826233 : Simple := ⟨534140950826233,fromLucas 534140950826233 5 [f2,f2,f2,f3,f3,f7418624317031] (by decide +kernel)⟩
def f2213 : Simple := ⟨2213,by norm_num⟩
def f193243 : Simple := ⟨193243,fromLucas 193243 2 [f2,f3,f7,f43,f107] (by decide +kernel)⟩
def f22666988814037 : Simple := ⟨22666988814037,fromLucas 22666988814037 11 [f2,f2,f3,f7,f631,f2213,f193243] (by decide +kernel)⟩
def f544007731536889 : Simple := ⟨544007731536889,fromLucas 544007731536889 29 [f2,f2,f2,f3,f22666988814037] (by decide +kernel)⟩
def f619 : Simple := ⟨619,by norm_num⟩
def f10639 : Simple := ⟨10639,by norm_num⟩
def f42557 : Simple := ⟨42557,fromLucas 42557 2 [f2,f2,f10639] (by decide +kernel)⟩
def f586265233 : Simple := ⟨586265233,fromLucas 586265233 5 [f2,f2,f2,f2,f3,f7,f41,f42557] (by decide +kernel)⟩
def f23225483470529 : Simple := ⟨23225483470529,fromLucas 23225483470529 3 [f2,f2,f2,f2,f2,f2,f619,f586265233] (by decide +kernel)⟩
def f557411603292697 : Simple := ⟨557411603292697,fromLucas 557411603292697 7 [f2,f2,f2,f3,f23225483470529] (by decide +kernel)⟩
def f3499 : Simple := ⟨3499,by norm_num⟩
def f186825607 : Simple := ⟨186825607,fromLucas 186825607 3 [f2,f3,f11,f809,f3499] (by decide +kernel)⟩
def f747302429 : Simple := ⟨747302429,fromLucas 747302429 2 [f2,f2,f186825607] (by decide +kernel)⟩
def f631111847339081 : Simple := ⟨631111847339081,fromLucas 631111847339081 3 [f2,f2,f2,f5,f43,f491,f747302429] (by decide +kernel)⟩
def f853 : Simple := ⟨853,by norm_num⟩
def f12119 : Simple := ⟨12119,by norm_num⟩
def f43441 : Simple := ⟨43441,fromLucas 43441 11 [f2,f2,f2,f2,f3,f5,f181] (by decide +kernel)⟩
def f434411 : Simple := ⟨434411,fromLucas 434411 2 [f2,f5,f43441] (by decide +kernel)⟩
def f646664652486289 : Simple := ⟨646664652486289,fromLucas 646664652486289 13 [f2,f2,f2,f2,f3,f3,f853,f12119,f434411] (by decide +kernel)⟩
def f72559 : Simple := ⟨72559,fromLucas 72559 3 [f2,f3,f3,f29,f139] (by decide +kernel)⟩
def f1596299 : Simple := ⟨1596299,fromLucas 1596299 2 [f2,f11,f72559] (by decide +kernel)⟩
def f3192599 : Simple := ⟨3192599,fromLucas 3192599 7 [f2,f1596299] (by decide +kernel)⟩
def f2127445810433 : Simple := ⟨2127445810433,fromLucas 2127445810433 3 [f2,f2,f2,f2,f2,f2,f2,f2,f19,f137,f3192599] (by decide +kernel)⟩
def f663763092855097 : Simple := ⟨663763092855097,fromLucas 663763092855097 17 [f2,f2,f2,f3,f13,f2127445810433] (by decide +kernel)⟩
def f827 : Simple := ⟨827,by norm_num⟩
def f78762503 : Simple := ⟨78762503,fromLucas 78762503 7 [f2,f7,f7,f13,f211,f293] (by decide +kernel)⟩
def f734740734985681 : Simple := ⟨734740734985681,fromLucas 734740734985681 11 [f2,f2,f2,f2,f3,f5,f47,f827,f78762503] (by decide +kernel)⟩
def f8087 : Simple := ⟨8087,by norm_num⟩
def f2065015451 : Simple := ⟨2065015451,fromLucas 2065015451 2 [f2,f5,f5,f5107,f8087] (by decide +kernel)⟩
def f795262230365513 : Simple := ⟨795262230365513,fromLucas 795262230365513 3 [f2,f2,f2,f7,f13,f23,f23,f2065015451] (by decide +kernel)⟩
def f27367 : Simple := ⟨27367,fromLucas 27367 3 [f2,f3,f4561] (by decide +kernel)⟩
def f11783 : Simple := ⟨11783,by norm_num⟩
def f23567 : Simple := ⟨23567,fromLucas 23567 5 [f2,f11783] (by decide +kernel)⟩
def f707011 : Simple := ⟨707011,fromLucas 707011 3 [f2,f3,f5,f23567] (by decide +kernel)⟩
def f309580320593 : Simple := ⟨309580320593,fromLucas 309580320593 3 [f2,f2,f2,f2,f27367,f707011] (by decide +kernel)⟩
def f861871612530913 : Simple := ⟨861871612530913,fromLucas 861871612530913 7 [f2,f2,f2,f2,f2,f3,f29,f309580320593] (by decide +kernel)⟩
def f2477 : Simple := ⟨2477,by norm_num⟩
def f222931 : Simple := ⟨222931,fromLucas 222931 2 [f2,f3,f3,f5,f2477] (by decide +kernel)⟩
def f255315740509 : Simple := ⟨255315740509,fromLucas 255315740509 2 [f2,f2,f3,f3,f29,f1097,f222931] (by decide +kernel)⟩
def f935476873224977 : Simple := ⟨935476873224977,fromLucas 935476873224977 3 [f2,f2,f2,f2,f229,f255315740509] (by decide +kernel)⟩
def f2164177 : Simple := ⟨2164177,fromLucas 2164177 5 [f2,f2,f2,f2,f3,f3,f7,f19,f113] (by decide +kernel)⟩
def f3090444757 : Simple := ⟨3090444757,fromLucas 3090444757 2 [f2,f2,f3,f7,f17,f2164177] (by decide +kernel)⟩
def f966443884409041 : Simple := ⟨966443884409041,fromLucas 966443884409041 7 [f2,f2,f2,f2,f3,f5,f1303,f3090444757] (by decide +kernel)⟩
def f193013 : Simple := ⟨193013,fromLucas 193013 2 [f2,f2,f73,f661] (by decide +kernel)⟩
def f1134406604653073 : Simple := ⟨1134406604653073,fromLucas 1134406604653073 3 [f2,f2,f2,f2,f23,f29,f691,f797,f193013] (by decide +kernel)⟩
def f1741 : Simple := ⟨1741,by norm_num⟩
def f1789 : Simple := ⟨1789,by norm_num⟩
def f1026887 : Simple := ⟨1026887,fromLucas 1026887 5 [f2,f7,f41,f1789] (by decide +kernel)⟩
def f26699063 : Simple := ⟨26699063,fromLucas 26699063 5 [f2,f13,f1026887] (by decide +kernel)⟩
def f13616522131 : Simple := ⟨13616522131,fromLucas 13616522131 3 [f2,f3,f5,f17,f26699063] (by decide +kernel)⟩
def f1137905521443409 : Simple := ⟨1137905521443409,fromLucas 1137905521443409 14 [f2,f2,f2,f2,f3,f1741,f13616522131] (by decide +kernel)⟩
def f1969969 : Simple := ⟨1969969,fromLucas 1969969 31 [f2,f2,f2,f2,f3,f7,f11,f13,f41] (by decide +kernel)⟩
def f1247067048193481 : Simple := ⟨1247067048193481,fromLucas 1247067048193481 3 [f2,f2,f2,f5,f37,f619,f691,f1969969] (by decide +kernel)⟩
def f1291 : Simple := ⟨1291,by norm_num⟩
def f112327 : Simple := ⟨112327,fromLucas 112327 5 [f2,f3,f97,f193] (by decide +kernel)⟩
def f10558739 : Simple := ⟨10558739,fromLucas 10558739 2 [f2,f47,f112327] (by decide +kernel)⟩
def f1311334143113801 : Simple := ⟨1311334143113801,fromLucas 1311334143113801 19 [f2,f2,f2,f5,f5,f13,f37,f1291,f10558739] (by decide +kernel)⟩
def f7877 : Simple := ⟨7877,by norm_num⟩
def f751 : Simple := ⟨751,by norm_num⟩
def f319927 : Simple := ⟨319927,fromLucas 319927 3 [f2,f3,f71,f751] (by decide +kernel)⟩
def f126691093 : Simple := ⟨126691093,fromLucas 126691093 5 [f2,f2,f3,f3,f11,f319927] (by decide +kernel)⟩
def f1325271942137009 : Simple := ⟨1325271942137009,fromLucas 1325271942137009 3 [f2,f2,f2,f2,f83,f7877,f126691093] (by decide +kernel)⟩
def f6679 : Simple := ⟨6679,by norm_num⟩
def f40373700089 : Simple := ⟨40373700089,fromLucas 40373700089 3 [f2,f2,f2,f281,f2689,f6679] (by decide +kernel)⟩
def f1776442803917 : Simple := ⟨1776442803917,fromLucas 1776442803917 2 [f2,f2,f11,f40373700089] (by decide +kernel)⟩
def f1364308073408257 : Simple := ⟨1364308073408257,fromLucas 1364308073408257 5 [f2,f2,f2,f2,f2,f2,f2,f2,f3,f1776442803917] (by decide +kernel)⟩
def f9059 : Simple := ⟨9059,by norm_num⟩
def f239572810207 : Simple := ⟨239572810207,fromLucas 239572810207 5 [f2,f3,f3,f19,f53,f1459,f9059] (by decide +kernel)⟩
def f1402938376572193 : Simple := ⟨1402938376572193,fromLucas 1402938376572193 10 [f2,f2,f2,f2,f2,f3,f61,f239572810207] (by decide +kernel)⟩
def f808603 : Simple := ⟨808603,fromLucas 808603 2 [f2,f3,f19,f41,f173] (by decide +kernel)⟩
def f102071 : Simple := ⟨102071,fromLucas 102071 7 [f2,f5,f59,f173] (by decide +kernel)⟩
def f204143 : Simple := ⟨204143,fromLucas 204143 5 [f2,f102071] (by decide +kernel)⟩
def f29396593 : Simple := ⟨29396593,fromLucas 29396593 10 [f2,f2,f2,f2,f3,f3,f204143] (by decide +kernel)⟩
def f1521291090533057 : Simple := ⟨1521291090533057,fromLucas 1521291090533057 3 [f2,f2,f2,f2,f2,f2,f808603,f29396593] (by decide +kernel)⟩
def f172626322177 : Simple := ⟨172626322177,fromLucas 172626322177 15 [f2,f2,f2,f2,f2,f2,f2,f2,f3,f3,f3,f7,f11,f19,f43,f397] (by decide +kernel)⟩
def f11393337263683 : Simple := ⟨11393337263683,fromLucas 11393337263683 2 [f2,f3,f11,f172626322177] (by decide +kernel)⟩
def f1640640565970353 : Simple := ⟨1640640565970353,fromLucas 1640640565970353 5 [f2,f2,f2,f2,f3,f3,f11393337263683] (by decide +kernel)⟩
def f2903 : Simple := ⟨2903,by norm_num⟩
def f683 : Simple := ⟨683,by norm_num⟩
def f17291 : Simple := ⟨17291,fromLucas 17291 6 [f2,f5,f7,f13,f19] (by decide +kernel)⟩
def f4599407 : Simple := ⟨4599407,fromLucas 4599407 5 [f2,f7,f19,f17291] (by decide +kernel)⟩
def f18848369887 : Simple := ⟨18848369887,fromLucas 18848369887 5 [f2,f3,f683,f4599407] (by decide +kernel)⟩
def f1750938169022753 : Simple := ⟨1750938169022753,fromLucas 1750938169022753 3 [f2,f2,f2,f2,f2,f2903,f18848369887] (by decide +kernel)⟩
def f1438609 : Simple := ⟨1438609,fromLucas 1438609 11 [f2,f2,f2,f2,f3,f17,f41,f43] (by decide +kernel)⟩
def f26987 : Simple := ⟨26987,fromLucas 26987 2 [f2,f103,f131] (by decide +kernel)⟩
def f1511273 : Simple := ⟨1511273,fromLucas 1511273 3 [f2,f2,f2,f7,f26987] (by decide +kernel)⟩
def f2191523986771057 : Simple := ⟨2191523986771057,fromLucas 2191523986771057 10 [f2,f2,f2,f2,f3,f3,f7,f1438609,f1511273] (by decide +kernel)⟩
def f33181 : Simple := ⟨33181,fromLucas 33181 6 [f2,f2,f3,f5,f7,f79] (by decide +kernel)⟩
def f11945161 : Simple := ⟨11945161,fromLucas 11945161 13 [f2,f2,f2,f3,f3,f5,f33181] (by decide +kernel)⟩
def f2299646273553137 : Simple := ⟨2299646273553137,fromLucas 2299646273553137 3 [f2,f2,f2,f2,f17,f41,f61,f283,f11945161] (by decide +kernel)⟩
def f15858847 : Simple := ⟨15858847,fromLucas 15858847 3 [f2,f3,f3,f59,f109,f137] (by decide +kernel)⟩
def f14717010017 : Simple := ⟨14717010017,fromLucas 14717010017 3 [f2,f2,f2,f2,f2,f29,f15858847] (by decide +kernel)⟩
def f2855099943299 : Simple := ⟨2855099943299,fromLucas 2855099943299 2 [f2,f97,f14717010017] (by decide +kernel)⟩
def f2352602353278377 : Simple := ⟨2352602353278377,fromLucas 2352602353278377 3 [f2,f2,f2,f103,f2855099943299] (by decide +kernel)⟩
def f158407 : Simple := ⟨158407,fromLucas 158407 3 [f2,f3,f17,f1553] (by decide +kernel)⟩
def f633629 : Simple := ⟨633629,fromLucas 633629 2 [f2,f2,f158407] (by decide +kernel)⟩
def f1034695880873 : Simple := ⟨1034695880873,fromLucas 1034695880873 3 [f2,f2,f2,f43,f47,f101,f633629] (by decide +kernel)⟩
def f2441882278860281 : Simple := ⟨2441882278860281,fromLucas 2441882278860281 3 [f2,f2,f2,f5,f59,f1034695880873] (by decide +kernel)⟩
def f701 : Simple := ⟨701,by norm_num⟩
def f40853 : Simple := ⟨40853,fromLucas 40853 2 [f2,f2,f7,f1459] (by decide +kernel)⟩
def f81707 : Simple := ⟨81707,fromLucas 81707 2 [f2,f40853] (by decide +kernel)⟩
def f982935211 : Simple := ⟨982935211,fromLucas 982935211 3 [f2,f3,f5,f401,f81707] (by decide +kernel)⟩
def f2535658305112481 : Simple := ⟨2535658305112481,fromLucas 2535658305112481 3 [f2,f2,f2,f2,f2,f5,f23,f701,f982935211] (by decide +kernel)⟩
def f3491 : Simple := ⟨3491,by norm_num⟩
def f35280337 : Simple := ⟨35280337,fromLucas 35280337 5 [f2,f2,f2,f2,f3,f7,f13,f41,f197] (by decide +kernel)⟩
def f2578554311793113 : Simple := ⟨2578554311793113,fromLucas 2578554311793113 3 [f2,f2,f2,f2617,f3491,f35280337] (by decide +kernel)⟩
def f1999 : Simple := ⟨1999,by norm_num⟩
def f2341 : Simple := ⟨2341,by norm_num⟩
def f74597 : Simple := ⟨74597,fromLucas 74597 2 [f2,f2,f17,f1097] (by decide +kernel)⟩
def f1939523 : Simple := ⟨1939523,fromLucas 1939523 5 [f2,f13,f74597] (by decide +kernel)⟩
def f3879047 : Simple := ⟨3879047,fromLucas 3879047 5 [f2,f1939523] (by decide +kernel)⟩
def f2613976877516113 : Simple := ⟨2613976877516113,fromLucas 2613976877516113 5 [f2,f2,f2,f2,f3,f3,f1999,f2341,f3879047] (by decide +kernel)⟩
def f64171 : Simple := ⟨64171,fromLucas 64171 7 [f2,f3,f3,f5,f23,f31] (by decide +kernel)⟩
def f26627 : Simple := ⟨26627,fromLucas 26627 2 [f2,f13313] (by decide +kernel)⟩
def f159763 : Simple := ⟨159763,fromLucas 159763 2 [f2,f3,f26627] (by decide +kernel)⟩
def f60036599025889 : Simple := ⟨60036599025889,fromLucas 60036599025889 7 [f2,f2,f2,f2,f2,f3,f61,f64171,f159763] (by decide +kernel)⟩
def f2881756753242673 : Simple := ⟨2881756753242673,fromLucas 2881756753242673 5 [f2,f2,f2,f2,f3,f60036599025889] (by decide +kernel)⟩
def f9631 : Simple := ⟨9631,by norm_num⟩
def f2168246293 : Simple := ⟨2168246293,fromLucas 2168246293 2 [f2,f2,f3,f73,f257,f9631] (by decide +kernel)⟩
def f767559187723 : Simple := ⟨767559187723,fromLucas 767559187723 3 [f2,f3,f59,f2168246293] (by decide +kernel)⟩
def f2978129648365241 : Simple := ⟨2978129648365241,fromLucas 2978129648365241 6 [f2,f2,f2,f5,f97,f767559187723] (by decide +kernel)⟩
def f5953 : Simple := ⟨5953,by norm_num⟩
def f71437 : Simple := ⟨71437,fromLucas 71437 2 [f2,f2,f3,f5953] (by decide +kernel)⟩
def f1694199893 : Simple := ⟨1694199893,fromLucas 1694199893 3 [f2,f2,f7,f7,f11,f11,f71437] (by decide +kernel)⟩
def f2997242914704161 : Simple := ⟨2997242914704161,fromLucas 2997242914704161 3 [f2,f2,f2,f2,f2,f5,f11057,f1694199893] (by decide +kernel)⟩
def f10453 : Simple := ⟨10453,by norm_num⟩
def f113023 : Simple := ⟨113023,fromLucas 113023 3 [f2,f3,f3,f3,f7,f13,f23] (by decide +kernel)⟩
def f1210476331 : Simple := ⟨1210476331,fromLucas 1210476331 3 [f2,f3,f3,f5,f7,f17,f113023] (by decide +kernel)⟩
def f3036746181106321 : Simple := ⟨3036746181106321,fromLucas 3036746181106321 7 [f2,f2,f2,f2,f3,f5,f10453,f1210476331] (by decide +kernel)⟩
def f14327 : Simple := ⟨14327,by norm_num⟩
def f3517 : Simple := ⟨3517,by norm_num⟩
def f1751467 : Simple := ⟨1751467,fromLucas 1751467 3 [f2,f3,f83,f3517] (by decide +kernel)⟩
def f4441720313 : Simple := ⟨4441720313,fromLucas 4441720313 3 [f2,f2,f2,f317,f1751467] (by decide +kernel)⟩
def f3054553292368849 : Simple := ⟨3054553292368849,fromLucas 3054553292368849 7 [f2,f2,f2,f2,f3,f14327,f4441720313] (by decide +kernel)⟩
def f81703 : Simple := ⟨81703,fromLucas 81703 3 [f2,f3,f3,f3,f17,f89] (by decide +kernel)⟩
def f79742129 : Simple := ⟨79742129,fromLucas 79742129 3 [f2,f2,f2,f2,f61,f81703] (by decide +kernel)⟩
def f3077523708970793 : Simple := ⟨3077523708970793,fromLucas 3077523708970793 3 [f2,f2,f2,f23,f137,f1531,f79742129] (by decide +kernel)⟩
def f8831 : Simple := ⟨8831,by norm_num⟩
def f7741 : Simple := ⟨7741,by norm_num⟩
def f29632549 : Simple := ⟨29632549,fromLucas 29632549 6 [f2,f2,f3,f11,f29,f7741] (by decide +kernel)⟩
def f3108818277801721 : Simple := ⟨3108818277801721,fromLucas 3108818277801721 67 [f2,f2,f2,f3,f3,f3,f5,f11,f8831,f29632549] (by decide +kernel)⟩
def f5557 : Simple := ⟨5557,by norm_num⟩
def f1013 : Simple := ⟨1013,by norm_num⟩
def f829 : Simple := ⟨829,by norm_num⟩
def f218857 : Simple := ⟨218857,fromLucas 218857 5 [f2,f2,f2,f3,f11,f829] (by decide +kernel)⟩
def f10067423 : Simple := ⟨10067423,fromLucas 10067423 5 [f2,f23,f218857] (by decide +kernel)⟩
def f101982994991 : Simple := ⟨101982994991,fromLucas 101982994991 13 [f2,f5,f1013,f10067423] (by decide +kernel)⟩
def f4533756025319897 : Simple := ⟨4533756025319897,fromLucas 4533756025319897 3 [f2,f2,f2,f5557,f101982994991] (by decide +kernel)⟩
def f309521 : Simple := ⟨309521,fromLucas 309521 6 [f2,f2,f2,f2,f5,f53,f73] (by decide +kernel)⟩
def f52618571 : Simple := ⟨52618571,fromLucas 52618571 2 [f2,f5,f17,f309521] (by decide +kernel)⟩
def f64510368047 : Simple := ⟨64510368047,fromLucas 64510368047 5 [f2,f613,f52618571] (by decide +kernel)⟩
def f4545658574063809 : Simple := ⟨4545658574063809,fromLucas 4545658574063809 7 [f2,f2,f2,f2,f2,f2,f3,f367,f64510368047] (by decide +kernel)⟩
def f13799 : Simple := ⟨13799,by norm_num⟩
def f887 : Simple := ⟨887,by norm_num⟩
def f771691 : Simple := ⟨771691,fromLucas 771691 10 [f2,f3,f5,f29,f887] (by decide +kernel)⟩
def f109580123 : Simple := ⟨109580123,fromLucas 109580123 2 [f2,f71,f771691] (by decide +kernel)⟩
def f4790320499533537 : Simple := ⟨4790320499533537,fromLucas 4790320499533537 5 [f2,f2,f2,f2,f2,f3,f3,f11,f13799,f109580123] (by decide +kernel)⟩
def f7193 : Simple := ⟨7193,by norm_num⟩
def f128969 : Simple := ⟨128969,fromLucas 128969 3 [f2,f2,f2,f7,f7,f7,f47] (by decide +kernel)⟩
def f574169989 : Simple := ⟨574169989,fromLucas 574169989 2 [f2,f2,f3,f7,f53,f128969] (by decide +kernel)⟩
def f4989045714899417 : Simple := ⟨4989045714899417,fromLucas 4989045714899417 3 [f2,f2,f2,f151,f7193,f574169989] (by decide +kernel)⟩
def f24590411 : Simple := ⟨24590411,fromLucas 24590411 2 [f2,f5,f13,f43,f53,f83] (by decide +kernel)⟩
def f91151 : Simple := ⟨91151,fromLucas 91151 7 [f2,f5,f5,f1823] (by decide +kernel)⟩
def f5104457 : Simple := ⟨5104457,fromLucas 5104457 3 [f2,f2,f2,f7,f91151] (by decide +kernel)⟩
def f5020827822473081 : Simple := ⟨5020827822473081,fromLucas 5020827822473081 3 [f2,f2,f2,f5,f24590411,f5104457] (by decide +kernel)⟩
def f1181 : Simple := ⟨1181,by norm_num⟩
def f238877 : Simple := ⟨238877,fromLucas 238877 2 [f2,f2,f11,f61,f89] (by decide +kernel)⟩
def f30576257 : Simple := ⟨30576257,fromLucas 30576257 3 [f2,f2,f2,f2,f2,f2,f2,f238877] (by decide +kernel)⟩
def f5065589289044761 : Simple := ⟨5065589289044761,fromLucas 5065589289044761 29 [f2,f2,f2,f3,f5,f7,f167,f1181,f30576257] (by decide +kernel)⟩
def f379 : Simple := ⟨379,by norm_num⟩
def f9791 : Simple := ⟨9791,by norm_num⟩
def f104117317763 : Simple := ⟨104117317763,fromLucas 104117317763 2 [f2,f379,f9791,f14029] (by decide +kernel)⟩
def f639905034971399 : Simple := ⟨639905034971399,fromLucas 639905034971399 7 [f2,f7,f439,f104117317763] (by decide +kernel)⟩
def f5119240279771193 : Simple := ⟨5119240279771193,fromLucas 5119240279771193 3 [f2,f2,f2,f639905034971399] (by decide +kernel)⟩
def f13781 : Simple := ⟨13781,by norm_num⟩
def f1783 : Simple := ⟨1783,by norm_num⟩
def f4083071 : Simple := ⟨4083071,fromLucas 4083071 11 [f2,f5,f229,f1783] (by decide +kernel)⟩
def f9453158643769 : Simple := ⟨9453158643769,fromLucas 9453158643769 17 [f2,f2,f2,f3,f7,f13781,f4083071] (by decide +kernel)⟩
def f5142518302210337 : Simple := ⟨5142518302210337,fromLucas 5142518302210337 3 [f2,f2,f2,f2,f2,f17,f9453158643769] (by decide +kernel)⟩
def f58129 : Simple := ⟨58129,fromLucas 58129 13 [f2,f2,f2,f2,f3,f7,f173] (by decide +kernel)⟩
def f26017 : Simple := ⟨26017,fromLucas 26017 5 [f2,f2,f2,f2,f2,f3,f271] (by decide +kernel)⟩
def f260171 : Simple := ⟨260171,fromLucas 260171 2 [f2,f5,f26017] (by decide +kernel)⟩
def f5143193098464721 : Simple := ⟨5143193098464721,fromLucas 5143193098464721 21 [f2,f2,f2,f2,f3,f5,f13,f109,f58129,f260171] (by decide +kernel)⟩
def f769973 : Simple := ⟨769973,fromLucas 769973 2 [f2,f2,f7,f107,f257] (by decide +kernel)⟩
def f883 : Simple := ⟨883,by norm_num⟩
def f21193 : Simple := ⟨21193,fromLucas 21193 11 [f2,f2,f2,f3,f883] (by decide +kernel)⟩
def f11571379 : Simple := ⟨11571379,fromLucas 11571379 3 [f2,f3,f7,f13,f21193] (by decide +kernel)⟩
def f5559621227326609 : Simple := ⟨5559621227326609,fromLucas 5559621227326609 19 [f2,f2,f2,f2,f3,f13,f769973,f11571379] (by decide +kernel)⟩
def f12547 : Simple := ⟨12547,by norm_num⟩
def f125471 : Simple := ⟨125471,fromLucas 125471 11 [f2,f5,f12547] (by decide +kernel)⟩
def f680347 : Simple := ⟨680347,fromLucas 680347 2 [f2,f3,f3,f3,f43,f293] (by decide +kernel)⟩
def f2888753363 : Simple := ⟨2888753363,fromLucas 2888753363 2 [f2,f11,f193,f680347] (by decide +kernel)⟩
def f5799276371343569 : Simple := ⟨5799276371343569,fromLucas 5799276371343569 3 [f2,f2,f2,f2,f125471,f2888753363] (by decide +kernel)⟩
def f5881 : Simple := ⟨5881,by norm_num⟩
def f175447 : Simple := ⟨175447,fromLucas 175447 3 [f2,f3,f3,f3,f3,f3,f19,f19] (by decide +kernel)⟩
def f5803945940957737 : Simple := ⟨5803945940957737,fromLucas 5803945940957737 7 [f2,f2,f2,f3,f11,f11,f13,f149,f5881,f175447] (by decide +kernel)⟩
def f4139 : Simple := ⟨4139,by norm_num⟩
def f3539 : Simple := ⟨3539,by norm_num⟩
def f49547 : Simple := ⟨49547,fromLucas 49547 2 [f2,f7,f3539] (by decide +kernel)⟩
def f6141619900289281 : Simple := ⟨6141619900289281,fromLucas 6141619900289281 13 [f2,f2,f2,f2,f2,f2,f2,f2,f3,f5,f11,f709,f4139,f49547] (by decide +kernel)⟩
def f2339 : Simple := ⟨2339,by norm_num⟩
def f28069 : Simple := ⟨28069,fromLucas 28069 7 [f2,f2,f3,f2339] (by decide +kernel)⟩
def f6898294755999793 : Simple := ⟨6898294755999793,fromLucas 6898294755999793 15 [f2,f2,f2,f2,f3,f3,f17,f307,f349,f937,f28069] (by decide +kernel)⟩
def f3229 : Simple := ⟨3229,by norm_num⟩
def f1549921 : Simple := ⟨1549921,fromLucas 1549921 17 [f2,f2,f2,f2,f2,f3,f5,f3229] (by decide +kernel)⟩
def f474275827 : Simple := ⟨474275827,fromLucas 474275827 2 [f2,f3,f3,f17,f1549921] (by decide +kernel)⟩
def f2845654963 : Simple := ⟨2845654963,fromLucas 2845654963 2 [f2,f3,f474275827] (by decide +kernel)⟩
def f7594870974329369 : Simple := ⟨7594870974329369,fromLucas 7594870974329369 3 [f2,f2,f2,f41,f79,f103,f2845654963] (by decide +kernel)⟩
def f4813 : Simple := ⟨4813,by norm_num⟩
def f1279 : Simple := ⟨1279,by norm_num⟩
def f890011 : Simple := ⟨890011,fromLucas 890011 12 [f2,f3,f3,f5,f11,f29,f31] (by decide +kernel)⟩
def f25043129519 : Simple := ⟨25043129519,fromLucas 25043129519 7 [f2,f11,f1279,f890011] (by decide +kernel)⟩
def f964260658999577 : Simple := ⟨964260658999577,fromLucas 964260658999577 3 [f2,f2,f2,f4813,f25043129519] (by decide +kernel)⟩
def f7714085271996617 : Simple := ⟨7714085271996617,fromLucas 7714085271996617 3 [f2,f2,f2,f964260658999577] (by decide +kernel)⟩
def f7079417 : Simple := ⟨7079417,fromLucas 7079417 3 [f2,f2,f2,f61,f89,f163] (by decide +kernel)⟩
def f11508209 : Simple := ⟨11508209,fromLucas 11508209 3 [f2,f2,f2,f2,f41,f53,f331] (by decide +kernel)⟩
def f7821255401678689 : Simple := ⟨7821255401678689,fromLucas 7821255401678689 7 [f2,f2,f2,f2,f2,f3,f7079417,f11508209] (by decide +kernel)⟩
def f28627 : Simple := ⟨28627,fromLucas 28627 5 [f2,f3,f13,f367] (by decide +kernel)⟩
def f845927851 : Simple := ⟨845927851,fromLucas 845927851 3 [f2,f3,f5,f5,f197,f28627] (by decide +kernel)⟩
def f7991825546960209 : Simple := ⟨7991825546960209,fromLucas 7991825546960209 7 [f2,f2,f2,f2,f3,f3,f3,f19,f1151,f845927851] (by decide +kernel)⟩
def f82325149 : Simple := ⟨82325149,fromLucas 82325149 6 [f2,f2,f3,f37,f157,f1181] (by decide +kernel)⟩
def f8046775533230969 : Simple := ⟨8046775533230969,fromLucas 8046775533230969 3 [f2,f2,f2,f47,f47,f5531,f82325149] (by decide +kernel)⟩
def f523 : Simple := ⟨523,by norm_num⟩
def f763429 : Simple := ⟨763429,fromLucas 763429 6 [f2,f2,f3,f113,f563] (by decide +kernel)⟩
def f7507 : Simple := ⟨7507,by norm_num⟩
def f630589 : Simple := ⟨630589,fromLucas 630589 2 [f2,f2,f3,f7,f7507] (by decide +kernel)⟩
def f2522357 : Simple := ⟨2522357,fromLucas 2522357 2 [f2,f2,f630589] (by decide +kernel)⟩
def f8056879777328153 : Simple := ⟨8056879777328153,fromLucas 8056879777328153 3 [f2,f2,f2,f523,f763429,f2522357] (by decide +kernel)⟩
def f19379 : Simple := ⟨19379,fromLucas 19379 2 [f2,f9689] (by decide +kernel)⟩
def f3732550433 : Simple := ⟨3732550433,fromLucas 3732550433 3 [f2,f2,f2,f2,f2,f13,f463,f19379] (by decide +kernel)⟩
def f8362316408882809 : Simple := ⟨8362316408882809,fromLucas 8362316408882809 11 [f2,f2,f2,f3,f277,f337,f3732550433] (by decide +kernel)⟩
def f228341 : Simple := ⟨228341,fromLucas 228341 2 [f2,f2,f5,f7,f7,f233] (by decide +kernel)⟩
def f456683 : Simple := ⟨456683,fromLucas 456683 2 [f2,f228341] (by decide +kernel)⟩
def f773621003 : Simple := ⟨773621003,fromLucas 773621003 2 [f2,f7,f11,f11,f456683] (by decide +kernel)⟩
def f1547242007 : Simple := ⟨1547242007,fromLucas 1547242007 5 [f2,f773621003] (by decide +kernel)⟩
def f485833990199 : Simple := ⟨485833990199,fromLucas 485833990199 17 [f2,f157,f1547242007] (by decide +kernel)⟩
def f8651731697463793 : Simple := ⟨8651731697463793,fromLucas 8651731697463793 10 [f2,f2,f2,f2,f3,f7,f53,f485833990199] (by decide +kernel)⟩
def f22721 : Simple := ⟨22721,fromLucas 22721 3 [f2,f2,f2,f2,f2,f2,f5,f71] (by decide +kernel)⟩
def f186629 : Simple := ⟨186629,fromLucas 186629 2 [f2,f2,f13,f37,f97] (by decide +kernel)⟩
def f8701295688468001 : Simple := ⟨8701295688468001,fromLucas 8701295688468001 7 [f2,f2,f2,f2,f2,f3,f3,f3,f5,f5,f5,f19,f22721,f186629] (by decide +kernel)⟩
def f9323 : Simple := ⟨9323,by norm_num⟩
def f9131535105120577 : Simple := ⟨9131535105120577,fromLucas 9131535105120577 5 [f2,f2,f2,f2,f2,f2,f3,f3,f43,f43,f71,f9323,f12953] (by decide +kernel)⟩
def f587 : Simple := ⟨587,by norm_num⟩
def f39821 : Simple := ⟨39821,fromLucas 39821 2 [f2,f2,f5,f11,f181] (by decide +kernel)⟩
def f8368223867 : Simple := ⟨8368223867,fromLucas 8368223867 2 [f2,f179,f587,f39821] (by decide +kernel)⟩
def f40970824052833 : Simple := ⟨40970824052833,fromLucas 40970824052833 5 [f2,f2,f2,f2,f2,f3,f3,f17,f8368223867] (by decide +kernel)⟩
def f163883296211333 : Simple := ⟨163883296211333,fromLucas 163883296211333 2 [f2,f2,f40970824052833] (by decide +kernel)⟩
def f9177464587834649 : Simple := ⟨9177464587834649,fromLucas 9177464587834649 6 [f2,f2,f2,f7,f163883296211333] (by decide +kernel)⟩
def f4643 : Simple := ⟨4643,by norm_num⟩
def f9929931902465401 : Simple := ⟨9929931902465401,fromLucas 9929931902465401 23 [f2,f2,f2,f3,f3,f5,f5,f7,f19,f29,f107,f2879,f4643] (by decide +kernel)⟩
def f50527 : Simple := ⟨50527,fromLucas 50527 3 [f2,f3,f3,f7,f401] (by decide +kernel)⟩
def f26497 : Simple := ⟨26497,fromLucas 26497 5 [f2,f2,f2,f2,f2,f2,f2,f3,f3,f23] (by decide +kernel)⟩
def f38897597 : Simple := ⟨38897597,fromLucas 38897597 2 [f2,f2,f367,f26497] (by decide +kernel)⟩
def f10613045971542601 : Simple := ⟨10613045971542601,fromLucas 10613045971542601 7 [f2,f2,f2,f3,f3,f3,f5,f5,f50527,f38897597] (by decide +kernel)⟩
def f2677 : Simple := ⟨2677,by norm_num⟩
def f6911 : Simple := ⟨6911,by norm_num⟩
def f241333 : Simple := ⟨241333,fromLucas 241333 14 [f2,f2,f3,f7,f13,f13,f17] (by decide +kernel)⟩
def f8929681551503 : Simple := ⟨8929681551503,fromLucas 8929681551503 5 [f2,f2677,f6911,f241333] (by decide +kernel)⟩
def f10715617861803601 : Simple := ⟨10715617861803601,fromLucas 10715617861803601 13 [f2,f2,f2,f2,f3,f5,f5,f8929681551503] (by decide +kernel)⟩
def f1039 : Simple := ⟨1039,by norm_num⟩
def f274121 : Simple := ⟨274121,fromLucas 274121 6 [f2,f2,f2,f5,f7,f11,f89] (by decide +kernel)⟩
def f548243 : Simple := ⟨548243,fromLucas 548243 2 [f2,f274121] (by decide +kernel)⟩
def f3289459 : Simple := ⟨3289459,fromLucas 3289459 3 [f2,f3,f548243] (by decide +kernel)⟩
def f41012974813 : Simple := ⟨41012974813,fromLucas 41012974813 5 [f2,f2,f3,f1039,f3289459] (by decide +kernel)⟩
def f6562075970081 : Simple := ⟨6562075970081,fromLucas 6562075970081 3 [f2,f2,f2,f2,f2,f5,f41012974813] (by decide +kernel)⟩
def f11234274060778673 : Simple := ⟨11234274060778673,fromLucas 11234274060778673 3 [f2,f2,f2,f2,f107,f6562075970081] (by decide +kernel)⟩
def f2663 : Simple := ⟨2663,by norm_num⟩
def f2659 : Simple := ⟨2659,by norm_num⟩
def f5106444643 : Simple := ⟨5106444643,fromLucas 5106444643 5 [f2,f3,f3,f13,f29,f283,f2659] (by decide +kernel)⟩
def f11531495847494033 : Simple := ⟨11531495847494033,fromLucas 11531495847494033 3 [f2,f2,f2,f2,f53,f2663,f5106444643] (by decide +kernel)⟩
def f4783 : Simple := ⟨4783,by norm_num⟩
def f52287757 : Simple := ⟨52287757,fromLucas 52287757 2 [f2,f2,f3,f911,f4783] (by decide +kernel)⟩
def f27921662239 : Simple := ⟨27921662239,fromLucas 27921662239 3 [f2,f3,f89,f52287757] (by decide +kernel)⟩
def f12159102098541809 : Simple := ⟨12159102098541809,fromLucas 12159102098541809 3 [f2,f2,f2,f2,f17,f1601,f27921662239] (by decide +kernel)⟩
def f185873 : Simple := ⟨185873,fromLucas 185873 3 [f2,f2,f2,f2,f11617] (by decide +kernel)⟩
def f22672045049 : Simple := ⟨22672045049,fromLucas 22672045049 3 [f2,f2,f2,f79,f193,f185873] (by decide +kernel)⟩
def f12288248416558001 : Simple := ⟨12288248416558001,fromLucas 12288248416558001 3 [f2,f2,f2,f2,f5,f5,f5,f271,f22672045049] (by decide +kernel)⟩
def f266099 : Simple := ⟨266099,fromLucas 266099 2 [f2,f7,f83,f229] (by decide +kernel)⟩
def f62921 : Simple := ⟨62921,fromLucas 62921 14 [f2,f2,f2,f5,f11,f11,f13] (by decide +kernel)⟩
def f10696571 : Simple := ⟨10696571,fromLucas 10696571 2 [f2,f5,f17,f62921] (by decide +kernel)⟩
def f1946775923 : Simple := ⟨1946775923,fromLucas 1946775923 2 [f2,f7,f13,f10696571] (by decide +kernel)⟩
def f12432843032025049 : Simple := ⟨12432843032025049,fromLucas 12432843032025049 11 [f2,f2,f2,f3,f266099,f1946775923] (by decide +kernel)⟩
def f73037 : Simple := ⟨73037,fromLucas 73037 2 [f2,f2,f19,f31,f31] (by decide +kernel)⟩
def f1022519 : Simple := ⟨1022519,fromLucas 1022519 7 [f2,f7,f73037] (by decide +kernel)⟩
def f34039657511 : Simple := ⟨34039657511,fromLucas 34039657511 13 [f2,f5,f3329,f1022519] (by decide +kernel)⟩
def f12469951973949697 : Simple := ⟨12469951973949697,fromLucas 12469951973949697 5 [f2,f2,f2,f2,f2,f2,f2,f2,f3,f3,f3,f53,f34039657511] (by decide +kernel)⟩
def f479327 : Simple := ⟨479327,fromLucas 479327 5 [f2,f443,f541] (by decide +kernel)⟩
def f67105781 : Simple := ⟨67105781,fromLucas 67105781 3 [f2,f2,f5,f7,f479327] (by decide +kernel)⟩
def f6844789663 : Simple := ⟨6844789663,fromLucas 6844789663 3 [f2,f3,f17,f67105781] (by decide +kernel)⟩
def f12481556087956457 : Simple := ⟨12481556087956457,fromLucas 12481556087956457 3 [f2,f2,f2,f103,f2213,f6844789663] (by decide +kernel)⟩
def f839 : Simple := ⟨839,by norm_num⟩
def f1327 : Simple := ⟨1327,by norm_num⟩
def f31849 : Simple := ⟨31849,fromLucas 31849 14 [f2,f2,f2,f3,f1327] (by decide +kernel)⟩
def f934871786647 : Simple := ⟨934871786647,fromLucas 934871786647 3 [f2,f3,f7,f7,f7,f17,f839,f31849] (by decide +kernel)⟩
def f12564676812535681 : Simple := ⟨12564676812535681,fromLucas 12564676812535681 17 [f2,f2,f2,f2,f2,f2,f2,f3,f5,f7,f934871786647] (by decide +kernel)⟩
def f4111 : Simple := ⟨4111,by norm_num⟩
def f1114873 : Simple := ⟨1114873,fromLucas 1114873 15 [f2,f2,f2,f3,f11,f41,f103] (by decide +kernel)⟩
def f6145179977 : Simple := ⟨6145179977,fromLucas 6145179977 3 [f2,f2,f2,f13,f53,f1114873] (by decide +kernel)⟩
def f12732468782265289 : Simple := ⟨12732468782265289,fromLucas 12732468782265289 11 [f2,f2,f2,f3,f3,f7,f4111,f6145179977] (by decide +kernel)⟩
def f14510233 : Simple := ⟨14510233,fromLucas 14510233 5 [f2,f2,f2,f3,f3,f3,f11,f31,f197] (by decide +kernel)⟩
def f2163475740301 : Simple := ⟨2163475740301,fromLucas 2163475740301 24 [f2,f2,f3,f5,f5,f7,f71,f14510233] (by decide +kernel)⟩
def f13344318366176569 : Simple := ⟨13344318366176569,fromLucas 13344318366176569 11 [f2,f2,f2,f3,f257,f2163475740301] (by decide +kernel)⟩
def f45013 : Simple := ⟨45013,fromLucas 45013 2 [f2,f2,f3,f11,f11,f31] (by decide +kernel)⟩
def f39199 : Simple := ⟨39199,fromLucas 39199 17 [f2,f3,f47,f139] (by decide +kernel)⟩
def f113833897 : Simple := ⟨113833897,fromLucas 113833897 10 [f2,f2,f2,f3,f11,f11,f39199] (by decide +kernel)⟩
def f13486381701299753 : Simple := ⟨13486381701299753,fromLucas 13486381701299753 3 [f2,f2,f2,f7,f47,f45013,f113833897] (by decide +kernel)⟩
def f6991 : Simple := ⟨6991,by norm_num⟩
def f315631 : Simple := ⟨315631,fromLucas 315631 23 [f2,f3,f3,f3,f5,f7,f167] (by decide +kernel)⟩
def f13239457927 : Simple := ⟨13239457927,fromLucas 13239457927 6 [f2,f3,f6991,f315631] (by decide +kernel)⟩
def f2224228931737 : Simple := ⟨2224228931737,fromLucas 2224228931737 5 [f2,f2,f2,f3,f7,f13239457927] (by decide +kernel)⟩
def f13487724242053169 : Simple := ⟨13487724242053169,fromLucas 13487724242053169 3 [f2,f2,f2,f2,f379,f2224228931737] (by decide +kernel)⟩
def f22133 : Simple := ⟨22133,fromLucas 22133 2 [f2,f2,f11,f503] (by decide +kernel)⟩
def f663991 : Simple := ⟨663991,fromLucas 663991 3 [f2,f3,f5,f22133] (by decide +kernel)⟩
def f1609 : Simple := ⟨1609,by norm_num⟩
def f16091 : Simple := ⟨16091,fromLucas 16091 6 [f2,f5,f1609] (by decide +kernel)⟩
def f32183 : Simple := ⟨32183,fromLucas 32183 5 [f2,f16091] (by decide +kernel)⟩
def f216720323 : Simple := ⟨216720323,fromLucas 216720323 2 [f2,f7,f13,f37,f32183] (by decide +kernel)⟩
def f433440647 : Simple := ⟨433440647,fromLucas 433440647 5 [f2,f216720323] (by decide +kernel)⟩
def f13814433054824497 : Simple := ⟨13814433054824497,fromLucas 13814433054824497 15 [f2,f2,f2,f2,f3,f663991,f433440647] (by decide +kernel)⟩
def f39607841859097 : Simple := ⟨39607841859097,fromLucas 39607841859097 5 [f2,f2,f2,f3,f7,f37,f59,f61,f73,f79,f307] (by decide +kernel)⟩
def f14258823069274921 : Simple := ⟨14258823069274921,fromLucas 14258823069274921 13 [f2,f2,f2,f3,f3,f5,f39607841859097] (by decide +kernel)⟩
def f117281 : Simple := ⟨117281,fromLucas 117281 3 [f2,f2,f2,f2,f2,f5,f733] (by decide +kernel)⟩
def f1901 : Simple := ⟨1901,by norm_num⟩
def f2075893 : Simple := ⟨2075893,fromLucas 2075893 5 [f2,f2,f3,f7,f13,f1901] (by decide +kernel)⟩
def f12173140346651 : Simple := ⟨12173140346651,fromLucas 12173140346651 2 [f2,f5,f5,f117281,f2075893] (by decide +kernel)⟩
def f14315613047661577 : Simple := ⟨14315613047661577,fromLucas 14315613047661577 5 [f2,f2,f2,f3,f7,f7,f12173140346651] (by decide +kernel)⟩
def f421 : Simple := ⟨421,by norm_num⟩
def f800743 : Simple := ⟨800743,fromLucas 800743 5 [f2,f3,f317,f421] (by decide +kernel)⟩
def f76871329 : Simple := ⟨76871329,fromLucas 76871329 7 [f2,f2,f2,f2,f2,f3,f800743] (by decide +kernel)⟩
def f99990381196751 : Simple := ⟨99990381196751,fromLucas 99990381196751 11 [f2,f5,f5,f5,f11,f11,f43,f76871329] (by decide +kernel)⟩
def f599942287180507 : Simple := ⟨599942287180507,fromLucas 599942287180507 2 [f2,f3,f99990381196751] (by decide +kernel)⟩
def f14398614892332169 : Simple := ⟨14398614892332169,fromLucas 14398614892332169 13 [f2,f2,f2,f3,f599942287180507] (by decide +kernel)⟩
def f4951 : Simple := ⟨4951,by norm_num⟩
def f1709 : Simple := ⟨1709,by norm_num⟩
def f30763 : Simple := ⟨30763,fromLucas 30763 2 [f2,f3,f3,f1709] (by decide +kernel)⟩
def f157931 : Simple := ⟨157931,fromLucas 157931 2 [f2,f5,f17,f929] (by decide +kernel)⟩
def f14432456177221801 : Simple := ⟨14432456177221801,fromLucas 14432456177221801 7 [f2,f2,f2,f3,f5,f5,f4951,f30763,f157931] (by decide +kernel)⟩
def f9733 : Simple := ⟨9733,by norm_num⟩
def f1214137 : Simple := ⟨1214137,fromLucas 1214137 5 [f2,f2,f2,f3,f3,f3,f7,f11,f73] (by decide +kernel)⟩
def f210582422402221 : Simple := ⟨210582422402221,fromLucas 210582422402221 2 [f2,f2,f3,f3,f3,f3,f5,f11,f9733,f1214137] (by decide +kernel)⟩
def f15161934412959913 : Simple := ⟨15161934412959913,fromLucas 15161934412959913 5 [f2,f2,f2,f3,f3,f210582422402221] (by decide +kernel)⟩
def f63421 : Simple := ⟨63421,fromLucas 63421 2 [f2,f2,f3,f5,f7,f151] (by decide +kernel)⟩
def f1093 : Simple := ⟨1093,by norm_num⟩
def f20583377 : Simple := ⟨20583377,fromLucas 20583377 3 [f2,f2,f2,f2,f11,f107,f1093] (by decide +kernel)⟩
def f15351719827951921 : Simple := ⟨15351719827951921,fromLucas 15351719827951921 13 [f2,f2,f2,f2,f3,f5,f7,f7,f63421,f20583377] (by decide +kernel)⟩
def f4965643 : Simple := ⟨4965643,fromLucas 4965643 2 [f2,f3,f3,f11,f31,f809] (by decide +kernel)⟩
def f2141 : Simple := ⟨2141,by norm_num⟩
def f55667 : Simple := ⟨55667,fromLucas 55667 2 [f2,f13,f2141] (by decide +kernel)⟩
def f15902030639226169 : Simple := ⟨15902030639226169,fromLucas 15902030639226169 23 [f2,f2,f2,f3,f3,f17,f47,f4965643,f55667] (by decide +kernel)⟩
def f6659 : Simple := ⟨6659,by norm_num⟩
def f10133 : Simple := ⟨10133,by norm_num⟩
def f141863 : Simple := ⟨141863,fromLucas 141863 5 [f2,f7,f10133] (by decide +kernel)⟩
def f16220076622056193 : Simple := ⟨16220076622056193,fromLucas 16220076622056193 5 [f2,f2,f2,f2,f2,f2,f2,f2,f3,f79,f283,f6659,f141863] (by decide +kernel)⟩
def f9151 : Simple := ⟨9151,by norm_num⟩
def f11149 : Simple := ⟨11149,by norm_num⟩
def f1867 : Simple := ⟨1867,by norm_num⟩
def f18671 : Simple := ⟨18671,fromLucas 18671 7 [f2,f5,f1867] (by decide +kernel)⟩
def f6646877 : Simple := ⟨6646877,fromLucas 6646877 2 [f2,f2,f89,f18671] (by decide +kernel)⟩
def f16275463100150953 : Simple := ⟨16275463100150953,fromLucas 16275463100150953 5 [f2,f2,f2,f3,f9151,f11149,f6646877] (by decide +kernel)⟩
def f31771 : Simple := ⟨31771,fromLucas 31771 10 [f2,f3,f3,f5,f353] (by decide +kernel)⟩
def f17477 : Simple := ⟨17477,fromLucas 17477 2 [f2,f2,f17,f257] (by decide +kernel)⟩
def f978713 : Simple := ⟨978713,fromLucas 978713 3 [f2,f2,f2,f7,f17477] (by decide +kernel)⟩
def f16691132465054833 : Simple := ⟨16691132465054833,fromLucas 16691132465054833 5 [f2,f2,f2,f2,f3,f53,f211,f31771,f978713] (by decide +kernel)⟩
def f208223 : Simple := ⟨208223,fromLucas 208223 5 [f2,f7,f107,f139] (by decide +kernel)⟩
def f1003634861 : Simple := ⟨1003634861,fromLucas 1003634861 2 [f2,f2,f5,f241,f208223] (by decide +kernel)⟩
def f180654274981 : Simple := ⟨180654274981,fromLucas 180654274981 7 [f2,f2,f3,f3,f5,f1003634861] (by decide +kernel)⟩
def f16965604272015673 : Simple := ⟨16965604272015673,fromLucas 16965604272015673 5 [f2,f2,f2,f3,f7,f13,f43,f180654274981] (by decide +kernel)⟩
def f743 : Simple := ⟨743,by norm_num⟩
def f2333 : Simple := ⟨2333,by norm_num⟩
def f3613 : Simple := ⟨3613,by norm_num⟩
def f6431141 : Simple := ⟨6431141,fromLucas 6431141 2 [f2,f2,f5,f89,f3613] (by decide +kernel)⟩
def f22295724002159 : Simple := ⟨22295724002159,fromLucas 22295724002159 11 [f2,f743,f2333,f6431141] (by decide +kernel)⟩
def f713463168069089 : Simple := ⟨713463168069089,fromLucas 713463168069089 3 [f2,f2,f2,f2,f2,f22295724002159] (by decide +kernel)⟩
def f17123116033658137 : Simple := ⟨17123116033658137,fromLucas 17123116033658137 7 [f2,f2,f2,f3,f713463168069089] (by decide +kernel)⟩
def f50221 : Simple := ⟨50221,fromLucas 50221 13 [f2,f2,f3,f3,f3,f3,f5,f31] (by decide +kernel)⟩
def f303581 : Simple := ⟨303581,fromLucas 303581 2 [f2,f2,f5,f43,f353] (by decide +kernel)⟩
def f47358637 : Simple := ⟨47358637,fromLucas 47358637 2 [f2,f2,f3,f13,f303581] (by decide +kernel)⟩
def f17980689702354121 : Simple := ⟨17980689702354121,fromLucas 17980689702354121 11 [f2,f2,f2,f3,f3,f3,f5,f7,f50221,f47358637] (by decide +kernel)⟩
def f647 : Simple := ⟨647,by norm_num⟩
def f439961 : Simple := ⟨439961,fromLucas 439961 3 [f2,f2,f2,f5,f17,f647] (by decide +kernel)⟩
def f825353 : Simple := ⟨825353,fromLucas 825353 3 [f2,f2,f2,f11,f83,f113] (by decide +kernel)⟩
def f762626173 : Simple := ⟨762626173,fromLucas 762626173 5 [f2,f2,f3,f7,f11,f825353] (by decide +kernel)⟩
def f18789443327158169 : Simple := ⟨18789443327158169,fromLucas 18789443327158169 3 [f2,f2,f2,f7,f439961,f762626173] (by decide +kernel)⟩
def f8641 : Simple := ⟨8641,by norm_num⟩
def f87517 : Simple := ⟨87517,fromLucas 87517 2 [f2,f2,f3,f3,f11,f13,f17] (by decide +kernel)⟩
def f90142511 : Simple := ⟨90142511,fromLucas 90142511 7 [f2,f5,f103,f87517] (by decide +kernel)⟩
def f1557842875103 : Simple := ⟨1557842875103,fromLucas 1557842875103 5 [f2,f8641,f90142511] (by decide +kernel)⟩
def f20875094526380201 : Simple := ⟨20875094526380201,fromLucas 20875094526380201 3 [f2,f2,f2,f5,f5,f67,f1557842875103] (by decide +kernel)⟩
def f5897 : Simple := ⟨5897,by norm_num⟩
def f88993 : Simple := ⟨88993,fromLucas 88993 5 [f2,f2,f2,f2,f2,f3,f3,f3,f103] (by decide +kernel)⟩
def f120702095831 : Simple := ⟨120702095831,fromLucas 120702095831 11 [f2,f5,f23,f5897,f88993] (by decide +kernel)⟩
def f21329508758487673 : Simple := ⟨21329508758487673,fromLucas 21329508758487673 5 [f2,f2,f2,f3,f37,f199,f120702095831] (by decide +kernel)⟩
def f3593 : Simple := ⟨3593,by norm_num⟩
def f182921 : Simple := ⟨182921,fromLucas 182921 11 [f2,f2,f2,f5,f17,f269] (by decide +kernel)⟩
def f1699 : Simple := ⟨1699,by norm_num⟩
def f20389 : Simple := ⟨20389,fromLucas 20389 6 [f2,f2,f3,f1699] (by decide +kernel)⟩
def f21547790995503337 : Simple := ⟨21547790995503337,fromLucas 21547790995503337 10 [f2,f2,f2,f3,f67,f3593,f182921,f20389] (by decide +kernel)⟩
def f18251 : Simple := ⟨18251,fromLucas 18251 2 [f2,f5,f5,f5,f73] (by decide +kernel)⟩
def f32304271 : Simple := ⟨32304271,fromLucas 32304271 6 [f2,f3,f5,f59,f18251] (by decide +kernel)⟩
def f23606539858877 : Simple := ⟨23606539858877,fromLucas 23606539858877 3 [f2,f2,f13,f13,f23,f47,f32304271] (by decide +kernel)⟩
def f23795392177748017 : Simple := ⟨23795392177748017,fromLucas 23795392177748017 10 [f2,f2,f2,f2,f3,f3,f7,f23606539858877] (by decide +kernel)⟩
def f1069 : Simple := ⟨1069,by norm_num⟩
def f1637 : Simple := ⟨1637,by norm_num⟩
def f24921340957 : Simple := ⟨24921340957,fromLucas 24921340957 2 [f2,f2,f3,f3,f3,f3,f19,f1637,f2473] (by decide +kernel)⟩
def f106563653932133 : Simple := ⟨106563653932133,fromLucas 106563653932133 2 [f2,f2,f1069,f24921340957] (by decide +kernel)⟩
def f23870258480797793 : Simple := ⟨23870258480797793,fromLucas 23870258480797793 3 [f2,f2,f2,f2,f2,f7,f106563653932133] (by decide +kernel)⟩
def f4493 : Simple := ⟨4493,by norm_num⟩
def f188707 : Simple := ⟨188707,fromLucas 188707 3 [f2,f3,f7,f4493] (by decide +kernel)⟩
def f1267848359857 : Simple := ⟨1267848359857,fromLucas 1267848359857 5 [f2,f2,f2,f2,f3,f3,f13,f37,f97,f188707] (by decide +kernel)⟩
def f23967405394736729 : Simple := ⟨23967405394736729,fromLucas 23967405394736729 3 [f2,f2,f2,f17,f139,f1267848359857] (by decide +kernel)⟩
def f4373 : Simple := ⟨4373,by norm_num⟩
def f607 : Simple := ⟨607,by norm_num⟩
def f1059823 : Simple := ⟨1059823,fromLucas 1059823 5 [f2,f3,f3,f97,f607] (by decide +kernel)⟩
def f23986903781760233 : Simple := ⟨23986903781760233,fromLucas 23986903781760233 3 [f2,f2,f2,f523,f1237,f4373,f1059823] (by decide +kernel)⟩
def f40393537 : Simple := ⟨40393537,fromLucas 40393537 13 [f2,f2,f2,f2,f2,f2,f3,f101,f2083] (by decide +kernel)⟩
def f24019813839920113 : Simple := ⟨24019813839920113,fromLucas 24019813839920113 5 [f2,f2,f2,f2,f3,f3,f3,f3,f19,f19,f31,f41,f40393537] (by decide +kernel)⟩
def f13831 : Simple := ⟨13831,by norm_num⟩
def f138311 : Simple := ⟨138311,fromLucas 138311 23 [f2,f5,f13831] (by decide +kernel)⟩
def f24362143002848641 : Simple := ⟨24362143002848641,fromLucas 24362143002848641 31 [f2,f2,f2,f2,f2,f2,f2,f3,f5,f11,f149,f223,f251,f138311] (by decide +kernel)⟩
def f7177 : Simple := ⟨7177,by norm_num⟩
def f11717 : Simple := ⟨11717,by norm_num⟩
def f26596915349669081 : Simple := ⟨26596915349669081,fromLucas 26596915349669081 15 [f2,f2,f2,f5,f13,f13,f13,f59,f61,f7177,f11717] (by decide +kernel)⟩
def f719 : Simple := ⟨719,by norm_num⟩
def f573763 : Simple := ⟨573763,fromLucas 573763 5 [f2,f3,f7,f19,f719] (by decide +kernel)⟩
def f516386701 : Simple := ⟨516386701,fromLucas 516386701 7 [f2,f2,f3,f3,f5,f5,f573763] (by decide +kernel)⟩
def f28955810036563489 : Simple := ⟨28955810036563489,fromLucas 28955810036563489 11 [f2,f2,f2,f2,f2,f3,f3,f13,f17,f881,f516386701] (by decide +kernel)⟩
def f18211 : Simple := ⟨18211,fromLucas 18211 7 [f2,f3,f5,f607] (by decide +kernel)⟩
def f2585963 : Simple := ⟨2585963,fromLucas 2585963 2 [f2,f71,f18211] (by decide +kernel)⟩
def f49883226271 : Simple := ⟨49883226271,fromLucas 49883226271 13 [f2,f3,f5,f643,f2585963] (by decide +kernel)⟩
def f3491825838971 : Simple := ⟨3491825838971,fromLucas 3491825838971 2 [f2,f5,f7,f49883226271] (by decide +kernel)⟩
def f29079925586950489 : Simple := ⟨29079925586950489,fromLucas 29079925586950489 7 [f2,f2,f2,f3,f347,f3491825838971] (by decide +kernel)⟩
def f23719 : Simple := ⟨23719,fromLucas 23719 6 [f2,f3,f59,f67] (by decide +kernel)⟩
def f74149 : Simple := ⟨74149,fromLucas 74149 2 [f2,f2,f3,f37,f167] (by decide +kernel)⟩
def f33430132410048001 : Simple := ⟨33430132410048001,fromLucas 33430132410048001 14 [f2,f2,f2,f2,f2,f2,f2,f2,f2,f3,f3,f3,f5,f5,f5,f11,f23719,f74149] (by decide +kernel)⟩
def f7723 : Simple := ⟨7723,by norm_num⟩
def f15245203 : Simple := ⟨15245203,fromLucas 15245203 2 [f2,f3,f7,f47,f7723] (by decide +kernel)⟩
def f2927078977 : Simple := ⟨2927078977,fromLucas 2927078977 5 [f2,f2,f2,f2,f2,f2,f3,f15245203] (by decide +kernel)⟩
def f11602941064829 : Simple := ⟨11602941064829,fromLucas 11602941064829 2 [f2,f2,f991,f2927078977] (by decide +kernel)⟩
def f23205882129659 : Simple := ⟨23205882129659,fromLucas 23205882129659 2 [f2,f11602941064829] (by decide +kernel)⟩
def f35087293780044409 : Simple := ⟨35087293780044409,fromLucas 35087293780044409 11 [f2,f2,f2,f3,f3,f3,f7,f23205882129659] (by decide +kernel)⟩
def f1031 : Simple := ⟨1031,by norm_num⟩
def f23371 : Simple := ⟨23371,fromLucas 23371 2 [f2,f3,f5,f19,f41] (by decide +kernel)⟩
def f393301 : Simple := ⟨393301,fromLucas 393301 2 [f2,f2,f3,f3,f5,f5,f19,f23] (by decide +kernel)⟩
def f56860707832807 : Simple := ⟨56860707832807,fromLucas 56860707832807 3 [f2,f3,f1031,f23371,f393301] (by decide +kernel)⟩
def f36390853012996481 : Simple := ⟨36390853012996481,fromLucas 36390853012996481 3 [f2,f2,f2,f2,f2,f2,f2,f5,f56860707832807] (by decide +kernel)⟩
def f42901 : Simple := ⟨42901,fromLucas 42901 6 [f2,f2,f3,f5,f5,f11,f13] (by decide +kernel)⟩
def f261676365541 : Simple := ⟨261676365541,fromLucas 261676365541 6 [f2,f2,f3,f5,f277,f367,f42901] (by decide +kernel)⟩
def f37065933826151569 : Simple := ⟨37065933826151569,fromLucas 37065933826151569 14 [f2,f2,f2,f2,f3,f13,f227,f261676365541] (by decide +kernel)⟩
def f2621 : Simple := ⟨2621,by norm_num⟩
def f94547 : Simple := ⟨94547,fromLucas 94547 2 [f2,f41,f1153] (by decide +kernel)⟩
def f52379039 : Simple := ⟨52379039,fromLucas 52379039 11 [f2,f277,f94547] (by decide +kernel)⟩
def f38912191127913361 : Simple := ⟨38912191127913361,fromLucas 38912191127913361 7 [f2,f2,f2,f2,f3,f5,f1181,f2621,f52379039] (by decide +kernel)⟩
def f15737 : Simple := ⟨15737,by norm_num⟩
def f1117 : Simple := ⟨1117,by norm_num⟩
def f93828001 : Simple := ⟨93828001,fromLucas 93828001 17 [f2,f2,f2,f2,f2,f3,f5,f5,f5,f7,f1117] (by decide +kernel)⟩
def f44297137552111 : Simple := ⟨44297137552111,fromLucas 44297137552111 3 [f2,f3,f5,f15737,f93828001] (by decide +kernel)⟩
def f41107743648359009 : Simple := ⟨41107743648359009,fromLucas 41107743648359009 3 [f2,f2,f2,f2,f2,f29,f44297137552111] (by decide +kernel)⟩
def f416393 : Simple := ⟨416393,fromLucas 416393 3 [f2,f2,f2,f23,f31,f73] (by decide +kernel)⟩
def f832787 : Simple := ⟨832787,fromLucas 832787 2 [f2,f416393] (by decide +kernel)⟩
def f4996723 : Simple := ⟨4996723,fromLucas 4996723 5 [f2,f3,f832787] (by decide +kernel)⟩
def f2478374609 : Simple := ⟨2478374609,fromLucas 2478374609 3 [f2,f2,f2,f2,f31,f4996723] (by decide +kernel)⟩
def f41726212322077081 : Simple := ⟨41726212322077081,fromLucas 41726212322077081 11 [f2,f2,f2,f3,f3,f3,f5,f7,f17,f131,f2478374609] (by decide +kernel)⟩
def f24137 : Simple := ⟨24137,fromLucas 24137 3 [f2,f2,f2,f7,f431] (by decide +kernel)⟩
def f5375442750049 : Simple := ⟨5375442750049,fromLucas 5375442750049 13 [f2,f2,f2,f2,f2,f3,f3,f3,f7,f23,f1601,f24137] (by decide +kernel)⟩
def f43863612840399841 : Simple := ⟨43863612840399841,fromLucas 43863612840399841 7 [f2,f2,f2,f2,f2,f3,f5,f17,f5375442750049] (by decide +kernel)⟩
def f919 : Simple := ⟨919,by norm_num⟩
def f1178159 : Simple := ⟨1178159,fromLucas 1178159 11 [f2,f641,f919] (by decide +kernel)⟩
def f6299 : Simple := ⟨6299,by norm_num⟩
def f41609 : Simple := ⟨41609,fromLucas 41609 3 [f2,f2,f2,f7,f743] (by decide +kernel)⟩
def f4717711639 : Simple := ⟨4717711639,fromLucas 4717711639 3 [f2,f3,f3,f6299,f41609] (by decide +kernel)⟩
def f44465715415140809 : Simple := ⟨44465715415140809,fromLucas 44465715415140809 3 [f2,f2,f2,f1178159,f4717711639] (by decide +kernel)⟩
def f12071 : Simple := ⟨12071,by norm_num⟩
def f38149 : Simple := ⟨38149,fromLucas 38149 6 [f2,f2,f3,f11,f17,f17] (by decide +kernel)⟩
def f152597 : Simple := ⟨152597,fromLucas 152597 2 [f2,f2,f38149] (by decide +kernel)⟩
def f1220777 : Simple := ⟨1220777,fromLucas 1220777 3 [f2,f2,f2,f152597] (by decide +kernel)⟩
def f13262399250301 : Simple := ⟨13262399250301,fromLucas 13262399250301 2 [f2,f2,f3,f3,f5,f5,f12071,f1220777] (by decide +kernel)⟩
def f46789744555061929 : Simple := ⟨46789744555061929,fromLucas 46789744555061929 13 [f2,f2,f2,f3,f3,f7,f7,f13262399250301] (by decide +kernel)⟩
def f1931 : Simple := ⟨1931,by norm_num⟩
def f1009201 : Simple := ⟨1009201,fromLucas 1009201 11 [f2,f2,f2,f2,f3,f5,f5,f29,f29] (by decide +kernel)⟩
def f48446678269538009 : Simple := ⟨48446678269538009,fromLucas 48446678269538009 3 [f2,f2,f2,f233,f1931,f13337,f1009201] (by decide +kernel)⟩
def f2917 : Simple := ⟨2917,by norm_num⟩
def f116681 : Simple := ⟨116681,fromLucas 116681 3 [f2,f2,f2,f5,f2917] (by decide +kernel)⟩
def f1400173 : Simple := ⟨1400173,fromLucas 1400173 2 [f2,f2,f3,f116681] (by decide +kernel)⟩
def f2659186158833 : Simple := ⟨2659186158833,fromLucas 2659186158833 3 [f2,f2,f2,f2,f7,f31,f547,f1400173] (by decide +kernel)⟩
def f31910233905997 : Simple := ⟨31910233905997,fromLucas 31910233905997 5 [f2,f2,f3,f2659186158833] (by decide +kernel)⟩
def f49014119279611393 : Simple := ⟨49014119279611393,fromLucas 49014119279611393 5 [f2,f2,f2,f2,f2,f2,f2,f2,f2,f3,f31910233905997] (by decide +kernel)⟩
def f5421803 : Simple := ⟨5421803,fromLucas 5421803 2 [f2,f19,f61,f2339] (by decide +kernel)⟩
def f10843607 : Simple := ⟨10843607,fromLucas 10843607 5 [f2,f5421803] (by decide +kernel)⟩
def f53781428094500857 : Simple := ⟨53781428094500857,fromLucas 53781428094500857 5 [f2,f2,f2,f3,f23,f2389,f3761,f10843607] (by decide +kernel)⟩
def f10529 : Simple := ⟨10529,by norm_num⟩
def f126349 : Simple := ⟨126349,fromLucas 126349 2 [f2,f2,f3,f10529] (by decide +kernel)⟩
def f359336557 : Simple := ⟨359336557,fromLucas 359336557 2 [f2,f2,f3,f3,f79,f126349] (by decide +kernel)⟩
def f1345207304073403 : Simple := ⟨1345207304073403,fromLucas 1345207304073403 2 [f2,f3,f3,f7,f11,f37,f73,f359336557] (by decide +kernel)⟩
def f53808292162936121 : Simple := ⟨53808292162936121,fromLucas 53808292162936121 3 [f2,f2,f2,f5,f1345207304073403] (by decide +kernel)⟩
def f43691 : Simple := ⟨43691,fromLucas 43691 6 [f2,f5,f17,f257] (by decide +kernel)⟩
def f349529 : Simple := ⟨349529,fromLucas 349529 3 [f2,f2,f2,f43691] (by decide +kernel)⟩
def f27263263 : Simple := ⟨27263263,fromLucas 27263263 3 [f2,f3,f13,f349529] (by decide +kernel)⟩
def f2929055923669 : Simple := ⟨2929055923669,fromLucas 2929055923669 10 [f2,f2,f3,f7,f1279,f27263263] (by decide +kernel)⟩
def f123020348794099 : Simple := ⟨123020348794099,fromLucas 123020348794099 3 [f2,f3,f7,f2929055923669] (by decide +kernel)⟩
def f55113116259756353 : Simple := ⟨55113116259756353,fromLucas 55113116259756353 3 [f2,f2,f2,f2,f2,f2,f7,f123020348794099] (by decide +kernel)⟩
def f1811 : Simple := ⟨1811,by norm_num⟩
def f15277 : Simple := ⟨15277,by norm_num⟩
def f61505203 : Simple := ⟨61505203,fromLucas 61505203 3 [f2,f3,f11,f61,f15277] (by decide +kernel)⟩
def f56799691843781489 : Simple := ⟨56799691843781489,fromLucas 56799691843781489 3 [f2,f2,f2,f2,f7,f29,f157,f1811,f61505203] (by decide +kernel)⟩
def f47653 : Simple := ⟨47653,fromLucas 47653 13 [f2,f2,f3,f11,f19,f19] (by decide +kernel)⟩
def f5419 : Simple := ⟨5419,by norm_num⟩
def f11054761 : Simple := ⟨11054761,fromLucas 11054761 19 [f2,f2,f2,f3,f5,f17,f5419] (by decide +kernel)⟩
def f5040971017 : Simple := ⟨5040971017,fromLucas 5040971017 5 [f2,f2,f2,f3,f19,f11054761] (by decide +kernel)⟩
def f30245826103 : Simple := ⟨30245826103,fromLucas 30245826103 5 [f2,f3,f5040971017] (by decide +kernel)⟩
def f57652174051450361 : Simple := ⟨57652174051450361,fromLucas 57652174051450361 3 [f2,f2,f2,f5,f47653,f30245826103] (by decide +kernel)⟩
def f16097 : Simple := ⟨16097,fromLucas 16097 3 [f2,f2,f2,f2,f2,f503] (by decide +kernel)⟩
def f38543 : Simple := ⟨38543,fromLucas 38543 5 [f2,f7,f2753] (by decide +kernel)⟩
def f11909 : Simple := ⟨11909,by norm_num⟩
def f1238537 : Simple := ⟨1238537,fromLucas 1238537 3 [f2,f2,f2,f13,f11909] (by decide +kernel)⟩
def f61473711025626161 : Simple := ⟨61473711025626161,fromLucas 61473711025626161 3 [f2,f2,f2,f2,f5,f16097,f38543,f1238537] (by decide +kernel)⟩
def f34763 : Simple := ⟨34763,fromLucas 34763 2 [f2,f7,f13,f191] (by decide +kernel)⟩
def f136955652049 : Simple := ⟨136955652049,fromLucas 136955652049 7 [f2,f2,f2,f2,f3,f3,f109,f251,f34763] (by decide +kernel)⟩
def f61816303108836641 : Simple := ⟨61816303108836641,fromLucas 61816303108836641 3 [f2,f2,f2,f2,f2,f5,f7,f13,f31,f136955652049] (by decide +kernel)⟩
def f4673 : Simple := ⟨4673,by norm_num⟩
def f54013489 : Simple := ⟨54013489,fromLucas 54013489 7 [f2,f2,f2,f2,f3,f17,f37,f1789] (by decide +kernel)⟩
def f499761967512061 : Simple := ⟨499761967512061,fromLucas 499761967512061 2 [f2,f2,f3,f3,f5,f11,f4673,f54013489] (by decide +kernel)⟩
def f7996191480192977 : Simple := ⟨7996191480192977,fromLucas 7996191480192977 3 [f2,f2,f2,f2,f499761967512061] (by decide +kernel)⟩
def f63969531841543817 : Simple := ⟨63969531841543817,fromLucas 63969531841543817 3 [f2,f2,f2,f7996191480192977] (by decide +kernel)⟩
def f1619 : Simple := ⟨1619,by norm_num⟩
def f509 : Simple := ⟨509,by norm_num⟩
def f161071 : Simple := ⟨161071,fromLucas 161071 11 [f2,f3,f5,f7,f13,f59] (by decide +kernel)⟩
def f1147791947 : Simple := ⟨1147791947,fromLucas 1147791947 2 [f2,f7,f509,f161071] (by decide +kernel)⟩
def f64965299670267281 : Simple := ⟨64965299670267281,fromLucas 64965299670267281 3 [f2,f2,f2,f2,f5,f19,f23,f1619,f1147791947] (by decide +kernel)⟩
def f1499 : Simple := ⟨1499,by norm_num⟩
def f1253999 : Simple := ⟨1253999,fromLucas 1253999 13 [f2,f127,f4937] (by decide +kernel)⟩
def f1355515235047 : Simple := ⟨1355515235047,fromLucas 1355515235047 5 [f2,f3,f3,f7,f23,f373,f1253999] (by decide +kernel)⟩
def f65021354794734497 : Simple := ⟨65021354794734497,fromLucas 65021354794734497 3 [f2,f2,f2,f2,f2,f1499,f1355515235047] (by decide +kernel)⟩
def f9181 : Simple := ⟨9181,by norm_num⟩
def f1431373 : Simple := ⟨1431373,fromLucas 1431373 6 [f2,f2,f3,f101,f1181] (by decide +kernel)⟩
def f68484120586123057 : Simple := ⟨68484120586123057,fromLucas 68484120586123057 15 [f2,f2,f2,f2,f3,f151,f719,f9181,f1431373] (by decide +kernel)⟩
def f29027837 : Simple := ⟨29027837,fromLucas 29027837 2 [f2,f2,f41,f263,f673] (by decide +kernel)⟩
def f3660642468397 : Simple := ⟨3660642468397,fromLucas 3660642468397 6 [f2,f2,f3,f3,f31,f113,f29027837] (by decide +kernel)⟩
def f68702937846874897 : Simple := ⟨68702937846874897,fromLucas 68702937846874897 5 [f2,f2,f2,f2,f3,f17,f23,f3660642468397] (by decide +kernel)⟩
def f4253 : Simple := ⟨4253,by norm_num⟩
def f2781463 : Simple := ⟨2781463,fromLucas 2781463 6 [f2,f3,f109,f4253] (by decide +kernel)⟩
def f11125853 : Simple := ⟨11125853,fromLucas 11125853 2 [f2,f2,f2781463] (by decide +kernel)⟩
def f9901 : Simple := ⟨9901,by norm_num⟩
def f10871299 : Simple := ⟨10871299,fromLucas 10871299 2 [f2,f3,f3,f61,f9901] (by decide +kernel)⟩
def f782733529 : Simple := ⟨782733529,fromLucas 782733529 19 [f2,f2,f2,f3,f3,f10871299] (by decide +kernel)⟩
def f69668625454601897 : Simple := ⟨69668625454601897,fromLucas 69668625454601897 3 [f2,f2,f2,f11125853,f782733529] (by decide +kernel)⟩
def f3607 : Simple := ⟨3607,by norm_num⟩
def f230849 : Simple := ⟨230849,fromLucas 230849 3 [f2,f2,f2,f2,f2,f2,f3607] (by decide +kernel)⟩
def f16194519049 : Simple := ⟨16194519049,fromLucas 16194519049 17 [f2,f2,f2,f3,f37,f79,f230849] (by decide +kernel)⟩
def f30963920421689 : Simple := ⟨30963920421689,fromLucas 30963920421689 3 [f2,f2,f2,f239,f16194519049] (by decide +kernel)⟩
def f81249327186511937 : Simple := ⟨81249327186511937,fromLucas 81249327186511937 3 [f2,f2,f2,f2,f2,f2,f41,f30963920421689] (by decide +kernel)⟩
def f1831 : Simple := ⟨1831,by norm_num⟩
def f55330359137 : Simple := ⟨55330359137,fromLucas 55330359137 3 [f2,f2,f2,f2,f2,f13,f17,f1831,f4273] (by decide +kernel)⟩
def f55773002010097 : Simple := ⟨55773002010097,fromLucas 55773002010097 10 [f2,f2,f2,f2,f3,f3,f7,f55330359137] (by decide +kernel)⟩
def f85667331087508993 : Simple := ⟨85667331087508993,fromLucas 85667331087508993 5 [f2,f2,f2,f2,f2,f2,f2,f2,f2,f3,f55773002010097] (by decide +kernel)⟩
def f3167 : Simple := ⟨3167,by norm_num⟩
def f36847 : Simple := ⟨36847,fromLucas 36847 3 [f2,f3,f3,f23,f89] (by decide +kernel)⟩
def f221083 : Simple := ⟨221083,fromLucas 221083 2 [f2,f3,f36847] (by decide +kernel)⟩
def f1326499 : Simple := ⟨1326499,fromLucas 1326499 2 [f2,f3,f221083] (by decide +kernel)⟩
def f680565617947 : Simple := ⟨680565617947,fromLucas 680565617947 19 [f2,f3,f3,f3,f3,f3167,f1326499] (by decide +kernel)⟩
def f89714882020245329 : Simple := ⟨89714882020245329,fromLucas 89714882020245329 3 [f2,f2,f2,f2,f7,f11,f107,f680565617947] (by decide +kernel)⟩
def f9949 : Simple := ⟨9949,by norm_num⟩
def f25907197 : Simple := ⟨25907197,fromLucas 25907197 2 [f2,f2,f3,f7,f31,f9949] (by decide +kernel)⟩
def f725401517 : Simple := ⟨725401517,fromLucas 725401517 2 [f2,f2,f7,f25907197] (by decide +kernel)⟩
def f385645208482711 : Simple := ⟨385645208482711,fromLucas 385645208482711 6 [f2,f3,f3,f3,f5,f11,f179,f725401517] (by decide +kernel)⟩
def f92554850035850641 : Simple := ⟨92554850035850641,fromLucas 92554850035850641 7 [f2,f2,f2,f2,f3,f5,f385645208482711] (by decide +kernel)⟩
def f5669 : Simple := ⟨5669,by norm_num⟩
def f136057 : Simple := ⟨136057,fromLucas 136057 5 [f2,f2,f2,f3,f5669] (by decide +kernel)⟩
def f73198667 : Simple := ⟨73198667,fromLucas 73198667 2 [f2,f269,f136057] (by decide +kernel)⟩
def f19609 : Simple := ⟨19609,fromLucas 19609 13 [f2,f2,f2,f3,f19,f43] (by decide +kernel)⟩
def f40237669 : Simple := ⟨40237669,fromLucas 40237669 6 [f2,f2,f3,f3,f3,f19,f19609] (by decide +kernel)⟩
def f94250999487591137 : Simple := ⟨94250999487591137,fromLucas 94250999487591137 3 [f2,f2,f2,f2,f2,f73198667,f40237669] (by decide +kernel)⟩
def f8849 : Simple := ⟨8849,by norm_num⟩
def f106189 : Simple := ⟨106189,fromLucas 106189 6 [f2,f2,f3,f8849] (by decide +kernel)⟩
def f5051 : Simple := ⟨5051,by norm_num⟩
def f101021 : Simple := ⟨101021,fromLucas 101021 2 [f2,f2,f5,f5051] (by decide +kernel)⟩
def f4242883 : Simple := ⟨4242883,fromLucas 4242883 2 [f2,f3,f7,f101021] (by decide +kernel)⟩
def f16971533 : Simple := ⟨16971533,fromLucas 16971533 2 [f2,f2,f4242883] (by decide +kernel)⟩
def f94953792923327057 : Simple := ⟨94953792923327057,fromLucas 94953792923327057 3 [f2,f2,f2,f2,f37,f89,f106189,f16971533] (by decide +kernel)⟩
def f42961 : Simple := ⟨42961,fromLucas 42961 11 [f2,f2,f2,f2,f3,f5,f179] (by decide +kernel)⟩
def f727 : Simple := ⟨727,by norm_num⟩
def f556883 : Simple := ⟨556883,fromLucas 556883 2 [f2,f383,f727] (by decide +kernel)⟩
def f95292969508492057 : Simple := ⟨95292969508492057,fromLucas 95292969508492057 15 [f2,f2,f2,f3,f3,f7,f7,f1129,f42961,f556883] (by decide +kernel)⟩
def f1919459 : Simple := ⟨1919459,fromLucas 1919459 2 [f2,f31,f83,f373] (by decide +kernel)⟩
def f78653 : Simple := ⟨78653,fromLucas 78653 3 [f2,f2,f7,f53,f53] (by decide +kernel)⟩
def f943837 : Simple := ⟨943837,fromLucas 943837 5 [f2,f2,f3,f78653] (by decide +kernel)⟩
def f6370899751 : Simple := ⟨6370899751,fromLucas 6370899751 3 [f2,f3,f3,f3,f5,f5,f5,f943837] (by decide +kernel)⟩
def f97829446921237673 : Simple := ⟨97829446921237673,fromLucas 97829446921237673 3 [f2,f2,f2,f1919459,f6370899751] (by decide +kernel)⟩
def f138571 : Simple := ⟨138571,fromLucas 138571 19 [f2,f3,f5,f31,f149] (by decide +kernel)⟩
def f25799980207 : Simple := ⟨25799980207,fromLucas 25799980207 3 [f2,f3,f7,f11,f13,f31,f138571] (by decide +kernel)⟩
def f6398653091138071 : Simple := ⟨6398653091138071,fromLucas 6398653091138071 3 [f2,f3,f5,f7,f1181,f25799980207] (by decide +kernel)⟩
def f102378449458209137 : Simple := ⟨102378449458209137,fromLucas 102378449458209137 3 [f2,f2,f2,f2,f6398653091138071] (by decide +kernel)⟩
def f2273 : Simple := ⟨2273,by norm_num⟩
def f2917532999 : Simple := ⟨2917532999,fromLucas 2917532999 17 [f2,f353,f467,f8849] (by decide +kernel)⟩
def f262577969911 : Simple := ⟨262577969911,fromLucas 262577969911 6 [f2,f3,f3,f5,f2917532999] (by decide +kernel)⟩
def f105043791706955729 : Simple := ⟨105043791706955729,fromLucas 105043791706955729 3 [f2,f2,f2,f2,f11,f2273,f262577969911] (by decide +kernel)⟩
def f4691 : Simple := ⟨4691,by norm_num⟩
def f9413 : Simple := ⟨9413,by norm_num⟩
def f3821 : Simple := ⟨3821,by norm_num⟩
def f45853 : Simple := ⟨45853,fromLucas 45853 5 [f2,f2,f3,f3821] (by decide +kernel)⟩
def f112589663832301993 : Simple := ⟨112589663832301993,fromLucas 112589663832301993 5 [f2,f2,f2,f3,f7,f331,f4691,f9413,f45853] (by decide +kernel)⟩
def f571 : Simple := ⟨571,by norm_num⟩
def f12703 : Simple := ⟨12703,by norm_num⟩
def f61681271 : Simple := ⟨61681271,fromLucas 61681271 11 [f2,f5,f7,f17,f17,f3049] (by decide +kernel)⟩
def f894799465855847 : Simple := ⟨894799465855847,fromLucas 894799465855847 5 [f2,f571,f12703,f61681271] (by decide +kernel)⟩
def f114534331629548417 : Simple := ⟨114534331629548417,fromLucas 114534331629548417 3 [f2,f2,f2,f2,f2,f2,f2,f894799465855847] (by decide +kernel)⟩
def f2027 : Simple := ⟨2027,by norm_num⟩
def f1117122401 : Simple := ⟨1117122401,fromLucas 1117122401 3 [f2,f2,f2,f2,f2,f5,f5,f631,f2213] (by decide +kernel)⟩
def f3909928403501 : Simple := ⟨3909928403501,fromLucas 3909928403501 2 [f2,f2,f5,f5,f5,f7,f1117122401] (by decide +kernel)⟩
def f126806797982344433 : Simple := ⟨126806797982344433,fromLucas 126806797982344433 3 [f2,f2,f2,f2,f2027,f3909928403501] (by decide +kernel)⟩
def f810871 : Simple := ⟨810871,fromLucas 810871 3 [f2,f3,f5,f151,f179] (by decide +kernel)⟩
def f21037897 : Simple := ⟨21037897,fromLucas 21037897 10 [f2,f2,f2,f3,f3,f11,f101,f263] (by decide +kernel)⟩
def f68236082313149 : Simple := ⟨68236082313149,fromLucas 68236082313149 2 [f2,f2,f810871,f21037897] (by decide +kernel)⟩
def f818832987757789 : Simple := ⟨818832987757789,fromLucas 818832987757789 2 [f2,f2,f3,f68236082313149] (by decide +kernel)⟩
def f137563941943308553 : Simple := ⟨137563941943308553,fromLucas 137563941943308553 5 [f2,f2,f2,f3,f7,f818832987757789] (by decide +kernel)⟩
def f6689 : Simple := ⟨6689,by norm_num⟩
def f2729113 : Simple := ⟨2729113,fromLucas 2729113 10 [f2,f2,f2,f3,f17,f6689] (by decide +kernel)⟩
def f16374679 : Simple := ⟨16374679,fromLucas 16374679 3 [f2,f3,f2729113] (by decide +kernel)⟩
def f41755431451 : Simple := ⟨41755431451,fromLucas 41755431451 10 [f2,f3,f5,f5,f17,f16374679] (by decide +kernel)⟩
def f37245844854293 : Simple := ⟨37245844854293,fromLucas 37245844854293 2 [f2,f2,f223,f41755431451] (by decide +kernel)⟩
def f142428110722816433 : Simple := ⟨142428110722816433,fromLucas 142428110722816433 3 [f2,f2,f2,f2,f239,f37245844854293] (by decide +kernel)⟩
def f7583 : Simple := ⟨7583,by norm_num⟩
def f144489309337201313 : Simple := ⟨144489309337201313,fromLucas 144489309337201313 3 [f2,f2,f2,f2,f2,f11,f19,f23,f23,f43,f251,f499,f7583] (by decide +kernel)⟩
def f22699181 : Simple := ⟨22699181,fromLucas 22699181 11 [f2,f2,f5,f7,f281,f577] (by decide +kernel)⟩
def f11117 : Simple := ⟨11117,by norm_num⟩
def f667021 : Simple := ⟨667021,fromLucas 667021 7 [f2,f2,f3,f5,f11117] (by decide +kernel)⟩
def f34685093 : Simple := ⟨34685093,fromLucas 34685093 2 [f2,f2,f13,f667021] (by decide +kernel)⟩
def f144867469537625273 : Simple := ⟨144867469537625273,fromLucas 144867469537625273 3 [f2,f2,f2,f23,f22699181,f34685093] (by decide +kernel)⟩
def f53719 : Simple := ⟨53719,fromLucas 53719 6 [f2,f3,f7,f1279] (by decide +kernel)⟩
def f7933 : Simple := ⟨7933,by norm_num⟩
def f333187 : Simple := ⟨333187,fromLucas 333187 2 [f2,f3,f7,f7933] (by decide +kernel)⟩
def f149048885007349193 : Simple := ⟨149048885007349193,fromLucas 149048885007349193 3 [f2,f2,f2,f571,f1823,f53719,f333187] (by decide +kernel)⟩
def f20602157 : Simple := ⟨20602157,fromLucas 20602157 2 [f2,f2,f19,f307,f883] (by decide +kernel)⟩
def f9394583593 : Simple := ⟨9394583593,fromLucas 9394583593 7 [f2,f2,f2,f3,f19,f20602157] (by decide +kernel)⟩
def f770355854627 : Simple := ⟨770355854627,fromLucas 770355854627 2 [f2,f41,f9394583593] (by decide +kernel)⟩
def f150607651002997009 : Simple := ⟨150607651002997009,fromLucas 150607651002997009 11 [f2,f2,f2,f2,f3,f4073,f770355854627] (by decide +kernel)⟩
def f1453 : Simple := ⟨1453,by norm_num⟩
def f10295959 : Simple := ⟨10295959,fromLucas 10295959 6 [f2,f3,f1181,f1453] (by decide +kernel)⟩
def f32678213 : Simple := ⟨32678213,fromLucas 32678213 2 [f2,f2,f7,f59,f131,f151] (by decide +kernel)⟩
def f4710349577377739 : Simple := ⟨4710349577377739,fromLucas 4710349577377739 2 [f2,f7,f10295959,f32678213] (by decide +kernel)⟩
def f150731186476087649 : Simple := ⟨150731186476087649,fromLucas 150731186476087649 3 [f2,f2,f2,f2,f2,f4710349577377739] (by decide +kernel)⟩
def f79059647 : Simple := ⟨79059647,fromLucas 79059647 5 [f2,f19,f59,f179,f197] (by decide +kernel)⟩
def f39383 : Simple := ⟨39383,fromLucas 39383 5 [f2,f7,f29,f97] (by decide +kernel)⟩
def f122717429 : Simple := ⟨122717429,fromLucas 122717429 2 [f2,f2,f19,f41,f39383] (by decide +kernel)⟩
def f155231945879801009 : Simple := ⟨155231945879801009,fromLucas 155231945879801009 3 [f2,f2,f2,f2,f79059647,f122717429] (by decide +kernel)⟩
def f8231 : Simple := ⟨8231,by norm_num⟩
def f88897 : Simple := ⟨88897,fromLucas 88897 11 [f2,f2,f2,f2,f2,f2,f3,f463] (by decide +kernel)⟩
def f7517 : Simple := ⟨7517,by norm_num⟩
def f33411937451 : Simple := ⟨33411937451,fromLucas 33411937451 10 [f2,f5,f5,f88897,f7517] (by decide +kernel)⟩
def f200471624707 : Simple := ⟨200471624707,fromLucas 200471624707 2 [f2,f3,f33411937451] (by decide +kernel)⟩
def f158407866524478433 : Simple := ⟨158407866524478433,fromLucas 158407866524478433 10 [f2,f2,f2,f2,f2,f3,f8231,f200471624707] (by decide +kernel)⟩
def f479 : Simple := ⟨479,by norm_num⟩
def f14831 : Simple := ⟨14831,by norm_num⟩
def f22679 : Simple := ⟨22679,fromLucas 22679 13 [f2,f17,f23,f29] (by decide +kernel)⟩
def f9797329 : Simple := ⟨9797329,fromLucas 9797329 7 [f2,f2,f2,f2,f3,f3,f3,f22679] (by decide +kernel)⟩
def f158689608050075881 : Simple := ⟨158689608050075881,fromLucas 158689608050075881 17 [f2,f2,f2,f3,f5,f19,f479,f14831,f9797329] (by decide +kernel)⟩
def f12853 : Simple := ⟨12853,by norm_num⟩
def f51413 : Simple := ⟨51413,fromLucas 51413 2 [f2,f2,f12853] (by decide +kernel)⟩
def f4817 : Simple := ⟨4817,by norm_num⟩
def f144511 : Simple := ⟨144511,fromLucas 144511 6 [f2,f3,f5,f4817] (by decide +kernel)⟩
def f158817911473406281 : Simple := ⟨158817911473406281,fromLucas 158817911473406281 7 [f2,f2,f2,f3,f5,f53,f3361,f51413,f144511] (by decide +kernel)⟩
def f373361 : Simple := ⟨373361,fromLucas 373361 3 [f2,f2,f2,f2,f5,f13,f359] (by decide +kernel)⟩
def f1961857 : Simple := ⟨1961857,fromLucas 1961857 10 [f2,f2,f2,f2,f2,f2,f2,f3,f3,f13,f131] (by decide +kernel)⟩
def f423761113 : Simple := ⟨423761113,fromLucas 423761113 5 [f2,f2,f2,f3,f3,f3,f1961857] (by decide +kernel)⟩
def f6780177809 : Simple := ⟨6780177809,fromLucas 6780177809 3 [f2,f2,f2,f2,f423761113] (by decide +kernel)⟩
def f162013053884547137 : Simple := ⟨162013053884547137,fromLucas 162013053884547137 3 [f2,f2,f2,f2,f2,f2,f373361,f6780177809] (by decide +kernel)⟩
def f3936293 : Simple := ⟨3936293,fromLucas 3936293 2 [f2,f2,f89,f11057] (by decide +kernel)⟩
def f173196893 : Simple := ⟨173196893,fromLucas 173196893 2 [f2,f2,f11,f3936293] (by decide +kernel)⟩
def f301362593821 : Simple := ⟨301362593821,fromLucas 301362593821 6 [f2,f2,f3,f5,f29,f173196893] (by decide +kernel)⟩
def f165079196192892097 : Simple := ⟨165079196192892097,fromLucas 165079196192892097 31 [f2,f2,f2,f2,f2,f2,f3,f3,f3,f317,f301362593821] (by decide +kernel)⟩
def f52963 : Simple := ⟨52963,fromLucas 52963 3 [f2,f3,f7,f13,f97] (by decide +kernel)⟩
def f35869 : Simple := ⟨35869,fromLucas 35869 10 [f2,f2,f3,f7,f7,f61] (by decide +kernel)⟩
def f10330273 : Simple := ⟨10330273,fromLucas 10330273 10 [f2,f2,f2,f2,f2,f3,f3,f35869] (by decide +kernel)⟩
def f169371540347165633 : Simple := ⟨169371540347165633,fromLucas 169371540347165633 3 [f2,f2,f2,f2,f2,f2,f7,f691,f52963,f10330273] (by decide +kernel)⟩
def f15887 : Simple := ⟨15887,by norm_num⟩
def f762577 : Simple := ⟨762577,fromLucas 762577 5 [f2,f2,f2,f2,f3,f15887] (by decide +kernel)⟩
def f4987 : Simple := ⟨4987,by norm_num⟩
def f74954611 : Simple := ⟨74954611,fromLucas 74954611 2 [f2,f3,f3,f5,f167,f4987] (by decide +kernel)⟩
def f7087674136675829 : Simple := ⟨7087674136675829,fromLucas 7087674136675829 2 [f2,f2,f31,f762577,f74954611] (by decide +kernel)⟩
def f170104179280219897 : Simple := ⟨170104179280219897,fromLucas 170104179280219897 5 [f2,f2,f2,f3,f7087674136675829] (by decide +kernel)⟩
def f4217 : Simple := ⟨4217,by norm_num⟩
def f8054471 : Simple := ⟨8054471,fromLucas 8054471 17 [f2,f5,f191,f4217] (by decide +kernel)⟩
def f22209775655148467 : Simple := ⟨22209775655148467,fromLucas 22209775655148467 2 [f2,f7,f11,f29,f479,f1289,f8054471] (by decide +kernel)⟩
def f177678205241187737 : Simple := ⟨177678205241187737,fromLucas 177678205241187737 3 [f2,f2,f2,f22209775655148467] (by decide +kernel)⟩
def f17209 : Simple := ⟨17209,fromLucas 17209 14 [f2,f2,f2,f3,f3,f239] (by decide +kernel)⟩
def f10211 : Simple := ⟨10211,by norm_num⟩
def f46589 : Simple := ⟨46589,fromLucas 46589 2 [f2,f2,f19,f613] (by decide +kernel)⟩
def f1902881117 : Simple := ⟨1902881117,fromLucas 1902881117 2 [f2,f2,f10211,f46589] (by decide +kernel)⟩
def f65493362284907 : Simple := ⟨65493362284907,fromLucas 65493362284907 2 [f2,f17209,f1902881117] (by decide +kernel)⟩
def f179713786109784809 : Simple := ⟨179713786109784809,fromLucas 179713786109784809 6 [f2,f2,f2,f7,f7,f7,f65493362284907] (by decide +kernel)⟩
def f109663 : Simple := ⟨109663,fromLucas 109663 11 [f2,f3,f7,f7,f373] (by decide +kernel)⟩
def f5857 : Simple := ⟨5857,by norm_num⟩
def f510929539 : Simple := ⟨510929539,fromLucas 510929539 7 [f2,f3,f7,f31,f67,f5857] (by decide +kernel)⟩
def f179744451841425257 : Simple := ⟨179744451841425257,fromLucas 179744451841425257 3 [f2,f2,f2,f401,f109663,f510929539] (by decide +kernel)⟩
def f11777 : Simple := ⟨11777,by norm_num⟩
def f5888501 : Simple := ⟨5888501,fromLucas 5888501 2 [f2,f2,f5,f5,f5,f11777] (by decide +kernel)⟩
def f348410827169 : Simple := ⟨348410827169,fromLucas 348410827169 3 [f2,f2,f2,f2,f2,f43,f43,f5888501] (by decide +kernel)⟩
def f696821654339 : Simple := ⟨696821654339,fromLucas 696821654339 2 [f2,f348410827169] (by decide +kernel)⟩
def f1393643308679 : Simple := ⟨1393643308679,fromLucas 1393643308679 13 [f2,f696821654339] (by decide +kernel)⟩
def f183225073078645489 : Simple := ⟨183225073078645489,fromLucas 183225073078645489 7 [f2,f2,f2,f2,f3,f3,f11,f83,f1393643308679] (by decide +kernel)⟩
def f677 : Simple := ⟨677,by norm_num⟩
def f17489 : Simple := ⟨17489,fromLucas 17489 3 [f2,f2,f2,f2,f1093] (by decide +kernel)⟩
def f839473 : Simple := ⟨839473,fromLucas 839473 7 [f2,f2,f2,f2,f3,f17489] (by decide +kernel)⟩
def f17149721516897 : Simple := ⟨17149721516897,fromLucas 17149721516897 3 [f2,f2,f2,f2,f2,f23,f41,f677,f839473] (by decide +kernel)⟩
def f186177376787433833 : Simple := ⟨186177376787433833,fromLucas 186177376787433833 3 [f2,f2,f2,f23,f59,f17149721516897] (by decide +kernel)⟩
def f12919 : Simple := ⟨12919,by norm_num⟩
def f7814881619961277 : Simple := ⟨7814881619961277,fromLucas 7814881619961277 2 [f2,f2,f3,f7,f97,f107,f241,f2879,f12919] (by decide +kernel)⟩
def f187557158879070649 : Simple := ⟨187557158879070649,fromLucas 187557158879070649 13 [f2,f2,f2,f3,f7814881619961277] (by decide +kernel)⟩
def f1381 : Simple := ⟨1381,by norm_num⟩
def f558763649 : Simple := ⟨558763649,fromLucas 558763649 3 [f2,f2,f2,f2,f2,f2,f2,f29,f109,f1381] (by decide +kernel)⟩
def f42821 : Simple := ⟨42821,fromLucas 42821 2 [f2,f2,f5,f2141] (by decide +kernel)⟩
def f188734742070683153 : Simple := ⟨188734742070683153,fromLucas 188734742070683153 3 [f2,f2,f2,f2,f17,f29,f558763649,f42821] (by decide +kernel)⟩
def f1307 : Simple := ⟨1307,by norm_num⟩
def f6268373 : Simple := ⟨6268373,fromLucas 6268373 2 [f2,f2,f11,f109,f1307] (by decide +kernel)⟩
def f63750761 : Simple := ⟨63750761,fromLucas 63750761 3 [f2,f2,f2,f5,f569,f2801] (by decide +kernel)⟩
def f201405228686853913 : Simple := ⟨201405228686853913,fromLucas 201405228686853913 11 [f2,f2,f2,f3,f3,f7,f6268373,f63750761] (by decide +kernel)⟩
def f16703 : Simple := ⟨16703,fromLucas 16703 5 [f2,f7,f1193] (by decide +kernel)⟩
def f2579 : Simple := ⟨2579,by norm_num⟩
def f309481 : Simple := ⟨309481,fromLucas 309481 22 [f2,f2,f2,f3,f5,f2579] (by decide +kernel)⟩
def f739040629 : Simple := ⟨739040629,fromLucas 739040629 2 [f2,f2,f3,f199,f309481] (by decide +kernel)⟩
def f25725303684973709 : Simple := ⟨25725303684973709,fromLucas 25725303684973709 2 [f2,f2,f521,f16703,f739040629] (by decide +kernel)⟩
def f205802429479789673 : Simple := ⟨205802429479789673,fromLucas 205802429479789673 3 [f2,f2,f2,f25725303684973709] (by decide +kernel)⟩
def f1283 : Simple := ⟨1283,by norm_num⟩
def f35569 : Simple := ⟨35569,fromLucas 35569 11 [f2,f2,f2,f2,f3,f3,f13,f19] (by decide +kernel)⟩
def f2063003 : Simple := ⟨2063003,fromLucas 2063003 2 [f2,f29,f35569] (by decide +kernel)⟩
def f21735799609 : Simple := ⟨21735799609,fromLucas 21735799609 7 [f2,f2,f2,f3,f439,f2063003] (by decide +kernel)⟩
def f206364028647767801 : Simple := ⟨206364028647767801,fromLucas 206364028647767801 3 [f2,f2,f2,f5,f5,f37,f1283,f21735799609] (by decide +kernel)⟩
def f4451 : Simple := ⟨4451,by norm_num⟩
def f6043 : Simple := ⟨6043,by norm_num⟩
def f200371 : Simple := ⟨200371,fromLucas 200371 10 [f2,f3,f5,f6679] (by decide +kernel)⟩
def f1496600653909 : Simple := ⟨1496600653909,fromLucas 1496600653909 6 [f2,f2,f3,f103,f6043,f200371] (by decide +kernel)⟩
def f213163824337566689 : Simple := ⟨213163824337566689,fromLucas 213163824337566689 3 [f2,f2,f2,f2,f2,f4451,f1496600653909] (by decide +kernel)⟩
def f377099 : Simple := ⟨377099,fromLucas 377099 2 [f2,f409,f461] (by decide +kernel)⟩
def f9857 : Simple := ⟨9857,by norm_num⟩
def f137999 : Simple := ⟨137999,fromLucas 137999 7 [f2,f7,f9857] (by decide +kernel)⟩
def f214639152931268561 : Simple := ⟨214639152931268561,fromLucas 214639152931268561 3 [f2,f2,f2,f2,f5,f11,f43,f109,f377099,f137999] (by decide +kernel)⟩
def f2137 : Simple := ⟨2137,by norm_num⟩
def f684310873 : Simple := ⟨684310873,fromLucas 684310873 10 [f2,f2,f2,f3,f7,f7,f659,f883] (by decide +kernel)⟩
def f23397957369617 : Simple := ⟨23397957369617,fromLucas 23397957369617 3 [f2,f2,f2,f2,f2137,f684310873] (by decide +kernel)⟩
def f842326465306213 : Simple := ⟨842326465306213,fromLucas 842326465306213 5 [f2,f2,f3,f3,f23397957369617] (by decide +kernel)⟩
def f215635575118390529 : Simple := ⟨215635575118390529,fromLucas 215635575118390529 3 [f2,f2,f2,f2,f2,f2,f2,f2,f842326465306213] (by decide +kernel)⟩
def f26759 : Simple := ⟨26759,fromLucas 26759 13 [f2,f17,f787] (by decide +kernel)⟩
def f321109 : Simple := ⟨321109,fromLucas 321109 2 [f2,f2,f3,f26759] (by decide +kernel)⟩
def f16697669 : Simple := ⟨16697669,fromLucas 16697669 3 [f2,f2,f13,f321109] (by decide +kernel)⟩
def f2110051036193 : Simple := ⟨2110051036193,fromLucas 2110051036193 3 [f2,f2,f2,f2,f2,f11,f359,f16697669] (by decide +kernel)⟩
def f216811964070903137 : Simple := ⟨216811964070903137,fromLucas 216811964070903137 3 [f2,f2,f2,f2,f2,f13,f13,f19,f2110051036193] (by decide +kernel)⟩
def f4013 : Simple := ⟨4013,by norm_num⟩
def f224729 : Simple := ⟨224729,fromLucas 224729 3 [f2,f2,f2,f7,f4013] (by decide +kernel)⟩
def f449459 : Simple := ⟨449459,fromLucas 449459 2 [f2,f224729] (by decide +kernel)⟩
def f3595673 : Simple := ⟨3595673,fromLucas 3595673 3 [f2,f2,f2,f449459] (by decide +kernel)⟩
def f7191347 : Simple := ⟨7191347,fromLucas 7191347 2 [f2,f3595673] (by decide +kernel)⟩
def f218651246635074041 : Simple := ⟨218651246635074041,fromLucas 218651246635074041 6 [f2,f2,f2,f5,f101,f1721,f4373,f7191347] (by decide +kernel)⟩
def f550289 : Simple := ⟨550289,fromLucas 550289 3 [f2,f2,f2,f2,f163,f211] (by decide +kernel)⟩
def f761153 : Simple := ⟨761153,fromLucas 761153 3 [f2,f2,f2,f2,f2,f2,f7,f1699] (by decide +kernel)⟩
def f10656143 : Simple := ⟨10656143,fromLucas 10656143 7 [f2,f7,f761153] (by decide +kernel)⟩
def f223440266123060009 : Simple := ⟨223440266123060009,fromLucas 223440266123060009 3 [f2,f2,f2,f11,f433,f550289,f10656143] (by decide +kernel)⟩
def f6197 : Simple := ⟨6197,by norm_num⟩
def f1429843328593 : Simple := ⟨1429843328593,fromLucas 1429843328593 5 [f2,f2,f2,f2,f3,f7,f59,f103,f113,f6197] (by decide +kernel)⟩
def f235031926980802969 : Simple := ⟨235031926980802969,fromLucas 235031926980802969 14 [f2,f2,f2,f3,f3,f3,f761,f1429843328593] (by decide +kernel)⟩
def f9127 : Simple := ⟨9127,by norm_num⟩
def f3823 : Simple := ⟨3823,by norm_num⟩
def f3533 : Simple := ⟨3533,by norm_num⟩
def f3907499 : Simple := ⟨3907499,fromLucas 3907499 2 [f2,f7,f79,f3533] (by decide +kernel)⟩
def f31259993 : Simple := ⟨31259993,fromLucas 31259993 3 [f2,f2,f2,f3907499] (by decide +kernel)⟩
def f235599831837868249 : Simple := ⟨235599831837868249,fromLucas 235599831837868249 7 [f2,f2,f2,f3,f3,f3,f9127,f3823,f31259993] (by decide +kernel)⟩
def f8581 : Simple := ⟨8581,by norm_num⟩
def f6109673 : Simple := ⟨6109673,fromLucas 6109673 3 [f2,f2,f2,f89,f8581] (by decide +kernel)⟩
def f562089917 : Simple := ⟨562089917,fromLucas 562089917 2 [f2,f2,f23,f6109673] (by decide +kernel)⟩
def f3372539503 : Simple := ⟨3372539503,fromLucas 3372539503 3 [f2,f3,f562089917] (by decide +kernel)⟩
def f74195869067 : Simple := ⟨74195869067,fromLucas 74195869067 2 [f2,f11,f3372539503] (by decide +kernel)⟩
def f146165862061991 : Simple := ⟨146165862061991,fromLucas 146165862061991 7 [f2,f5,f197,f74195869067] (by decide +kernel)⟩
def f236204033092177457 : Simple := ⟨236204033092177457,fromLucas 236204033092177457 3 [f2,f2,f2,f2,f101,f146165862061991] (by decide +kernel)⟩
def f267961 : Simple := ⟨267961,fromLucas 267961 17 [f2,f2,f2,f3,f5,f7,f11,f29] (by decide +kernel)⟩
def f5348273793151 : Simple := ⟨5348273793151,fromLucas 5348273793151 3 [f2,f3,f5,f5,f271,f491,f267961] (by decide +kernel)⟩
def f32089642758907 : Simple := ⟨32089642758907,fromLucas 32089642758907 2 [f2,f3,f5348273793151] (by decide +kernel)⟩
def f240800679262838129 : Simple := ⟨240800679262838129,fromLucas 240800679262838129 3 [f2,f2,f2,f2,f7,f67,f32089642758907] (by decide +kernel)⟩
def f8543 : Simple := ⟨8543,by norm_num⟩
def f43774333 : Simple := ⟨43774333,fromLucas 43774333 5 [f2,f2,f3,f7,f61,f8543] (by decide +kernel)⟩
def f12753827016883 : Simple := ⟨12753827016883,fromLucas 12753827016883 2 [f2,f3,f7,f7,f991,f43774333] (by decide +kernel)⟩
def f249975009530906801 : Simple := ⟨249975009530906801,fromLucas 249975009530906801 13 [f2,f2,f2,f2,f5,f5,f7,f7,f12753827016883] (by decide +kernel)⟩
def f3343 : Simple := ⟨3343,by norm_num⟩
def f114872167 : Simple := ⟨114872167,fromLucas 114872167 3 [f2,f3,f3,f23,f83,f3343] (by decide +kernel)⟩
def f253354241146821337 : Simple := ⟨253354241146821337,fromLucas 253354241146821337 5 [f2,f2,f2,f3,f3,f19,f23,f191,f367,f114872167] (by decide +kernel)⟩
def f103837 : Simple := ⟨103837,fromLucas 103837 5 [f2,f2,f3,f17,f509] (by decide +kernel)⟩
def f4409981 : Simple := ⟨4409981,fromLucas 4409981 2 [f2,f2,f5,f311,f709] (by decide +kernel)⟩
def f258145536494674393 : Simple := ⟨258145536494674393,fromLucas 258145536494674393 5 [f2,f2,f2,f3,f83,f283,f103837,f4409981] (by decide +kernel)⟩
def f1123 : Simple := ⟨1123,by norm_num⟩
def f28537 : Simple := ⟨28537,fromLucas 28537 5 [f2,f2,f2,f3,f29,f41] (by decide +kernel)⟩
def f4550681243 : Simple := ⟨4550681243,fromLucas 4550681243 2 [f2,f71,f1123,f28537] (by decide +kernel)⟩
def f81457194249701 : Simple := ⟨81457194249701,fromLucas 81457194249701 3 [f2,f2,f5,f5,f179,f4550681243] (by decide +kernel)⟩
def f260011364045045593 : Simple := ⟨260011364045045593,fromLucas 260011364045045593 5 [f2,f2,f2,f3,f7,f19,f81457194249701] (by decide +kernel)⟩
def f16661 : Simple := ⟨16661,fromLucas 16661 10 [f2,f2,f5,f7,f7,f17] (by decide +kernel)⟩
def f3203 : Simple := ⟨3203,by norm_num⟩
def f2265877 : Simple := ⟨2265877,fromLucas 2265877 2 [f2,f2,f3,f3,f113,f557] (by decide +kernel)⟩
def f14515208063 : Simple := ⟨14515208063,fromLucas 14515208063 5 [f2,f3203,f2265877] (by decide +kernel)⟩
def f265054318165256729 : Simple := ⟨265054318165256729,fromLucas 265054318165256729 3 [f2,f2,f2,f137,f16661,f14515208063] (by decide +kernel)⟩
def f6121 : Simple := ⟨6121,by norm_num⟩
def f12743 : Simple := ⟨12743,by norm_num⟩
def f190129 : Simple := ⟨190129,fromLucas 190129 19 [f2,f2,f2,f2,f3,f17,f233] (by decide +kernel)⟩
def f265279819156327457 : Simple := ⟨265279819156327457,fromLucas 265279819156327457 3 [f2,f2,f2,f2,f2,f13,f43,f6121,f12743,f190129] (by decide +kernel)⟩
def f10091 : Simple := ⟨10091,by norm_num⟩
def f5231 : Simple := ⟨5231,by norm_num⟩
def f823 : Simple := ⟨823,by norm_num⟩
def f7212773 : Simple := ⟨7212773,fromLucas 7212773 2 [f2,f2,f7,f313,f823] (by decide +kernel)⟩
def f14425547 : Simple := ⟨14425547,fromLucas 14425547 2 [f2,f7212773] (by decide +kernel)⟩
def f274128201676255321 : Simple := ⟨274128201676255321,fromLucas 274128201676255321 7 [f2,f2,f2,f3,f3,f5,f10091,f5231,f14425547] (by decide +kernel)⟩
def f2003 : Simple := ⟨2003,by norm_num⟩
def f893339 : Simple := ⟨893339,fromLucas 893339 2 [f2,f223,f2003] (by decide +kernel)⟩
def f1786679 : Simple := ⟨1786679,fromLucas 1786679 11 [f2,f893339] (by decide +kernel)⟩
def f7057 : Simple := ⟨7057,by norm_num⟩
def f6252503 : Simple := ⟨6252503,fromLucas 6252503 5 [f2,f443,f7057] (by decide +kernel)⟩
def f284642578776042761 : Simple := ⟨284642578776042761,fromLucas 284642578776042761 3 [f2,f2,f2,f5,f7,f7,f13,f1786679,f6252503] (by decide +kernel)⟩
def f739 : Simple := ⟨739,by norm_num⟩
def f31039 : Simple := ⟨31039,fromLucas 31039 7 [f2,f3,f7,f739] (by decide +kernel)⟩
def f8387 : Simple := ⟨8387,by norm_num⟩
def f63419 : Simple := ⟨63419,fromLucas 63419 2 [f2,f37,f857] (by decide +kernel)⟩
def f126839 : Simple := ⟨126839,fromLucas 126839 11 [f2,f63419] (by decide +kernel)⟩
def f286078761483881929 : Simple := ⟨286078761483881929,fromLucas 286078761483881929 7 [f2,f2,f2,f3,f19,f19,f31039,f8387,f126839] (by decide +kernel)⟩
def f6131 : Simple := ⟨6131,by norm_num⟩
def f50053 : Simple := ⟨50053,fromLucas 50053 2 [f2,f2,f3,f43,f97] (by decide +kernel)⟩
def f300319 : Simple := ⟨300319,fromLucas 300319 3 [f2,f3,f50053] (by decide +kernel)⟩
def f15616589 : Simple := ⟨15616589,fromLucas 15616589 2 [f2,f2,f13,f300319] (by decide +kernel)⟩
def f292954597182992753 : Simple := ⟨292954597182992753,fromLucas 292954597182992753 5 [f2,f2,f2,f2,f7,f17,f1607,f6131,f15616589] (by decide +kernel)⟩
def f520981 : Simple := ⟨520981,fromLucas 520981 13 [f2,f2,f3,f5,f19,f457] (by decide +kernel)⟩
def f16493 : Simple := ⟨16493,fromLucas 16493 2 [f2,f2,f7,f19,f31] (by decide +kernel)⟩
def f84048329 : Simple := ⟨84048329,fromLucas 84048329 3 [f2,f2,f2,f7,f7,f13,f16493] (by decide +kernel)⟩
def f74298722837 : Simple := ⟨74298722837,fromLucas 74298722837 2 [f2,f2,f13,f17,f84048329] (by decide +kernel)⟩
def f309665783378744777 : Simple := ⟨309665783378744777,fromLucas 309665783378744777 3 [f2,f2,f2,f520981,f74298722837] (by decide +kernel)⟩
def f183439 : Simple := ⟨183439,fromLucas 183439 3 [f2,f3,f3,f3,f43,f79] (by decide +kernel)⟩
def f733757 : Simple := ⟨733757,fromLucas 733757 2 [f2,f2,f183439] (by decide +kernel)⟩
def f5870057 : Simple := ⟨5870057,fromLucas 5870057 3 [f2,f2,f2,f733757] (by decide +kernel)⟩
def f167779 : Simple := ⟨167779,fromLucas 167779 3 [f2,f3,f3,f3,f13,f239] (by decide +kernel)⟩
def f26844641 : Simple := ⟨26844641,fromLucas 26844641 3 [f2,f2,f2,f2,f2,f5,f167779] (by decide +kernel)⟩
def f312637872464041409 : Simple := ⟨312637872464041409,fromLucas 312637872464041409 3 [f2,f2,f2,f2,f2,f2,f31,f5870057,f26844641] (by decide +kernel)⟩
def f145121 : Simple := ⟨145121,fromLucas 145121 3 [f2,f2,f2,f2,f2,f5,f907] (by decide +kernel)⟩
def f328277451634267 : Simple := ⟨328277451634267,fromLucas 328277451634267 2 [f2,f3,f409,f509,f1811,f145121] (by decide +kernel)⟩
def f19696647098056021 : Simple := ⟨19696647098056021,fromLucas 19696647098056021 2 [f2,f2,f3,f5,f328277451634267] (by decide +kernel)⟩
def f315146353568896337 : Simple := ⟨315146353568896337,fromLucas 315146353568896337 3 [f2,f2,f2,f2,f19696647098056021] (by decide +kernel)⟩
def f8243 : Simple := ⟨8243,by norm_num⟩
def f2251 : Simple := ⟨2251,by norm_num⟩
def f117053 : Simple := ⟨117053,fromLucas 117053 2 [f2,f2,f13,f2251] (by decide +kernel)⟩
def f4028496049 : Simple := ⟨4028496049,fromLucas 4028496049 13 [f2,f2,f2,f2,f3,f3,f239,f117053] (by decide +kernel)⟩
def f315598310424844129 : Simple := ⟨315598310424844129,fromLucas 315598310424844129 13 [f2,f2,f2,f2,f2,f3,f3,f3,f11,f8243,f4028496049] (by decide +kernel)⟩
def f1523 : Simple := ⟨1523,by norm_num⟩
def f1006303 : Simple := ⟨1006303,fromLucas 1006303 3 [f2,f3,f11,f79,f193] (by decide +kernel)⟩
def f45977984071 : Simple := ⟨45977984071,fromLucas 45977984071 3 [f2,f3,f5,f1523,f1006303] (by decide +kernel)⟩
def f315887141761398401 : Simple := ⟨315887141761398401,fromLucas 315887141761398401 3 [f2,f2,f2,f2,f2,f2,f2,f5,f5,f19,f113,f45977984071] (by decide +kernel)⟩
def f13681 : Simple := ⟨13681,by norm_num⟩
def f5252497 : Simple := ⟨5252497,fromLucas 5252497 5 [f2,f2,f2,f2,f3,f73,f1499] (by decide +kernel)⟩
def f326099158942449313 : Simple := ⟨326099158942449313,fromLucas 326099158942449313 13 [f2,f2,f2,f2,f2,f3,f3,f7,f2251,f13681,f5252497] (by decide +kernel)⟩
def f11699 : Simple := ⟨11699,by norm_num⟩
def f216973 : Simple := ⟨216973,fromLucas 216973 6 [f2,f2,f3,f3,f3,f7,f7,f41] (by decide +kernel)⟩
def f2603677 : Simple := ⟨2603677,fromLucas 2603677 2 [f2,f2,f3,f216973] (by decide +kernel)⟩
def f15622063 : Simple := ⟨15622063,fromLucas 15622063 3 [f2,f3,f2603677] (by decide +kernel)⟩
def f187464757 : Simple := ⟨187464757,fromLucas 187464757 2 [f2,f2,f3,f15622063] (by decide +kernel)⟩
def f337446861163890553 : Simple := ⟨337446861163890553,fromLucas 337446861163890553 5 [f2,f2,f2,f3,f3,f2137,f11699,f187464757] (by decide +kernel)⟩
def f32369 : Simple := ⟨32369,fromLucas 32369 6 [f2,f2,f2,f2,f7,f17,f17] (by decide +kernel)⟩
def f154733 : Simple := ⟨154733,fromLucas 154733 2 [f2,f2,f101,f383] (by decide +kernel)⟩
def f928399 : Simple := ⟨928399,fromLucas 928399 6 [f2,f3,f154733] (by decide +kernel)⟩
def f12160170103 : Simple := ⟨12160170103,fromLucas 12160170103 5 [f2,f3,f37,f59,f928399] (by decide +kernel)⟩
def f340081239799302049 : Simple := ⟨340081239799302049,fromLucas 340081239799302049 7 [f2,f2,f2,f2,f2,f3,f3,f3,f32369,f12160170103] (by decide +kernel)⟩
def f4051 : Simple := ⟨4051,by norm_num⟩
def f536779 : Simple := ⟨536779,fromLucas 536779 2 [f2,f3,f3,f11,f2711] (by decide +kernel)⟩
def f6441349 : Simple := ⟨6441349,fromLucas 6441349 2 [f2,f2,f3,f536779] (by decide +kernel)⟩
def f348690344814176297 : Simple := ⟨348690344814176297,fromLucas 348690344814176297 3 [f2,f2,f2,f61,f139,f197,f4051,f6441349] (by decide +kernel)⟩
def f34591 : Simple := ⟨34591,fromLucas 34591 3 [f2,f3,f5,f1153] (by decide +kernel)⟩
def f35281 : Simple := ⟨35281,fromLucas 35281 23 [f2,f2,f2,f2,f3,f3,f5,f7,f7] (by decide +kernel)⟩
def f354383870355173929 : Simple := ⟨354383870355173929,fromLucas 354383870355173929 29 [f2,f2,f2,f3,f17,f19,f47,f797,f34591,f35281] (by decide +kernel)⟩
def f11471 : Simple := ⟨11471,by norm_num⟩
def f13306361 : Simple := ⟨13306361,fromLucas 13306361 3 [f2,f2,f2,f5,f29,f11471] (by decide +kernel)⟩
def f958057993 : Simple := ⟨958057993,fromLucas 958057993 10 [f2,f2,f2,f3,f3,f13306361] (by decide +kernel)⟩
def f618905463479 : Simple := ⟨618905463479,fromLucas 618905463479 7 [f2,f17,f19,f958057993] (by decide +kernel)⟩
def f354801172859533289 : Simple := ⟨354801172859533289,fromLucas 354801172859533289 3 [f2,f2,f2,f7,f29,f353,f618905463479] (by decide +kernel)⟩
def f1301 : Simple := ⟨1301,by norm_num⟩
def f4447 : Simple := ⟨4447,by norm_num⟩
def f3217 : Simple := ⟨3217,by norm_num⟩
def f7477 : Simple := ⟨7477,by norm_num⟩
def f673498253 : Simple := ⟨673498253,fromLucas 673498253 2 [f2,f2,f7,f3217,f7477] (by decide +kernel)⟩
def f374069356526341537 : Simple := ⟨374069356526341537,fromLucas 374069356526341537 5 [f2,f2,f2,f2,f2,f3,f1301,f4447,f673498253] (by decide +kernel)⟩
def f2713 : Simple := ⟨2713,by norm_num⟩
def f3253 : Simple := ⟨3253,by norm_num⟩
def f409879 : Simple := ⟨409879,fromLucas 409879 6 [f2,f3,f3,f7,f3253] (by decide +kernel)⟩
def f53376082897 : Simple := ⟨53376082897,fromLucas 53376082897 5 [f2,f2,f2,f2,f3,f2713,f409879] (by decide +kernel)⟩
def f213504331589 : Simple := ⟨213504331589,fromLucas 213504331589 2 [f2,f2,f53376082897] (by decide +kernel)⟩
def f376500370462653449 : Simple := ⟨376500370462653449,fromLucas 376500370462653449 3 [f2,f2,f2,f11,f29,f691,f213504331589] (by decide +kernel)⟩
def f303727 : Simple := ⟨303727,fromLucas 303727 3 [f2,f3,f223,f227] (by decide +kernel)⟩
def f1441488343 : Simple := ⟨1441488343,fromLucas 1441488343 3 [f2,f3,f7,f113,f303727] (by decide +kernel)⟩
def f377213835890461313 : Simple := ⟨377213835890461313,fromLucas 377213835890461313 3 [f2,f2,f2,f2,f2,f2,f2,f17,f241,f499,f1441488343] (by decide +kernel)⟩
def f3067 : Simple := ⟨3067,by norm_num⟩
def f9161 : Simple := ⟨9161,by norm_num⟩
def f2909 : Simple := ⟨2909,by norm_num⟩
def f7225957 : Simple := ⟨7225957,fromLucas 7225957 5 [f2,f2,f3,f3,f3,f23,f2909] (by decide +kernel)⟩
def f17054198674813357 : Simple := ⟨17054198674813357,fromLucas 17054198674813357 2 [f2,f2,f3,f7,f3067,f9161,f7225957] (by decide +kernel)⟩
def f409300768195520569 : Simple := ⟨409300768195520569,fromLucas 409300768195520569 17 [f2,f2,f2,f3,f17054198674813357] (by decide +kernel)⟩
def f12503 : Simple := ⟨12503,by norm_num⟩
def f2080349 : Simple := ⟨2080349,fromLucas 2080349 2 [f2,f2,f19,f31,f883] (by decide +kernel)⟩
def f1290906254037611 : Simple := ⟨1290906254037611,fromLucas 1290906254037611 2 [f2,f5,f7,f709,f12503,f2080349] (by decide +kernel)⟩
def f413090001292035521 : Simple := ⟨413090001292035521,fromLucas 413090001292035521 3 [f2,f2,f2,f2,f2,f2,f5,f1290906254037611] (by decide +kernel)⟩
def f371083 : Simple := ⟨371083,fromLucas 371083 5 [f2,f3,f23,f2689] (by decide +kernel)⟩
def f4099 : Simple := ⟨4099,by norm_num⟩
def f631247 : Simple := ⟨631247,fromLucas 631247 5 [f2,f7,f11,f4099] (by decide +kernel)⟩
def f425447068157380249 : Simple := ⟨425447068157380249,fromLucas 425447068157380249 11 [f2,f2,f2,f3,f7,f19,f569,f371083,f631247] (by decide +kernel)⟩
def f18045301 : Simple := ⟨18045301,fromLucas 18045301 2 [f2,f2,f3,f5,f5,f7,f13,f661] (by decide +kernel)⟩
def f20968639763 : Simple := ⟨20968639763,fromLucas 20968639763 6 [f2,f7,f83,f18045301] (by decide +kernel)⟩
def f922620149573 : Simple := ⟨922620149573,fromLucas 922620149573 2 [f2,f2,f11,f20968639763] (by decide +kernel)⟩
def f434517185642900081 : Simple := ⟨434517185642900081,fromLucas 434517185642900081 3 [f2,f2,f2,f2,f5,f7,f29,f29,f922620149573] (by decide +kernel)⟩
def f190997 : Simple := ⟨190997,fromLucas 190997 2 [f2,f2,f13,f3673] (by decide +kernel)⟩
def f773 : Simple := ⟨773,by norm_num⟩
def f8287 : Simple := ⟨8287,by norm_num⟩
def f12811703 : Simple := ⟨12811703,fromLucas 12811703 5 [f2,f773,f8287] (by decide +kernel)⟩
def f25623407 : Simple := ⟨25623407,fromLucas 25623407 5 [f2,f12811703] (by decide +kernel)⟩
def f444687858711007057 : Simple := ⟨444687858711007057,fromLucas 444687858711007057 5 [f2,f2,f2,f2,f3,f3,f631,f190997,f25623407] (by decide +kernel)⟩
def f2423 : Simple := ⟨2423,by norm_num⟩
def f1778099 : Simple := ⟨1778099,fromLucas 1778099 2 [f2,f7,f17,f31,f241] (by decide +kernel)⟩
def f1726871967811 : Simple := ⟨1726871967811,fromLucas 1726871967811 7 [f2,f3,f3,f3,f3,f5,f11,f109,f1778099] (by decide +kernel)⟩
def f8368421556012107 : Simple := ⟨8368421556012107,fromLucas 8368421556012107 2 [f2,f2423,f1726871967811] (by decide +kernel)⟩
def f468631607136677993 : Simple := ⟨468631607136677993,fromLucas 468631607136677993 3 [f2,f2,f2,f7,f8368421556012107] (by decide +kernel)⟩
def f941 : Simple := ⟨941,by norm_num⟩
def f1419029 : Simple := ⟨1419029,fromLucas 1419029 2 [f2,f2,f13,f29,f941] (by decide +kernel)⟩
def f775441 : Simple := ⟨775441,fromLucas 775441 11 [f2,f2,f2,f2,f3,f3,f3,f5,f359] (by decide +kernel)⟩
def f4181177873 : Simple := ⟨4181177873,fromLucas 4181177873 3 [f2,f2,f2,f2,f337,f775441] (by decide +kernel)⟩
def f522122713723187897 : Simple := ⟨522122713723187897,fromLucas 522122713723187897 3 [f2,f2,f2,f11,f1419029,f4181177873] (by decide +kernel)⟩
def f56731 : Simple := ⟨56731,fromLucas 56731 2 [f2,f3,f5,f31,f61] (by decide +kernel)⟩
def f648283 : Simple := ⟨648283,fromLucas 648283 2 [f2,f3,f103,f1049] (by decide +kernel)⟩
def f5662103723 : Simple := ⟨5662103723,fromLucas 5662103723 2 [f2,f11,f397,f648283] (by decide +kernel)⟩
def f33972622339 : Simple := ⟨33972622339,fromLucas 33972622339 14 [f2,f3,f5662103723] (by decide +kernel)⟩
def f555062641319176993 : Simple := ⟨555062641319176993,fromLucas 555062641319176993 10 [f2,f2,f2,f2,f2,f3,f3,f56731,f33972622339] (by decide +kernel)⟩
def f127597 : Simple := ⟨127597,fromLucas 127597 6 [f2,f2,f3,f7,f7,f7,f31] (by decide +kernel)⟩
def f5103881 : Simple := ⟨5103881,fromLucas 5103881 3 [f2,f2,f2,f5,f127597] (by decide +kernel)⟩
def f41844211 : Simple := ⟨41844211,fromLucas 41844211 2 [f2,f3,f5,f251,f5557] (by decide +kernel)⟩
def f555276471055516601 : Simple := ⟨555276471055516601,fromLucas 555276471055516601 6 [f2,f2,f2,f5,f5,f13,f5103881,f41844211] (by decide +kernel)⟩
def f40153 : Simple := ⟨40153,fromLucas 40153 5 [f2,f2,f2,f3,f7,f239] (by decide +kernel)⟩
def f227371 : Simple := ⟨227371,fromLucas 227371 11 [f2,f3,f5,f11,f13,f53] (by decide +kernel)⟩
def f4092679 : Simple := ⟨4092679,fromLucas 4092679 3 [f2,f3,f3,f227371] (by decide +kernel)⟩
def f555492702153228361 : Simple := ⟨555492702153228361,fromLucas 555492702153228361 13 [f2,f2,f2,f3,f5,f17,f1657,f40153,f4092679] (by decide +kernel)⟩
def f1021 : Simple := ⟨1021,by norm_num⟩
def f6521 : Simple := ⟨6521,by norm_num⟩
def f118709 : Simple := ⟨118709,fromLucas 118709 2 [f2,f2,f59,f503] (by decide +kernel)⟩
def f949673 : Simple := ⟨949673,fromLucas 949673 3 [f2,f2,f2,f118709] (by decide +kernel)⟩
def f562684562558650657 : Simple := ⟨562684562558650657,fromLucas 562684562558650657 5 [f2,f2,f2,f2,f2,f3,f3,f3,f103,f1021,f6521,f949673] (by decide +kernel)⟩
def f3989 : Simple := ⟨3989,by norm_num⟩
def f23021 : Simple := ⟨23021,fromLucas 23021 2 [f2,f2,f5,f1151] (by decide +kernel)⟩
def f26814584549 : Simple := ⟨26814584549,fromLucas 26814584549 2 [f2,f2,f73,f3989,f23021] (by decide +kernel)⟩
def f567326033070307033 : Simple := ⟨567326033070307033,fromLucas 567326033070307033 5 [f2,f2,f2,f3,f811,f1087,f26814584549] (by decide +kernel)⟩
def f28703 : Simple := ⟨28703,fromLucas 28703 5 [f2,f113,f127] (by decide +kernel)⟩
def f12539 : Simple := ⟨12539,by norm_num⟩
def f100313 : Simple := ⟨100313,fromLucas 100313 3 [f2,f2,f2,f12539] (by decide +kernel)⟩
def f2815939790143 : Simple := ⟨2815939790143,fromLucas 2815939790143 5 [f2,f3,f163,f28703,f100313] (by decide +kernel)⟩
def f662692006453093049 : Simple := ⟨662692006453093049,fromLucas 662692006453093049 3 [f2,f2,f2,f23,f1279,f2815939790143] (by decide +kernel)⟩
def f32833 : Simple := ⟨32833,fromLucas 32833 5 [f2,f2,f2,f2,f2,f2,f3,f3,f3,f19] (by decide +kernel)⟩
def f16060241 : Simple := ⟨16060241,fromLucas 16060241 3 [f2,f2,f2,f2,f5,f7,f7,f17,f241] (by decide +kernel)⟩
def f665645648328535057 : Simple := ⟨665645648328535057,fromLucas 665645648328535057 10 [f2,f2,f2,f2,f3,f7,f13,f17,f17,f32833,f16060241] (by decide +kernel)⟩
def f4933 : Simple := ⟨4933,by norm_num⟩
def f374909 : Simple := ⟨374909,fromLucas 374909 2 [f2,f2,f19,f4933] (by decide +kernel)⟩
def f2429815221721 : Simple := ⟨2429815221721,fromLucas 2429815221721 7 [f2,f2,f2,f3,f3,f3,f5,f17,f353,f374909] (by decide +kernel)⟩
def f668860095713583113 : Simple := ⟨668860095713583113,fromLucas 668860095713583113 3 [f2,f2,f2,f19,f1811,f2429815221721] (by decide +kernel)⟩
def f74887 : Simple := ⟨74887,fromLucas 74887 3 [f2,f3,f7,f1783] (by decide +kernel)⟩
def f53019997 : Simple := ⟨53019997,fromLucas 53019997 2 [f2,f2,f3,f59,f74887] (by decide +kernel)⟩
def f10073799431 : Simple := ⟨10073799431,fromLucas 10073799431 11 [f2,f5,f19,f53019997] (by decide +kernel)⟩
def f768992908641652417 : Simple := ⟨768992908641652417,fromLucas 768992908641652417 10 [f2,f2,f2,f2,f2,f2,f3,f151,f2633,f10073799431] (by decide +kernel)⟩
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def u17 : CertifiedRoot := ⟨k17,by apply decide_eq_true;exact ⟨by norm_num [k17],by decide,by decide +kernel⟩⟩
def u41 : CertifiedRoot := ⟨k41,by apply decide_eq_true;exact ⟨by norm_num [k41],by decide,by decide +kernel⟩⟩
def u73 : CertifiedRoot := ⟨k73,by apply decide_eq_true;exact ⟨by norm_num [k73],by decide,by decide +kernel⟩⟩
def u89 : CertifiedRoot := ⟨k89,by apply decide_eq_true;exact ⟨by norm_num [k89],by decide,by decide +kernel⟩⟩
def u97 : CertifiedRoot := ⟨k97,by apply decide_eq_true;exact ⟨by norm_num [k97],by decide,by decide +kernel⟩⟩
def u113 : CertifiedRoot := ⟨k113,by apply decide_eq_true;exact ⟨by norm_num [k113],by decide,by decide +kernel⟩⟩
def u137 : CertifiedRoot := ⟨k137,by apply decide_eq_true;exact ⟨by norm_num [k137],by decide,by decide +kernel⟩⟩
def u193 : CertifiedRoot := ⟨k193,by apply decide_eq_true;exact ⟨by norm_num [k193],by decide,by decide +kernel⟩⟩
def u233 : CertifiedRoot := ⟨k233,by apply decide_eq_true;exact ⟨by norm_num [k233],by decide,by decide +kernel⟩⟩
def u241 : CertifiedRoot := ⟨k241,by apply decide_eq_true;exact ⟨by norm_num [k241],by decide,by decide +kernel⟩⟩
def u257 : CertifiedRoot := ⟨k257,by apply decide_eq_true;exact ⟨by norm_num [k257],by decide,by decide +kernel⟩⟩
def u281 : CertifiedRoot := ⟨k281,by apply decide_eq_true;exact ⟨by norm_num [k281],by decide,by decide +kernel⟩⟩
def u313 : CertifiedRoot := ⟨k313,by apply decide_eq_true;exact ⟨by norm_num [k313],by decide,by decide +kernel⟩⟩
def u337 : CertifiedRoot := ⟨k337,by apply decide_eq_true;exact ⟨by norm_num [k337],by decide,by decide +kernel⟩⟩
def u353 : CertifiedRoot := ⟨k353,by apply decide_eq_true;exact ⟨by norm_num [k353],by decide,by decide +kernel⟩⟩
def u401 : CertifiedRoot := ⟨k401,by apply decide_eq_true;exact ⟨by norm_num [k401],by decide,by decide +kernel⟩⟩
def u409 : CertifiedRoot := ⟨k409,by apply decide_eq_true;exact ⟨by norm_num [k409],by decide,by decide +kernel⟩⟩
def u433 : CertifiedRoot := ⟨k433,by apply decide_eq_true;exact ⟨by norm_num [k433],by decide,by decide +kernel⟩⟩
def u449 : CertifiedRoot := ⟨k449,by apply decide_eq_true;exact ⟨by norm_num [k449],by decide,by decide +kernel⟩⟩
def u457 : CertifiedRoot := ⟨k457,by apply decide_eq_true;exact ⟨by norm_num [k457],by decide,by decide +kernel⟩⟩
def u521 : CertifiedRoot := ⟨k521,by apply decide_eq_true;exact ⟨by norm_num [k521],by decide,by decide +kernel⟩⟩
def u569 : CertifiedRoot := ⟨k569,by apply decide_eq_true;exact ⟨by norm_num [k569],by decide,by decide +kernel⟩⟩
def u577 : CertifiedRoot := ⟨k577,by apply decide_eq_true;exact ⟨by norm_num [k577],by decide,by decide +kernel⟩⟩
def u593 : CertifiedRoot := ⟨k593,by apply decide_eq_true;exact ⟨by norm_num [k593],by decide,by decide +kernel⟩⟩
def u601 : CertifiedRoot := ⟨k601,by apply decide_eq_true;exact ⟨by norm_num [k601],by decide,by decide +kernel⟩⟩
def u617 : CertifiedRoot := ⟨k617,by apply decide_eq_true;exact ⟨by norm_num [k617],by decide,by decide +kernel⟩⟩
def u641 : CertifiedRoot := ⟨k641,by apply decide_eq_true;exact ⟨by norm_num [k641],by decide,by decide +kernel⟩⟩
def u673 : CertifiedRoot := ⟨k673,by apply decide_eq_true;exact ⟨by norm_num [k673],by decide,by decide +kernel⟩⟩
def u761 : CertifiedRoot := ⟨k761,by apply decide_eq_true;exact ⟨by norm_num [k761],by decide,by decide +kernel⟩⟩
def u769 : CertifiedRoot := ⟨k769,by apply decide_eq_true;exact ⟨by norm_num [k769],by decide,by decide +kernel⟩⟩
def u809 : CertifiedRoot := ⟨k809,by apply decide_eq_true;exact ⟨by norm_num [k809],by decide,by decide +kernel⟩⟩
def u857 : CertifiedRoot := ⟨k857,by apply decide_eq_true;exact ⟨by norm_num [k857],by decide,by decide +kernel⟩⟩
def u881 : CertifiedRoot := ⟨k881,by apply decide_eq_true;exact ⟨by norm_num [k881],by decide,by decide +kernel⟩⟩
def u929 : CertifiedRoot := ⟨k929,by apply decide_eq_true;exact ⟨by norm_num [k929],by decide,by decide +kernel⟩⟩
def u937 : CertifiedRoot := ⟨k937,by apply decide_eq_true;exact ⟨by norm_num [k937],by decide,by decide +kernel⟩⟩
def u953 : CertifiedRoot := ⟨k953,by apply decide_eq_true;exact ⟨by norm_num [k953],by decide,by decide +kernel⟩⟩
def u977 : CertifiedRoot := ⟨k977,by apply decide_eq_true;exact ⟨by norm_num [k977],by decide,by decide +kernel⟩⟩
def u1009 : CertifiedRoot := ⟨k1009,by apply decide_eq_true;exact ⟨by norm_num [k1009],by decide,by decide +kernel⟩⟩
def u1033 : CertifiedRoot := ⟨k1033,by apply decide_eq_true;exact ⟨by norm_num [k1033],by decide,by decide +kernel⟩⟩
def u1049 : CertifiedRoot := ⟨k1049,by apply decide_eq_true;exact ⟨by norm_num [k1049],by decide,by decide +kernel⟩⟩
def u1097 : CertifiedRoot := ⟨k1097,by apply decide_eq_true;exact ⟨by norm_num [k1097],by decide,by decide +kernel⟩⟩
def u1129 : CertifiedRoot := ⟨k1129,by apply decide_eq_true;exact ⟨by norm_num [k1129],by decide,by decide +kernel⟩⟩
def u1153 : CertifiedRoot := ⟨k1153,by apply decide_eq_true;exact ⟨by norm_num [k1153],by decide,by decide +kernel⟩⟩
def u1193 : CertifiedRoot := ⟨k1193,by apply decide_eq_true;exact ⟨by norm_num [k1193],by decide,by decide +kernel⟩⟩
def u1201 : CertifiedRoot := ⟨k1201,by apply decide_eq_true;exact ⟨by norm_num [k1201],by decide,by decide +kernel⟩⟩
def u1217 : CertifiedRoot := ⟨k1217,by apply decide_eq_true;exact ⟨by norm_num [k1217],by decide,by decide +kernel⟩⟩
def u1249 : CertifiedRoot := ⟨k1249,by apply decide_eq_true;exact ⟨by norm_num [k1249],by decide,by decide +kernel⟩⟩
def u1289 : CertifiedRoot := ⟨k1289,by apply decide_eq_true;exact ⟨by norm_num [k1289],by decide,by decide +kernel⟩⟩
def u1297 : CertifiedRoot := ⟨k1297,by apply decide_eq_true;exact ⟨by norm_num [k1297],by decide,by decide +kernel⟩⟩
def u1321 : CertifiedRoot := ⟨k1321,by apply decide_eq_true;exact ⟨by norm_num [k1321],by decide,by decide +kernel⟩⟩
def u1361 : CertifiedRoot := ⟨k1361,by apply decide_eq_true;exact ⟨by norm_num [k1361],by decide,by decide +kernel⟩⟩
def u1409 : CertifiedRoot := ⟨k1409,by apply decide_eq_true;exact ⟨by norm_num [k1409],by decide,by decide +kernel⟩⟩
def u1433 : CertifiedRoot := ⟨k1433,by apply decide_eq_true;exact ⟨by norm_num [k1433],by decide,by decide +kernel⟩⟩
def u1481 : CertifiedRoot := ⟨k1481,by apply decide_eq_true;exact ⟨by norm_num [k1481],by decide,by decide +kernel⟩⟩
def u1489 : CertifiedRoot := ⟨k1489,by apply decide_eq_true;exact ⟨by norm_num [k1489],by decide,by decide +kernel⟩⟩
def u1553 : CertifiedRoot := ⟨k1553,by apply decide_eq_true;exact ⟨by norm_num [k1553],by decide,by decide +kernel⟩⟩
def u1601 : CertifiedRoot := ⟨k1601,by apply decide_eq_true;exact ⟨by norm_num [k1601],by decide,by decide +kernel⟩⟩
def u1609 : CertifiedRoot := ⟨k1609,by apply decide_eq_true;exact ⟨by norm_num [k1609],by decide,by decide +kernel⟩⟩
def u1657 : CertifiedRoot := ⟨k1657,by apply decide_eq_true;exact ⟨by norm_num [k1657],by decide,by decide +kernel⟩⟩
def u1697 : CertifiedRoot := ⟨k1697,by apply decide_eq_true;exact ⟨by norm_num [k1697],by decide,by decide +kernel⟩⟩
def u1721 : CertifiedRoot := ⟨k1721,by apply decide_eq_true;exact ⟨by norm_num [k1721],by decide,by decide +kernel⟩⟩
def u1753 : CertifiedRoot := ⟨k1753,by apply decide_eq_true;exact ⟨by norm_num [k1753],by decide,by decide +kernel⟩⟩
def u1777 : CertifiedRoot := ⟨k1777,by apply decide_eq_true;exact ⟨by norm_num [k1777],by decide,by decide +kernel⟩⟩
def u1801 : CertifiedRoot := ⟨k1801,by apply decide_eq_true;exact ⟨by norm_num [k1801],by decide,by decide +kernel⟩⟩
def u1873 : CertifiedRoot := ⟨k1873,by apply decide_eq_true;exact ⟨by norm_num [k1873],by decide,by decide +kernel⟩⟩
def u1889 : CertifiedRoot := ⟨k1889,by apply decide_eq_true;exact ⟨by norm_num [k1889],by decide,by decide +kernel⟩⟩
def u1913 : CertifiedRoot := ⟨k1913,by apply decide_eq_true;exact ⟨by norm_num [k1913],by decide,by decide +kernel⟩⟩
def u1993 : CertifiedRoot := ⟨k1993,by apply decide_eq_true;exact ⟨by norm_num [k1993],by decide,by decide +kernel⟩⟩
def u2017 : CertifiedRoot := ⟨k2017,by apply decide_eq_true;exact ⟨by norm_num [k2017],by decide,by decide +kernel⟩⟩
def u2081 : CertifiedRoot := ⟨k2081,by apply decide_eq_true;exact ⟨by norm_num [k2081],by decide,by decide +kernel⟩⟩
def u2089 : CertifiedRoot := ⟨k2089,by apply decide_eq_true;exact ⟨by norm_num [k2089],by decide,by decide +kernel⟩⟩
def u2113 : CertifiedRoot := ⟨k2113,by apply decide_eq_true;exact ⟨by norm_num [k2113],by decide,by decide +kernel⟩⟩
def u2129 : CertifiedRoot := ⟨k2129,by apply decide_eq_true;exact ⟨by norm_num [k2129],by decide,by decide +kernel⟩⟩
def u2137 : CertifiedRoot := ⟨k2137,by apply decide_eq_true;exact ⟨by norm_num [k2137],by decide,by decide +kernel⟩⟩
def u2153 : CertifiedRoot := ⟨k2153,by apply decide_eq_true;exact ⟨by norm_num [k2153],by decide,by decide +kernel⟩⟩
def u2161 : CertifiedRoot := ⟨k2161,by apply decide_eq_true;exact ⟨by norm_num [k2161],by decide,by decide +kernel⟩⟩
def u2273 : CertifiedRoot := ⟨k2273,by apply decide_eq_true;exact ⟨by norm_num [k2273],by decide,by decide +kernel⟩⟩
def u2281 : CertifiedRoot := ⟨k2281,by apply decide_eq_true;exact ⟨by norm_num [k2281],by decide,by decide +kernel⟩⟩
def u2297 : CertifiedRoot := ⟨k2297,by apply decide_eq_true;exact ⟨by norm_num [k2297],by decide,by decide +kernel⟩⟩
def u2377 : CertifiedRoot := ⟨k2377,by apply decide_eq_true;exact ⟨by norm_num [k2377],by decide,by decide +kernel⟩⟩
def u2393 : CertifiedRoot := ⟨k2393,by apply decide_eq_true;exact ⟨by norm_num [k2393],by decide,by decide +kernel⟩⟩
def u2417 : CertifiedRoot := ⟨k2417,by apply decide_eq_true;exact ⟨by norm_num [k2417],by decide,by decide +kernel⟩⟩
def u2441 : CertifiedRoot := ⟨k2441,by apply decide_eq_true;exact ⟨by norm_num [k2441],by decide,by decide +kernel⟩⟩
def u2473 : CertifiedRoot := ⟨k2473,by apply decide_eq_true;exact ⟨by norm_num [k2473],by decide,by decide +kernel⟩⟩
def u2521 : CertifiedRoot := ⟨k2521,by apply decide_eq_true;exact ⟨by norm_num [k2521],by decide,by decide +kernel⟩⟩
def u2593 : CertifiedRoot := ⟨k2593,by apply decide_eq_true;exact ⟨by norm_num [k2593],by decide,by decide +kernel⟩⟩
def u2609 : CertifiedRoot := ⟨k2609,by apply decide_eq_true;exact ⟨by norm_num [k2609],by decide,by decide +kernel⟩⟩
def u2617 : CertifiedRoot := ⟨k2617,by apply decide_eq_true;exact ⟨by norm_num [k2617],by decide,by decide +kernel⟩⟩
def u2633 : CertifiedRoot := ⟨k2633,by apply decide_eq_true;exact ⟨by norm_num [k2633],by decide,by decide +kernel⟩⟩
def u2657 : CertifiedRoot := ⟨k2657,by apply decide_eq_true;exact ⟨by norm_num [k2657],by decide,by decide +kernel⟩⟩
def u2689 : CertifiedRoot := ⟨k2689,by apply decide_eq_true;exact ⟨by norm_num [k2689],by decide,by decide +kernel⟩⟩
def u2713 : CertifiedRoot := ⟨k2713,by apply decide_eq_true;exact ⟨by norm_num [k2713],by decide,by decide +kernel⟩⟩
def u2729 : CertifiedRoot := ⟨k2729,by apply decide_eq_true;exact ⟨by norm_num [k2729],by decide,by decide +kernel⟩⟩
def u2753 : CertifiedRoot := ⟨k2753,by apply decide_eq_true;exact ⟨by norm_num [k2753],by decide,by decide +kernel⟩⟩
def u2777 : CertifiedRoot := ⟨k2777,by apply decide_eq_true;exact ⟨by norm_num [k2777],by decide,by decide +kernel⟩⟩
def u2801 : CertifiedRoot := ⟨k2801,by apply decide_eq_true;exact ⟨by norm_num [k2801],by decide,by decide +kernel⟩⟩
def u2833 : CertifiedRoot := ⟨k2833,by apply decide_eq_true;exact ⟨by norm_num [k2833],by decide,by decide +kernel⟩⟩
def u2857 : CertifiedRoot := ⟨k2857,by apply decide_eq_true;exact ⟨by norm_num [k2857],by decide,by decide +kernel⟩⟩
def u2897 : CertifiedRoot := ⟨k2897,by apply decide_eq_true;exact ⟨by norm_num [k2897],by decide,by decide +kernel⟩⟩
def u2953 : CertifiedRoot := ⟨k2953,by apply decide_eq_true;exact ⟨by norm_num [k2953],by decide,by decide +kernel⟩⟩
def u2969 : CertifiedRoot := ⟨k2969,by apply decide_eq_true;exact ⟨by norm_num [k2969],by decide,by decide +kernel⟩⟩
def u3001 : CertifiedRoot := ⟨k3001,by apply decide_eq_true;exact ⟨by norm_num [k3001],by decide,by decide +kernel⟩⟩
def u3041 : CertifiedRoot := ⟨k3041,by apply decide_eq_true;exact ⟨by norm_num [k3041],by decide,by decide +kernel⟩⟩
def u3049 : CertifiedRoot := ⟨k3049,by apply decide_eq_true;exact ⟨by norm_num [k3049],by decide,by decide +kernel⟩⟩
def u3089 : CertifiedRoot := ⟨k3089,by apply decide_eq_true;exact ⟨by norm_num [k3089],by decide,by decide +kernel⟩⟩
def u3121 : CertifiedRoot := ⟨k3121,by apply decide_eq_true;exact ⟨by norm_num [k3121],by decide,by decide +kernel⟩⟩
def u3137 : CertifiedRoot := ⟨k3137,by apply decide_eq_true;exact ⟨by norm_num [k3137],by decide,by decide +kernel⟩⟩
def u3169 : CertifiedRoot := ⟨k3169,by apply decide_eq_true;exact ⟨by norm_num [k3169],by decide,by decide +kernel⟩⟩
def u3209 : CertifiedRoot := ⟨k3209,by apply decide_eq_true;exact ⟨by norm_num [k3209],by decide,by decide +kernel⟩⟩
def u3217 : CertifiedRoot := ⟨k3217,by apply decide_eq_true;exact ⟨by norm_num [k3217],by decide,by decide +kernel⟩⟩
def u3257 : CertifiedRoot := ⟨k3257,by apply decide_eq_true;exact ⟨by norm_num [k3257],by decide,by decide +kernel⟩⟩
def u3313 : CertifiedRoot := ⟨k3313,by apply decide_eq_true;exact ⟨by norm_num [k3313],by decide,by decide +kernel⟩⟩
def u3329 : CertifiedRoot := ⟨k3329,by apply decide_eq_true;exact ⟨by norm_num [k3329],by decide,by decide +kernel⟩⟩
def u3361 : CertifiedRoot := ⟨k3361,by apply decide_eq_true;exact ⟨by norm_num [k3361],by decide,by decide +kernel⟩⟩
def u3433 : CertifiedRoot := ⟨k3433,by apply decide_eq_true;exact ⟨by norm_num [k3433],by decide,by decide +kernel⟩⟩
def u3449 : CertifiedRoot := ⟨k3449,by apply decide_eq_true;exact ⟨by norm_num [k3449],by decide,by decide +kernel⟩⟩
def u3457 : CertifiedRoot := ⟨k3457,by apply decide_eq_true;exact ⟨by norm_num [k3457],by decide,by decide +kernel⟩⟩
def u3529 : CertifiedRoot := ⟨k3529,by apply decide_eq_true;exact ⟨by norm_num [k3529],by decide,by decide +kernel⟩⟩
def u3593 : CertifiedRoot := ⟨k3593,by apply decide_eq_true;exact ⟨by norm_num [k3593],by decide,by decide +kernel⟩⟩
def u3617 : CertifiedRoot := ⟨k3617,by apply decide_eq_true;exact ⟨by norm_num [k3617],by decide,by decide +kernel⟩⟩
def u3673 : CertifiedRoot := ⟨k3673,by apply decide_eq_true;exact ⟨by norm_num [k3673],by decide,by decide +kernel⟩⟩
def u3697 : CertifiedRoot := ⟨k3697,by apply decide_eq_true;exact ⟨by norm_num [k3697],by decide,by decide +kernel⟩⟩
def u3761 : CertifiedRoot := ⟨k3761,by apply decide_eq_true;exact ⟨by norm_num [k3761],by decide,by decide +kernel⟩⟩
def u3769 : CertifiedRoot := ⟨k3769,by apply decide_eq_true;exact ⟨by norm_num [k3769],by decide,by decide +kernel⟩⟩
def u3793 : CertifiedRoot := ⟨k3793,by apply decide_eq_true;exact ⟨by norm_num [k3793],by decide,by decide +kernel⟩⟩
def u3833 : CertifiedRoot := ⟨k3833,by apply decide_eq_true;exact ⟨by norm_num [k3833],by decide,by decide +kernel⟩⟩
def u3881 : CertifiedRoot := ⟨k3881,by apply decide_eq_true;exact ⟨by norm_num [k3881],by decide,by decide +kernel⟩⟩
def u3889 : CertifiedRoot := ⟨k3889,by apply decide_eq_true;exact ⟨by norm_num [k3889],by decide,by decide +kernel⟩⟩
def u3929 : CertifiedRoot := ⟨k3929,by apply decide_eq_true;exact ⟨by norm_num [k3929],by decide,by decide +kernel⟩⟩
def u4001 : CertifiedRoot := ⟨k4001,by apply decide_eq_true;exact ⟨by norm_num [k4001],by decide,by decide +kernel⟩⟩
def u4049 : CertifiedRoot := ⟨k4049,by apply decide_eq_true;exact ⟨by norm_num [k4049],by decide,by decide +kernel⟩⟩
def u4057 : CertifiedRoot := ⟨k4057,by apply decide_eq_true;exact ⟨by norm_num [k4057],by decide,by decide +kernel⟩⟩
def u4073 : CertifiedRoot := ⟨k4073,by apply decide_eq_true;exact ⟨by norm_num [k4073],by decide,by decide +kernel⟩⟩
def u4129 : CertifiedRoot := ⟨k4129,by apply decide_eq_true;exact ⟨by norm_num [k4129],by decide,by decide +kernel⟩⟩
def u4153 : CertifiedRoot := ⟨k4153,by apply decide_eq_true;exact ⟨by norm_num [k4153],by decide,by decide +kernel⟩⟩
def u4177 : CertifiedRoot := ⟨k4177,by apply decide_eq_true;exact ⟨by norm_num [k4177],by decide,by decide +kernel⟩⟩
def u4201 : CertifiedRoot := ⟨k4201,by apply decide_eq_true;exact ⟨by norm_num [k4201],by decide,by decide +kernel⟩⟩
def u4217 : CertifiedRoot := ⟨k4217,by apply decide_eq_true;exact ⟨by norm_num [k4217],by decide,by decide +kernel⟩⟩
def u4241 : CertifiedRoot := ⟨k4241,by apply decide_eq_true;exact ⟨by norm_num [k4241],by decide,by decide +kernel⟩⟩
def u4273 : CertifiedRoot := ⟨k4273,by apply decide_eq_true;exact ⟨by norm_num [k4273],by decide,by decide +kernel⟩⟩
def u4289 : CertifiedRoot := ⟨k4289,by apply decide_eq_true;exact ⟨by norm_num [k4289],by decide,by decide +kernel⟩⟩
def u4297 : CertifiedRoot := ⟨k4297,by apply decide_eq_true;exact ⟨by norm_num [k4297],by decide,by decide +kernel⟩⟩
def u4337 : CertifiedRoot := ⟨k4337,by apply decide_eq_true;exact ⟨by norm_num [k4337],by decide,by decide +kernel⟩⟩
def u4409 : CertifiedRoot := ⟨k4409,by apply decide_eq_true;exact ⟨by norm_num [k4409],by decide,by decide +kernel⟩⟩
def u4441 : CertifiedRoot := ⟨k4441,by apply decide_eq_true;exact ⟨by norm_num [k4441],by decide,by decide +kernel⟩⟩
def u4457 : CertifiedRoot := ⟨k4457,by apply decide_eq_true;exact ⟨by norm_num [k4457],by decide,by decide +kernel⟩⟩
def u4481 : CertifiedRoot := ⟨k4481,by apply decide_eq_true;exact ⟨by norm_num [k4481],by decide,by decide +kernel⟩⟩
def u4513 : CertifiedRoot := ⟨k4513,by apply decide_eq_true;exact ⟨by norm_num [k4513],by decide,by decide +kernel⟩⟩
def u4561 : CertifiedRoot := ⟨k4561,by apply decide_eq_true;exact ⟨by norm_num [k4561],by decide,by decide +kernel⟩⟩
def u4649 : CertifiedRoot := ⟨k4649,by apply decide_eq_true;exact ⟨by norm_num [k4649],by decide,by decide +kernel⟩⟩
def u4657 : CertifiedRoot := ⟨k4657,by apply decide_eq_true;exact ⟨by norm_num [k4657],by decide,by decide +kernel⟩⟩
def u4673 : CertifiedRoot := ⟨k4673,by apply decide_eq_true;exact ⟨by norm_num [k4673],by decide,by decide +kernel⟩⟩
def u4721 : CertifiedRoot := ⟨k4721,by apply decide_eq_true;exact ⟨by norm_num [k4721],by decide,by decide +kernel⟩⟩
def u4729 : CertifiedRoot := ⟨k4729,by apply decide_eq_true;exact ⟨by norm_num [k4729],by decide,by decide +kernel⟩⟩
def u4793 : CertifiedRoot := ⟨k4793,by apply decide_eq_true;exact ⟨by norm_num [k4793],by decide,by decide +kernel⟩⟩
def u4801 : CertifiedRoot := ⟨k4801,by apply decide_eq_true;exact ⟨by norm_num [k4801],by decide,by decide +kernel⟩⟩
def u4817 : CertifiedRoot := ⟨k4817,by apply decide_eq_true;exact ⟨by norm_num [k4817],by decide,by decide +kernel⟩⟩
def u4889 : CertifiedRoot := ⟨k4889,by apply decide_eq_true;exact ⟨by norm_num [k4889],by decide,by decide +kernel⟩⟩
def u4937 : CertifiedRoot := ⟨k4937,by apply decide_eq_true;exact ⟨by norm_num [k4937],by decide,by decide +kernel⟩⟩
def u4969 : CertifiedRoot := ⟨k4969,by apply decide_eq_true;exact ⟨by norm_num [k4969],by decide,by decide +kernel⟩⟩
def u4993 : CertifiedRoot := ⟨k4993,by apply decide_eq_true;exact ⟨by norm_num [k4993],by decide,by decide +kernel⟩⟩
def u5009 : CertifiedRoot := ⟨k5009,by apply decide_eq_true;exact ⟨by norm_num [k5009],by decide,by decide +kernel⟩⟩
def u5081 : CertifiedRoot := ⟨k5081,by apply decide_eq_true;exact ⟨by norm_num [k5081],by decide,by decide +kernel⟩⟩
def u5113 : CertifiedRoot := ⟨k5113,by apply decide_eq_true;exact ⟨by norm_num [k5113],by decide,by decide +kernel⟩⟩
def u5153 : CertifiedRoot := ⟨k5153,by apply decide_eq_true;exact ⟨by norm_num [k5153],by decide,by decide +kernel⟩⟩
def u5209 : CertifiedRoot := ⟨k5209,by apply decide_eq_true;exact ⟨by norm_num [k5209],by decide,by decide +kernel⟩⟩
def u5233 : CertifiedRoot := ⟨k5233,by apply decide_eq_true;exact ⟨by norm_num [k5233],by decide,by decide +kernel⟩⟩
def u5273 : CertifiedRoot := ⟨k5273,by apply decide_eq_true;exact ⟨by norm_num [k5273],by decide,by decide +kernel⟩⟩
def u5281 : CertifiedRoot := ⟨k5281,by apply decide_eq_true;exact ⟨by norm_num [k5281],by decide,by decide +kernel⟩⟩
def u5297 : CertifiedRoot := ⟨k5297,by apply decide_eq_true;exact ⟨by norm_num [k5297],by decide,by decide +kernel⟩⟩
def u5393 : CertifiedRoot := ⟨k5393,by apply decide_eq_true;exact ⟨by norm_num [k5393],by decide,by decide +kernel⟩⟩
def u5417 : CertifiedRoot := ⟨k5417,by apply decide_eq_true;exact ⟨by norm_num [k5417],by decide,by decide +kernel⟩⟩
def u5441 : CertifiedRoot := ⟨k5441,by apply decide_eq_true;exact ⟨by norm_num [k5441],by decide,by decide +kernel⟩⟩
def u5449 : CertifiedRoot := ⟨k5449,by apply decide_eq_true;exact ⟨by norm_num [k5449],by decide,by decide +kernel⟩⟩
def u5521 : CertifiedRoot := ⟨k5521,by apply decide_eq_true;exact ⟨by norm_num [k5521],by decide,by decide +kernel⟩⟩
def u5569 : CertifiedRoot := ⟨k5569,by apply decide_eq_true;exact ⟨by norm_num [k5569],by decide,by decide +kernel⟩⟩
def u5641 : CertifiedRoot := ⟨k5641,by apply decide_eq_true;exact ⟨by norm_num [k5641],by decide,by decide +kernel⟩⟩
def u5657 : CertifiedRoot := ⟨k5657,by apply decide_eq_true;exact ⟨by norm_num [k5657],by decide,by decide +kernel⟩⟩
def u5689 : CertifiedRoot := ⟨k5689,by apply decide_eq_true;exact ⟨by norm_num [k5689],by decide,by decide +kernel⟩⟩
def u5737 : CertifiedRoot := ⟨k5737,by apply decide_eq_true;exact ⟨by norm_num [k5737],by decide,by decide +kernel⟩⟩
def u5801 : CertifiedRoot := ⟨k5801,by apply decide_eq_true;exact ⟨by norm_num [k5801],by decide,by decide +kernel⟩⟩
def u5849 : CertifiedRoot := ⟨k5849,by apply decide_eq_true;exact ⟨by norm_num [k5849],by decide,by decide +kernel⟩⟩
def u5857 : CertifiedRoot := ⟨k5857,by apply decide_eq_true;exact ⟨by norm_num [k5857],by decide,by decide +kernel⟩⟩
def u5881 : CertifiedRoot := ⟨k5881,by apply decide_eq_true;exact ⟨by norm_num [k5881],by decide,by decide +kernel⟩⟩
def u5897 : CertifiedRoot := ⟨k5897,by apply decide_eq_true;exact ⟨by norm_num [k5897],by decide,by decide +kernel⟩⟩
def u5953 : CertifiedRoot := ⟨k5953,by apply decide_eq_true;exact ⟨by norm_num [k5953],by decide,by decide +kernel⟩⟩
def u6073 : CertifiedRoot := ⟨k6073,by apply decide_eq_true;exact ⟨by norm_num [k6073],by decide,by decide +kernel⟩⟩
def u6089 : CertifiedRoot := ⟨k6089,by apply decide_eq_true;exact ⟨by norm_num [k6089],by decide,by decide +kernel⟩⟩
def u6113 : CertifiedRoot := ⟨k6113,by apply decide_eq_true;exact ⟨by norm_num [k6113],by decide,by decide +kernel⟩⟩
def u6121 : CertifiedRoot := ⟨k6121,by apply decide_eq_true;exact ⟨by norm_num [k6121],by decide,by decide +kernel⟩⟩
def u6217 : CertifiedRoot := ⟨k6217,by apply decide_eq_true;exact ⟨by norm_num [k6217],by decide,by decide +kernel⟩⟩
def u6257 : CertifiedRoot := ⟨k6257,by apply decide_eq_true;exact ⟨by norm_num [k6257],by decide,by decide +kernel⟩⟩
def u6329 : CertifiedRoot := ⟨k6329,by apply decide_eq_true;exact ⟨by norm_num [k6329],by decide,by decide +kernel⟩⟩
def u6337 : CertifiedRoot := ⟨k6337,by apply decide_eq_true;exact ⟨by norm_num [k6337],by decide,by decide +kernel⟩⟩
def u6353 : CertifiedRoot := ⟨k6353,by apply decide_eq_true;exact ⟨by norm_num [k6353],by decide,by decide +kernel⟩⟩
def u6361 : CertifiedRoot := ⟨k6361,by apply decide_eq_true;exact ⟨by norm_num [k6361],by decide,by decide +kernel⟩⟩
def u6449 : CertifiedRoot := ⟨k6449,by apply decide_eq_true;exact ⟨by norm_num [k6449],by decide,by decide +kernel⟩⟩
def u6473 : CertifiedRoot := ⟨k6473,by apply decide_eq_true;exact ⟨by norm_num [k6473],by decide,by decide +kernel⟩⟩
def u6481 : CertifiedRoot := ⟨k6481,by apply decide_eq_true;exact ⟨by norm_num [k6481],by decide,by decide +kernel⟩⟩
def u6521 : CertifiedRoot := ⟨k6521,by apply decide_eq_true;exact ⟨by norm_num [k6521],by decide,by decide +kernel⟩⟩
def u6529 : CertifiedRoot := ⟨k6529,by apply decide_eq_true;exact ⟨by norm_num [k6529],by decide,by decide +kernel⟩⟩
def u6553 : CertifiedRoot := ⟨k6553,by apply decide_eq_true;exact ⟨by norm_num [k6553],by decide,by decide +kernel⟩⟩
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
structure Tiny where
  a : CertifiedRoot
  b : CertifiedRoot
  c : CertifiedRoot
  factors : List Simple
def Tiny.entry (v : Tiny) : Entry := ⟨v.a.v,v.b.v,v.c.v,v.factors⟩
def Tiny.value (v : Tiny) := v.entry.triple.d
def Tiny.test (v : Tiny) : Bool :=
  let z:=v.entry.triple
  decide ((z.a.p^3).Coprime (z.b.p^3) ∧ (z.a.p^3*z.b.p^3).Coprime (z.c.p^3) ∧ 2*1325648472^2<z.d^3) &&
    !(z.rs.any (fastMaybe z.d 1325648472 3088257489493360278725196965477359217 z.bad))
theorem Tiny.sound (v : Tiny) (ok : v.test=true) : ExcludesDivisor v.value := by
  apply v.entry.decided
  apply quick_ok
  obtain ⟨math,test⟩ := Bool.and_eq_true_iff.mp ok
  simp only [quick,Bool.and_eq_true]
  exact ⟨⟨⟨⟨v.a.correct,v.b.correct⟩,v.c.correct⟩,math⟩,test⟩

theorem tabulated {xs : List Tiny} (test : xs.all Tiny.test=true) : ∀ D∈xs.map Tiny.value, ExcludesDivisor D := by
  intro D hit
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hit
  exact v.sound (List.all_eq_true.mp test v mem)

theorem append_table {a b : List ℕ} (ha : ∀ d∈a,ExcludesDivisor d) (hb : ∀ d∈b,ExcludesDivisor d) :
    ∀ d∈(a++b),ExcludesDivisor d := by
  intro d hd;rcases List.mem_append.mp hd with h|h
  · exact ha _ h
  · exact hb _ h
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t0c0 : List Tiny := [⟨u17,u41,u2273,[f2,f73,f80737,f6211297,f20875094526380201,f284642578776042761]⟩,
⟨u17,u41,u2281,[f2,f89,f137,f5521,f50993,f105043791706955729]⟩,
⟨u17,u41,u2297,[f2,f313,f521,f977,f3313,f11057,f25801,f240800679262838129]⟩,
⟨u17,u41,u2377,[f2,f2753,f4153,f4969,f169681,f199921,f970433,f105661289]⟩,
⟨u17,u41,u2393,[f2,f5142518302210337,f216811964070903137,f434517185642900081]⟩,
⟨u17,u41,u2417,[f2,f137,f257,f2017,f35087293780044409]⟩,
⟨u17,u41,u2441,[f2,f1721,f40241,f1324849]⟩,
⟨u17,u41,u2473,[f2,f73,f374069356526341537]⟩,
⟨u17,u41,u2521,[f2,f1409,f1480313,f1535353,f1364308073408257,f12159102098541809]⟩,
⟨u17,u41,u2593,[f2,f73,f313,f2969,f12049,f572440273]⟩,
⟨u17,u41,u2609,[f2]⟩,
⟨u17,u41,u2617,[f2,f73,f907969,f138384667859953,f292954597182992753,f326099158942449313]⟩,
⟨u17,u41,u2633,[f2,f1193,f11057,f2756009,f94250999487591137]⟩,
⟨u17,u41,u2657,[f73,f5081,f14753,f2578554311793113,f8046775533230969,f409300768195520569]⟩,
⟨u17,u41,u2689,[f2,f73,f195761]⟩,
⟨u17,u41,u2713,[f2,f87961,f51889073,f230071817811761]⟩,
⟨u17,u41,u2729,[f2,f89,f14033,f1134406604653073,f188734742070683153]⟩,
⟨u17,u41,u2753,[f1153,f40577,f1381921,f35545417]⟩,
⟨u17,u41,u2777,[f2,f73]⟩,
⟨u17,u41,u2801,[f2,f601]⟩,
⟨u17,u41,u2833,[f2,f113,f10193]⟩,
⟨u17,u41,u2857,[f2,f761]⟩,
⟨u17,u41,u2897,[f2,f241,f1049,f14489,f5438401]⟩,
⟨u17,u41,u2953,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t0c0 : t0c0.all Tiny.test=true := by decide +kernel
def t0c1 : List Tiny := [⟨u17,u41,u2969,[f2,f52057]⟩,
⟨u17,u41,u3001,[f2,f352081,f183225073078645489,f315598310424844129]⟩,
⟨u17,u41,u3041,[f1409,f2345017,f70333537]⟩,
⟨u17,u41,u3049,[f97,f1361,f147202249,f61816303108836641]⟩,
⟨u17,u41,u3089,[f2,f1049,f13313,f70100521]⟩,
⟨u17,u41,u3121,[f521,f761,f25153,f49536937]⟩,
⟨u17,u41,u3137,[f2,f7129]⟩,
⟨u17,u41,u3169,[f2,f89]⟩,
⟨u17,u41,u3209,[f2,f72577,f43863612840399841]⟩,
⟨u17,u41,u3217,[f2,f112589663832301993]⟩,
⟨u17,u41,u3257,[f2,f313,f1601,f13050073]⟩,
⟨u17,u41,u3313,[f521]⟩,
⟨u17,u41,u3329,[f20129]⟩,
⟨u17,u41,u3361,[f2]⟩,
⟨u17,u41,u3433,[f3313,f2101249]⟩,
⟨u17,u41,u3449,[f2,f433,f1321,f16691132465054833]⟩,
⟨u17,u41,u3457,[f2,f188783393651569]⟩,
⟨u17,u41,u3529,[f2,f5209]⟩,
⟨u17,u41,u3593,[f2,f137,f241,f12601,f61729,f165079196192892097]⟩,
⟨u17,u41,u3617,[f73]⟩,
⟨u17,u41,u3673,[f241,f1249,f1601]⟩,
⟨u17,u41,u3697,[f2,f337]⟩,
⟨u17,u41,u3761,[f89,f4937]⟩,
⟨u17,u41,u3769,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t0c1 : t0c1.all Tiny.test=true := by decide +kernel
def t0c2 : List Tiny := [⟨u17,u41,u3793,[f16729,f61863281]⟩,
⟨u17,u41,u3833,[f353,f68484120586123057]⟩,
⟨u17,u41,u3881,[f16937]⟩,
⟨u17,u41,u3889,[f193]⟩,
⟨u17,u41,u3929,[f2]⟩,
⟨u17,u41,u4001,[f3433]⟩,
⟨u17,u41,u4049,[f608633,f26596915349669081]⟩,
⟨u17,u41,u4057,[f2,f18793]⟩,
⟨u17,u41,u4073,[f29569]⟩,
⟨u17,u41,u4129,[]⟩,
⟨u17,u41,u4153,[f353]⟩,
⟨u17,u41,u4177,[f89]⟩,
⟨u17,u41,u4201,[f1538281,f2956091236289]⟩,
⟨u17,u41,u4217,[f2]⟩,
⟨u17,u41,u4241,[]⟩,
⟨u17,u41,u4273,[f2]⟩,
⟨u17,u41,u4289,[f2]⟩,
⟨u17,u41,u4297,[]⟩,
⟨u17,u41,u4337,[]⟩,
⟨u17,u41,u4409,[]⟩,
⟨u17,u41,u4441,[f113]⟩,
⟨u17,u41,u4457,[]⟩,
⟨u17,u41,u4481,[f2]⟩,
⟨u17,u41,u4513,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t0c2 : t0c2.all Tiny.test=true := by decide +kernel
def t0c3 : List Tiny := [⟨u17,u41,u4561,[]⟩,
⟨u17,u41,u4649,[f2,f16779001]⟩,
⟨u17,u41,u4657,[f2,f473929]⟩,
⟨u17,u41,u4673,[]⟩,
⟨u17,u41,u4721,[]⟩,
⟨u17,u41,u4729,[]⟩,
⟨u17,u41,u4793,[f9001]⟩,
⟨u17,u41,u4801,[f2]⟩,
⟨u17,u41,u4817,[]⟩,
⟨u17,u41,u4889,[]⟩,
⟨u17,u41,u4937,[]⟩,
⟨u17,u41,u4969,[f18217]⟩,
⟨u17,u41,u4993,[f521]⟩,
⟨u17,u41,u5009,[f2]⟩,
⟨u17,u41,u5081,[f2]⟩,
⟨u17,u41,u5113,[]⟩,
⟨u17,u41,u5153,[f2,f83938457]⟩,
⟨u17,u41,u5209,[f2]⟩,
⟨u17,u41,u5233,[]⟩,
⟨u17,u41,u5273,[f20681]⟩,
⟨u17,u41,u5281,[]⟩,
⟨u17,u41,u5297,[]⟩,
⟨u17,u41,u5393,[]⟩,
⟨u17,u41,u5417,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t0c3 : t0c3.all Tiny.test=true := by decide +kernel
def t0c4 : List Tiny := [⟨u17,u41,u5441,[]⟩,
⟨u17,u41,u5449,[]⟩,
⟨u17,u41,u5521,[]⟩,
⟨u17,u41,u5569,[f631111847339081]⟩,
⟨u17,u41,u5641,[f4337]⟩,
⟨u17,u41,u5657,[f6898294755999793]⟩,
⟨u17,u41,u5689,[]⟩,
⟨u17,u41,u5737,[]⟩,
⟨u17,u41,u5801,[f1993]⟩,
⟨u17,u41,u5849,[]⟩,
⟨u17,u41,u5857,[]⟩,
⟨u17,u41,u5881,[f2]⟩,
⟨u17,u41,u5897,[f2,f2153]⟩,
⟨u17,u41,u5953,[f2]⟩,
⟨u17,u41,u6073,[f2089]⟩,
⟨u17,u41,u6089,[]⟩,
⟨u17,u41,u6113,[]⟩,
⟨u17,u41,u6121,[]⟩,
⟨u17,u41,u6217,[]⟩,
⟨u17,u41,u6257,[f97]⟩,
⟨u17,u41,u6329,[]⟩,
⟨u17,u41,u6337,[f2,f73]⟩,
⟨u17,u41,u6353,[]⟩,
⟨u17,u41,u6361,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t0c4 : t0c4.all Tiny.test=true := by decide +kernel
def t0c5 : List Tiny := [⟨u17,u41,u6449,[]⟩,
⟨u17,u41,u6473,[]⟩,
⟨u17,u41,u6481,[]⟩,
⟨u17,u41,u6521,[]⟩,
⟨u17,u41,u6529,[]⟩,
⟨u17,u41,u6553,[f337]⟩,
⟨u17,u73,u1249,[f2,f89,f449,f1201,f3049,f25969,f235599831837868249]⟩,
⟨u17,u73,u1289,[f2,f41,f97,f1553,f23833,f527489,f557411603292697]⟩,
⟨u17,u73,u1297,[f2,f137,f313,f409,f392942177]⟩,
⟨u17,u73,u1321,[f2,f241,f281,f160481,f1773281]⟩,
⟨u17,u73,u1361,[f2,f577,f2633,f179744451841425257]⟩,
⟨u17,u73,u1409,[f2,f313,f567326033070307033]⟩,
⟨u17,u73,u1433,[f2,f7297]⟩,
⟨u17,u73,u1481,[f89,f433,f593,f2017,f16433,f444687858711007057]⟩,
⟨u17,u73,u1489,[f2,f97,f257,f14398614892332169,f144867469537625273]⟩,
⟨u17,u73,u1553,[f2,f41,f97,f193]⟩,
⟨u17,u73,u1601,[f2,f217725202181321]⟩,
⟨u17,u73,u1609,[f2,f41,f1889]⟩,
⟨u17,u73,u1657,[f2,f41,f281,f601]⟩,
⟨u17,u73,u1697,[f2,f617,f1289,f35081]⟩,
⟨u17,u73,u1721,[f2,f41,f241,f433]⟩,
⟨u17,u73,u1753,[f2]⟩,
⟨u17,u73,u1777,[f241,f769,f55578673]⟩,
⟨u17,u73,u1801,[f41]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t0c5 : t0c5.all Tiny.test=true := by decide +kernel
def vals0 := ((t0c0.map Tiny.value++(t0c1.map Tiny.value++t0c2.map Tiny.value))++(t0c3.map Tiny.value++(t0c4.map Tiny.value++t0c5.map Tiny.value)))
theorem all0 : ∀ d∈vals0,ExcludesDivisor d := (append_table (append_table (tabulated ok_t0c0) (append_table (tabulated ok_t0c1) (tabulated ok_t0c2))) (append_table (tabulated ok_t0c3) (append_table (tabulated ok_t0c4) (tabulated ok_t0c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t1c0 : List Tiny := [⟨u17,u73,u1873,[f2,f2891737]⟩,
⟨u17,u73,u1889,[f2,f577,f2441,f1000721,f21329508758487673]⟩,
⟨u17,u73,u1913,[f2,f16193,f12288248416558001]⟩,
⟨u17,u73,u1993,[]⟩,
⟨u17,u73,u2017,[f857,f2634953]⟩,
⟨u17,u73,u2081,[]⟩,
⟨u17,u73,u2089,[f137]⟩,
⟨u17,u73,u2113,[f2,f3433]⟩,
⟨u17,u73,u2129,[f41]⟩,
⟨u17,u73,u2137,[f2,f3049,f47497,f922729,f65021354794734497]⟩,
⟨u17,u73,u2153,[f1033]⟩,
⟨u17,u73,u2161,[f2]⟩,
⟨u17,u73,u2273,[f1553]⟩,
⟨u17,u73,u2281,[f2,f41,f241]⟩,
⟨u17,u73,u2297,[f2]⟩,
⟨u17,u73,u2377,[]⟩,
⟨u17,u73,u2393,[f2]⟩,
⟨u17,u73,u2417,[f2,f5081,f13008113]⟩,
⟨u17,u73,u2441,[f2]⟩,
⟨u17,u73,u2473,[]⟩,
⟨u17,u73,u2521,[f953]⟩,
⟨u17,u73,u2593,[f41]⟩,
⟨u17,u73,u2609,[]⟩,
⟨u17,u73,u2617,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t1c0 : t1c0.all Tiny.test=true := by decide +kernel
def t1c1 : List Tiny := [⟨u17,u73,u2633,[f2,f569,f85667331087508993]⟩,
⟨u17,u73,u2657,[f23967405394736729]⟩,
⟨u17,u73,u2689,[]⟩,
⟨u17,u73,u2713,[]⟩,
⟨u17,u73,u2729,[]⟩,
⟨u17,u73,u2753,[f89,f1201]⟩,
⟨u17,u73,u2777,[f12469951973949697]⟩,
⟨u17,u73,u2801,[]⟩,
⟨u17,u73,u2833,[]⟩,
⟨u17,u73,u2857,[f2]⟩,
⟨u17,u73,u2897,[]⟩,
⟨u17,u73,u2953,[]⟩,
⟨u17,u73,u2969,[f89]⟩,
⟨u17,u73,u3001,[]⟩,
⟨u17,u73,u3041,[f2]⟩,
⟨u17,u73,u3049,[]⟩,
⟨u17,u73,u3089,[]⟩,
⟨u17,u73,u3121,[]⟩,
⟨u17,u73,u3137,[f2]⟩,
⟨u17,u73,u3169,[f2,f433,f7791233]⟩,
⟨u17,u73,u3209,[f24097]⟩,
⟨u17,u73,u3217,[]⟩,
⟨u17,u73,u3257,[]⟩,
⟨u17,u73,u3313,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t1c1 : t1c1.all Tiny.test=true := by decide +kernel
def t1c2 : List Tiny := [⟨u17,u73,u3329,[]⟩,
⟨u17,u73,u3361,[]⟩,
⟨u17,u73,u3433,[]⟩,
⟨u17,u73,u3449,[]⟩,
⟨u17,u73,u3457,[]⟩,
⟨u17,u73,u3529,[]⟩,
⟨u17,u73,u3593,[]⟩,
⟨u17,u73,u3617,[]⟩,
⟨u17,u73,u3673,[]⟩,
⟨u17,u73,u3697,[]⟩,
⟨u17,u73,u3761,[]⟩,
⟨u17,u73,u3769,[]⟩,
⟨u17,u73,u3793,[f257]⟩,
⟨u17,u73,u3833,[f769]⟩,
⟨u17,u73,u3881,[]⟩,
⟨u17,u73,u3889,[f527495734662649]⟩,
⟨u17,u73,u3929,[]⟩,
⟨u17,u73,u4001,[]⟩,
⟨u17,u73,u4049,[]⟩,
⟨u17,u73,u4057,[]⟩,
⟨u17,u73,u4073,[]⟩,
⟨u17,u73,u4129,[]⟩,
⟨u17,u73,u4153,[]⟩,
⟨u17,u73,u4177,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t1c2 : t1c2.all Tiny.test=true := by decide +kernel
def t1c3 : List Tiny := [⟨u17,u73,u4201,[]⟩,
⟨u17,u73,u4217,[]⟩,
⟨u17,u73,u4241,[]⟩,
⟨u17,u73,u4273,[]⟩,
⟨u17,u73,u4289,[]⟩,
⟨u17,u73,u4297,[]⟩,
⟨u17,u73,u4337,[]⟩,
⟨u17,u73,u4409,[]⟩,
⟨u17,u73,u4441,[]⟩,
⟨u17,u73,u4457,[]⟩,
⟨u17,u73,u4481,[]⟩,
⟨u17,u73,u4513,[f41]⟩,
⟨u17,u73,u4561,[f761]⟩,
⟨u17,u73,u4649,[f7991825546960209]⟩,
⟨u17,u73,u4657,[]⟩,
⟨u17,u73,u4673,[]⟩,
⟨u17,u73,u4721,[]⟩,
⟨u17,u73,u4729,[]⟩,
⟨u17,u73,u4793,[]⟩,
⟨u17,u73,u4801,[]⟩,
⟨u17,u73,u4817,[]⟩,
⟨u17,u73,u4889,[]⟩,
⟨u17,u89,u1009,[f2,f73,f113,f5441,f6857,f66713,f21547790995503337,f354383870355173929,f662692006453093049]⟩,
⟨u17,u89,u1033,[f2,f337,f433,f191833]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t1c3 : t1c3.all Tiny.test=true := by decide +kernel
def t1c4 : List Tiny := [⟨u17,u89,u1049,[f2,f569,f2633,f730033,f4723777,f562684562558650657]⟩,
⟨u17,u89,u1097,[f73,f137,f457,f6481,f72353,f235177,f6676793]⟩,
⟨u17,u89,u1129,[f2,f521,f5449,f962161]⟩,
⟨u17,u89,u1153,[f2,f97,f3313,f31481,f8362316408882809,f15161934412959913]⟩,
⟨u17,u89,u1193,[f2,f41,f1129,f9833,f2355433]⟩,
⟨u17,u89,u1201,[f2,f73,f137,f4721]⟩,
⟨u17,u89,u1217,[f281,f641,f14249,f2352602353278377,f158689608050075881,f274128201676255321]⟩,
⟨u17,u89,u1249,[f2,f1153,f582809,f1960201]⟩,
⟨u17,u89,u1289,[f2,f193,f457,f79201,f150607651002997009]⟩,
⟨u17,u89,u1297,[f41,f137]⟩,
⟨u17,u89,u1321,[f2,f601,f881]⟩,
⟨u17,u89,u1361,[f2,f257,f5569]⟩,
⟨u17,u89,u1409,[f449,f66601]⟩,
⟨u17,u89,u1433,[f2,f41]⟩,
⟨u17,u89,u1481,[f41,f1640640565970353,f2997242914704161]⟩,
⟨u17,u89,u1489,[f97]⟩,
⟨u17,u89,u1553,[f2,f1481]⟩,
⟨u17,u89,u1601,[]⟩,
⟨u17,u89,u1609,[f114534331629548417]⟩,
⟨u17,u89,u1657,[]⟩,
⟨u17,u89,u1697,[f2,f2441]⟩,
⟨u17,u89,u1721,[f2,f169371540347165633]⟩,
⟨u17,u89,u1753,[f189169]⟩,
⟨u17,u89,u1777,[f1571761]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t1c4 : t1c4.all Tiny.test=true := by decide +kernel
def t1c5 : List Tiny := [⟨u17,u89,u1801,[f2]⟩,
⟨u17,u89,u1873,[f97]⟩,
⟨u17,u89,u1889,[f73,f113]⟩,
⟨u17,u89,u1913,[f41]⟩,
⟨u17,u89,u1993,[f2,f41]⟩,
⟨u17,u89,u2017,[f113,f5803945940957737]⟩,
⟨u17,u89,u2081,[f2,f137]⟩,
⟨u17,u89,u2089,[]⟩,
⟨u17,u89,u2113,[f8056879777328153]⟩,
⟨u17,u89,u2129,[]⟩,
⟨u17,u89,u2137,[f52553]⟩,
⟨u17,u89,u2153,[]⟩,
⟨u17,u89,u2161,[]⟩,
⟨u17,u89,u2273,[]⟩,
⟨u17,u89,u2281,[f113,f137]⟩,
⟨u17,u89,u2297,[f2]⟩,
⟨u17,u89,u2377,[f2046881,f13814433054824497]⟩,
⟨u17,u89,u2393,[]⟩,
⟨u17,u89,u2417,[]⟩,
⟨u17,u89,u2441,[]⟩,
⟨u17,u89,u2473,[]⟩,
⟨u17,u89,u2521,[]⟩,
⟨u17,u89,u2593,[f41,f257]⟩,
⟨u17,u89,u2609,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t1c5 : t1c5.all Tiny.test=true := by decide +kernel
def vals1 := ((t1c0.map Tiny.value++(t1c1.map Tiny.value++t1c2.map Tiny.value))++(t1c3.map Tiny.value++(t1c4.map Tiny.value++t1c5.map Tiny.value)))
theorem all1 : ∀ d∈vals1,ExcludesDivisor d := (append_table (append_table (tabulated ok_t1c0) (append_table (tabulated ok_t1c1) (tabulated ok_t1c2))) (append_table (tabulated ok_t1c3) (append_table (tabulated ok_t1c4) (tabulated ok_t1c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t2c0 : List Tiny := [⟨u17,u89,u2617,[f2]⟩,
⟨u17,u89,u2633,[]⟩,
⟨u17,u89,u2657,[f14057]⟩,
⟨u17,u89,u2689,[]⟩,
⟨u17,u89,u2713,[]⟩,
⟨u17,u89,u2729,[]⟩,
⟨u17,u89,u2753,[f41177]⟩,
⟨u17,u89,u2777,[]⟩,
⟨u17,u89,u2801,[]⟩,
⟨u17,u89,u2833,[f2804617]⟩,
⟨u17,u89,u2857,[f2535658305112481]⟩,
⟨u17,u89,u2897,[]⟩,
⟨u17,u89,u2953,[]⟩,
⟨u17,u89,u2969,[f409,f601]⟩,
⟨u17,u89,u3001,[f257]⟩,
⟨u17,u89,u3041,[]⟩,
⟨u17,u89,u3049,[]⟩,
⟨u17,u89,u3089,[]⟩,
⟨u17,u89,u3121,[f288241]⟩,
⟨u17,u89,u3137,[f17980689702354121]⟩,
⟨u17,u89,u3169,[]⟩,
⟨u17,u89,u3209,[]⟩,
⟨u17,u89,u3217,[f313]⟩,
⟨u17,u89,u3257,[f935476873224977]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t2c0 : t2c0.all Tiny.test=true := by decide +kernel
def t2c1 : List Tiny := [⟨u17,u89,u3313,[]⟩,
⟨u17,u89,u3329,[]⟩,
⟨u17,u89,u3361,[f601]⟩,
⟨u17,u89,u3433,[]⟩,
⟨u17,u89,u3449,[f2]⟩,
⟨u17,u89,u3457,[]⟩,
⟨u17,u89,u3529,[]⟩,
⟨u17,u89,u3593,[]⟩,
⟨u17,u89,u3617,[f2,f7297]⟩,
⟨u17,u89,u3673,[]⟩,
⟨u17,u89,u3697,[]⟩,
⟨u17,u89,u3761,[f5065589289044761]⟩,
⟨u17,u89,u3769,[]⟩,
⟨u17,u89,u3793,[]⟩,
⟨u17,u89,u3833,[]⟩,
⟨u17,u89,u3881,[]⟩,
⟨u17,u89,u3889,[]⟩,
⟨u17,u89,u3929,[]⟩,
⟨u17,u89,u4001,[]⟩,
⟨u17,u89,u4049,[f2]⟩,
⟨u17,u89,u4057,[]⟩,
⟨u17,u89,u4073,[]⟩,
⟨u17,u89,u4129,[f2]⟩,
⟨u17,u89,u4153,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t2c1 : t2c1.all Tiny.test=true := by decide +kernel
def t2c2 : List Tiny := [⟨u17,u89,u4177,[]⟩,
⟨u17,u89,u4201,[]⟩,
⟨u17,u89,u4217,[f3036746181106321]⟩,
⟨u17,u89,u4241,[]⟩,
⟨u17,u89,u4273,[]⟩,
⟨u17,u89,u4289,[]⟩,
⟨u17,u89,u4297,[]⟩,
⟨u17,u89,u4337,[]⟩,
⟨u17,u89,u4409,[]⟩,
⟨u17,u89,u4441,[]⟩,
⟨u17,u89,u4457,[]⟩,
⟨u17,u97,u929,[f2,f41,f137,f10889,f3295441,f15351719827951921]⟩,
⟨u17,u97,u937,[f2,f41,f73,f569,f1029001,f205802429479789673,f668860095713583113]⟩,
⟨u17,u97,u953,[f2,f73,f89,f522122713723187897]⟩,
⟨u17,u97,u977,[f2,f41,f257,f3617,f6473,f92554850035850641]⟩,
⟨u17,u97,u1009,[f41,f233,f281,f401,f617,f24337,f1750938169022753,f236204033092177457,f665645648328535057]⟩,
⟨u17,u97,u1033,[f2,f41,f89,f113,f233,f353,f4729]⟩,
⟨u17,u97,u1049,[f2,f257]⟩,
⟨u17,u97,u1097,[f2,f41,f281,f26833,f245521,f97098473,f137563941943308553]⟩,
⟨u17,u97,u1129,[f2]⟩,
⟨u17,u97,u1153,[f2]⟩,
⟨u17,u97,u1193,[f2,f56897]⟩,
⟨u17,u97,u1201,[f41,f5081,f1705369,f56799691843781489]⟩,
⟨u17,u97,u1217,[f2,f133481,f64965299670267281,f249975009530906801]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t2c2 : t2c2.all Tiny.test=true := by decide +kernel
def t2c3 : List Tiny := [⟨u17,u97,u1249,[f2,f6808969]⟩,
⟨u17,u97,u1289,[f2,f41,f2593]⟩,
⟨u17,u97,u1297,[f2,f137,f61473711025626161]⟩,
⟨u17,u97,u1321,[f137,f1049,f1409,f1489,f4241]⟩,
⟨u17,u97,u1361,[f2,f137,f4153]⟩,
⟨u17,u97,u1409,[f2,f41]⟩,
⟨u17,u97,u1433,[f2,f1249,f6257,f70868321]⟩,
⟨u17,u97,u1481,[f2]⟩,
⟨u17,u97,u1489,[f2,f89]⟩,
⟨u17,u97,u1553,[f2]⟩,
⟨u17,u97,u1601,[f23870258480797793]⟩,
⟨u17,u97,u1609,[f2,f241]⟩,
⟨u17,u97,u1657,[f2,f1481,f3077523708970793]⟩,
⟨u17,u97,u1697,[f2,f84913]⟩,
⟨u17,u97,u1721,[f2]⟩,
⟨u17,u97,u1753,[f2]⟩,
⟨u17,u97,u1777,[f73,f1481]⟩,
⟨u17,u97,u1801,[]⟩,
⟨u17,u97,u1873,[f2]⟩,
⟨u17,u97,u1889,[f11161]⟩,
⟨u17,u97,u1913,[f2,f449]⟩,
⟨u17,u97,u1993,[]⟩,
⟨u17,u97,u2017,[f89]⟩,
⟨u17,u97,u2081,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t2c3 : t2c3.all Tiny.test=true := by decide +kernel
def t2c4 : List Tiny := [⟨u17,u97,u2089,[]⟩,
⟨u17,u97,u2113,[f41,f113]⟩,
⟨u17,u97,u2129,[]⟩,
⟨u17,u97,u2137,[f409,f3108818277801721]⟩,
⟨u17,u97,u2153,[f7700257]⟩,
⟨u17,u97,u2161,[]⟩,
⟨u17,u97,u2273,[f2161]⟩,
⟨u17,u97,u2281,[f89]⟩,
⟨u17,u97,u2297,[f113]⟩,
⟨u17,u97,u2377,[]⟩,
⟨u17,u97,u2393,[]⟩,
⟨u17,u97,u2417,[f2]⟩,
⟨u17,u97,u2441,[]⟩,
⟨u17,u97,u2473,[]⟩,
⟨u17,u97,u2521,[]⟩,
⟨u17,u97,u2593,[]⟩,
⟨u17,u97,u2609,[]⟩,
⟨u17,u97,u2617,[f11393]⟩,
⟨u17,u97,u2633,[f18789443327158169]⟩,
⟨u17,u97,u2657,[]⟩,
⟨u17,u97,u2689,[f41]⟩,
⟨u17,u97,u2713,[]⟩,
⟨u17,u97,u2729,[]⟩,
⟨u17,u97,u2753,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t2c4 : t2c4.all Tiny.test=true := by decide +kernel
def t2c5 : List Tiny := [⟨u17,u97,u2777,[]⟩,
⟨u17,u97,u2801,[]⟩,
⟨u17,u97,u2833,[f929]⟩,
⟨u17,u97,u2857,[f2]⟩,
⟨u17,u97,u2897,[f24019813839920113]⟩,
⟨u17,u97,u2953,[]⟩,
⟨u17,u97,u2969,[f2,f137]⟩,
⟨u17,u97,u3001,[]⟩,
⟨u17,u97,u3041,[]⟩,
⟨u17,u97,u3049,[]⟩,
⟨u17,u97,u3089,[]⟩,
⟨u17,u97,u3121,[]⟩,
⟨u17,u97,u3137,[]⟩,
⟨u17,u97,u3169,[]⟩,
⟨u17,u97,u3209,[]⟩,
⟨u17,u97,u3217,[f41]⟩,
⟨u17,u97,u3257,[]⟩,
⟨u17,u97,u3313,[]⟩,
⟨u17,u97,u3329,[]⟩,
⟨u17,u97,u3361,[]⟩,
⟨u17,u97,u3433,[]⟩,
⟨u17,u97,u3449,[]⟩,
⟨u17,u97,u3457,[]⟩,
⟨u17,u97,u3529,[f8273]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t2c5 : t2c5.all Tiny.test=true := by decide +kernel
def vals2 := ((t2c0.map Tiny.value++(t2c1.map Tiny.value++t2c2.map Tiny.value))++(t2c3.map Tiny.value++(t2c4.map Tiny.value++t2c5.map Tiny.value)))
theorem all2 : ∀ d∈vals2,ExcludesDivisor d := (append_table (append_table (tabulated ok_t2c0) (append_table (tabulated ok_t2c1) (tabulated ok_t2c2))) (append_table (tabulated ok_t2c3) (append_table (tabulated ok_t2c4) (tabulated ok_t2c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t3c0 : List Tiny := [⟨u17,u97,u3593,[]⟩,
⟨u17,u97,u3617,[]⟩,
⟨u17,u97,u3673,[f2]⟩,
⟨u17,u97,u3697,[]⟩,
⟨u17,u97,u3761,[]⟩,
⟨u17,u97,u3769,[f2]⟩,
⟨u17,u97,u3793,[]⟩,
⟨u17,u97,u3833,[]⟩,
⟨u17,u97,u3881,[]⟩,
⟨u17,u97,u3889,[]⟩,
⟨u17,u97,u3929,[f2]⟩,
⟨u17,u97,u4001,[]⟩,
⟨u17,u97,u4049,[]⟩,
⟨u17,u97,u4057,[]⟩,
⟨u17,u97,u4073,[f41]⟩,
⟨u17,u97,u4129,[]⟩,
⟨u17,u97,u4153,[]⟩,
⟨u17,u97,u4177,[]⟩,
⟨u17,u97,u4201,[]⟩,
⟨u17,u97,u4217,[]⟩,
⟨u17,u97,u4241,[]⟩,
⟨u17,u113,u809,[f2,f41,f89,f433,f977,f1129]⟩,
⟨u17,u113,u857,[f2,f137,f26777,f544007731536889,f354801172859533289]⟩,
⟨u17,u113,u881,[f73,f433,f68209,f19362313]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t3c0 : t3c0.all Tiny.test=true := by decide +kernel
def t3c1 : List Tiny := [⟨u17,u113,u929,[f521201,f1323073,f5210753]⟩,
⟨u17,u113,u937,[f73,f137,f95292969508492057,f348690344814176297]⟩,
⟨u17,u113,u953,[f2,f41,f73,f2801,f13486381701299753]⟩,
⟨u17,u113,u977,[f2,f41,f89,f1325271942137009]⟩,
⟨u17,u113,u1009,[f41,f89,f97,f63362633]⟩,
⟨u17,u113,u1033,[f2,f4729913,f23986903781760233]⟩,
⟨u17,u113,u1049,[f2,f97,f409,f641,f10263279376169]⟩,
⟨u17,u113,u1097,[f2,f137,f196657,f14315613047661577]⟩,
⟨u17,u113,u1129,[f2,f179713786109784809,f201405228686853913]⟩,
⟨u17,u113,u1153,[f41,f321329]⟩,
⟨u17,u113,u1193,[f89,f3257,f2441882278860281]⟩,
⟨u17,u113,u1201,[f2,f89]⟩,
⟨u17,u113,u1217,[f2,f257]⟩,
⟨u17,u113,u1249,[f2,f233,f409]⟩,
⟨u17,u113,u1289,[]⟩,
⟨u17,u113,u1297,[f2,f9689]⟩,
⟨u17,u113,u1321,[f170104179280219897]⟩,
⟨u17,u113,u1361,[f12401]⟩,
⟨u17,u113,u1409,[f8929]⟩,
⟨u17,u113,u1433,[]⟩,
⟨u17,u113,u1481,[f97]⟩,
⟨u17,u113,u1489,[f41]⟩,
⟨u17,u113,u1553,[f89]⟩,
⟨u17,u113,u1601,[f94953792923327057]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t3c1 : t3c1.all Tiny.test=true := by decide +kernel
def t3c2 : List Tiny := [⟨u17,u113,u1609,[f1601]⟩,
⟨u17,u113,u1657,[]⟩,
⟨u17,u113,u1697,[]⟩,
⟨u17,u113,u1721,[f2,f241]⟩,
⟨u17,u113,u1753,[f2]⟩,
⟨u17,u113,u1777,[f137,f37065933826151569]⟩,
⟨u17,u113,u1801,[]⟩,
⟨u17,u113,u1873,[f89]⟩,
⟨u17,u113,u1889,[f12889]⟩,
⟨u17,u113,u1913,[]⟩,
⟨u17,u113,u1993,[]⟩,
⟨u17,u113,u2017,[f97,f9600817]⟩,
⟨u17,u113,u2081,[f160713410045057]⟩,
⟨u17,u113,u2089,[]⟩,
⟨u17,u113,u2113,[]⟩,
⟨u17,u113,u2129,[]⟩,
⟨u17,u113,u2137,[]⟩,
⟨u17,u113,u2153,[]⟩,
⟨u17,u113,u2161,[]⟩,
⟨u17,u113,u2273,[]⟩,
⟨u17,u113,u2281,[]⟩,
⟨u17,u113,u2297,[]⟩,
⟨u17,u113,u2377,[]⟩,
⟨u17,u113,u2393,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t3c2 : t3c2.all Tiny.test=true := by decide +kernel
def t3c3 : List Tiny := [⟨u17,u113,u2417,[]⟩,
⟨u17,u113,u2441,[]⟩,
⟨u17,u113,u2473,[]⟩,
⟨u17,u113,u2521,[f2017]⟩,
⟨u17,u113,u2593,[f10715617861803601,f12564676812535681]⟩,
⟨u17,u113,u2609,[]⟩,
⟨u17,u113,u2617,[]⟩,
⟨u17,u113,u2633,[]⟩,
⟨u17,u113,u2657,[f38818433]⟩,
⟨u17,u113,u2689,[]⟩,
⟨u17,u113,u2713,[]⟩,
⟨u17,u113,u2729,[]⟩,
⟨u17,u113,u2753,[]⟩,
⟨u17,u113,u2777,[]⟩,
⟨u17,u113,u2801,[f89]⟩,
⟨u17,u113,u2833,[f1049]⟩,
⟨u17,u113,u2857,[]⟩,
⟨u17,u113,u2897,[]⟩,
⟨u17,u113,u2953,[f41]⟩,
⟨u17,u113,u2969,[]⟩,
⟨u17,u113,u3001,[]⟩,
⟨u17,u113,u3041,[]⟩,
⟨u17,u113,u3049,[]⟩,
⟨u17,u113,u3089,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t3c3 : t3c3.all Tiny.test=true := by decide +kernel
def t3c4 : List Tiny := [⟨u17,u113,u3121,[]⟩,
⟨u17,u113,u3137,[]⟩,
⟨u17,u113,u3169,[]⟩,
⟨u17,u113,u3209,[]⟩,
⟨u17,u113,u3217,[f5559621227326609]⟩,
⟨u17,u113,u3257,[]⟩,
⟨u17,u113,u3313,[]⟩,
⟨u17,u113,u3329,[]⟩,
⟨u17,u113,u3361,[]⟩,
⟨u17,u113,u3433,[]⟩,
⟨u17,u113,u3449,[]⟩,
⟨u17,u113,u3457,[]⟩,
⟨u17,u113,u3529,[]⟩,
⟨u17,u113,u3593,[]⟩,
⟨u17,u113,u3617,[]⟩,
⟨u17,u113,u3673,[]⟩,
⟨u17,u113,u3697,[]⟩,
⟨u17,u113,u3761,[]⟩,
⟨u17,u113,u3769,[]⟩,
⟨u17,u113,u3793,[]⟩,
⟨u17,u113,u3833,[]⟩,
⟨u17,u113,u3881,[]⟩,
⟨u17,u113,u3889,[]⟩,
⟨u17,u113,u3929,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t3c4 : t3c4.all Tiny.test=true := by decide +kernel
def t3c5 : List Tiny := [⟨u17,u137,u673,[f2,f41,f313,f337,f353,f4106513]⟩,
⟨u17,u137,u761,[f2,f5641,f84521]⟩,
⟨u17,u137,u769,[f2,f12401]⟩,
⟨u17,u137,u809,[f2,f41,f1009,f178793,f943153]⟩,
⟨u17,u137,u857,[f2,f41,f593,f29569]⟩,
⟨u17,u137,u881,[f2,f409,f769,f857]⟩,
⟨u17,u137,u929,[f457,f103913,f5119240279771193,f12481556087956457]⟩,
⟨u17,u137,u937,[f2,f1321,f142428110722816433]⟩,
⟨u17,u137,u953,[f2,f41,f769,f3100697]⟩,
⟨u17,u137,u977,[f2]⟩,
⟨u17,u137,u1009,[f2,f206364028647767801]⟩,
⟨u17,u137,u1033,[f2,f193]⟩,
⟨u17,u137,u1049,[f2,f2158577]⟩,
⟨u17,u137,u1097,[]⟩,
⟨u17,u137,u1129,[f41,f193,f953]⟩,
⟨u17,u137,u1153,[]⟩,
⟨u17,u137,u1193,[f2]⟩,
⟨u17,u137,u1201,[f2]⟩,
⟨u17,u137,u1217,[f2]⟩,
⟨u17,u137,u1249,[f53781428094500857]⟩,
⟨u17,u137,u1289,[]⟩,
⟨u17,u137,u1297,[f73,f2473]⟩,
⟨u17,u137,u1321,[f2]⟩,
⟨u17,u137,u1361,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t3c5 : t3c5.all Tiny.test=true := by decide +kernel
def vals3 := ((t3c0.map Tiny.value++(t3c1.map Tiny.value++t3c2.map Tiny.value))++(t3c3.map Tiny.value++(t3c4.map Tiny.value++t3c5.map Tiny.value)))
theorem all3 : ∀ d∈vals3,ExcludesDivisor d := (append_table (append_table (tabulated ok_t3c0) (append_table (tabulated ok_t3c1) (tabulated ok_t3c2))) (append_table (tabulated ok_t3c3) (append_table (tabulated ok_t3c4) (tabulated ok_t3c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t4c0 : List Tiny := [⟨u17,u137,u1409,[f2]⟩,
⟨u17,u137,u1433,[]⟩,
⟨u17,u137,u1481,[f601]⟩,
⟨u17,u137,u1489,[]⟩,
⟨u17,u137,u1553,[]⟩,
⟨u17,u137,u1601,[]⟩,
⟨u17,u137,u1609,[f241]⟩,
⟨u17,u137,u1657,[f601]⟩,
⟨u17,u137,u1697,[f2]⟩,
⟨u17,u137,u1721,[f241]⟩,
⟨u17,u137,u1753,[]⟩,
⟨u17,u137,u1777,[f18913]⟩,
⟨u17,u137,u1801,[]⟩,
⟨u17,u137,u1873,[]⟩,
⟨u17,u137,u1889,[f89]⟩,
⟨u17,u137,u1913,[f2,f41]⟩,
⟨u17,u137,u1993,[]⟩,
⟨u17,u137,u2017,[]⟩,
⟨u17,u137,u2081,[]⟩,
⟨u17,u137,u2089,[]⟩,
⟨u17,u137,u2113,[]⟩,
⟨u17,u137,u2129,[]⟩,
⟨u17,u137,u2137,[f2]⟩,
⟨u17,u137,u2153,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t4c0 : t4c0.all Tiny.test=true := by decide +kernel
def t4c1 : List Tiny := [⟨u17,u137,u2161,[f2]⟩,
⟨u17,u137,u2273,[]⟩,
⟨u17,u137,u2281,[]⟩,
⟨u17,u137,u2297,[]⟩,
⟨u17,u137,u2377,[]⟩,
⟨u17,u137,u2393,[]⟩,
⟨u17,u137,u2417,[]⟩,
⟨u17,u137,u2441,[f2]⟩,
⟨u17,u137,u2473,[]⟩,
⟨u17,u137,u2521,[]⟩,
⟨u17,u137,u2593,[]⟩,
⟨u17,u137,u2609,[]⟩,
⟨u17,u137,u2617,[]⟩,
⟨u17,u137,u2633,[]⟩,
⟨u17,u137,u2657,[]⟩,
⟨u17,u137,u2689,[]⟩,
⟨u17,u137,u2713,[f4241]⟩,
⟨u17,u137,u2729,[f641]⟩,
⟨u17,u137,u2753,[]⟩,
⟨u17,u137,u2777,[]⟩,
⟨u17,u137,u2801,[]⟩,
⟨u17,u137,u2833,[]⟩,
⟨u17,u137,u2857,[]⟩,
⟨u17,u137,u2897,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t4c1 : t4c1.all Tiny.test=true := by decide +kernel
def t4c2 : List Tiny := [⟨u17,u137,u2953,[]⟩,
⟨u17,u137,u2969,[]⟩,
⟨u17,u137,u3001,[]⟩,
⟨u17,u137,u3041,[]⟩,
⟨u17,u137,u3049,[]⟩,
⟨u17,u137,u3089,[]⟩,
⟨u17,u137,u3121,[]⟩,
⟨u17,u137,u3137,[]⟩,
⟨u17,u137,u3169,[f97]⟩,
⟨u17,u137,u3209,[]⟩,
⟨u17,u137,u3217,[]⟩,
⟨u17,u137,u3257,[]⟩,
⟨u17,u137,u3313,[]⟩,
⟨u17,u137,u3329,[]⟩,
⟨u17,u137,u3361,[]⟩,
⟨u17,u137,u3433,[f60654992358529]⟩,
⟨u17,u137,u3449,[]⟩,
⟨u17,u137,u3457,[]⟩,
⟨u17,u137,u3529,[]⟩,
⟨u17,u137,u3593,[]⟩,
⟨u17,u193,u521,[f2,f97,f113,f337,f1553,f37321,f98081]⟩,
⟨u17,u193,u569,[f2,f41,f97,f35153929,f149048885007349193,f265054318165256729]⟩,
⟨u17,u193,u577,[f73,f89714882020245329,f340081239799302049]⟩,
⟨u17,u193,u593,[f2,f41,f4409,f5986313026433]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t4c2 : t4c2.all Tiny.test=true := by decide +kernel
def t4c3 : List Tiny := [⟨u17,u193,u601,[f2,f41,f353,f4177]⟩,
⟨u17,u193,u617,[f2,f1854089,f253354241146821337]⟩,
⟨u17,u193,u641,[f2,f1249,f94777,f533353]⟩,
⟨u17,u193,u673,[f73,f5737,f7447681]⟩,
⟨u17,u193,u761,[f137]⟩,
⟨u17,u193,u769,[f233]⟩,
⟨u17,u193,u809,[f41]⟩,
⟨u17,u193,u857,[f2]⟩,
⟨u17,u193,u881,[f47999201]⟩,
⟨u17,u193,u929,[f113]⟩,
⟨u17,u193,u937,[]⟩,
⟨u17,u193,u953,[f433,f4001]⟩,
⟨u17,u193,u977,[]⟩,
⟨u17,u193,u1009,[]⟩,
⟨u17,u193,u1033,[f8300353]⟩,
⟨u17,u193,u1049,[f2,f68041]⟩,
⟨u17,u193,u1097,[]⟩,
⟨u17,u193,u1129,[]⟩,
⟨u17,u193,u1153,[f2]⟩,
⟨u17,u193,u1193,[]⟩,
⟨u17,u193,u1201,[f2]⟩,
⟨u17,u193,u1217,[]⟩,
⟨u17,u193,u1249,[]⟩,
⟨u17,u193,u1289,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t4c3 : t4c3.all Tiny.test=true := by decide +kernel
def t4c4 : List Tiny := [⟨u17,u193,u1297,[f5207619538529]⟩,
⟨u17,u193,u1321,[]⟩,
⟨u17,u193,u1361,[]⟩,
⟨u17,u193,u1409,[]⟩,
⟨u17,u193,u1433,[]⟩,
⟨u17,u193,u1481,[]⟩,
⟨u17,u193,u1489,[f313]⟩,
⟨u17,u193,u1553,[]⟩,
⟨u17,u193,u1601,[f337]⟩,
⟨u17,u193,u1609,[]⟩,
⟨u17,u193,u1657,[]⟩,
⟨u17,u193,u1697,[]⟩,
⟨u17,u193,u1721,[]⟩,
⟨u17,u193,u1753,[]⟩,
⟨u17,u193,u1777,[f11776169]⟩,
⟨u17,u193,u1801,[]⟩,
⟨u17,u193,u1873,[]⟩,
⟨u17,u193,u1889,[]⟩,
⟨u17,u193,u1913,[f2]⟩,
⟨u17,u193,u1993,[]⟩,
⟨u17,u193,u2017,[]⟩,
⟨u17,u193,u2081,[]⟩,
⟨u17,u193,u2089,[f73]⟩,
⟨u17,u193,u2113,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t4c4 : t4c4.all Tiny.test=true := by decide +kernel
def t4c5 : List Tiny := [⟨u17,u193,u2129,[]⟩,
⟨u17,u193,u2137,[]⟩,
⟨u17,u193,u2153,[]⟩,
⟨u17,u193,u2161,[]⟩,
⟨u17,u193,u2273,[f2]⟩,
⟨u17,u193,u2281,[]⟩,
⟨u17,u193,u2297,[]⟩,
⟨u17,u193,u2377,[]⟩,
⟨u17,u193,u2393,[]⟩,
⟨u17,u193,u2417,[]⟩,
⟨u17,u193,u2441,[]⟩,
⟨u17,u193,u2473,[]⟩,
⟨u17,u193,u2521,[]⟩,
⟨u17,u193,u2593,[]⟩,
⟨u17,u193,u2609,[]⟩,
⟨u17,u193,u2617,[]⟩,
⟨u17,u193,u2633,[]⟩,
⟨u17,u193,u2657,[]⟩,
⟨u17,u193,u2689,[]⟩,
⟨u17,u193,u2713,[]⟩,
⟨u17,u193,u2729,[]⟩,
⟨u17,u193,u2753,[]⟩,
⟨u17,u193,u2777,[]⟩,
⟨u17,u193,u2801,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t4c5 : t4c5.all Tiny.test=true := by decide +kernel
def vals4 := ((t4c0.map Tiny.value++(t4c1.map Tiny.value++t4c2.map Tiny.value))++(t4c3.map Tiny.value++(t4c4.map Tiny.value++t4c5.map Tiny.value)))
theorem all4 : ∀ d∈vals4,ExcludesDivisor d := (append_table (append_table (tabulated ok_t4c0) (append_table (tabulated ok_t4c1) (tabulated ok_t4c2))) (append_table (tabulated ok_t4c3) (append_table (tabulated ok_t4c4) (tabulated ok_t4c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t5c0 : List Tiny := [⟨u17,u193,u2833,[]⟩,
⟨u17,u193,u2857,[]⟩,
⟨u17,u193,u2897,[]⟩,
⟨u17,u193,u2953,[]⟩,
⟨u17,u193,u2969,[]⟩,
⟨u17,u193,u3001,[]⟩,
⟨u17,u233,u401,[f97,f3769,f6673,f29009,f58193,f176650365074497]⟩,
⟨u17,u233,u409,[f193,f569,f12953,f742185497]⟩,
⟨u17,u233,u433,[f2,f137,f1721,f555276471055516601]⟩,
⟨u17,u233,u449,[f2,f137,f337,f1201]⟩,
⟨u17,u233,u457,[f2,f1049,f4790320499533537]⟩,
⟨u17,u233,u521,[f2,f457,f137332913]⟩,
⟨u17,u233,u569,[f2,f3534337,f150731186476087649]⟩,
⟨u17,u233,u577,[f2,f41,f6257]⟩,
⟨u17,u233,u593,[f2,f2113]⟩,
⟨u17,u233,u601,[f2,f1217]⟩,
⟨u17,u233,u617,[]⟩,
⟨u17,u233,u641,[f41,f1049]⟩,
⟨u17,u233,u673,[f16965604272015673]⟩,
⟨u17,u233,u761,[f2,f41]⟩,
⟨u17,u233,u769,[f89]⟩,
⟨u17,u233,u809,[f4993]⟩,
⟨u17,u233,u857,[f2]⟩,
⟨u17,u233,u881,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t5c0 : t5c0.all Tiny.test=true := by decide +kernel
def t5c1 : List Tiny := [⟨u17,u233,u929,[f29079925586950489]⟩,
⟨u17,u233,u937,[f73]⟩,
⟨u17,u233,u953,[f47799281]⟩,
⟨u17,u233,u977,[]⟩,
⟨u17,u233,u1009,[]⟩,
⟨u17,u233,u1033,[]⟩,
⟨u17,u233,u1049,[]⟩,
⟨u17,u233,u1097,[]⟩,
⟨u17,u233,u1129,[]⟩,
⟨u17,u233,u1153,[]⟩,
⟨u17,u233,u1193,[]⟩,
⟨u17,u233,u1201,[]⟩,
⟨u17,u233,u1217,[]⟩,
⟨u17,u233,u1249,[]⟩,
⟨u17,u233,u1289,[f89]⟩,
⟨u17,u233,u1297,[]⟩,
⟨u17,u233,u1321,[]⟩,
⟨u17,u233,u1361,[]⟩,
⟨u17,u233,u1409,[]⟩,
⟨u17,u233,u1433,[f380753]⟩,
⟨u17,u233,u1481,[]⟩,
⟨u17,u233,u1489,[]⟩,
⟨u17,u233,u1553,[]⟩,
⟨u17,u233,u1601,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t5c1 : t5c1.all Tiny.test=true := by decide +kernel
def t5c2 : List Tiny := [⟨u17,u233,u1609,[]⟩,
⟨u17,u233,u1657,[]⟩,
⟨u17,u233,u1697,[f41]⟩,
⟨u17,u233,u1721,[]⟩,
⟨u17,u233,u1753,[]⟩,
⟨u17,u233,u1777,[]⟩,
⟨u17,u233,u1801,[]⟩,
⟨u17,u233,u1873,[]⟩,
⟨u17,u233,u1889,[]⟩,
⟨u17,u233,u1913,[]⟩,
⟨u17,u233,u1993,[]⟩,
⟨u17,u233,u2017,[]⟩,
⟨u17,u233,u2081,[]⟩,
⟨u17,u233,u2089,[]⟩,
⟨u17,u233,u2113,[]⟩,
⟨u17,u233,u2129,[]⟩,
⟨u17,u233,u2137,[]⟩,
⟨u17,u233,u2153,[]⟩,
⟨u17,u233,u2161,[]⟩,
⟨u17,u233,u2273,[]⟩,
⟨u17,u233,u2281,[]⟩,
⟨u17,u233,u2297,[]⟩,
⟨u17,u233,u2377,[]⟩,
⟨u17,u233,u2393,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t5c2 : t5c2.all Tiny.test=true := by decide +kernel
def t5c3 : List Tiny := [⟨u17,u233,u2417,[f97]⟩,
⟨u17,u233,u2441,[f734740734985681]⟩,
⟨u17,u233,u2473,[]⟩,
⟨u17,u233,u2521,[]⟩,
⟨u17,u233,u2593,[]⟩,
⟨u17,u233,u2609,[]⟩,
⟨u17,u233,u2617,[f41]⟩,
⟨u17,u233,u2633,[]⟩,
⟨u17,u233,u2657,[]⟩,
⟨u17,u233,u2689,[]⟩,
⟨u17,u233,u2713,[]⟩,
⟨u17,u233,u2729,[]⟩,
⟨u17,u233,u2753,[]⟩,
⟨u17,u241,u401,[f2,f41,f457,f558123155489]⟩,
⟨u17,u241,u409,[f2,f113,f337,f1729369]⟩,
⟨u17,u241,u433,[f2,f1889,f12359953,f265279819156327457]⟩,
⟨u17,u241,u449,[f2,f41,f89,f97,f14657,f20089,f413090001292035521]⟩,
⟨u17,u241,u457,[f2,f1889,f552809,f12432843032025049]⟩,
⟨u17,u241,u521,[f809,f25841,f232217]⟩,
⟨u17,u241,u569,[f113,f281,f313,f186177376787433833]⟩,
⟨u17,u241,u577,[f2,f41,f193,f3529]⟩,
⟨u17,u241,u593,[]⟩,
⟨u17,u241,u601,[]⟩,
⟨u17,u241,u617,[f89]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t5c3 : t5c3.all Tiny.test=true := by decide +kernel
def t5c4 : List Tiny := [⟨u17,u241,u641,[f2,f97,f449]⟩,
⟨u17,u241,u673,[f9131535105120577]⟩,
⟨u17,u241,u761,[f2617]⟩,
⟨u17,u241,u769,[]⟩,
⟨u17,u241,u809,[f1889,f162553]⟩,
⟨u17,u241,u857,[f313]⟩,
⟨u17,u241,u881,[]⟩,
⟨u17,u241,u929,[]⟩,
⟨u17,u241,u937,[]⟩,
⟨u17,u241,u953,[f41]⟩,
⟨u17,u241,u977,[]⟩,
⟨u17,u241,u1009,[]⟩,
⟨u17,u241,u1033,[f11057]⟩,
⟨u17,u241,u1049,[f34337]⟩,
⟨u17,u241,u1097,[f2]⟩,
⟨u17,u241,u1129,[]⟩,
⟨u17,u241,u1153,[]⟩,
⟨u17,u241,u1193,[f73]⟩,
⟨u17,u241,u1201,[]⟩,
⟨u17,u241,u1217,[f25547198649697]⟩,
⟨u17,u241,u1249,[]⟩,
⟨u17,u241,u1289,[]⟩,
⟨u17,u241,u1297,[f2,f15970785068113]⟩,
⟨u17,u241,u1321,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t5c4 : t5c4.all Tiny.test=true := by decide +kernel
def t5c5 : List Tiny := [⟨u17,u241,u1361,[]⟩,
⟨u17,u241,u1409,[]⟩,
⟨u17,u241,u1433,[]⟩,
⟨u17,u241,u1481,[]⟩,
⟨u17,u241,u1489,[]⟩,
⟨u17,u241,u1553,[]⟩,
⟨u17,u241,u1601,[f10645156265089]⟩,
⟨u17,u241,u1609,[]⟩,
⟨u17,u241,u1657,[]⟩,
⟨u17,u241,u1697,[]⟩,
⟨u17,u241,u1721,[]⟩,
⟨u17,u241,u1753,[]⟩,
⟨u17,u241,u1777,[]⟩,
⟨u17,u241,u1801,[]⟩,
⟨u17,u241,u1873,[]⟩,
⟨u17,u241,u1889,[]⟩,
⟨u17,u241,u1913,[]⟩,
⟨u17,u241,u1993,[]⟩,
⟨u17,u241,u2017,[]⟩,
⟨u17,u241,u2081,[]⟩,
⟨u17,u241,u2089,[]⟩,
⟨u17,u241,u2113,[]⟩,
⟨u17,u241,u2129,[]⟩,
⟨u17,u241,u2137,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t5c5 : t5c5.all Tiny.test=true := by decide +kernel
def vals5 := ((t5c0.map Tiny.value++(t5c1.map Tiny.value++t5c2.map Tiny.value))++(t5c3.map Tiny.value++(t5c4.map Tiny.value++t5c5.map Tiny.value)))
theorem all5 : ∀ d∈vals5,ExcludesDivisor d := (append_table (append_table (tabulated ok_t5c0) (append_table (tabulated ok_t5c1) (tabulated ok_t5c2))) (append_table (tabulated ok_t5c3) (append_table (tabulated ok_t5c4) (tabulated ok_t5c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t6c0 : List Tiny := [⟨u17,u241,u2153,[]⟩,
⟨u17,u241,u2161,[]⟩,
⟨u17,u241,u2273,[]⟩,
⟨u17,u241,u2281,[]⟩,
⟨u17,u241,u2297,[]⟩,
⟨u17,u241,u2377,[]⟩,
⟨u17,u241,u2393,[]⟩,
⟨u17,u241,u2417,[]⟩,
⟨u17,u241,u2441,[]⟩,
⟨u17,u241,u2473,[]⟩,
⟨u17,u241,u2521,[]⟩,
⟨u17,u241,u2593,[]⟩,
⟨u17,u241,u2609,[]⟩,
⟨u17,u241,u2617,[]⟩,
⟨u17,u241,u2633,[f75689]⟩,
⟨u17,u241,u2657,[]⟩,
⟨u17,u241,u2689,[]⟩,
⟨u17,u257,u353,[f2,f41,f569,f385657,f229276241,f768992908641652417]⟩,
⟨u17,u257,u401,[f2,f73,f526441,f555062641319176993]⟩,
⟨u17,u257,u409,[f2,f41,f89,f97,f113,f1601,f19273]⟩,
⟨u17,u257,u433,[f2,f89,f1033,f4545658574063809,f28955810036563489,f215635575118390529]⟩,
⟨u17,u257,u449,[f2,f137,f1249,f16458401,f173326482295441]⟩,
⟨u17,u257,u457,[f2,f41,f409,f14657]⟩,
⟨u17,u257,u521,[f2,f137,f977,f260011364045045593]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t6c0 : t6c0.all Tiny.test=true := by decide +kernel
def t6c1 : List Tiny := [⟨u17,u257,u569,[f2]⟩,
⟨u17,u257,u577,[f281]⟩,
⟨u17,u257,u593,[f2,f14753]⟩,
⟨u17,u257,u601,[f2,f11419441139417]⟩,
⟨u17,u257,u617,[f1097,f10613045971542601,f97829446921237673]⟩,
⟨u17,u257,u641,[]⟩,
⟨u17,u257,u673,[f2,f6257]⟩,
⟨u17,u257,u761,[f113]⟩,
⟨u17,u257,u769,[]⟩,
⟨u17,u257,u809,[f2,f281]⟩,
⟨u17,u257,u857,[]⟩,
⟨u17,u257,u881,[]⟩,
⟨u17,u257,u929,[f4938209]⟩,
⟨u17,u257,u937,[]⟩,
⟨u17,u257,u953,[]⟩,
⟨u17,u257,u977,[]⟩,
⟨u17,u257,u1009,[]⟩,
⟨u17,u257,u1033,[f2]⟩,
⟨u17,u257,u1049,[]⟩,
⟨u17,u257,u1097,[]⟩,
⟨u17,u257,u1129,[]⟩,
⟨u17,u257,u1153,[]⟩,
⟨u17,u257,u1193,[]⟩,
⟨u17,u257,u1201,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t6c1 : t6c1.all Tiny.test=true := by decide +kernel
def t6c2 : List Tiny := [⟨u17,u257,u1217,[]⟩,
⟨u17,u257,u1249,[]⟩,
⟨u17,u257,u1289,[f2]⟩,
⟨u17,u257,u1297,[]⟩,
⟨u17,u257,u1321,[]⟩,
⟨u17,u257,u1361,[]⟩,
⟨u17,u257,u1409,[f2]⟩,
⟨u17,u257,u1433,[]⟩,
⟨u17,u257,u1481,[]⟩,
⟨u17,u257,u1489,[]⟩,
⟨u17,u257,u1553,[]⟩,
⟨u17,u257,u1601,[]⟩,
⟨u17,u257,u1609,[]⟩,
⟨u17,u257,u1657,[]⟩,
⟨u17,u257,u1697,[]⟩,
⟨u17,u257,u1721,[]⟩,
⟨u17,u257,u1753,[]⟩,
⟨u17,u257,u1777,[]⟩,
⟨u17,u257,u1801,[]⟩,
⟨u17,u257,u1873,[]⟩,
⟨u17,u257,u1889,[]⟩,
⟨u17,u257,u1913,[]⟩,
⟨u17,u257,u1993,[]⟩,
⟨u17,u257,u2017,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t6c2 : t6c2.all Tiny.test=true := by decide +kernel
def t6c3 : List Tiny := [⟨u17,u257,u2081,[]⟩,
⟨u17,u257,u2089,[]⟩,
⟨u17,u257,u2113,[]⟩,
⟨u17,u257,u2129,[]⟩,
⟨u17,u257,u2137,[]⟩,
⟨u17,u257,u2153,[]⟩,
⟨u17,u257,u2161,[]⟩,
⟨u17,u257,u2273,[]⟩,
⟨u17,u257,u2281,[]⟩,
⟨u17,u257,u2297,[]⟩,
⟨u17,u257,u2377,[]⟩,
⟨u17,u257,u2393,[]⟩,
⟨u17,u257,u2417,[]⟩,
⟨u17,u257,u2441,[]⟩,
⟨u17,u257,u2473,[]⟩,
⟨u17,u257,u2521,[]⟩,
⟨u17,u257,u2593,[f281]⟩,
⟨u17,u257,u2609,[f2]⟩,
⟨u17,u257,u2617,[]⟩,
⟨u17,u281,u337,[f2,f41,f89]⟩,
⟨u17,u281,u353,[f2,f41,f313,f1289,f43969,f476043041,f63969531841543817]⟩,
⟨u17,u281,u401,[f2,f235031926980802969]⟩,
⟨u17,u281,u409,[f12541457]⟩,
⟨u17,u281,u433,[f73,f137,f1361,f48865657]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t6c3 : t6c3.all Tiny.test=true := by decide +kernel
def t6c4 : List Tiny := [⟨u17,u281,u449,[f4001]⟩,
⟨u17,u281,u457,[f2,f41,f5737]⟩,
⟨u17,u281,u521,[f73,f89,f1226209]⟩,
⟨u17,u281,u569,[]⟩,
⟨u17,u281,u577,[f2]⟩,
⟨u17,u281,u593,[f2]⟩,
⟨u17,u281,u601,[f89]⟩,
⟨u17,u281,u617,[f2,f89]⟩,
⟨u17,u281,u641,[f2,f1657]⟩,
⟨u17,u281,u673,[]⟩,
⟨u17,u281,u761,[f73]⟩,
⟨u17,u281,u769,[]⟩,
⟨u17,u281,u809,[f2]⟩,
⟨u17,u281,u857,[f257]⟩,
⟨u17,u281,u881,[]⟩,
⟨u17,u281,u929,[]⟩,
⟨u17,u281,u937,[]⟩,
⟨u17,u281,u953,[]⟩,
⟨u17,u281,u977,[]⟩,
⟨u17,u281,u1009,[]⟩,
⟨u17,u281,u1033,[]⟩,
⟨u17,u281,u1049,[f2]⟩,
⟨u17,u281,u1097,[]⟩,
⟨u17,u281,u1129,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t6c4 : t6c4.all Tiny.test=true := by decide +kernel
def t6c5 : List Tiny := [⟨u17,u281,u1153,[f2]⟩,
⟨u17,u281,u1193,[]⟩,
⟨u17,u281,u1201,[]⟩,
⟨u17,u281,u1217,[]⟩,
⟨u17,u281,u1249,[]⟩,
⟨u17,u281,u1289,[]⟩,
⟨u17,u281,u1297,[]⟩,
⟨u17,u281,u1321,[]⟩,
⟨u17,u281,u1361,[]⟩,
⟨u17,u281,u1409,[]⟩,
⟨u17,u281,u1433,[]⟩,
⟨u17,u281,u1481,[]⟩,
⟨u17,u281,u1489,[]⟩,
⟨u17,u281,u1553,[]⟩,
⟨u17,u281,u1601,[]⟩,
⟨u17,u281,u1609,[]⟩,
⟨u17,u281,u1657,[]⟩,
⟨u17,u281,u1697,[]⟩,
⟨u17,u281,u1721,[]⟩,
⟨u17,u281,u1753,[]⟩,
⟨u17,u281,u1777,[]⟩,
⟨u17,u281,u1801,[]⟩,
⟨u17,u281,u1873,[]⟩,
⟨u17,u281,u1889,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t6c5 : t6c5.all Tiny.test=true := by decide +kernel
def vals6 := ((t6c0.map Tiny.value++(t6c1.map Tiny.value++t6c2.map Tiny.value))++(t6c3.map Tiny.value++(t6c4.map Tiny.value++t6c5.map Tiny.value)))
theorem all6 : ∀ d∈vals6,ExcludesDivisor d := (append_table (append_table (tabulated ok_t6c0) (append_table (tabulated ok_t6c1) (tabulated ok_t6c2))) (append_table (tabulated ok_t6c3) (append_table (tabulated ok_t6c4) (tabulated ok_t6c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t7c0 : List Tiny := [⟨u17,u281,u1913,[]⟩,
⟨u17,u281,u1993,[]⟩,
⟨u17,u281,u2017,[]⟩,
⟨u17,u281,u2081,[]⟩,
⟨u17,u281,u2089,[]⟩,
⟨u17,u281,u2113,[]⟩,
⟨u17,u281,u2129,[]⟩,
⟨u17,u281,u2137,[]⟩,
⟨u17,u281,u2153,[]⟩,
⟨u17,u281,u2161,[]⟩,
⟨u17,u281,u2273,[]⟩,
⟨u17,u281,u2281,[]⟩,
⟨u17,u281,u2297,[]⟩,
⟨u17,u281,u2377,[]⟩,
⟨u17,u281,u2393,[]⟩,
⟨u17,u281,u2417,[]⟩,
⟨u17,u281,u2441,[]⟩,
⟨u17,u281,u2473,[]⟩,
⟨u17,u313,u337,[f2,f73,f113,f223440266123060009]⟩,
⟨u17,u313,u353,[f2,f601,f169249]⟩,
⟨u17,u313,u401,[f2]⟩,
⟨u17,u313,u409,[f2]⟩,
⟨u17,u313,u433,[f2,f12457]⟩,
⟨u17,u313,u449,[f2,f641,f15069137]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t7c0 : t7c0.all Tiny.test=true := by decide +kernel
def t7c1 : List Tiny := [⟨u17,u313,u457,[]⟩,
⟨u17,u313,u521,[f81249327186511937]⟩,
⟨u17,u313,u569,[]⟩,
⟨u17,u313,u577,[f2]⟩,
⟨u17,u313,u593,[]⟩,
⟨u17,u313,u601,[]⟩,
⟨u17,u313,u617,[]⟩,
⟨u17,u313,u641,[f2,f97369]⟩,
⟨u17,u313,u673,[]⟩,
⟨u17,u313,u761,[]⟩,
⟨u17,u313,u769,[]⟩,
⟨u17,u313,u809,[]⟩,
⟨u17,u313,u857,[]⟩,
⟨u17,u313,u881,[f2]⟩,
⟨u17,u313,u929,[]⟩,
⟨u17,u313,u937,[]⟩,
⟨u17,u313,u953,[]⟩,
⟨u17,u313,u977,[]⟩,
⟨u17,u313,u1009,[]⟩,
⟨u17,u313,u1033,[]⟩,
⟨u17,u313,u1049,[]⟩,
⟨u17,u313,u1097,[]⟩,
⟨u17,u313,u1129,[]⟩,
⟨u17,u313,u1153,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t7c1 : t7c1.all Tiny.test=true := by decide +kernel
def t7c2 : List Tiny := [⟨u17,u313,u1193,[]⟩,
⟨u17,u313,u1201,[]⟩,
⟨u17,u313,u1217,[]⟩,
⟨u17,u313,u1249,[]⟩,
⟨u17,u313,u1289,[]⟩,
⟨u17,u313,u1297,[f2]⟩,
⟨u17,u313,u1321,[]⟩,
⟨u17,u313,u1361,[]⟩,
⟨u17,u313,u1409,[]⟩,
⟨u17,u313,u1433,[]⟩,
⟨u17,u313,u1481,[]⟩,
⟨u17,u313,u1489,[]⟩,
⟨u17,u313,u1553,[]⟩,
⟨u17,u313,u1601,[]⟩,
⟨u17,u313,u1609,[]⟩,
⟨u17,u313,u1657,[]⟩,
⟨u17,u313,u1697,[]⟩,
⟨u17,u313,u1721,[]⟩,
⟨u17,u313,u1753,[]⟩,
⟨u17,u313,u1777,[]⟩,
⟨u17,u313,u1801,[]⟩,
⟨u17,u313,u1873,[]⟩,
⟨u17,u313,u1889,[]⟩,
⟨u17,u313,u1913,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t7c2 : t7c2.all Tiny.test=true := by decide +kernel
def t7c3 : List Tiny := [⟨u17,u313,u1993,[]⟩,
⟨u17,u313,u2017,[]⟩,
⟨u17,u313,u2081,[]⟩,
⟨u17,u313,u2089,[]⟩,
⟨u17,u313,u2113,[]⟩,
⟨u17,u313,u2129,[]⟩,
⟨u17,u313,u2137,[]⟩,
⟨u17,u313,u2153,[]⟩,
⟨u17,u313,u2161,[]⟩,
⟨u17,u313,u2273,[f2]⟩,
⟨u17,u313,u2281,[]⟩,
⟨u17,u313,u2297,[f3696281]⟩,
⟨u17,u313,u2377,[]⟩,
⟨u17,u337,u353,[f1217,f1889,f162013053884547137]⟩,
⟨u17,u337,u401,[]⟩,
⟨u17,u337,u409,[f2,f2288249]⟩,
⟨u17,u337,u433,[f2,f426073]⟩,
⟨u17,u337,u449,[f2]⟩,
⟨u17,u337,u457,[f2,f41]⟩,
⟨u17,u337,u521,[]⟩,
⟨u17,u337,u569,[]⟩,
⟨u17,u337,u577,[f2017]⟩,
⟨u17,u337,u593,[]⟩,
⟨u17,u337,u601,[f409]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t7c3 : t7c3.all Tiny.test=true := by decide +kernel
def t7c4 : List Tiny := [⟨u17,u337,u617,[]⟩,
⟨u17,u337,u641,[f353]⟩,
⟨u17,u337,u673,[f2,f41]⟩,
⟨u17,u337,u761,[]⟩,
⟨u17,u337,u769,[]⟩,
⟨u17,u337,u809,[]⟩,
⟨u17,u337,u857,[]⟩,
⟨u17,u337,u881,[]⟩,
⟨u17,u337,u929,[f2]⟩,
⟨u17,u337,u937,[]⟩,
⟨u17,u337,u953,[]⟩,
⟨u17,u337,u977,[]⟩,
⟨u17,u337,u1009,[]⟩,
⟨u17,u337,u1033,[]⟩,
⟨u17,u337,u1049,[]⟩,
⟨u17,u337,u1097,[f2]⟩,
⟨u17,u337,u1129,[]⟩,
⟨u17,u337,u1153,[f41]⟩,
⟨u17,u337,u1193,[]⟩,
⟨u17,u337,u1201,[]⟩,
⟨u17,u337,u1217,[f2]⟩,
⟨u17,u337,u1249,[]⟩,
⟨u17,u337,u1289,[f2]⟩,
⟨u17,u337,u1297,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t7c4 : t7c4.all Tiny.test=true := by decide +kernel
def t7c5 : List Tiny := [⟨u17,u337,u1321,[]⟩,
⟨u17,u337,u1361,[]⟩,
⟨u17,u337,u1409,[]⟩,
⟨u17,u337,u1433,[]⟩,
⟨u17,u337,u1481,[]⟩,
⟨u17,u337,u1489,[]⟩,
⟨u17,u337,u1553,[]⟩,
⟨u17,u337,u1601,[]⟩,
⟨u17,u337,u1609,[]⟩,
⟨u17,u337,u1657,[]⟩,
⟨u17,u337,u1697,[]⟩,
⟨u17,u337,u1721,[]⟩,
⟨u17,u337,u1753,[]⟩,
⟨u17,u337,u1777,[]⟩,
⟨u17,u337,u1801,[]⟩,
⟨u17,u337,u1873,[f89]⟩,
⟨u17,u337,u1889,[]⟩,
⟨u17,u337,u1913,[]⟩,
⟨u17,u337,u1993,[]⟩,
⟨u17,u337,u2017,[]⟩,
⟨u17,u337,u2081,[]⟩,
⟨u17,u337,u2089,[]⟩,
⟨u17,u337,u2113,[]⟩,
⟨u17,u337,u2129,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t7c5 : t7c5.all Tiny.test=true := by decide +kernel
def vals7 := ((t7c0.map Tiny.value++(t7c1.map Tiny.value++t7c2.map Tiny.value))++(t7c3.map Tiny.value++(t7c4.map Tiny.value++t7c5.map Tiny.value)))
theorem all7 : ∀ d∈vals7,ExcludesDivisor d := (append_table (append_table (tabulated ok_t7c0) (append_table (tabulated ok_t7c1) (tabulated ok_t7c2))) (append_table (tabulated ok_t7c3) (append_table (tabulated ok_t7c4) (tabulated ok_t7c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t8c0 : List Tiny := [⟨u17,u337,u2137,[]⟩,
⟨u17,u337,u2153,[]⟩,
⟨u17,u337,u2161,[]⟩,
⟨u17,u337,u2273,[]⟩,
⟨u17,u337,u2281,[]⟩,
⟨u17,u353,u401,[f41,f73553]⟩,
⟨u17,u353,u409,[f449]⟩,
⟨u17,u353,u433,[]⟩,
⟨u17,u353,u449,[]⟩,
⟨u17,u353,u457,[f2,f48446678269538009]⟩,
⟨u17,u353,u521,[f409]⟩,
⟨u17,u353,u569,[f89,f11681]⟩,
⟨u17,u353,u577,[]⟩,
⟨u17,u353,u593,[]⟩,
⟨u17,u353,u601,[f281]⟩,
⟨u17,u353,u617,[]⟩,
⟨u17,u353,u641,[]⟩,
⟨u17,u353,u673,[]⟩,
⟨u17,u353,u761,[]⟩,
⟨u17,u353,u769,[]⟩,
⟨u17,u353,u809,[f3329]⟩,
⟨u17,u353,u857,[]⟩,
⟨u17,u353,u881,[]⟩,
⟨u17,u353,u929,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t8c0 : t8c0.all Tiny.test=true := by decide +kernel
def t8c1 : List Tiny := [⟨u17,u353,u937,[]⟩,
⟨u17,u353,u953,[]⟩,
⟨u17,u353,u977,[]⟩,
⟨u17,u353,u1009,[]⟩,
⟨u17,u353,u1033,[]⟩,
⟨u17,u353,u1049,[]⟩,
⟨u17,u353,u1097,[]⟩,
⟨u17,u353,u1129,[]⟩,
⟨u17,u353,u1153,[]⟩,
⟨u17,u353,u1193,[]⟩,
⟨u17,u353,u1201,[f3769]⟩,
⟨u17,u353,u1217,[f1129]⟩,
⟨u17,u353,u1249,[]⟩,
⟨u17,u353,u1289,[f137]⟩,
⟨u17,u353,u1297,[]⟩,
⟨u17,u353,u1321,[]⟩,
⟨u17,u353,u1361,[]⟩,
⟨u17,u353,u1409,[]⟩,
⟨u17,u353,u1433,[]⟩,
⟨u17,u353,u1481,[]⟩,
⟨u17,u353,u1489,[]⟩,
⟨u17,u353,u1553,[]⟩,
⟨u17,u353,u1601,[]⟩,
⟨u17,u353,u1609,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t8c1 : t8c1.all Tiny.test=true := by decide +kernel
def t8c2 : List Tiny := [⟨u17,u353,u1657,[]⟩,
⟨u17,u353,u1697,[]⟩,
⟨u17,u353,u1721,[]⟩,
⟨u17,u353,u1753,[]⟩,
⟨u17,u353,u1777,[]⟩,
⟨u17,u353,u1801,[]⟩,
⟨u17,u353,u1873,[]⟩,
⟨u17,u353,u1889,[]⟩,
⟨u17,u353,u1913,[]⟩,
⟨u17,u353,u1993,[]⟩,
⟨u17,u353,u2017,[]⟩,
⟨u17,u353,u2081,[]⟩,
⟨u17,u353,u2089,[]⟩,
⟨u17,u353,u2113,[]⟩,
⟨u17,u353,u2129,[]⟩,
⟨u17,u353,u2137,[]⟩,
⟨u17,u353,u2153,[]⟩,
⟨u17,u353,u2161,[]⟩,
⟨u17,u401,u409,[f4338569]⟩,
⟨u17,u401,u433,[f2]⟩,
⟨u17,u401,u449,[]⟩,
⟨u17,u401,u457,[f2]⟩,
⟨u17,u401,u521,[f2]⟩,
⟨u17,u401,u569,[f41]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t8c2 : t8c2.all Tiny.test=true := by decide +kernel
def t8c3 : List Tiny := [⟨u17,u401,u577,[]⟩,
⟨u17,u401,u593,[f2]⟩,
⟨u17,u401,u601,[f1168169]⟩,
⟨u17,u401,u617,[f2]⟩,
⟨u17,u401,u641,[]⟩,
⟨u17,u401,u673,[]⟩,
⟨u17,u401,u761,[]⟩,
⟨u17,u401,u769,[f2]⟩,
⟨u17,u401,u809,[]⟩,
⟨u17,u401,u857,[f41,f89]⟩,
⟨u17,u401,u881,[]⟩,
⟨u17,u401,u929,[]⟩,
⟨u17,u401,u937,[]⟩,
⟨u17,u401,u953,[]⟩,
⟨u17,u401,u977,[f8651731697463793]⟩,
⟨u17,u401,u1009,[]⟩,
⟨u17,u401,u1033,[]⟩,
⟨u17,u401,u1049,[]⟩,
⟨u17,u401,u1097,[]⟩,
⟨u17,u401,u1129,[f41]⟩,
⟨u17,u401,u1153,[f2]⟩,
⟨u17,u401,u1193,[]⟩,
⟨u17,u401,u1201,[]⟩,
⟨u17,u401,u1217,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t8c3 : t8c3.all Tiny.test=true := by decide +kernel
def t8c4 : List Tiny := [⟨u17,u401,u1249,[]⟩,
⟨u17,u401,u1289,[]⟩,
⟨u17,u401,u1297,[]⟩,
⟨u17,u401,u1321,[]⟩,
⟨u17,u401,u1361,[f203916748816897]⟩,
⟨u17,u401,u1409,[]⟩,
⟨u17,u401,u1433,[]⟩,
⟨u17,u401,u1481,[]⟩,
⟨u17,u401,u1489,[]⟩,
⟨u17,u401,u1553,[]⟩,
⟨u17,u401,u1601,[]⟩,
⟨u17,u401,u1609,[]⟩,
⟨u17,u401,u1657,[]⟩,
⟨u17,u401,u1697,[]⟩,
⟨u17,u401,u1721,[]⟩,
⟨u17,u401,u1753,[]⟩,
⟨u17,u401,u1777,[]⟩,
⟨u17,u401,u1801,[]⟩,
⟨u17,u401,u1873,[]⟩,
⟨u17,u401,u1889,[]⟩,
⟨u17,u401,u1913,[]⟩,
⟨u17,u401,u1993,[]⟩,
⟨u17,u401,u2017,[]⟩,
⟨u17,u401,u2081,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t8c4 : t8c4.all Tiny.test=true := by decide +kernel
def t8c5 : List Tiny := [⟨u17,u401,u2089,[]⟩,
⟨u17,u409,u433,[]⟩,
⟨u17,u409,u449,[f193]⟩,
⟨u17,u409,u457,[f2]⟩,
⟨u17,u409,u521,[]⟩,
⟨u17,u409,u569,[]⟩,
⟨u17,u409,u577,[f379849]⟩,
⟨u17,u409,u593,[]⟩,
⟨u17,u409,u601,[f41]⟩,
⟨u17,u409,u617,[f41,f113]⟩,
⟨u17,u409,u641,[]⟩,
⟨u17,u409,u673,[]⟩,
⟨u17,u409,u761,[]⟩,
⟨u17,u409,u769,[]⟩,
⟨u17,u409,u809,[f421009]⟩,
⟨u17,u409,u857,[]⟩,
⟨u17,u409,u881,[]⟩,
⟨u17,u409,u929,[]⟩,
⟨u17,u409,u937,[f41]⟩,
⟨u17,u409,u953,[]⟩,
⟨u17,u409,u977,[]⟩,
⟨u17,u409,u1009,[]⟩,
⟨u17,u409,u1033,[]⟩,
⟨u17,u409,u1049,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t8c5 : t8c5.all Tiny.test=true := by decide +kernel
def vals8 := ((t8c0.map Tiny.value++(t8c1.map Tiny.value++t8c2.map Tiny.value))++(t8c3.map Tiny.value++(t8c4.map Tiny.value++t8c5.map Tiny.value)))
theorem all8 : ∀ d∈vals8,ExcludesDivisor d := (append_table (append_table (tabulated ok_t8c0) (append_table (tabulated ok_t8c1) (tabulated ok_t8c2))) (append_table (tabulated ok_t8c3) (append_table (tabulated ok_t8c4) (tabulated ok_t8c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t9c0 : List Tiny := [⟨u17,u409,u1097,[]⟩,
⟨u17,u409,u1129,[f1801]⟩,
⟨u17,u409,u1153,[]⟩,
⟨u17,u409,u1193,[]⟩,
⟨u17,u409,u1201,[]⟩,
⟨u17,u409,u1217,[]⟩,
⟨u17,u409,u1249,[]⟩,
⟨u17,u409,u1289,[]⟩,
⟨u17,u409,u1297,[f953]⟩,
⟨u17,u409,u1321,[]⟩,
⟨u17,u409,u1361,[]⟩,
⟨u17,u409,u1409,[]⟩,
⟨u17,u409,u1433,[]⟩,
⟨u17,u409,u1481,[]⟩,
⟨u17,u409,u1489,[]⟩,
⟨u17,u409,u1553,[]⟩,
⟨u17,u409,u1601,[]⟩,
⟨u17,u409,u1609,[]⟩,
⟨u17,u409,u1657,[]⟩,
⟨u17,u409,u1697,[]⟩,
⟨u17,u409,u1721,[]⟩,
⟨u17,u409,u1753,[]⟩,
⟨u17,u409,u1777,[]⟩,
⟨u17,u409,u1801,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t9c0 : t9c0.all Tiny.test=true := by decide +kernel
def t9c1 : List Tiny := [⟨u17,u409,u1873,[]⟩,
⟨u17,u409,u1889,[]⟩,
⟨u17,u409,u1913,[]⟩,
⟨u17,u409,u1993,[]⟩,
⟨u17,u409,u2017,[]⟩,
⟨u17,u433,u449,[f2]⟩,
⟨u17,u433,u457,[f2]⟩,
⟨u17,u433,u521,[f2,f4989045714899417]⟩,
⟨u17,u433,u569,[]⟩,
⟨u17,u433,u577,[]⟩,
⟨u17,u433,u593,[]⟩,
⟨u17,u433,u601,[]⟩,
⟨u17,u433,u617,[f2]⟩,
⟨u17,u433,u641,[f2]⟩,
⟨u17,u433,u673,[]⟩,
⟨u17,u433,u761,[]⟩,
⟨u17,u433,u769,[]⟩,
⟨u17,u433,u809,[]⟩,
⟨u17,u433,u857,[]⟩,
⟨u17,u433,u881,[]⟩,
⟨u17,u433,u929,[]⟩,
⟨u17,u433,u937,[f151337302104169]⟩,
⟨u17,u433,u953,[]⟩,
⟨u17,u433,u977,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t9c1 : t9c1.all Tiny.test=true := by decide +kernel
def t9c2 : List Tiny := [⟨u17,u433,u1009,[]⟩,
⟨u17,u433,u1033,[]⟩,
⟨u17,u433,u1049,[]⟩,
⟨u17,u433,u1097,[]⟩,
⟨u17,u433,u1129,[]⟩,
⟨u17,u433,u1153,[]⟩,
⟨u17,u433,u1193,[]⟩,
⟨u17,u433,u1201,[]⟩,
⟨u17,u433,u1217,[]⟩,
⟨u17,u433,u1249,[]⟩,
⟨u17,u433,u1289,[]⟩,
⟨u17,u433,u1297,[]⟩,
⟨u17,u433,u1321,[]⟩,
⟨u17,u433,u1361,[]⟩,
⟨u17,u433,u1409,[]⟩,
⟨u17,u433,u1433,[]⟩,
⟨u17,u433,u1481,[]⟩,
⟨u17,u433,u1489,[]⟩,
⟨u17,u433,u1553,[]⟩,
⟨u17,u433,u1601,[]⟩,
⟨u17,u433,u1609,[]⟩,
⟨u17,u433,u1657,[]⟩,
⟨u17,u433,u1697,[]⟩,
⟨u17,u433,u1721,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t9c2 : t9c2.all Tiny.test=true := by decide +kernel
def t9c3 : List Tiny := [⟨u17,u433,u1753,[]⟩,
⟨u17,u433,u1777,[]⟩,
⟨u17,u433,u1801,[]⟩,
⟨u17,u433,u1873,[]⟩,
⟨u17,u433,u1889,[]⟩,
⟨u17,u433,u1913,[]⟩,
⟨u17,u433,u1993,[]⟩,
⟨u17,u433,u2017,[]⟩,
⟨u17,u449,u457,[]⟩,
⟨u17,u449,u521,[f2,f313]⟩,
⟨u17,u449,u569,[f6841]⟩,
⟨u17,u449,u577,[f24362143002848641]⟩,
⟨u17,u449,u593,[]⟩,
⟨u17,u449,u601,[]⟩,
⟨u17,u449,u617,[]⟩,
⟨u17,u449,u641,[f8701295688468001]⟩,
⟨u17,u449,u673,[]⟩,
⟨u17,u449,u761,[]⟩,
⟨u17,u449,u769,[f41]⟩,
⟨u17,u449,u809,[]⟩,
⟨u17,u449,u857,[]⟩,
⟨u17,u449,u881,[]⟩,
⟨u17,u449,u929,[]⟩,
⟨u17,u449,u937,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t9c3 : t9c3.all Tiny.test=true := by decide +kernel
def t9c4 : List Tiny := [⟨u17,u449,u953,[]⟩,
⟨u17,u449,u977,[]⟩,
⟨u17,u449,u1009,[]⟩,
⟨u17,u449,u1033,[f207401]⟩,
⟨u17,u449,u1049,[]⟩,
⟨u17,u449,u1097,[]⟩,
⟨u17,u449,u1129,[]⟩,
⟨u17,u449,u1153,[]⟩,
⟨u17,u449,u1193,[]⟩,
⟨u17,u449,u1201,[]⟩,
⟨u17,u449,u1217,[f2]⟩,
⟨u17,u449,u1249,[]⟩,
⟨u17,u449,u1289,[]⟩,
⟨u17,u449,u1297,[]⟩,
⟨u17,u449,u1321,[]⟩,
⟨u17,u449,u1361,[]⟩,
⟨u17,u449,u1409,[]⟩,
⟨u17,u449,u1433,[]⟩,
⟨u17,u449,u1481,[]⟩,
⟨u17,u449,u1489,[]⟩,
⟨u17,u449,u1553,[]⟩,
⟨u17,u449,u1601,[]⟩,
⟨u17,u449,u1609,[]⟩,
⟨u17,u449,u1657,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t9c4 : t9c4.all Tiny.test=true := by decide +kernel
def t9c5 : List Tiny := [⟨u17,u449,u1697,[]⟩,
⟨u17,u449,u1721,[]⟩,
⟨u17,u449,u1753,[]⟩,
⟨u17,u449,u1777,[]⟩,
⟨u17,u449,u1801,[]⟩,
⟨u17,u449,u1873,[]⟩,
⟨u17,u449,u1889,[]⟩,
⟨u17,u449,u1913,[]⟩,
⟨u17,u457,u521,[f3793,f1306633]⟩,
⟨u17,u457,u569,[]⟩,
⟨u17,u457,u577,[]⟩,
⟨u17,u457,u593,[f97]⟩,
⟨u17,u457,u601,[]⟩,
⟨u17,u457,u617,[]⟩,
⟨u17,u457,u641,[]⟩,
⟨u17,u457,u673,[]⟩,
⟨u17,u457,u761,[f11234274060778673]⟩,
⟨u17,u457,u769,[]⟩,
⟨u17,u457,u809,[]⟩,
⟨u17,u457,u857,[]⟩,
⟨u17,u457,u881,[]⟩,
⟨u17,u457,u929,[]⟩,
⟨u17,u457,u937,[]⟩,
⟨u17,u457,u953,[f41]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t9c5 : t9c5.all Tiny.test=true := by decide +kernel
def vals9 := ((t9c0.map Tiny.value++(t9c1.map Tiny.value++t9c2.map Tiny.value))++(t9c3.map Tiny.value++(t9c4.map Tiny.value++t9c5.map Tiny.value)))
theorem all9 : ∀ d∈vals9,ExcludesDivisor d := (append_table (append_table (tabulated ok_t9c0) (append_table (tabulated ok_t9c1) (tabulated ok_t9c2))) (append_table (tabulated ok_t9c3) (append_table (tabulated ok_t9c4) (tabulated ok_t9c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t10c0 : List Tiny := [⟨u17,u457,u977,[]⟩,
⟨u17,u457,u1009,[]⟩,
⟨u17,u457,u1033,[]⟩,
⟨u17,u457,u1049,[f41804441962081]⟩,
⟨u17,u457,u1097,[]⟩,
⟨u17,u457,u1129,[]⟩,
⟨u17,u457,u1153,[]⟩,
⟨u17,u457,u1193,[]⟩,
⟨u17,u457,u1201,[]⟩,
⟨u17,u457,u1217,[]⟩,
⟨u17,u457,u1249,[f1311334143113801]⟩,
⟨u17,u457,u1289,[]⟩,
⟨u17,u457,u1297,[]⟩,
⟨u17,u457,u1321,[]⟩,
⟨u17,u457,u1361,[]⟩,
⟨u17,u457,u1409,[]⟩,
⟨u17,u457,u1433,[]⟩,
⟨u17,u457,u1481,[f617]⟩,
⟨u17,u457,u1489,[]⟩,
⟨u17,u457,u1553,[]⟩,
⟨u17,u457,u1601,[]⟩,
⟨u17,u457,u1609,[]⟩,
⟨u17,u457,u1657,[]⟩,
⟨u17,u457,u1697,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t10c0 : t10c0.all Tiny.test=true := by decide +kernel
def t10c1 : List Tiny := [⟨u17,u457,u1721,[]⟩,
⟨u17,u457,u1753,[]⟩,
⟨u17,u457,u1777,[f89]⟩,
⟨u17,u457,u1801,[]⟩,
⟨u17,u457,u1873,[]⟩,
⟨u17,u457,u1889,[]⟩,
⟨u17,u457,u1913,[]⟩,
⟨u17,u521,u569,[]⟩,
⟨u17,u521,u577,[f2]⟩,
⟨u17,u521,u593,[f1433,f3209]⟩,
⟨u17,u521,u601,[f1409]⟩,
⟨u17,u521,u617,[]⟩,
⟨u17,u521,u641,[]⟩,
⟨u17,u521,u673,[]⟩,
⟨u17,u521,u761,[]⟩,
⟨u17,u521,u769,[]⟩,
⟨u17,u521,u809,[f4014497]⟩,
⟨u17,u521,u857,[f137]⟩,
⟨u17,u521,u881,[]⟩,
⟨u17,u521,u929,[]⟩,
⟨u17,u521,u937,[]⟩,
⟨u17,u521,u953,[]⟩,
⟨u17,u521,u977,[]⟩,
⟨u17,u521,u1009,[f113122765537193]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t10c1 : t10c1.all Tiny.test=true := by decide +kernel
def t10c2 : List Tiny := [⟨u17,u521,u1033,[]⟩,
⟨u17,u521,u1049,[]⟩,
⟨u17,u521,u1097,[]⟩,
⟨u17,u521,u1129,[]⟩,
⟨u17,u521,u1153,[]⟩,
⟨u17,u521,u1193,[]⟩,
⟨u17,u521,u1201,[]⟩,
⟨u17,u521,u1217,[]⟩,
⟨u17,u521,u1249,[]⟩,
⟨u17,u521,u1289,[]⟩,
⟨u17,u521,u1297,[]⟩,
⟨u17,u521,u1321,[]⟩,
⟨u17,u521,u1361,[]⟩,
⟨u17,u521,u1409,[]⟩,
⟨u17,u521,u1433,[]⟩,
⟨u17,u521,u1481,[]⟩,
⟨u17,u521,u1489,[]⟩,
⟨u17,u521,u1553,[]⟩,
⟨u17,u521,u1601,[]⟩,
⟨u17,u521,u1609,[]⟩,
⟨u17,u521,u1657,[]⟩,
⟨u17,u521,u1697,[]⟩,
⟨u17,u521,u1721,[]⟩,
⟨u17,u521,u1753,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t10c2 : t10c2.all Tiny.test=true := by decide +kernel
def t10c3 : List Tiny := [⟨u17,u521,u1777,[]⟩,
⟨u17,u521,u1801,[]⟩,
⟨u17,u569,u577,[]⟩,
⟨u17,u569,u593,[]⟩,
⟨u17,u569,u601,[]⟩,
⟨u17,u569,u617,[f2]⟩,
⟨u17,u569,u641,[f5020827822473081]⟩,
⟨u17,u569,u673,[]⟩,
⟨u17,u569,u761,[]⟩,
⟨u17,u569,u769,[]⟩,
⟨u17,u569,u809,[]⟩,
⟨u17,u569,u857,[]⟩,
⟨u17,u569,u881,[]⟩,
⟨u17,u569,u929,[]⟩,
⟨u17,u569,u937,[]⟩,
⟨u17,u569,u953,[]⟩,
⟨u17,u569,u977,[]⟩,
⟨u17,u569,u1009,[]⟩,
⟨u17,u569,u1033,[]⟩,
⟨u17,u569,u1049,[]⟩,
⟨u17,u569,u1097,[f2]⟩,
⟨u17,u569,u1129,[]⟩,
⟨u17,u569,u1153,[f2]⟩,
⟨u17,u569,u1193,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t10c3 : t10c3.all Tiny.test=true := by decide +kernel
def t10c4 : List Tiny := [⟨u17,u569,u1201,[]⟩,
⟨u17,u569,u1217,[]⟩,
⟨u17,u569,u1249,[]⟩,
⟨u17,u569,u1289,[]⟩,
⟨u17,u569,u1297,[]⟩,
⟨u17,u569,u1321,[]⟩,
⟨u17,u569,u1361,[]⟩,
⟨u17,u569,u1409,[]⟩,
⟨u17,u569,u1433,[]⟩,
⟨u17,u569,u1481,[]⟩,
⟨u17,u569,u1489,[]⟩,
⟨u17,u569,u1553,[]⟩,
⟨u17,u569,u1601,[]⟩,
⟨u17,u569,u1609,[]⟩,
⟨u17,u569,u1657,[]⟩,
⟨u17,u569,u1697,[]⟩,
⟨u17,u569,u1721,[]⟩,
⟨u17,u569,u1753,[]⟩,
⟨u17,u577,u593,[f7821255401678689]⟩,
⟨u17,u577,u601,[]⟩,
⟨u17,u577,u617,[f2]⟩,
⟨u17,u577,u641,[]⟩,
⟨u17,u577,u673,[]⟩,
⟨u17,u577,u761,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t10c4 : t10c4.all Tiny.test=true := by decide +kernel
def t10c5 : List Tiny := [⟨u17,u577,u769,[]⟩,
⟨u17,u577,u809,[]⟩,
⟨u17,u577,u857,[]⟩,
⟨u17,u577,u881,[]⟩,
⟨u17,u577,u929,[]⟩,
⟨u17,u577,u937,[f2]⟩,
⟨u17,u577,u953,[]⟩,
⟨u17,u577,u977,[]⟩,
⟨u17,u577,u1009,[]⟩,
⟨u17,u577,u1033,[]⟩,
⟨u17,u577,u1049,[]⟩,
⟨u17,u577,u1097,[]⟩,
⟨u17,u577,u1129,[]⟩,
⟨u17,u577,u1153,[]⟩,
⟨u17,u577,u1193,[]⟩,
⟨u17,u577,u1201,[]⟩,
⟨u17,u577,u1217,[]⟩,
⟨u17,u577,u1249,[]⟩,
⟨u17,u577,u1289,[]⟩,
⟨u17,u577,u1297,[]⟩,
⟨u17,u577,u1321,[]⟩,
⟨u17,u577,u1361,[]⟩,
⟨u17,u577,u1409,[]⟩,
⟨u17,u577,u1433,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t10c5 : t10c5.all Tiny.test=true := by decide +kernel
def vals10 := ((t10c0.map Tiny.value++(t10c1.map Tiny.value++t10c2.map Tiny.value))++(t10c3.map Tiny.value++(t10c4.map Tiny.value++t10c5.map Tiny.value)))
theorem all10 : ∀ d∈vals10,ExcludesDivisor d := (append_table (append_table (tabulated ok_t10c0) (append_table (tabulated ok_t10c1) (tabulated ok_t10c2))) (append_table (tabulated ok_t10c3) (append_table (tabulated ok_t10c4) (tabulated ok_t10c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t11c0 : List Tiny := [⟨u17,u577,u1481,[]⟩,
⟨u17,u577,u1489,[]⟩,
⟨u17,u577,u1553,[]⟩,
⟨u17,u577,u1601,[]⟩,
⟨u17,u577,u1609,[]⟩,
⟨u17,u577,u1657,[]⟩,
⟨u17,u577,u1697,[]⟩,
⟨u17,u577,u1721,[]⟩,
⟨u17,u593,u601,[f2]⟩,
⟨u17,u593,u617,[]⟩,
⟨u17,u593,u641,[]⟩,
⟨u17,u593,u673,[]⟩,
⟨u17,u593,u761,[]⟩,
⟨u17,u593,u769,[]⟩,
⟨u17,u593,u809,[]⟩,
⟨u17,u593,u857,[]⟩,
⟨u17,u593,u881,[]⟩,
⟨u17,u593,u929,[]⟩,
⟨u17,u593,u937,[]⟩,
⟨u17,u593,u953,[]⟩,
⟨u17,u593,u977,[]⟩,
⟨u17,u593,u1009,[]⟩,
⟨u17,u593,u1033,[]⟩,
⟨u17,u593,u1049,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t11c0 : t11c0.all Tiny.test=true := by decide +kernel
def t11c1 : List Tiny := [⟨u17,u593,u1097,[]⟩,
⟨u17,u593,u1129,[]⟩,
⟨u17,u593,u1153,[]⟩,
⟨u17,u593,u1193,[]⟩,
⟨u17,u593,u1201,[]⟩,
⟨u17,u593,u1217,[]⟩,
⟨u17,u593,u1249,[]⟩,
⟨u17,u593,u1289,[]⟩,
⟨u17,u593,u1297,[]⟩,
⟨u17,u593,u1321,[]⟩,
⟨u17,u593,u1361,[]⟩,
⟨u17,u593,u1409,[]⟩,
⟨u17,u593,u1433,[]⟩,
⟨u17,u593,u1481,[]⟩,
⟨u17,u593,u1489,[]⟩,
⟨u17,u593,u1553,[]⟩,
⟨u17,u593,u1601,[]⟩,
⟨u17,u593,u1609,[]⟩,
⟨u17,u593,u1657,[]⟩,
⟨u17,u593,u1697,[]⟩,
⟨u17,u593,u1721,[]⟩,
⟨u17,u601,u617,[]⟩,
⟨u17,u601,u641,[]⟩,
⟨u17,u601,u673,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t11c1 : t11c1.all Tiny.test=true := by decide +kernel
def t11c2 : List Tiny := [⟨u17,u601,u761,[]⟩,
⟨u17,u601,u769,[]⟩,
⟨u17,u601,u809,[]⟩,
⟨u17,u601,u857,[]⟩,
⟨u17,u601,u881,[]⟩,
⟨u17,u601,u929,[]⟩,
⟨u17,u601,u937,[]⟩,
⟨u17,u601,u953,[]⟩,
⟨u17,u601,u977,[]⟩,
⟨u17,u601,u1009,[]⟩,
⟨u17,u601,u1033,[]⟩,
⟨u17,u601,u1049,[]⟩,
⟨u17,u601,u1097,[]⟩,
⟨u17,u601,u1129,[]⟩,
⟨u17,u601,u1153,[]⟩,
⟨u17,u601,u1193,[]⟩,
⟨u17,u601,u1201,[]⟩,
⟨u17,u601,u1217,[]⟩,
⟨u17,u601,u1249,[]⟩,
⟨u17,u601,u1289,[]⟩,
⟨u17,u601,u1297,[]⟩,
⟨u17,u601,u1321,[]⟩,
⟨u17,u601,u1361,[]⟩,
⟨u17,u601,u1409,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t11c2 : t11c2.all Tiny.test=true := by decide +kernel
def t11c3 : List Tiny := [⟨u17,u601,u1433,[]⟩,
⟨u17,u601,u1481,[]⟩,
⟨u17,u601,u1489,[]⟩,
⟨u17,u601,u1553,[]⟩,
⟨u17,u601,u1601,[]⟩,
⟨u17,u601,u1609,[]⟩,
⟨u17,u601,u1657,[]⟩,
⟨u17,u601,u1697,[]⟩,
⟨u17,u617,u641,[]⟩,
⟨u17,u617,u673,[]⟩,
⟨u17,u617,u761,[]⟩,
⟨u17,u617,u769,[]⟩,
⟨u17,u617,u809,[]⟩,
⟨u17,u617,u857,[]⟩,
⟨u17,u617,u881,[]⟩,
⟨u17,u617,u929,[]⟩,
⟨u17,u617,u937,[]⟩,
⟨u17,u617,u953,[]⟩,
⟨u17,u617,u977,[]⟩,
⟨u17,u617,u1009,[]⟩,
⟨u17,u617,u1033,[]⟩,
⟨u17,u617,u1049,[]⟩,
⟨u17,u617,u1097,[]⟩,
⟨u17,u617,u1129,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t11c3 : t11c3.all Tiny.test=true := by decide +kernel
def t11c4 : List Tiny := [⟨u17,u617,u1153,[]⟩,
⟨u17,u617,u1193,[]⟩,
⟨u17,u617,u1201,[]⟩,
⟨u17,u617,u1217,[]⟩,
⟨u17,u617,u1249,[]⟩,
⟨u17,u617,u1289,[]⟩,
⟨u17,u617,u1297,[]⟩,
⟨u17,u617,u1321,[]⟩,
⟨u17,u617,u1361,[]⟩,
⟨u17,u617,u1409,[]⟩,
⟨u17,u617,u1433,[]⟩,
⟨u17,u617,u1481,[]⟩,
⟨u17,u617,u1489,[]⟩,
⟨u17,u617,u1553,[]⟩,
⟨u17,u617,u1601,[]⟩,
⟨u17,u617,u1609,[]⟩,
⟨u17,u617,u1657,[]⟩,
⟨u17,u641,u673,[]⟩,
⟨u17,u641,u761,[]⟩,
⟨u17,u641,u769,[]⟩,
⟨u17,u641,u809,[]⟩,
⟨u17,u641,u857,[]⟩,
⟨u17,u641,u881,[]⟩,
⟨u17,u641,u929,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t11c4 : t11c4.all Tiny.test=true := by decide +kernel
def t11c5 : List Tiny := [⟨u17,u641,u937,[]⟩,
⟨u17,u641,u953,[]⟩,
⟨u17,u641,u977,[]⟩,
⟨u17,u641,u1009,[]⟩,
⟨u17,u641,u1033,[]⟩,
⟨u17,u641,u1049,[]⟩,
⟨u17,u641,u1097,[]⟩,
⟨u17,u641,u1129,[]⟩,
⟨u17,u641,u1153,[]⟩,
⟨u17,u641,u1193,[]⟩,
⟨u17,u641,u1201,[]⟩,
⟨u17,u641,u1217,[]⟩,
⟨u17,u641,u1249,[]⟩,
⟨u17,u641,u1289,[]⟩,
⟨u17,u641,u1297,[]⟩,
⟨u17,u641,u1321,[]⟩,
⟨u17,u641,u1361,[]⟩,
⟨u17,u641,u1409,[]⟩,
⟨u17,u641,u1433,[]⟩,
⟨u17,u641,u1481,[]⟩,
⟨u17,u641,u1489,[]⟩,
⟨u17,u641,u1553,[]⟩,
⟨u17,u641,u1601,[]⟩,
⟨u17,u641,u1609,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t11c5 : t11c5.all Tiny.test=true := by decide +kernel
def vals11 := ((t11c0.map Tiny.value++(t11c1.map Tiny.value++t11c2.map Tiny.value))++(t11c3.map Tiny.value++(t11c4.map Tiny.value++t11c5.map Tiny.value)))
theorem all11 : ∀ d∈vals11,ExcludesDivisor d := (append_table (append_table (tabulated ok_t11c0) (append_table (tabulated ok_t11c1) (tabulated ok_t11c2))) (append_table (tabulated ok_t11c3) (append_table (tabulated ok_t11c4) (tabulated ok_t11c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t12c0 : List Tiny := [⟨u17,u641,u1657,[]⟩,
⟨u17,u673,u761,[]⟩,
⟨u17,u673,u769,[]⟩,
⟨u17,u673,u809,[]⟩,
⟨u17,u673,u857,[]⟩,
⟨u17,u673,u881,[]⟩,
⟨u17,u673,u929,[]⟩,
⟨u17,u673,u937,[]⟩,
⟨u17,u673,u953,[]⟩,
⟨u17,u673,u977,[]⟩,
⟨u17,u673,u1009,[]⟩,
⟨u17,u673,u1033,[]⟩,
⟨u17,u673,u1049,[]⟩,
⟨u17,u673,u1097,[]⟩,
⟨u17,u673,u1129,[]⟩,
⟨u17,u673,u1153,[]⟩,
⟨u17,u673,u1193,[]⟩,
⟨u17,u673,u1201,[]⟩,
⟨u17,u673,u1217,[f314759163156769]⟩,
⟨u17,u673,u1249,[]⟩,
⟨u17,u673,u1289,[]⟩,
⟨u17,u673,u1297,[]⟩,
⟨u17,u673,u1321,[]⟩,
⟨u17,u673,u1361,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t12c0 : t12c0.all Tiny.test=true := by decide +kernel
def t12c1 : List Tiny := [⟨u17,u673,u1409,[]⟩,
⟨u17,u673,u1433,[]⟩,
⟨u17,u673,u1481,[]⟩,
⟨u17,u673,u1489,[]⟩,
⟨u17,u673,u1553,[]⟩,
⟨u17,u673,u1601,[]⟩,
⟨u17,u673,u1609,[]⟩,
⟨u17,u761,u769,[]⟩,
⟨u17,u761,u809,[]⟩,
⟨u17,u761,u857,[]⟩,
⟨u17,u761,u881,[]⟩,
⟨u17,u761,u929,[]⟩,
⟨u17,u761,u937,[]⟩,
⟨u17,u761,u953,[]⟩,
⟨u17,u761,u977,[]⟩,
⟨u17,u761,u1009,[]⟩,
⟨u17,u761,u1033,[]⟩,
⟨u17,u761,u1049,[]⟩,
⟨u17,u761,u1097,[]⟩,
⟨u17,u761,u1129,[]⟩,
⟨u17,u761,u1153,[]⟩,
⟨u17,u761,u1193,[]⟩,
⟨u17,u761,u1201,[]⟩,
⟨u17,u761,u1217,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t12c1 : t12c1.all Tiny.test=true := by decide +kernel
def t12c2 : List Tiny := [⟨u17,u761,u1249,[]⟩,
⟨u17,u761,u1289,[]⟩,
⟨u17,u761,u1297,[]⟩,
⟨u17,u761,u1321,[f41]⟩,
⟨u17,u761,u1361,[]⟩,
⟨u17,u761,u1409,[]⟩,
⟨u17,u761,u1433,[]⟩,
⟨u17,u761,u1481,[]⟩,
⟨u17,u761,u1489,[]⟩,
⟨u17,u769,u809,[]⟩,
⟨u17,u769,u857,[]⟩,
⟨u17,u769,u881,[]⟩,
⟨u17,u769,u929,[]⟩,
⟨u17,u769,u937,[]⟩,
⟨u17,u769,u953,[f534140950826233]⟩,
⟨u17,u769,u977,[]⟩,
⟨u17,u769,u1009,[]⟩,
⟨u17,u769,u1033,[]⟩,
⟨u17,u769,u1049,[]⟩,
⟨u17,u769,u1097,[]⟩,
⟨u17,u769,u1129,[]⟩,
⟨u17,u769,u1153,[]⟩,
⟨u17,u769,u1193,[]⟩,
⟨u17,u769,u1201,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t12c2 : t12c2.all Tiny.test=true := by decide +kernel
def t12c3 : List Tiny := [⟨u17,u769,u1217,[]⟩,
⟨u17,u769,u1249,[]⟩,
⟨u17,u769,u1289,[]⟩,
⟨u17,u769,u1297,[]⟩,
⟨u17,u769,u1321,[]⟩,
⟨u17,u769,u1361,[]⟩,
⟨u17,u769,u1409,[]⟩,
⟨u17,u769,u1433,[]⟩,
⟨u17,u769,u1481,[]⟩,
⟨u17,u769,u1489,[]⟩,
⟨u17,u809,u857,[]⟩,
⟨u17,u809,u881,[]⟩,
⟨u17,u809,u929,[]⟩,
⟨u17,u809,u937,[]⟩,
⟨u17,u809,u953,[]⟩,
⟨u17,u809,u977,[]⟩,
⟨u17,u809,u1009,[]⟩,
⟨u17,u809,u1033,[]⟩,
⟨u17,u809,u1049,[]⟩,
⟨u17,u809,u1097,[]⟩,
⟨u17,u809,u1129,[]⟩,
⟨u17,u809,u1153,[]⟩,
⟨u17,u809,u1193,[]⟩,
⟨u17,u809,u1201,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t12c3 : t12c3.all Tiny.test=true := by decide +kernel
def t12c4 : List Tiny := [⟨u17,u809,u1217,[]⟩,
⟨u17,u809,u1249,[]⟩,
⟨u17,u809,u1289,[]⟩,
⟨u17,u809,u1297,[]⟩,
⟨u17,u809,u1321,[]⟩,
⟨u17,u809,u1361,[]⟩,
⟨u17,u809,u1409,[]⟩,
⟨u17,u809,u1433,[]⟩,
⟨u17,u857,u881,[]⟩,
⟨u17,u857,u929,[]⟩,
⟨u17,u857,u937,[]⟩,
⟨u17,u857,u953,[]⟩,
⟨u17,u857,u977,[]⟩,
⟨u17,u857,u1009,[]⟩,
⟨u17,u857,u1033,[]⟩,
⟨u17,u857,u1049,[]⟩,
⟨u17,u857,u1097,[]⟩,
⟨u17,u857,u1129,[]⟩,
⟨u17,u857,u1153,[]⟩,
⟨u17,u857,u1193,[]⟩,
⟨u17,u857,u1201,[]⟩,
⟨u17,u857,u1217,[]⟩,
⟨u17,u857,u1249,[]⟩,
⟨u17,u857,u1289,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t12c4 : t12c4.all Tiny.test=true := by decide +kernel
def t12c5 : List Tiny := [⟨u17,u857,u1297,[]⟩,
⟨u17,u857,u1321,[]⟩,
⟨u17,u857,u1361,[]⟩,
⟨u17,u857,u1409,[]⟩,
⟨u17,u857,u1433,[]⟩,
⟨u17,u881,u929,[]⟩,
⟨u17,u881,u937,[]⟩,
⟨u17,u881,u953,[]⟩,
⟨u17,u881,u977,[]⟩,
⟨u17,u881,u1009,[]⟩,
⟨u17,u881,u1033,[]⟩,
⟨u17,u881,u1049,[]⟩,
⟨u17,u881,u1097,[]⟩,
⟨u17,u881,u1129,[]⟩,
⟨u17,u881,u1153,[]⟩,
⟨u17,u881,u1193,[]⟩,
⟨u17,u881,u1201,[]⟩,
⟨u17,u881,u1217,[]⟩,
⟨u17,u881,u1249,[]⟩,
⟨u17,u881,u1289,[]⟩,
⟨u17,u881,u1297,[]⟩,
⟨u17,u881,u1321,[]⟩,
⟨u17,u881,u1361,[]⟩,
⟨u17,u881,u1409,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t12c5 : t12c5.all Tiny.test=true := by decide +kernel
def vals12 := ((t12c0.map Tiny.value++(t12c1.map Tiny.value++t12c2.map Tiny.value))++(t12c3.map Tiny.value++(t12c4.map Tiny.value++t12c5.map Tiny.value)))
theorem all12 : ∀ d∈vals12,ExcludesDivisor d := (append_table (append_table (tabulated ok_t12c0) (append_table (tabulated ok_t12c1) (tabulated ok_t12c2))) (append_table (tabulated ok_t12c3) (append_table (tabulated ok_t12c4) (tabulated ok_t12c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t13c0 : List Tiny := [⟨u17,u929,u937,[]⟩,
⟨u17,u929,u953,[]⟩,
⟨u17,u929,u977,[]⟩,
⟨u17,u929,u1009,[]⟩,
⟨u17,u929,u1033,[]⟩,
⟨u17,u929,u1049,[]⟩,
⟨u17,u929,u1097,[]⟩,
⟨u17,u929,u1129,[]⟩,
⟨u17,u929,u1153,[]⟩,
⟨u17,u929,u1193,[]⟩,
⟨u17,u929,u1201,[]⟩,
⟨u17,u929,u1217,[]⟩,
⟨u17,u929,u1249,[]⟩,
⟨u17,u929,u1289,[]⟩,
⟨u17,u929,u1297,[]⟩,
⟨u17,u929,u1321,[]⟩,
⟨u17,u929,u1361,[]⟩,
⟨u17,u937,u953,[]⟩,
⟨u17,u937,u977,[]⟩,
⟨u17,u937,u1009,[]⟩,
⟨u17,u937,u1033,[]⟩,
⟨u17,u937,u1049,[]⟩,
⟨u17,u937,u1097,[]⟩,
⟨u17,u937,u1129,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t13c0 : t13c0.all Tiny.test=true := by decide +kernel
def t13c1 : List Tiny := [⟨u17,u937,u1153,[]⟩,
⟨u17,u937,u1193,[f569]⟩,
⟨u17,u937,u1201,[]⟩,
⟨u17,u937,u1217,[]⟩,
⟨u17,u937,u1249,[]⟩,
⟨u17,u937,u1289,[]⟩,
⟨u17,u937,u1297,[]⟩,
⟨u17,u937,u1321,[]⟩,
⟨u17,u937,u1361,[]⟩,
⟨u17,u953,u977,[]⟩,
⟨u17,u953,u1009,[]⟩,
⟨u17,u953,u1033,[]⟩,
⟨u17,u953,u1049,[]⟩,
⟨u17,u953,u1097,[]⟩,
⟨u17,u953,u1129,[]⟩,
⟨u17,u953,u1153,[]⟩,
⟨u17,u953,u1193,[]⟩,
⟨u17,u953,u1201,[]⟩,
⟨u17,u953,u1217,[]⟩,
⟨u17,u953,u1249,[]⟩,
⟨u17,u953,u1289,[]⟩,
⟨u17,u953,u1297,[]⟩,
⟨u17,u953,u1321,[]⟩,
⟨u17,u953,u1361,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t13c1 : t13c1.all Tiny.test=true := by decide +kernel
def t13c2 : List Tiny := [⟨u17,u977,u1009,[]⟩,
⟨u17,u977,u1033,[]⟩,
⟨u17,u977,u1049,[]⟩,
⟨u17,u977,u1097,[]⟩,
⟨u17,u977,u1129,[]⟩,
⟨u17,u977,u1153,[]⟩,
⟨u17,u977,u1193,[]⟩,
⟨u17,u977,u1201,[]⟩,
⟨u17,u977,u1217,[]⟩,
⟨u17,u977,u1249,[]⟩,
⟨u17,u977,u1289,[]⟩,
⟨u17,u977,u1297,[]⟩,
⟨u17,u977,u1321,[]⟩,
⟨u17,u1009,u1033,[]⟩,
⟨u17,u1009,u1049,[]⟩,
⟨u17,u1009,u1097,[]⟩,
⟨u17,u1009,u1129,[]⟩,
⟨u17,u1009,u1153,[]⟩,
⟨u17,u1009,u1193,[]⟩,
⟨u17,u1009,u1201,[]⟩,
⟨u17,u1009,u1217,[]⟩,
⟨u17,u1009,u1249,[]⟩,
⟨u17,u1009,u1289,[]⟩,
⟨u17,u1009,u1297,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t13c2 : t13c2.all Tiny.test=true := by decide +kernel
def t13c3 : List Tiny := [⟨u17,u1009,u1321,[]⟩,
⟨u17,u1033,u1049,[]⟩,
⟨u17,u1033,u1097,[]⟩,
⟨u17,u1033,u1129,[]⟩,
⟨u17,u1033,u1153,[]⟩,
⟨u17,u1033,u1193,[]⟩,
⟨u17,u1033,u1201,[]⟩,
⟨u17,u1033,u1217,[]⟩,
⟨u17,u1033,u1249,[]⟩,
⟨u17,u1033,u1289,[]⟩,
⟨u17,u1033,u1297,[]⟩,
⟨u17,u1049,u1097,[]⟩,
⟨u17,u1049,u1129,[]⟩,
⟨u17,u1049,u1153,[]⟩,
⟨u17,u1049,u1193,[]⟩,
⟨u17,u1049,u1201,[]⟩,
⟨u17,u1049,u1217,[]⟩,
⟨u17,u1049,u1249,[]⟩,
⟨u17,u1049,u1289,[]⟩,
⟨u17,u1049,u1297,[]⟩,
⟨u17,u1097,u1129,[]⟩,
⟨u17,u1097,u1153,[]⟩,
⟨u17,u1097,u1193,[]⟩,
⟨u17,u1097,u1201,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t13c3 : t13c3.all Tiny.test=true := by decide +kernel
def t13c4 : List Tiny := [⟨u17,u1097,u1217,[]⟩,
⟨u17,u1097,u1249,[]⟩,
⟨u17,u1129,u1153,[]⟩,
⟨u17,u1129,u1193,[]⟩,
⟨u17,u1129,u1201,[]⟩,
⟨u17,u1129,u1217,[]⟩,
⟨u17,u1129,u1249,[]⟩,
⟨u17,u1153,u1193,[]⟩,
⟨u17,u1153,u1201,[]⟩,
⟨u17,u1153,u1217,[f203242953662369]⟩,
⟨u17,u1193,u1201,[]⟩,
⟨u17,u1193,u1217,[]⟩,
⟨u41,u73,u521,[f2,f17,f89,f1201,f18433,f130457]⟩,
⟨u41,u73,u569,[f2,f228353,f376500370462653449]⟩,
⟨u41,u73,u577,[f2,f17,f97,f641,f214639152931268561]⟩,
⟨u41,u73,u593,[f2,f17,f13001,f832969,f126806797982344433]⟩,
⟨u41,u73,u601,[f2,f17,f89]⟩,
⟨u41,u73,u617,[f2,f193]⟩,
⟨u41,u73,u641,[f2,f137,f281,f1249,f1409,f6857,f752009]⟩,
⟨u41,u73,u673,[f2,f17]⟩,
⟨u41,u73,u761,[f2,f158817911473406281,f218651246635074041]⟩,
⟨u41,u73,u769,[f17,f52433]⟩,
⟨u41,u73,u809,[]⟩,
⟨u41,u73,u857,[f601,f69668625454601897]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t13c4 : t13c4.all Tiny.test=true := by decide +kernel
def t13c5 : List Tiny := [⟨u41,u73,u881,[f353]⟩,
⟨u41,u73,u929,[f89,f22129]⟩,
⟨u41,u73,u937,[f2633]⟩,
⟨u41,u73,u953,[f113]⟩,
⟨u41,u73,u977,[f2]⟩,
⟨u41,u73,u1009,[f113]⟩,
⟨u41,u73,u1033,[f137]⟩,
⟨u41,u73,u1049,[f4533756025319897]⟩,
⟨u41,u73,u1097,[f2,f2393]⟩,
⟨u41,u73,u1129,[]⟩,
⟨u41,u73,u1153,[f3673]⟩,
⟨u41,u73,u1193,[]⟩,
⟨u41,u73,u1201,[f38912191127913361]⟩,
⟨u41,u73,u1217,[f6551833,f2299646273553137]⟩,
⟨u41,u73,u1249,[f17,f401]⟩,
⟨u41,u73,u1289,[]⟩,
⟨u41,u73,u1297,[]⟩,
⟨u41,u73,u1321,[f18313]⟩,
⟨u41,u73,u1361,[]⟩,
⟨u41,u73,u1409,[]⟩,
⟨u41,u73,u1433,[]⟩,
⟨u41,u73,u1481,[]⟩,
⟨u41,u73,u1489,[]⟩,
⟨u41,u73,u1553,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t13c5 : t13c5.all Tiny.test=true := by decide +kernel
def vals13 := ((t13c0.map Tiny.value++(t13c1.map Tiny.value++t13c2.map Tiny.value))++(t13c3.map Tiny.value++(t13c4.map Tiny.value++t13c5.map Tiny.value)))
theorem all13 : ∀ d∈vals13,ExcludesDivisor d := (append_table (append_table (tabulated ok_t13c0) (append_table (tabulated ok_t13c1) (tabulated ok_t13c2))) (append_table (tabulated ok_t13c3) (append_table (tabulated ok_t13c4) (tabulated ok_t13c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t14c0 : List Tiny := [⟨u41,u73,u1601,[]⟩,
⟨u41,u73,u1609,[f7594870974329369]⟩,
⟨u41,u73,u1657,[]⟩,
⟨u41,u73,u1697,[]⟩,
⟨u41,u73,u1721,[]⟩,
⟨u41,u73,u1753,[]⟩,
⟨u41,u73,u1777,[]⟩,
⟨u41,u73,u1801,[]⟩,
⟨u41,u73,u1873,[]⟩,
⟨u41,u73,u1889,[]⟩,
⟨u41,u73,u1913,[f25097]⟩,
⟨u41,u73,u1993,[]⟩,
⟨u41,u73,u2017,[]⟩,
⟨u41,u73,u2081,[]⟩,
⟨u41,u73,u2089,[]⟩,
⟨u41,u73,u2113,[]⟩,
⟨u41,u73,u2129,[]⟩,
⟨u41,u73,u2137,[f17]⟩,
⟨u41,u73,u2153,[]⟩,
⟨u41,u73,u2161,[]⟩,
⟨u41,u73,u2273,[]⟩,
⟨u41,u73,u2281,[]⟩,
⟨u41,u73,u2297,[]⟩,
⟨u41,u73,u2377,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t14c0 : t14c0.all Tiny.test=true := by decide +kernel
def t14c1 : List Tiny := [⟨u41,u73,u2393,[]⟩,
⟨u41,u73,u2417,[]⟩,
⟨u41,u73,u2441,[]⟩,
⟨u41,u73,u2473,[]⟩,
⟨u41,u73,u2521,[]⟩,
⟨u41,u73,u2593,[f6155761]⟩,
⟨u41,u73,u2609,[]⟩,
⟨u41,u73,u2617,[]⟩,
⟨u41,u73,u2633,[]⟩,
⟨u41,u73,u2657,[]⟩,
⟨u41,u73,u2689,[]⟩,
⟨u41,u73,u2713,[]⟩,
⟨u41,u73,u2729,[]⟩,
⟨u41,u73,u2753,[]⟩,
⟨u41,u73,u2777,[]⟩,
⟨u41,u73,u2801,[]⟩,
⟨u41,u73,u2833,[]⟩,
⟨u41,u73,u2857,[]⟩,
⟨u41,u73,u2897,[]⟩,
⟨u41,u73,u2953,[]⟩,
⟨u41,u73,u2969,[]⟩,
⟨u41,u73,u3001,[]⟩,
⟨u41,u73,u3041,[f2]⟩,
⟨u41,u73,u3049,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t14c1 : t14c1.all Tiny.test=true := by decide +kernel
def t14c2 : List Tiny := [⟨u41,u73,u3089,[]⟩,
⟨u41,u73,u3121,[]⟩,
⟨u41,u73,u3137,[]⟩,
⟨u41,u73,u3169,[]⟩,
⟨u41,u89,u433,[f17,f73,f113,f673,f1409,f14561,f118457]⟩,
⟨u41,u89,u449,[f2,f17,f433,f641,f33329,f315146353568896337]⟩,
⟨u41,u89,u457,[f2,f17,f5281,f7817,f32057,f2617513]⟩,
⟨u41,u89,u521,[f2,f17,f258145536494674393,f337446861163890553]⟩,
⟨u41,u89,u569,[f2,f257,f7129]⟩,
⟨u41,u89,u577,[f2,f11617,f36390853012996481]⟩,
⟨u41,u89,u593,[f2,f17,f1193,f2377]⟩,
⟨u41,u89,u601,[f69401]⟩,
⟨u41,u89,u617,[f2,f91494049]⟩,
⟨u41,u89,u641,[f73,f97,f379913]⟩,
⟨u41,u89,u673,[f2,f17,f521]⟩,
⟨u41,u89,u761,[f17]⟩,
⟨u41,u89,u769,[f2]⟩,
⟨u41,u89,u809,[]⟩,
⟨u41,u89,u857,[f137]⟩,
⟨u41,u89,u881,[f2]⟩,
⟨u41,u89,u929,[f2]⟩,
⟨u41,u89,u937,[]⟩,
⟨u41,u89,u953,[f2,f28097,f106217]⟩,
⟨u41,u89,u977,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t14c2 : t14c2.all Tiny.test=true := by decide +kernel
def t14c3 : List Tiny := [⟨u41,u89,u1009,[f577]⟩,
⟨u41,u89,u1033,[]⟩,
⟨u41,u89,u1049,[]⟩,
⟨u41,u89,u1097,[]⟩,
⟨u41,u89,u1129,[]⟩,
⟨u41,u89,u1153,[f2]⟩,
⟨u41,u89,u1193,[]⟩,
⟨u41,u89,u1201,[]⟩,
⟨u41,u89,u1217,[f137]⟩,
⟨u41,u89,u1249,[f13368715675201]⟩,
⟨u41,u89,u1289,[]⟩,
⟨u41,u89,u1297,[f2]⟩,
⟨u41,u89,u1321,[]⟩,
⟨u41,u89,u1361,[]⟩,
⟨u41,u89,u1409,[]⟩,
⟨u41,u89,u1433,[]⟩,
⟨u41,u89,u1481,[]⟩,
⟨u41,u89,u1489,[]⟩,
⟨u41,u89,u1553,[]⟩,
⟨u41,u89,u1601,[]⟩,
⟨u41,u89,u1609,[]⟩,
⟨u41,u89,u1657,[]⟩,
⟨u41,u89,u1697,[]⟩,
⟨u41,u89,u1721,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t14c3 : t14c3.all Tiny.test=true := by decide +kernel
def t14c4 : List Tiny := [⟨u41,u89,u1753,[]⟩,
⟨u41,u89,u1777,[]⟩,
⟨u41,u89,u1801,[]⟩,
⟨u41,u89,u1873,[]⟩,
⟨u41,u89,u1889,[]⟩,
⟨u41,u89,u1913,[]⟩,
⟨u41,u89,u1993,[]⟩,
⟨u41,u89,u2017,[]⟩,
⟨u41,u89,u2081,[]⟩,
⟨u41,u89,u2089,[]⟩,
⟨u41,u89,u2113,[]⟩,
⟨u41,u89,u2129,[]⟩,
⟨u41,u89,u2137,[]⟩,
⟨u41,u89,u2153,[]⟩,
⟨u41,u89,u2161,[]⟩,
⟨u41,u89,u2273,[]⟩,
⟨u41,u89,u2281,[]⟩,
⟨u41,u89,u2297,[]⟩,
⟨u41,u89,u2377,[]⟩,
⟨u41,u89,u2393,[]⟩,
⟨u41,u89,u2417,[f113]⟩,
⟨u41,u89,u2441,[]⟩,
⟨u41,u89,u2473,[]⟩,
⟨u41,u89,u2521,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t14c4 : t14c4.all Tiny.test=true := by decide +kernel
def t14c5 : List Tiny := [⟨u41,u89,u2593,[]⟩,
⟨u41,u89,u2609,[]⟩,
⟨u41,u89,u2617,[]⟩,
⟨u41,u89,u2633,[]⟩,
⟨u41,u89,u2657,[]⟩,
⟨u41,u89,u2689,[]⟩,
⟨u41,u89,u2713,[]⟩,
⟨u41,u89,u2729,[]⟩,
⟨u41,u89,u2753,[f2]⟩,
⟨u41,u89,u2777,[]⟩,
⟨u41,u89,u2801,[]⟩,
⟨u41,u89,u2833,[]⟩,
⟨u41,u89,u2857,[f2]⟩,
⟨u41,u97,u401,[f2,f2113,f7321,f113921,f194569,f286078761483881929]⟩,
⟨u41,u97,u409,[f2,f17]⟩,
⟨u41,u97,u433,[f2,f7369,f196807969,f37034327357449]⟩,
⟨u41,u97,u449,[f2,f17,f137,f193,f363889,f9929931902465401]⟩,
⟨u41,u97,u457,[f2,f17,f137,f55113116259756353]⟩,
⟨u41,u97,u521,[f17,f233,f16657]⟩,
⟨u41,u97,u569,[f2,f601]⟩,
⟨u41,u97,u577,[f2,f17,f308849,f187557158879070649]⟩,
⟨u41,u97,u593,[f2,f193,f15137]⟩,
⟨u41,u97,u601,[]⟩,
⟨u41,u97,u617,[f2,f17,f14929]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t14c5 : t14c5.all Tiny.test=true := by decide +kernel
def vals14 := ((t14c0.map Tiny.value++(t14c1.map Tiny.value++t14c2.map Tiny.value))++(t14c3.map Tiny.value++(t14c4.map Tiny.value++t14c5.map Tiny.value)))
theorem all14 : ∀ d∈vals14,ExcludesDivisor d := (append_table (append_table (tabulated ok_t14c0) (append_table (tabulated ok_t14c1) (tabulated ok_t14c2))) (append_table (tabulated ok_t14c3) (append_table (tabulated ok_t14c4) (tabulated ok_t14c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t15c0 : List Tiny := [⟨u41,u97,u641,[]⟩,
⟨u41,u97,u673,[f2,f17]⟩,
⟨u41,u97,u761,[]⟩,
⟨u41,u97,u769,[f241,f18593]⟩,
⟨u41,u97,u809,[f47417916544393]⟩,
⟨u41,u97,u857,[f2]⟩,
⟨u41,u97,u881,[f44633,f2620073]⟩,
⟨u41,u97,u929,[f2978129648365241]⟩,
⟨u41,u97,u937,[]⟩,
⟨u41,u97,u953,[]⟩,
⟨u41,u97,u977,[f2]⟩,
⟨u41,u97,u1009,[f16275463100150953]⟩,
⟨u41,u97,u1033,[]⟩,
⟨u41,u97,u1049,[]⟩,
⟨u41,u97,u1097,[]⟩,
⟨u41,u97,u1129,[f2,f17,f145633]⟩,
⟨u41,u97,u1153,[]⟩,
⟨u41,u97,u1193,[]⟩,
⟨u41,u97,u1201,[]⟩,
⟨u41,u97,u1217,[]⟩,
⟨u41,u97,u1249,[]⟩,
⟨u41,u97,u1289,[]⟩,
⟨u41,u97,u1297,[f2]⟩,
⟨u41,u97,u1321,[f3054553292368849]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t15c0 : t15c0.all Tiny.test=true := by decide +kernel
def t15c1 : List Tiny := [⟨u41,u97,u1361,[f15902030639226169]⟩,
⟨u41,u97,u1409,[]⟩,
⟨u41,u97,u1433,[f17,f113,f24287068319681]⟩,
⟨u41,u97,u1481,[]⟩,
⟨u41,u97,u1489,[]⟩,
⟨u41,u97,u1553,[]⟩,
⟨u41,u97,u1601,[f653617]⟩,
⟨u41,u97,u1609,[]⟩,
⟨u41,u97,u1657,[]⟩,
⟨u41,u97,u1697,[]⟩,
⟨u41,u97,u1721,[]⟩,
⟨u41,u97,u1753,[]⟩,
⟨u41,u97,u1777,[]⟩,
⟨u41,u97,u1801,[f17]⟩,
⟨u41,u97,u1873,[]⟩,
⟨u41,u97,u1889,[]⟩,
⟨u41,u97,u1913,[]⟩,
⟨u41,u97,u1993,[]⟩,
⟨u41,u97,u2017,[]⟩,
⟨u41,u97,u2081,[]⟩,
⟨u41,u97,u2089,[]⟩,
⟨u41,u97,u2113,[]⟩,
⟨u41,u97,u2129,[]⟩,
⟨u41,u97,u2137,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t15c1 : t15c1.all Tiny.test=true := by decide +kernel
def t15c2 : List Tiny := [⟨u41,u97,u2153,[]⟩,
⟨u41,u97,u2161,[]⟩,
⟨u41,u97,u2273,[]⟩,
⟨u41,u97,u2281,[]⟩,
⟨u41,u97,u2297,[]⟩,
⟨u41,u97,u2377,[]⟩,
⟨u41,u97,u2393,[]⟩,
⟨u41,u97,u2417,[]⟩,
⟨u41,u97,u2441,[]⟩,
⟨u41,u97,u2473,[]⟩,
⟨u41,u97,u2521,[]⟩,
⟨u41,u97,u2593,[]⟩,
⟨u41,u97,u2609,[]⟩,
⟨u41,u97,u2617,[]⟩,
⟨u41,u97,u2633,[]⟩,
⟨u41,u97,u2657,[]⟩,
⟨u41,u97,u2689,[]⟩,
⟨u41,u97,u2713,[]⟩,
⟨u41,u97,u2729,[]⟩,
⟨u41,u113,u337,[f2,f17,f137,f433,f3169,f13009,f7714085271996617,f555492702153228361]⟩,
⟨u41,u113,u353,[f2,f457,f3361,f347201,f468631607136677993]⟩,
⟨u41,u113,u401,[f17,f1433,f47299817]⟩,
⟨u41,u113,u409,[f2,f17,f1489]⟩,
⟨u41,u113,u433,[f17,f12732468782265289]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t15c2 : t15c2.all Tiny.test=true := by decide +kernel
def t15c3 : List Tiny := [⟨u41,u113,u449,[f2,f23297,f309665783378744777]⟩,
⟨u41,u113,u457,[f2,f17,f97]⟩,
⟨u41,u113,u521,[f977]⟩,
⟨u41,u113,u569,[f4441529,f13064089]⟩,
⟨u41,u113,u577,[f353,f857]⟩,
⟨u41,u113,u593,[f2,f17,f193,f7537]⟩,
⟨u41,u113,u601,[f401]⟩,
⟨u41,u113,u617,[f2,f5641]⟩,
⟨u41,u113,u641,[f17,f473089]⟩,
⟨u41,u113,u673,[f17,f73]⟩,
⟨u41,u113,u761,[f2]⟩,
⟨u41,u113,u769,[f73]⟩,
⟨u41,u113,u809,[f1137905521443409]⟩,
⟨u41,u113,u857,[]⟩,
⟨u41,u113,u881,[f257]⟩,
⟨u41,u113,u929,[]⟩,
⟨u41,u113,u937,[]⟩,
⟨u41,u113,u953,[f66664441]⟩,
⟨u41,u113,u977,[f17]⟩,
⟨u41,u113,u1009,[]⟩,
⟨u41,u113,u1033,[f1657]⟩,
⟨u41,u113,u1049,[]⟩,
⟨u41,u113,u1097,[f2377]⟩,
⟨u41,u113,u1129,[f2191523986771057]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t15c3 : t15c3.all Tiny.test=true := by decide +kernel
def t15c4 : List Tiny := [⟨u41,u113,u1153,[f4889]⟩,
⟨u41,u113,u1193,[]⟩,
⟨u41,u113,u1201,[]⟩,
⟨u41,u113,u1217,[]⟩,
⟨u41,u113,u1249,[]⟩,
⟨u41,u113,u1289,[]⟩,
⟨u41,u113,u1297,[]⟩,
⟨u41,u113,u1321,[]⟩,
⟨u41,u113,u1361,[]⟩,
⟨u41,u113,u1409,[]⟩,
⟨u41,u113,u1433,[f2]⟩,
⟨u41,u113,u1481,[f641]⟩,
⟨u41,u113,u1489,[]⟩,
⟨u41,u113,u1553,[]⟩,
⟨u41,u113,u1601,[]⟩,
⟨u41,u113,u1609,[]⟩,
⟨u41,u113,u1657,[]⟩,
⟨u41,u113,u1697,[]⟩,
⟨u41,u113,u1721,[]⟩,
⟨u41,u113,u1753,[]⟩,
⟨u41,u113,u1777,[]⟩,
⟨u41,u113,u1801,[]⟩,
⟨u41,u113,u1873,[]⟩,
⟨u41,u113,u1889,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t15c4 : t15c4.all Tiny.test=true := by decide +kernel
def t15c5 : List Tiny := [⟨u41,u113,u1913,[]⟩,
⟨u41,u113,u1993,[]⟩,
⟨u41,u113,u2017,[]⟩,
⟨u41,u113,u2081,[]⟩,
⟨u41,u113,u2089,[]⟩,
⟨u41,u113,u2113,[]⟩,
⟨u41,u113,u2129,[]⟩,
⟨u41,u113,u2137,[]⟩,
⟨u41,u113,u2153,[]⟩,
⟨u41,u113,u2161,[]⟩,
⟨u41,u113,u2273,[]⟩,
⟨u41,u113,u2281,[]⟩,
⟨u41,u113,u2297,[]⟩,
⟨u41,u113,u2377,[]⟩,
⟨u41,u113,u2393,[]⟩,
⟨u41,u113,u2417,[]⟩,
⟨u41,u113,u2441,[]⟩,
⟨u41,u113,u2473,[]⟩,
⟨u41,u113,u2521,[]⟩,
⟨u41,u137,u281,[f2,f593,f13344318366176569,f425447068157380249]⟩,
⟨u41,u137,u313,[f17]⟩,
⟨u41,u137,u337,[f313,f314921097420913,f144489309337201313,f312637872464041409]⟩,
⟨u41,u137,u353,[f2,f22409]⟩,
⟨u41,u137,u401,[f2,f73,f213163824337566689]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t15c5 : t15c5.all Tiny.test=true := by decide +kernel
def vals15 := ((t15c0.map Tiny.value++(t15c1.map Tiny.value++t15c2.map Tiny.value))++(t15c3.map Tiny.value++(t15c4.map Tiny.value++t15c5.map Tiny.value)))
theorem all15 : ∀ d∈vals15,ExcludesDivisor d := (append_table (append_table (tabulated ok_t15c0) (append_table (tabulated ok_t15c1) (tabulated ok_t15c2))) (append_table (tabulated ok_t15c3) (append_table (tabulated ok_t15c4) (tabulated ok_t15c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t16c0 : List Tiny := [⟨u41,u137,u409,[f4721,f14258823069274921]⟩,
⟨u41,u137,u433,[]⟩,
⟨u41,u137,u449,[f2]⟩,
⟨u41,u137,u457,[f2]⟩,
⟨u41,u137,u521,[f113,f193]⟩,
⟨u41,u137,u569,[]⟩,
⟨u41,u137,u577,[f1997263525681,f49014119279611393]⟩,
⟨u41,u137,u593,[f113]⟩,
⟨u41,u137,u601,[]⟩,
⟨u41,u137,u617,[f17]⟩,
⟨u41,u137,u641,[]⟩,
⟨u41,u137,u673,[]⟩,
⟨u41,u137,u761,[f2,f17]⟩,
⟨u41,u137,u769,[]⟩,
⟨u41,u137,u809,[]⟩,
⟨u41,u137,u857,[]⟩,
⟨u41,u137,u881,[]⟩,
⟨u41,u137,u929,[]⟩,
⟨u41,u137,u937,[]⟩,
⟨u41,u137,u953,[]⟩,
⟨u41,u137,u977,[f13913]⟩,
⟨u41,u137,u1009,[f14177]⟩,
⟨u41,u137,u1033,[]⟩,
⟨u41,u137,u1049,[f1545097]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t16c0 : t16c0.all Tiny.test=true := by decide +kernel
def t16c1 : List Tiny := [⟨u41,u137,u1097,[]⟩,
⟨u41,u137,u1129,[f617]⟩,
⟨u41,u137,u1153,[]⟩,
⟨u41,u137,u1193,[]⟩,
⟨u41,u137,u1201,[]⟩,
⟨u41,u137,u1217,[]⟩,
⟨u41,u137,u1249,[]⟩,
⟨u41,u137,u1289,[]⟩,
⟨u41,u137,u1297,[]⟩,
⟨u41,u137,u1321,[]⟩,
⟨u41,u137,u1361,[]⟩,
⟨u41,u137,u1409,[]⟩,
⟨u41,u137,u1433,[]⟩,
⟨u41,u137,u1481,[]⟩,
⟨u41,u137,u1489,[]⟩,
⟨u41,u137,u1553,[]⟩,
⟨u41,u137,u1601,[]⟩,
⟨u41,u137,u1609,[]⟩,
⟨u41,u137,u1657,[]⟩,
⟨u41,u137,u1697,[]⟩,
⟨u41,u137,u1721,[]⟩,
⟨u41,u137,u1753,[]⟩,
⟨u41,u137,u1777,[]⟩,
⟨u41,u137,u1801,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t16c1 : t16c1.all Tiny.test=true := by decide +kernel
def t16c2 : List Tiny := [⟨u41,u137,u1873,[]⟩,
⟨u41,u137,u1889,[]⟩,
⟨u41,u137,u1913,[]⟩,
⟨u41,u137,u1993,[]⟩,
⟨u41,u137,u2017,[]⟩,
⟨u41,u137,u2081,[]⟩,
⟨u41,u137,u2089,[f97]⟩,
⟨u41,u137,u2113,[]⟩,
⟨u41,u137,u2129,[]⟩,
⟨u41,u137,u2137,[]⟩,
⟨u41,u137,u2153,[]⟩,
⟨u41,u137,u2161,[]⟩,
⟨u41,u137,u2273,[]⟩,
⟨u41,u137,u2281,[]⟩,
⟨u41,u137,u2297,[]⟩,
⟨u41,u193,u233,[f2,f17,f377213835890461313]⟩,
⟨u41,u193,u241,[f2,f257,f281,f782057]⟩,
⟨u41,u193,u257,[f2,f241,f42649]⟩,
⟨u41,u193,u281,[f97,f113,f4649]⟩,
⟨u41,u193,u313,[f2,f17,f158407866524478433]⟩,
⟨u41,u193,u337,[f17]⟩,
⟨u41,u193,u353,[]⟩,
⟨u41,u193,u401,[]⟩,
⟨u41,u193,u409,[f2,f4073]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t16c2 : t16c2.all Tiny.test=true := by decide +kernel
def t16c3 : List Tiny := [⟨u41,u193,u433,[f2]⟩,
⟨u41,u193,u449,[f2,f46789744555061929]⟩,
⟨u41,u193,u457,[f89,f23795392177748017]⟩,
⟨u41,u193,u521,[]⟩,
⟨u41,u193,u569,[f2]⟩,
⟨u41,u193,u577,[]⟩,
⟨u41,u193,u593,[f2]⟩,
⟨u41,u193,u601,[]⟩,
⟨u41,u193,u617,[f2]⟩,
⟨u41,u193,u641,[]⟩,
⟨u41,u193,u673,[f17]⟩,
⟨u41,u193,u761,[]⟩,
⟨u41,u193,u769,[]⟩,
⟨u41,u193,u809,[]⟩,
⟨u41,u193,u857,[f70849]⟩,
⟨u41,u193,u881,[]⟩,
⟨u41,u193,u929,[]⟩,
⟨u41,u193,u937,[]⟩,
⟨u41,u193,u953,[f17]⟩,
⟨u41,u193,u977,[]⟩,
⟨u41,u193,u1009,[]⟩,
⟨u41,u193,u1033,[]⟩,
⟨u41,u193,u1049,[]⟩,
⟨u41,u193,u1097,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t16c3 : t16c3.all Tiny.test=true := by decide +kernel
def t16c4 : List Tiny := [⟨u41,u193,u1129,[]⟩,
⟨u41,u193,u1153,[]⟩,
⟨u41,u193,u1193,[]⟩,
⟨u41,u193,u1201,[]⟩,
⟨u41,u193,u1217,[]⟩,
⟨u41,u193,u1249,[]⟩,
⟨u41,u193,u1289,[]⟩,
⟨u41,u193,u1297,[]⟩,
⟨u41,u193,u1321,[]⟩,
⟨u41,u193,u1361,[]⟩,
⟨u41,u193,u1409,[]⟩,
⟨u41,u193,u1433,[]⟩,
⟨u41,u193,u1481,[f271610748882001]⟩,
⟨u41,u193,u1489,[]⟩,
⟨u41,u193,u1553,[]⟩,
⟨u41,u193,u1601,[]⟩,
⟨u41,u193,u1609,[]⟩,
⟨u41,u193,u1657,[]⟩,
⟨u41,u193,u1697,[]⟩,
⟨u41,u193,u1721,[]⟩,
⟨u41,u193,u1753,[]⟩,
⟨u41,u193,u1777,[]⟩,
⟨u41,u193,u1801,[]⟩,
⟨u41,u193,u1873,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t16c4 : t16c4.all Tiny.test=true := by decide +kernel
def t16c5 : List Tiny := [⟨u41,u193,u1889,[]⟩,
⟨u41,u193,u1913,[]⟩,
⟨u41,u233,u241,[f1129]⟩,
⟨u41,u233,u257,[f2,f241]⟩,
⟨u41,u233,u281,[]⟩,
⟨u41,u233,u313,[f73,f438937,f496289]⟩,
⟨u41,u233,u337,[f2,f52249]⟩,
⟨u41,u233,u353,[f2,f113]⟩,
⟨u41,u233,u401,[f17,f73]⟩,
⟨u41,u233,u409,[f25673]⟩,
⟨u41,u233,u433,[f2]⟩,
⟨u41,u233,u449,[]⟩,
⟨u41,u233,u457,[]⟩,
⟨u41,u233,u521,[f17]⟩,
⟨u41,u233,u569,[]⟩,
⟨u41,u233,u577,[]⟩,
⟨u41,u233,u593,[]⟩,
⟨u41,u233,u601,[]⟩,
⟨u41,u233,u617,[]⟩,
⟨u41,u233,u641,[]⟩,
⟨u41,u233,u673,[]⟩,
⟨u41,u233,u761,[]⟩,
⟨u41,u233,u769,[]⟩,
⟨u41,u233,u809,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t16c5 : t16c5.all Tiny.test=true := by decide +kernel
def vals16 := ((t16c0.map Tiny.value++(t16c1.map Tiny.value++t16c2.map Tiny.value))++(t16c3.map Tiny.value++(t16c4.map Tiny.value++t16c5.map Tiny.value)))
theorem all16 : ∀ d∈vals16,ExcludesDivisor d := (append_table (append_table (tabulated ok_t16c0) (append_table (tabulated ok_t16c1) (tabulated ok_t16c2))) (append_table (tabulated ok_t16c3) (append_table (tabulated ok_t16c4) (tabulated ok_t16c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t17c0 : List Tiny := [⟨u41,u233,u857,[]⟩,
⟨u41,u233,u881,[]⟩,
⟨u41,u233,u929,[]⟩,
⟨u41,u233,u937,[]⟩,
⟨u41,u233,u953,[]⟩,
⟨u41,u233,u977,[]⟩,
⟨u41,u233,u1009,[]⟩,
⟨u41,u233,u1033,[]⟩,
⟨u41,u233,u1049,[]⟩,
⟨u41,u233,u1097,[]⟩,
⟨u41,u233,u1129,[]⟩,
⟨u41,u233,u1153,[]⟩,
⟨u41,u233,u1193,[]⟩,
⟨u41,u233,u1201,[]⟩,
⟨u41,u233,u1217,[]⟩,
⟨u41,u233,u1249,[]⟩,
⟨u41,u233,u1289,[]⟩,
⟨u41,u233,u1297,[]⟩,
⟨u41,u233,u1321,[]⟩,
⟨u41,u233,u1361,[]⟩,
⟨u41,u233,u1409,[]⟩,
⟨u41,u233,u1433,[]⟩,
⟨u41,u233,u1481,[]⟩,
⟨u41,u233,u1489,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t17c0 : t17c0.all Tiny.test=true := by decide +kernel
def t17c1 : List Tiny := [⟨u41,u233,u1553,[]⟩,
⟨u41,u233,u1601,[]⟩,
⟨u41,u233,u1609,[]⟩,
⟨u41,u233,u1657,[]⟩,
⟨u41,u233,u1697,[]⟩,
⟨u41,u233,u1721,[]⟩,
⟨u41,u233,u1753,[]⟩,
⟨u41,u241,u257,[f17,f193]⟩,
⟨u41,u241,u281,[]⟩,
⟨u41,u241,u313,[f73,f1803001]⟩,
⟨u41,u241,u337,[]⟩,
⟨u41,u241,u353,[f89,f255474379470473]⟩,
⟨u41,u241,u401,[]⟩,
⟨u41,u241,u409,[]⟩,
⟨u41,u241,u433,[]⟩,
⟨u41,u241,u449,[]⟩,
⟨u41,u241,u457,[]⟩,
⟨u41,u241,u521,[]⟩,
⟨u41,u241,u569,[]⟩,
⟨u41,u241,u577,[]⟩,
⟨u41,u241,u593,[]⟩,
⟨u41,u241,u601,[f8209]⟩,
⟨u41,u241,u617,[f29612211150209]⟩,
⟨u41,u241,u641,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t17c1 : t17c1.all Tiny.test=true := by decide +kernel
def t17c2 : List Tiny := [⟨u41,u241,u673,[]⟩,
⟨u41,u241,u761,[]⟩,
⟨u41,u241,u769,[]⟩,
⟨u41,u241,u809,[]⟩,
⟨u41,u241,u857,[]⟩,
⟨u41,u241,u881,[]⟩,
⟨u41,u241,u929,[]⟩,
⟨u41,u241,u937,[]⟩,
⟨u41,u241,u953,[]⟩,
⟨u41,u241,u977,[]⟩,
⟨u41,u241,u1009,[]⟩,
⟨u41,u241,u1033,[]⟩,
⟨u41,u241,u1049,[]⟩,
⟨u41,u241,u1097,[]⟩,
⟨u41,u241,u1129,[]⟩,
⟨u41,u241,u1153,[f2]⟩,
⟨u41,u241,u1193,[]⟩,
⟨u41,u241,u1201,[]⟩,
⟨u41,u241,u1217,[]⟩,
⟨u41,u241,u1249,[]⟩,
⟨u41,u241,u1289,[]⟩,
⟨u41,u241,u1297,[]⟩,
⟨u41,u241,u1321,[]⟩,
⟨u41,u241,u1361,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t17c2 : t17c2.all Tiny.test=true := by decide +kernel
def t17c3 : List Tiny := [⟨u41,u241,u1409,[]⟩,
⟨u41,u241,u1433,[]⟩,
⟨u41,u241,u1481,[]⟩,
⟨u41,u241,u1489,[]⟩,
⟨u41,u241,u1553,[]⟩,
⟨u41,u241,u1601,[]⟩,
⟨u41,u241,u1609,[]⟩,
⟨u41,u241,u1657,[]⟩,
⟨u41,u241,u1697,[]⟩,
⟨u41,u241,u1721,[]⟩,
⟨u41,u257,u281,[f17,f569,f1049]⟩,
⟨u41,u257,u313,[]⟩,
⟨u41,u257,u337,[f2]⟩,
⟨u41,u257,u353,[f6610601]⟩,
⟨u41,u257,u401,[]⟩,
⟨u41,u257,u409,[f2]⟩,
⟨u41,u257,u433,[]⟩,
⟨u41,u257,u449,[f2]⟩,
⟨u41,u257,u457,[f241,f13487724242053169]⟩,
⟨u41,u257,u521,[]⟩,
⟨u41,u257,u569,[f2]⟩,
⟨u41,u257,u577,[]⟩,
⟨u41,u257,u593,[f73,f89]⟩,
⟨u41,u257,u601,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t17c3 : t17c3.all Tiny.test=true := by decide +kernel
def t17c4 : List Tiny := [⟨u41,u257,u617,[]⟩,
⟨u41,u257,u641,[]⟩,
⟨u41,u257,u673,[]⟩,
⟨u41,u257,u761,[]⟩,
⟨u41,u257,u769,[]⟩,
⟨u41,u257,u809,[f1402938376572193]⟩,
⟨u41,u257,u857,[]⟩,
⟨u41,u257,u881,[]⟩,
⟨u41,u257,u929,[]⟩,
⟨u41,u257,u937,[]⟩,
⟨u41,u257,u953,[]⟩,
⟨u41,u257,u977,[]⟩,
⟨u41,u257,u1009,[]⟩,
⟨u41,u257,u1033,[]⟩,
⟨u41,u257,u1049,[]⟩,
⟨u41,u257,u1097,[]⟩,
⟨u41,u257,u1129,[]⟩,
⟨u41,u257,u1153,[]⟩,
⟨u41,u257,u1193,[]⟩,
⟨u41,u257,u1201,[]⟩,
⟨u41,u257,u1217,[]⟩,
⟨u41,u257,u1249,[]⟩,
⟨u41,u257,u1289,[]⟩,
⟨u41,u257,u1297,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t17c4 : t17c4.all Tiny.test=true := by decide +kernel
def t17c5 : List Tiny := [⟨u41,u257,u1321,[]⟩,
⟨u41,u257,u1361,[]⟩,
⟨u41,u257,u1409,[]⟩,
⟨u41,u257,u1433,[]⟩,
⟨u41,u257,u1481,[]⟩,
⟨u41,u257,u1489,[]⟩,
⟨u41,u257,u1553,[]⟩,
⟨u41,u257,u1601,[]⟩,
⟨u41,u257,u1609,[]⟩,
⟨u41,u257,u1657,[]⟩,
⟨u41,u281,u313,[]⟩,
⟨u41,u281,u337,[f89]⟩,
⟨u41,u281,u353,[]⟩,
⟨u41,u281,u401,[]⟩,
⟨u41,u281,u409,[]⟩,
⟨u41,u281,u433,[f5143193098464721]⟩,
⟨u41,u281,u449,[]⟩,
⟨u41,u281,u457,[f2]⟩,
⟨u41,u281,u521,[]⟩,
⟨u41,u281,u569,[]⟩,
⟨u41,u281,u577,[]⟩,
⟨u41,u281,u593,[]⟩,
⟨u41,u281,u601,[f2]⟩,
⟨u41,u281,u617,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t17c5 : t17c5.all Tiny.test=true := by decide +kernel
def vals17 := ((t17c0.map Tiny.value++(t17c1.map Tiny.value++t17c2.map Tiny.value))++(t17c3.map Tiny.value++(t17c4.map Tiny.value++t17c5.map Tiny.value)))
theorem all17 : ∀ d∈vals17,ExcludesDivisor d := (append_table (append_table (tabulated ok_t17c0) (append_table (tabulated ok_t17c1) (tabulated ok_t17c2))) (append_table (tabulated ok_t17c3) (append_table (tabulated ok_t17c4) (tabulated ok_t17c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t18c0 : List Tiny := [⟨u41,u281,u641,[]⟩,
⟨u41,u281,u673,[]⟩,
⟨u41,u281,u761,[]⟩,
⟨u41,u281,u769,[]⟩,
⟨u41,u281,u809,[]⟩,
⟨u41,u281,u857,[]⟩,
⟨u41,u281,u881,[]⟩,
⟨u41,u281,u929,[]⟩,
⟨u41,u281,u937,[]⟩,
⟨u41,u281,u953,[]⟩,
⟨u41,u281,u977,[]⟩,
⟨u41,u281,u1009,[]⟩,
⟨u41,u281,u1033,[]⟩,
⟨u41,u281,u1049,[]⟩,
⟨u41,u281,u1097,[]⟩,
⟨u41,u281,u1129,[]⟩,
⟨u41,u281,u1153,[]⟩,
⟨u41,u281,u1193,[]⟩,
⟨u41,u281,u1201,[]⟩,
⟨u41,u281,u1217,[]⟩,
⟨u41,u281,u1249,[]⟩,
⟨u41,u281,u1289,[]⟩,
⟨u41,u281,u1297,[]⟩,
⟨u41,u281,u1321,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t18c0 : t18c0.all Tiny.test=true := by decide +kernel
def t18c1 : List Tiny := [⟨u41,u281,u1361,[]⟩,
⟨u41,u281,u1409,[]⟩,
⟨u41,u281,u1433,[]⟩,
⟨u41,u281,u1481,[]⟩,
⟨u41,u281,u1489,[]⟩,
⟨u41,u281,u1553,[]⟩,
⟨u41,u281,u1601,[]⟩,
⟨u41,u281,u1609,[f2]⟩,
⟨u41,u313,u337,[]⟩,
⟨u41,u313,u353,[]⟩,
⟨u41,u313,u401,[]⟩,
⟨u41,u313,u409,[]⟩,
⟨u41,u313,u433,[]⟩,
⟨u41,u313,u449,[]⟩,
⟨u41,u313,u457,[]⟩,
⟨u41,u313,u521,[]⟩,
⟨u41,u313,u569,[]⟩,
⟨u41,u313,u577,[]⟩,
⟨u41,u313,u593,[]⟩,
⟨u41,u313,u601,[]⟩,
⟨u41,u313,u617,[]⟩,
⟨u41,u313,u641,[]⟩,
⟨u41,u313,u673,[]⟩,
⟨u41,u313,u761,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t18c1 : t18c1.all Tiny.test=true := by decide +kernel
def t18c2 : List Tiny := [⟨u41,u313,u769,[]⟩,
⟨u41,u313,u809,[]⟩,
⟨u41,u313,u857,[]⟩,
⟨u41,u313,u881,[]⟩,
⟨u41,u313,u929,[f913889]⟩,
⟨u41,u313,u937,[]⟩,
⟨u41,u313,u953,[]⟩,
⟨u41,u313,u977,[]⟩,
⟨u41,u313,u1009,[]⟩,
⟨u41,u313,u1033,[]⟩,
⟨u41,u313,u1049,[]⟩,
⟨u41,u313,u1097,[]⟩,
⟨u41,u313,u1129,[]⟩,
⟨u41,u313,u1153,[]⟩,
⟨u41,u313,u1193,[]⟩,
⟨u41,u313,u1201,[]⟩,
⟨u41,u313,u1217,[]⟩,
⟨u41,u313,u1249,[]⟩,
⟨u41,u313,u1289,[]⟩,
⟨u41,u313,u1297,[]⟩,
⟨u41,u313,u1321,[]⟩,
⟨u41,u313,u1361,[]⟩,
⟨u41,u313,u1409,[f3041]⟩,
⟨u41,u313,u1433,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t18c2 : t18c2.all Tiny.test=true := by decide +kernel
def t18c3 : List Tiny := [⟨u41,u313,u1481,[]⟩,
⟨u41,u313,u1489,[]⟩,
⟨u41,u337,u353,[]⟩,
⟨u41,u337,u401,[]⟩,
⟨u41,u337,u409,[]⟩,
⟨u41,u337,u433,[f13337]⟩,
⟨u41,u337,u449,[f2]⟩,
⟨u41,u337,u457,[]⟩,
⟨u41,u337,u521,[]⟩,
⟨u41,u337,u569,[]⟩,
⟨u41,u337,u577,[]⟩,
⟨u41,u337,u593,[]⟩,
⟨u41,u337,u601,[]⟩,
⟨u41,u337,u617,[]⟩,
⟨u41,u337,u641,[]⟩,
⟨u41,u337,u673,[]⟩,
⟨u41,u337,u761,[f17]⟩,
⟨u41,u337,u769,[]⟩,
⟨u41,u337,u809,[]⟩,
⟨u41,u337,u857,[]⟩,
⟨u41,u337,u881,[]⟩,
⟨u41,u337,u929,[]⟩,
⟨u41,u337,u937,[]⟩,
⟨u41,u337,u953,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t18c3 : t18c3.all Tiny.test=true := by decide +kernel
def t18c4 : List Tiny := [⟨u41,u337,u977,[]⟩,
⟨u41,u337,u1009,[]⟩,
⟨u41,u337,u1033,[]⟩,
⟨u41,u337,u1049,[]⟩,
⟨u41,u337,u1097,[]⟩,
⟨u41,u337,u1129,[]⟩,
⟨u41,u337,u1153,[]⟩,
⟨u41,u337,u1193,[]⟩,
⟨u41,u337,u1201,[]⟩,
⟨u41,u337,u1217,[]⟩,
⟨u41,u337,u1249,[]⟩,
⟨u41,u337,u1289,[]⟩,
⟨u41,u337,u1297,[]⟩,
⟨u41,u337,u1321,[]⟩,
⟨u41,u337,u1361,[]⟩,
⟨u41,u337,u1409,[]⟩,
⟨u41,u337,u1433,[]⟩,
⟨u41,u353,u401,[]⟩,
⟨u41,u353,u409,[]⟩,
⟨u41,u353,u433,[]⟩,
⟨u41,u353,u449,[]⟩,
⟨u41,u353,u457,[f17]⟩,
⟨u41,u353,u521,[]⟩,
⟨u41,u353,u569,[f521]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t18c4 : t18c4.all Tiny.test=true := by decide +kernel
def t18c5 : List Tiny := [⟨u41,u353,u577,[]⟩,
⟨u41,u353,u593,[]⟩,
⟨u41,u353,u601,[]⟩,
⟨u41,u353,u617,[]⟩,
⟨u41,u353,u641,[]⟩,
⟨u41,u353,u673,[]⟩,
⟨u41,u353,u761,[f3313]⟩,
⟨u41,u353,u769,[]⟩,
⟨u41,u353,u809,[]⟩,
⟨u41,u353,u857,[]⟩,
⟨u41,u353,u881,[]⟩,
⟨u41,u353,u929,[]⟩,
⟨u41,u353,u937,[]⟩,
⟨u41,u353,u953,[]⟩,
⟨u41,u353,u977,[]⟩,
⟨u41,u353,u1009,[]⟩,
⟨u41,u353,u1033,[]⟩,
⟨u41,u353,u1049,[]⟩,
⟨u41,u353,u1097,[]⟩,
⟨u41,u353,u1129,[]⟩,
⟨u41,u353,u1153,[]⟩,
⟨u41,u353,u1193,[]⟩,
⟨u41,u353,u1201,[]⟩,
⟨u41,u353,u1217,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t18c5 : t18c5.all Tiny.test=true := by decide +kernel
def vals18 := ((t18c0.map Tiny.value++(t18c1.map Tiny.value++t18c2.map Tiny.value))++(t18c3.map Tiny.value++(t18c4.map Tiny.value++t18c5.map Tiny.value)))
theorem all18 : ∀ d∈vals18,ExcludesDivisor d := (append_table (append_table (tabulated ok_t18c0) (append_table (tabulated ok_t18c1) (tabulated ok_t18c2))) (append_table (tabulated ok_t18c3) (append_table (tabulated ok_t18c4) (tabulated ok_t18c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t19c0 : List Tiny := [⟨u41,u353,u1249,[]⟩,
⟨u41,u353,u1289,[]⟩,
⟨u41,u353,u1297,[]⟩,
⟨u41,u353,u1321,[]⟩,
⟨u41,u353,u1361,[]⟩,
⟨u41,u353,u1409,[]⟩,
⟨u41,u353,u1433,[]⟩,
⟨u41,u401,u409,[]⟩,
⟨u41,u401,u433,[]⟩,
⟨u41,u401,u449,[]⟩,
⟨u41,u401,u457,[]⟩,
⟨u41,u401,u521,[]⟩,
⟨u41,u401,u569,[]⟩,
⟨u41,u401,u577,[]⟩,
⟨u41,u401,u593,[]⟩,
⟨u41,u401,u601,[]⟩,
⟨u41,u401,u617,[]⟩,
⟨u41,u401,u641,[]⟩,
⟨u41,u401,u673,[]⟩,
⟨u41,u401,u761,[]⟩,
⟨u41,u401,u769,[]⟩,
⟨u41,u401,u809,[]⟩,
⟨u41,u401,u857,[]⟩,
⟨u41,u401,u881,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t19c0 : t19c0.all Tiny.test=true := by decide +kernel
def t19c1 : List Tiny := [⟨u41,u401,u929,[]⟩,
⟨u41,u401,u937,[]⟩,
⟨u41,u401,u953,[]⟩,
⟨u41,u401,u977,[f2]⟩,
⟨u41,u401,u1009,[]⟩,
⟨u41,u401,u1033,[]⟩,
⟨u41,u401,u1049,[]⟩,
⟨u41,u401,u1097,[]⟩,
⟨u41,u401,u1129,[]⟩,
⟨u41,u401,u1153,[]⟩,
⟨u41,u401,u1193,[]⟩,
⟨u41,u401,u1201,[]⟩,
⟨u41,u401,u1217,[]⟩,
⟨u41,u401,u1249,[]⟩,
⟨u41,u401,u1289,[]⟩,
⟨u41,u401,u1297,[]⟩,
⟨u41,u401,u1321,[]⟩,
⟨u41,u409,u433,[]⟩,
⟨u41,u409,u449,[]⟩,
⟨u41,u409,u457,[]⟩,
⟨u41,u409,u521,[]⟩,
⟨u41,u409,u569,[]⟩,
⟨u41,u409,u577,[]⟩,
⟨u41,u409,u593,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t19c1 : t19c1.all Tiny.test=true := by decide +kernel
def t19c2 : List Tiny := [⟨u41,u409,u601,[]⟩,
⟨u41,u409,u617,[]⟩,
⟨u41,u409,u641,[]⟩,
⟨u41,u409,u673,[]⟩,
⟨u41,u409,u761,[]⟩,
⟨u41,u409,u769,[]⟩,
⟨u41,u409,u809,[]⟩,
⟨u41,u409,u857,[]⟩,
⟨u41,u409,u881,[]⟩,
⟨u41,u409,u929,[]⟩,
⟨u41,u409,u937,[]⟩,
⟨u41,u409,u953,[]⟩,
⟨u41,u409,u977,[]⟩,
⟨u41,u409,u1009,[]⟩,
⟨u41,u409,u1033,[]⟩,
⟨u41,u409,u1049,[]⟩,
⟨u41,u409,u1097,[]⟩,
⟨u41,u409,u1129,[]⟩,
⟨u41,u409,u1153,[]⟩,
⟨u41,u409,u1193,[]⟩,
⟨u41,u409,u1201,[]⟩,
⟨u41,u409,u1217,[]⟩,
⟨u41,u409,u1249,[]⟩,
⟨u41,u409,u1289,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t19c2 : t19c2.all Tiny.test=true := by decide +kernel
def t19c3 : List Tiny := [⟨u41,u409,u1297,[]⟩,
⟨u41,u409,u1321,[]⟩,
⟨u41,u433,u449,[]⟩,
⟨u41,u433,u457,[]⟩,
⟨u41,u433,u521,[]⟩,
⟨u41,u433,u569,[]⟩,
⟨u41,u433,u577,[]⟩,
⟨u41,u433,u593,[]⟩,
⟨u41,u433,u601,[]⟩,
⟨u41,u433,u617,[]⟩,
⟨u41,u433,u641,[]⟩,
⟨u41,u433,u673,[]⟩,
⟨u41,u433,u761,[]⟩,
⟨u41,u433,u769,[]⟩,
⟨u41,u433,u809,[]⟩,
⟨u41,u433,u857,[]⟩,
⟨u41,u433,u881,[]⟩,
⟨u41,u433,u929,[]⟩,
⟨u41,u433,u937,[]⟩,
⟨u41,u433,u953,[]⟩,
⟨u41,u433,u977,[]⟩,
⟨u41,u433,u1009,[]⟩,
⟨u41,u433,u1033,[]⟩,
⟨u41,u433,u1049,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t19c3 : t19c3.all Tiny.test=true := by decide +kernel
def t19c4 : List Tiny := [⟨u41,u433,u1097,[]⟩,
⟨u41,u433,u1129,[]⟩,
⟨u41,u433,u1153,[]⟩,
⟨u41,u433,u1193,[]⟩,
⟨u41,u433,u1201,[]⟩,
⟨u41,u433,u1217,[]⟩,
⟨u41,u433,u1249,[]⟩,
⟨u41,u433,u1289,[]⟩,
⟨u41,u433,u1297,[]⟩,
⟨u41,u449,u457,[]⟩,
⟨u41,u449,u521,[]⟩,
⟨u41,u449,u569,[]⟩,
⟨u41,u449,u577,[]⟩,
⟨u41,u449,u593,[]⟩,
⟨u41,u449,u601,[]⟩,
⟨u41,u449,u617,[]⟩,
⟨u41,u449,u641,[]⟩,
⟨u41,u449,u673,[]⟩,
⟨u41,u449,u761,[]⟩,
⟨u41,u449,u769,[]⟩,
⟨u41,u449,u809,[]⟩,
⟨u41,u449,u857,[]⟩,
⟨u41,u449,u881,[]⟩,
⟨u41,u449,u929,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t19c4 : t19c4.all Tiny.test=true := by decide +kernel
def t19c5 : List Tiny := [⟨u41,u449,u937,[]⟩,
⟨u41,u449,u953,[]⟩,
⟨u41,u449,u977,[]⟩,
⟨u41,u449,u1009,[]⟩,
⟨u41,u449,u1033,[]⟩,
⟨u41,u449,u1049,[]⟩,
⟨u41,u449,u1097,[]⟩,
⟨u41,u449,u1129,[]⟩,
⟨u41,u449,u1153,[]⟩,
⟨u41,u449,u1193,[]⟩,
⟨u41,u449,u1201,[]⟩,
⟨u41,u449,u1217,[]⟩,
⟨u41,u449,u1249,[]⟩,
⟨u41,u457,u521,[]⟩,
⟨u41,u457,u569,[]⟩,
⟨u41,u457,u577,[]⟩,
⟨u41,u457,u593,[]⟩,
⟨u41,u457,u601,[]⟩,
⟨u41,u457,u617,[]⟩,
⟨u41,u457,u641,[]⟩,
⟨u41,u457,u673,[]⟩,
⟨u41,u457,u761,[]⟩,
⟨u41,u457,u769,[]⟩,
⟨u41,u457,u809,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t19c5 : t19c5.all Tiny.test=true := by decide +kernel
def vals19 := ((t19c0.map Tiny.value++(t19c1.map Tiny.value++t19c2.map Tiny.value))++(t19c3.map Tiny.value++(t19c4.map Tiny.value++t19c5.map Tiny.value)))
theorem all19 : ∀ d∈vals19,ExcludesDivisor d := (append_table (append_table (tabulated ok_t19c0) (append_table (tabulated ok_t19c1) (tabulated ok_t19c2))) (append_table (tabulated ok_t19c3) (append_table (tabulated ok_t19c4) (tabulated ok_t19c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t20c0 : List Tiny := [⟨u41,u457,u857,[]⟩,
⟨u41,u457,u881,[]⟩,
⟨u41,u457,u929,[]⟩,
⟨u41,u457,u937,[]⟩,
⟨u41,u457,u953,[]⟩,
⟨u41,u457,u977,[]⟩,
⟨u41,u457,u1009,[]⟩,
⟨u41,u457,u1033,[]⟩,
⟨u41,u457,u1049,[]⟩,
⟨u41,u457,u1097,[]⟩,
⟨u41,u457,u1129,[]⟩,
⟨u41,u457,u1153,[]⟩,
⟨u41,u457,u1193,[]⟩,
⟨u41,u457,u1201,[]⟩,
⟨u41,u457,u1217,[]⟩,
⟨u41,u457,u1249,[]⟩,
⟨u41,u521,u569,[]⟩,
⟨u41,u521,u577,[]⟩,
⟨u41,u521,u593,[]⟩,
⟨u41,u521,u601,[]⟩,
⟨u41,u521,u617,[]⟩,
⟨u41,u521,u641,[]⟩,
⟨u41,u521,u673,[]⟩,
⟨u41,u521,u761,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t20c0 : t20c0.all Tiny.test=true := by decide +kernel
def t20c1 : List Tiny := [⟨u41,u521,u769,[]⟩,
⟨u41,u521,u809,[]⟩,
⟨u41,u521,u857,[]⟩,
⟨u41,u521,u881,[]⟩,
⟨u41,u521,u929,[]⟩,
⟨u41,u521,u937,[]⟩,
⟨u41,u521,u953,[]⟩,
⟨u41,u521,u977,[]⟩,
⟨u41,u521,u1009,[]⟩,
⟨u41,u521,u1033,[]⟩,
⟨u41,u521,u1049,[]⟩,
⟨u41,u521,u1097,[]⟩,
⟨u41,u521,u1129,[]⟩,
⟨u41,u521,u1153,[]⟩,
⟨u41,u569,u577,[]⟩,
⟨u41,u569,u593,[]⟩,
⟨u41,u569,u601,[]⟩,
⟨u41,u569,u617,[]⟩,
⟨u41,u569,u641,[]⟩,
⟨u41,u569,u673,[]⟩,
⟨u41,u569,u761,[]⟩,
⟨u41,u569,u769,[]⟩,
⟨u41,u569,u809,[]⟩,
⟨u41,u569,u857,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t20c1 : t20c1.all Tiny.test=true := by decide +kernel
def t20c2 : List Tiny := [⟨u41,u569,u881,[]⟩,
⟨u41,u569,u929,[]⟩,
⟨u41,u569,u937,[]⟩,
⟨u41,u569,u953,[]⟩,
⟨u41,u569,u977,[]⟩,
⟨u41,u569,u1009,[]⟩,
⟨u41,u569,u1033,[]⟩,
⟨u41,u569,u1049,[]⟩,
⟨u41,u569,u1097,[]⟩,
⟨u41,u569,u1129,[]⟩,
⟨u41,u577,u593,[]⟩,
⟨u41,u577,u601,[]⟩,
⟨u41,u577,u617,[]⟩,
⟨u41,u577,u641,[]⟩,
⟨u41,u577,u673,[]⟩,
⟨u41,u577,u761,[]⟩,
⟨u41,u577,u769,[]⟩,
⟨u41,u577,u809,[]⟩,
⟨u41,u577,u857,[]⟩,
⟨u41,u577,u881,[]⟩,
⟨u41,u577,u929,[]⟩,
⟨u41,u577,u937,[]⟩,
⟨u41,u577,u953,[]⟩,
⟨u41,u577,u977,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t20c2 : t20c2.all Tiny.test=true := by decide +kernel
def t20c3 : List Tiny := [⟨u41,u577,u1009,[]⟩,
⟨u41,u577,u1033,[]⟩,
⟨u41,u577,u1049,[]⟩,
⟨u41,u577,u1097,[]⟩,
⟨u41,u593,u601,[]⟩,
⟨u41,u593,u617,[]⟩,
⟨u41,u593,u641,[]⟩,
⟨u41,u593,u673,[]⟩,
⟨u41,u593,u761,[]⟩,
⟨u41,u593,u769,[]⟩,
⟨u41,u593,u809,[]⟩,
⟨u41,u593,u857,[]⟩,
⟨u41,u593,u881,[]⟩,
⟨u41,u593,u929,[]⟩,
⟨u41,u593,u937,[]⟩,
⟨u41,u593,u953,[]⟩,
⟨u41,u593,u977,[]⟩,
⟨u41,u593,u1009,[]⟩,
⟨u41,u593,u1033,[]⟩,
⟨u41,u593,u1049,[]⟩,
⟨u41,u593,u1097,[]⟩,
⟨u41,u601,u617,[]⟩,
⟨u41,u601,u641,[]⟩,
⟨u41,u601,u673,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t20c3 : t20c3.all Tiny.test=true := by decide +kernel
def t20c4 : List Tiny := [⟨u41,u601,u761,[]⟩,
⟨u41,u601,u769,[]⟩,
⟨u41,u601,u809,[]⟩,
⟨u41,u601,u857,[]⟩,
⟨u41,u601,u881,[]⟩,
⟨u41,u601,u929,[]⟩,
⟨u41,u601,u937,[]⟩,
⟨u41,u601,u953,[]⟩,
⟨u41,u601,u977,[]⟩,
⟨u41,u601,u1009,[]⟩,
⟨u41,u601,u1033,[]⟩,
⟨u41,u601,u1049,[]⟩,
⟨u41,u601,u1097,[]⟩,
⟨u41,u617,u641,[]⟩,
⟨u41,u617,u673,[]⟩,
⟨u41,u617,u761,[]⟩,
⟨u41,u617,u769,[]⟩,
⟨u41,u617,u809,[]⟩,
⟨u41,u617,u857,[]⟩,
⟨u41,u617,u881,[]⟩,
⟨u41,u617,u929,[]⟩,
⟨u41,u617,u937,[]⟩,
⟨u41,u617,u953,[]⟩,
⟨u41,u617,u977,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t20c4 : t20c4.all Tiny.test=true := by decide +kernel
def t20c5 : List Tiny := [⟨u41,u617,u1009,[]⟩,
⟨u41,u617,u1033,[]⟩,
⟨u41,u617,u1049,[]⟩,
⟨u41,u641,u673,[]⟩,
⟨u41,u641,u761,[]⟩,
⟨u41,u641,u769,[]⟩,
⟨u41,u641,u809,[]⟩,
⟨u41,u641,u857,[]⟩,
⟨u41,u641,u881,[]⟩,
⟨u41,u641,u929,[]⟩,
⟨u41,u641,u937,[]⟩,
⟨u41,u641,u953,[]⟩,
⟨u41,u641,u977,[]⟩,
⟨u41,u641,u1009,[]⟩,
⟨u41,u641,u1033,[]⟩,
⟨u41,u641,u1049,[]⟩,
⟨u41,u673,u761,[]⟩,
⟨u41,u673,u769,[]⟩,
⟨u41,u673,u809,[]⟩,
⟨u41,u673,u857,[]⟩,
⟨u41,u673,u881,[]⟩,
⟨u41,u673,u929,[]⟩,
⟨u41,u673,u937,[]⟩,
⟨u41,u673,u953,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t20c5 : t20c5.all Tiny.test=true := by decide +kernel
def vals20 := ((t20c0.map Tiny.value++(t20c1.map Tiny.value++t20c2.map Tiny.value))++(t20c3.map Tiny.value++(t20c4.map Tiny.value++t20c5.map Tiny.value)))
theorem all20 : ∀ d∈vals20,ExcludesDivisor d := (append_table (append_table (tabulated ok_t20c0) (append_table (tabulated ok_t20c1) (tabulated ok_t20c2))) (append_table (tabulated ok_t20c3) (append_table (tabulated ok_t20c4) (tabulated ok_t20c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t21c0 : List Tiny := [⟨u41,u673,u977,[]⟩,
⟨u41,u673,u1009,[]⟩,
⟨u41,u673,u1033,[]⟩,
⟨u41,u761,u769,[]⟩,
⟨u41,u761,u809,[]⟩,
⟨u41,u761,u857,[]⟩,
⟨u41,u761,u881,[]⟩,
⟨u41,u761,u929,[]⟩,
⟨u41,u761,u937,[]⟩,
⟨u41,u761,u953,[]⟩,
⟨u41,u761,u977,[]⟩,
⟨u41,u769,u809,[]⟩,
⟨u41,u769,u857,[]⟩,
⟨u41,u769,u881,[]⟩,
⟨u41,u769,u929,[]⟩,
⟨u41,u769,u937,[]⟩,
⟨u41,u769,u953,[]⟩,
⟨u41,u809,u857,[]⟩,
⟨u41,u809,u881,[]⟩,
⟨u41,u809,u929,[]⟩,
⟨u41,u809,u937,[]⟩,
⟨u41,u857,u881,[]⟩,
⟨u73,u89,u241,[f2,f17,f41,f97,f353,f769]⟩,
⟨u73,u89,u257,[f2,f97,f113,f11429497,f1521291090533057]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t21c0 : t21c0.all Tiny.test=true := by decide +kernel
def t21c1 : List Tiny := [⟨u73,u89,u281,[f2,f17,f41,f337,f1201,f6857]⟩,
⟨u73,u89,u313,[f2,f795262230365513]⟩,
⟨u73,u89,u337,[f2,f17,f113]⟩,
⟨u73,u89,u353,[f2,f193,f2441,f4481]⟩,
⟨u73,u89,u401,[f3881]⟩,
⟨u73,u89,u409,[f57652174051450361]⟩,
⟨u73,u89,u433,[f2]⟩,
⟨u73,u89,u449,[f1697]⟩,
⟨u73,u89,u457,[]⟩,
⟨u73,u89,u521,[]⟩,
⟨u73,u89,u569,[]⟩,
⟨u73,u89,u577,[]⟩,
⟨u73,u89,u593,[f2,f1302233]⟩,
⟨u73,u89,u601,[]⟩,
⟨u73,u89,u617,[]⟩,
⟨u73,u89,u641,[f433]⟩,
⟨u73,u89,u673,[f401]⟩,
⟨u73,u89,u761,[]⟩,
⟨u73,u89,u769,[]⟩,
⟨u73,u89,u809,[f17,f281,f56569]⟩,
⟨u73,u89,u857,[]⟩,
⟨u73,u89,u881,[]⟩,
⟨u73,u89,u929,[]⟩,
⟨u73,u89,u937,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t21c1 : t21c1.all Tiny.test=true := by decide +kernel
def t21c2 : List Tiny := [⟨u73,u89,u953,[]⟩,
⟨u73,u89,u977,[]⟩,
⟨u73,u89,u1009,[f27529]⟩,
⟨u73,u89,u1033,[]⟩,
⟨u73,u89,u1049,[]⟩,
⟨u73,u89,u1097,[]⟩,
⟨u73,u89,u1129,[]⟩,
⟨u73,u89,u1153,[]⟩,
⟨u73,u89,u1193,[]⟩,
⟨u73,u89,u1201,[f2]⟩,
⟨u73,u89,u1217,[]⟩,
⟨u73,u89,u1249,[]⟩,
⟨u73,u89,u1289,[]⟩,
⟨u73,u89,u1297,[]⟩,
⟨u73,u89,u1321,[]⟩,
⟨u73,u89,u1361,[]⟩,
⟨u73,u89,u1409,[]⟩,
⟨u73,u89,u1433,[]⟩,
⟨u73,u89,u1481,[f794953]⟩,
⟨u73,u89,u1489,[]⟩,
⟨u73,u89,u1553,[]⟩,
⟨u73,u89,u1601,[]⟩,
⟨u73,u89,u1609,[]⟩,
⟨u73,u89,u1657,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t21c2 : t21c2.all Tiny.test=true := by decide +kernel
def t21c3 : List Tiny := [⟨u73,u89,u1697,[]⟩,
⟨u73,u89,u1721,[f2]⟩,
⟨u73,u89,u1753,[]⟩,
⟨u73,u89,u1777,[]⟩,
⟨u73,u89,u1801,[]⟩,
⟨u73,u89,u1873,[]⟩,
⟨u73,u89,u1889,[]⟩,
⟨u73,u89,u1913,[]⟩,
⟨u73,u89,u1993,[]⟩,
⟨u73,u89,u2017,[]⟩,
⟨u73,u89,u2081,[]⟩,
⟨u73,u89,u2089,[]⟩,
⟨u73,u89,u2113,[]⟩,
⟨u73,u89,u2129,[]⟩,
⟨u73,u89,u2137,[]⟩,
⟨u73,u97,u233,[f2,f17,f1097,f14489,f260569]⟩,
⟨u73,u97,u241,[f2,f17,f353,f641,f11748689,f41726212322077081]⟩,
⟨u73,u97,u257,[f2,f186889]⟩,
⟨u73,u97,u281,[f2,f89,f1297]⟩,
⟨u73,u97,u313,[f2]⟩,
⟨u73,u97,u337,[f177678205241187737]⟩,
⟨u73,u97,u353,[f17]⟩,
⟨u73,u97,u401,[f2,f673]⟩,
⟨u73,u97,u409,[f41107743648359009]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t21c3 : t21c3.all Tiny.test=true := by decide +kernel
def t21c4 : List Tiny := [⟨u73,u97,u433,[f137,f593]⟩,
⟨u73,u97,u449,[f2]⟩,
⟨u73,u97,u457,[]⟩,
⟨u73,u97,u521,[f2,f33430132410048001]⟩,
⟨u73,u97,u569,[f2,f257]⟩,
⟨u73,u97,u577,[]⟩,
⟨u73,u97,u593,[f337]⟩,
⟨u73,u97,u601,[]⟩,
⟨u73,u97,u617,[]⟩,
⟨u73,u97,u641,[]⟩,
⟨u73,u97,u673,[]⟩,
⟨u73,u97,u761,[]⟩,
⟨u73,u97,u769,[f2]⟩,
⟨u73,u97,u809,[]⟩,
⟨u73,u97,u857,[]⟩,
⟨u73,u97,u881,[]⟩,
⟨u73,u97,u929,[]⟩,
⟨u73,u97,u937,[]⟩,
⟨u73,u97,u953,[f41]⟩,
⟨u73,u97,u977,[]⟩,
⟨u73,u97,u1009,[]⟩,
⟨u73,u97,u1033,[]⟩,
⟨u73,u97,u1049,[]⟩,
⟨u73,u97,u1097,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t21c4 : t21c4.all Tiny.test=true := by decide +kernel
def t21c5 : List Tiny := [⟨u73,u97,u1129,[]⟩,
⟨u73,u97,u1153,[]⟩,
⟨u73,u97,u1193,[]⟩,
⟨u73,u97,u1201,[]⟩,
⟨u73,u97,u1217,[]⟩,
⟨u73,u97,u1249,[]⟩,
⟨u73,u97,u1289,[]⟩,
⟨u73,u97,u1297,[]⟩,
⟨u73,u97,u1321,[]⟩,
⟨u73,u97,u1361,[]⟩,
⟨u73,u97,u1409,[]⟩,
⟨u73,u97,u1433,[]⟩,
⟨u73,u97,u1481,[]⟩,
⟨u73,u97,u1489,[]⟩,
⟨u73,u97,u1553,[]⟩,
⟨u73,u97,u1601,[f2]⟩,
⟨u73,u97,u1609,[]⟩,
⟨u73,u97,u1657,[]⟩,
⟨u73,u97,u1697,[]⟩,
⟨u73,u97,u1721,[]⟩,
⟨u73,u97,u1753,[]⟩,
⟨u73,u97,u1777,[]⟩,
⟨u73,u97,u1801,[]⟩,
⟨u73,u97,u1873,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t21c5 : t21c5.all Tiny.test=true := by decide +kernel
def vals21 := ((t21c0.map Tiny.value++(t21c1.map Tiny.value++t21c2.map Tiny.value))++(t21c3.map Tiny.value++(t21c4.map Tiny.value++t21c5.map Tiny.value)))
theorem all21 : ∀ d∈vals21,ExcludesDivisor d := (append_table (append_table (tabulated ok_t21c0) (append_table (tabulated ok_t21c1) (tabulated ok_t21c2))) (append_table (tabulated ok_t21c3) (append_table (tabulated ok_t21c4) (tabulated ok_t21c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t22c0 : List Tiny := [⟨u73,u97,u1889,[]⟩,
⟨u73,u97,u1913,[]⟩,
⟨u73,u97,u1993,[]⟩,
⟨u73,u97,u2017,[]⟩,
⟨u73,u113,u193,[f2,f17,f1801,f20201,f119929,f1848169]⟩,
⟨u73,u113,u233,[f17,f457,f2017,f194509361]⟩,
⟨u73,u113,u241,[f17,f374784257]⟩,
⟨u73,u113,u257,[f2,f17,f9377]⟩,
⟨u73,u113,u281,[f337,f16220076622056193]⟩,
⟨u73,u113,u313,[]⟩,
⟨u73,u113,u337,[f1193,f1247067048193481]⟩,
⟨u73,u113,u353,[f17]⟩,
⟨u73,u113,u401,[f2]⟩,
⟨u73,u113,u409,[]⟩,
⟨u73,u113,u433,[f2]⟩,
⟨u73,u113,u449,[]⟩,
⟨u73,u113,u457,[]⟩,
⟨u73,u113,u521,[]⟩,
⟨u73,u113,u569,[]⟩,
⟨u73,u113,u577,[]⟩,
⟨u73,u113,u593,[]⟩,
⟨u73,u113,u601,[]⟩,
⟨u73,u113,u617,[f1249]⟩,
⟨u73,u113,u641,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t22c0 : t22c0.all Tiny.test=true := by decide +kernel
def t22c1 : List Tiny := [⟨u73,u113,u673,[]⟩,
⟨u73,u113,u761,[]⟩,
⟨u73,u113,u769,[]⟩,
⟨u73,u113,u809,[]⟩,
⟨u73,u113,u857,[]⟩,
⟨u73,u113,u881,[]⟩,
⟨u73,u113,u929,[]⟩,
⟨u73,u113,u937,[]⟩,
⟨u73,u113,u953,[]⟩,
⟨u73,u113,u977,[]⟩,
⟨u73,u113,u1009,[]⟩,
⟨u73,u113,u1033,[]⟩,
⟨u73,u113,u1049,[]⟩,
⟨u73,u113,u1097,[]⟩,
⟨u73,u113,u1129,[]⟩,
⟨u73,u113,u1153,[]⟩,
⟨u73,u113,u1193,[f1361]⟩,
⟨u73,u113,u1201,[]⟩,
⟨u73,u113,u1217,[]⟩,
⟨u73,u113,u1249,[]⟩,
⟨u73,u113,u1289,[]⟩,
⟨u73,u113,u1297,[]⟩,
⟨u73,u113,u1321,[]⟩,
⟨u73,u113,u1361,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t22c1 : t22c1.all Tiny.test=true := by decide +kernel
def t22c2 : List Tiny := [⟨u73,u113,u1409,[]⟩,
⟨u73,u113,u1433,[]⟩,
⟨u73,u113,u1481,[]⟩,
⟨u73,u113,u1489,[]⟩,
⟨u73,u113,u1553,[]⟩,
⟨u73,u113,u1601,[]⟩,
⟨u73,u113,u1609,[]⟩,
⟨u73,u113,u1657,[]⟩,
⟨u73,u113,u1697,[]⟩,
⟨u73,u113,u1721,[]⟩,
⟨u73,u113,u1753,[]⟩,
⟨u73,u113,u1777,[]⟩,
⟨u73,u113,u1801,[]⟩,
⟨u73,u113,u1873,[]⟩,
⟨u73,u113,u1889,[]⟩,
⟨u73,u137,u193,[f2,f17,f257,f401,f3020873]⟩,
⟨u73,u137,u233,[]⟩,
⟨u73,u137,u241,[f2,f17,f401,f68702937846874897]⟩,
⟨u73,u137,u257,[]⟩,
⟨u73,u137,u281,[f2,f97]⟩,
⟨u73,u137,u313,[f12113]⟩,
⟨u73,u137,u337,[f2,f17,f97]⟩,
⟨u73,u137,u353,[]⟩,
⟨u73,u137,u401,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t22c2 : t22c2.all Tiny.test=true := by decide +kernel
def t22c3 : List Tiny := [⟨u73,u137,u409,[]⟩,
⟨u73,u137,u433,[f41,f2613976877516113]⟩,
⟨u73,u137,u449,[]⟩,
⟨u73,u137,u457,[]⟩,
⟨u73,u137,u521,[]⟩,
⟨u73,u137,u569,[]⟩,
⟨u73,u137,u577,[]⟩,
⟨u73,u137,u593,[]⟩,
⟨u73,u137,u601,[]⟩,
⟨u73,u137,u617,[]⟩,
⟨u73,u137,u641,[]⟩,
⟨u73,u137,u673,[]⟩,
⟨u73,u137,u761,[]⟩,
⟨u73,u137,u769,[]⟩,
⟨u73,u137,u809,[]⟩,
⟨u73,u137,u857,[]⟩,
⟨u73,u137,u881,[]⟩,
⟨u73,u137,u929,[]⟩,
⟨u73,u137,u937,[f41]⟩,
⟨u73,u137,u953,[]⟩,
⟨u73,u137,u977,[]⟩,
⟨u73,u137,u1009,[]⟩,
⟨u73,u137,u1033,[]⟩,
⟨u73,u137,u1049,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t22c3 : t22c3.all Tiny.test=true := by decide +kernel
def t22c4 : List Tiny := [⟨u73,u137,u1097,[]⟩,
⟨u73,u137,u1129,[]⟩,
⟨u73,u137,u1153,[]⟩,
⟨u73,u137,u1193,[]⟩,
⟨u73,u137,u1201,[]⟩,
⟨u73,u137,u1217,[]⟩,
⟨u73,u137,u1249,[]⟩,
⟨u73,u137,u1289,[]⟩,
⟨u73,u137,u1297,[]⟩,
⟨u73,u137,u1321,[]⟩,
⟨u73,u137,u1361,[]⟩,
⟨u73,u137,u1409,[]⟩,
⟨u73,u137,u1433,[]⟩,
⟨u73,u137,u1481,[]⟩,
⟨u73,u137,u1489,[]⟩,
⟨u73,u137,u1553,[]⟩,
⟨u73,u137,u1601,[]⟩,
⟨u73,u137,u1609,[]⟩,
⟨u73,u137,u1657,[]⟩,
⟨u73,u137,u1697,[f41]⟩,
⟨u73,u137,u1721,[]⟩,
⟨u73,u193,u233,[f89]⟩,
⟨u73,u193,u241,[f17]⟩,
⟨u73,u193,u257,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t22c4 : t22c4.all Tiny.test=true := by decide +kernel
def t22c5 : List Tiny := [⟨u73,u193,u281,[]⟩,
⟨u73,u193,u313,[f2,f937]⟩,
⟨u73,u193,u337,[]⟩,
⟨u73,u193,u353,[f663763092855097,f9177464587834649]⟩,
⟨u73,u193,u401,[]⟩,
⟨u73,u193,u409,[]⟩,
⟨u73,u193,u433,[]⟩,
⟨u73,u193,u449,[]⟩,
⟨u73,u193,u457,[]⟩,
⟨u73,u193,u521,[]⟩,
⟨u73,u193,u569,[]⟩,
⟨u73,u193,u577,[]⟩,
⟨u73,u193,u593,[]⟩,
⟨u73,u193,u601,[]⟩,
⟨u73,u193,u617,[]⟩,
⟨u73,u193,u641,[]⟩,
⟨u73,u193,u673,[]⟩,
⟨u73,u193,u761,[]⟩,
⟨u73,u193,u769,[]⟩,
⟨u73,u193,u809,[]⟩,
⟨u73,u193,u857,[]⟩,
⟨u73,u193,u881,[]⟩,
⟨u73,u193,u929,[]⟩,
⟨u73,u193,u937,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t22c5 : t22c5.all Tiny.test=true := by decide +kernel
def vals22 := ((t22c0.map Tiny.value++(t22c1.map Tiny.value++t22c2.map Tiny.value))++(t22c3.map Tiny.value++(t22c4.map Tiny.value++t22c5.map Tiny.value)))
theorem all22 : ∀ d∈vals22,ExcludesDivisor d := (append_table (append_table (tabulated ok_t22c0) (append_table (tabulated ok_t22c1) (tabulated ok_t22c2))) (append_table (tabulated ok_t22c3) (append_table (tabulated ok_t22c4) (tabulated ok_t22c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t23c0 : List Tiny := [⟨u73,u193,u953,[]⟩,
⟨u73,u193,u977,[]⟩,
⟨u73,u193,u1009,[]⟩,
⟨u73,u193,u1033,[]⟩,
⟨u73,u193,u1049,[]⟩,
⟨u73,u193,u1097,[]⟩,
⟨u73,u193,u1129,[]⟩,
⟨u73,u193,u1153,[]⟩,
⟨u73,u193,u1193,[]⟩,
⟨u73,u193,u1201,[]⟩,
⟨u73,u193,u1217,[]⟩,
⟨u73,u193,u1249,[]⟩,
⟨u73,u193,u1289,[]⟩,
⟨u73,u193,u1297,[]⟩,
⟨u73,u193,u1321,[]⟩,
⟨u73,u193,u1361,[]⟩,
⟨u73,u193,u1409,[]⟩,
⟨u73,u193,u1433,[]⟩,
⟨u73,u233,u241,[]⟩,
⟨u73,u233,u257,[]⟩,
⟨u73,u233,u281,[]⟩,
⟨u73,u233,u313,[]⟩,
⟨u73,u233,u337,[f2]⟩,
⟨u73,u233,u353,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t23c0 : t23c0.all Tiny.test=true := by decide +kernel
def t23c1 : List Tiny := [⟨u73,u233,u401,[]⟩,
⟨u73,u233,u409,[f17]⟩,
⟨u73,u233,u433,[]⟩,
⟨u73,u233,u449,[]⟩,
⟨u73,u233,u457,[]⟩,
⟨u73,u233,u521,[]⟩,
⟨u73,u233,u569,[]⟩,
⟨u73,u233,u577,[]⟩,
⟨u73,u233,u593,[]⟩,
⟨u73,u233,u601,[]⟩,
⟨u73,u233,u617,[]⟩,
⟨u73,u233,u641,[]⟩,
⟨u73,u233,u673,[]⟩,
⟨u73,u233,u761,[]⟩,
⟨u73,u233,u769,[]⟩,
⟨u73,u233,u809,[]⟩,
⟨u73,u233,u857,[]⟩,
⟨u73,u233,u881,[]⟩,
⟨u73,u233,u929,[]⟩,
⟨u73,u233,u937,[]⟩,
⟨u73,u233,u953,[]⟩,
⟨u73,u233,u977,[]⟩,
⟨u73,u233,u1009,[]⟩,
⟨u73,u233,u1033,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t23c1 : t23c1.all Tiny.test=true := by decide +kernel
def t23c2 : List Tiny := [⟨u73,u233,u1049,[]⟩,
⟨u73,u233,u1097,[]⟩,
⟨u73,u233,u1129,[]⟩,
⟨u73,u233,u1153,[]⟩,
⟨u73,u233,u1193,[]⟩,
⟨u73,u233,u1201,[]⟩,
⟨u73,u233,u1217,[]⟩,
⟨u73,u233,u1249,[]⟩,
⟨u73,u233,u1289,[]⟩,
⟨u73,u233,u1297,[]⟩,
⟨u73,u233,u1321,[]⟩,
⟨u73,u241,u257,[]⟩,
⟨u73,u241,u281,[]⟩,
⟨u73,u241,u313,[]⟩,
⟨u73,u241,u337,[]⟩,
⟨u73,u241,u353,[]⟩,
⟨u73,u241,u401,[]⟩,
⟨u73,u241,u409,[]⟩,
⟨u73,u241,u433,[]⟩,
⟨u73,u241,u449,[]⟩,
⟨u73,u241,u457,[]⟩,
⟨u73,u241,u521,[f89]⟩,
⟨u73,u241,u569,[f769]⟩,
⟨u73,u241,u577,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t23c2 : t23c2.all Tiny.test=true := by decide +kernel
def t23c3 : List Tiny := [⟨u73,u241,u593,[]⟩,
⟨u73,u241,u601,[]⟩,
⟨u73,u241,u617,[]⟩,
⟨u73,u241,u641,[]⟩,
⟨u73,u241,u673,[]⟩,
⟨u73,u241,u761,[]⟩,
⟨u73,u241,u769,[f378456233727097]⟩,
⟨u73,u241,u809,[]⟩,
⟨u73,u241,u857,[]⟩,
⟨u73,u241,u881,[]⟩,
⟨u73,u241,u929,[]⟩,
⟨u73,u241,u937,[]⟩,
⟨u73,u241,u953,[]⟩,
⟨u73,u241,u977,[]⟩,
⟨u73,u241,u1009,[]⟩,
⟨u73,u241,u1033,[]⟩,
⟨u73,u241,u1049,[]⟩,
⟨u73,u241,u1097,[]⟩,
⟨u73,u241,u1129,[]⟩,
⟨u73,u241,u1153,[]⟩,
⟨u73,u241,u1193,[]⟩,
⟨u73,u241,u1201,[]⟩,
⟨u73,u241,u1217,[]⟩,
⟨u73,u241,u1249,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t23c3 : t23c3.all Tiny.test=true := by decide +kernel
def t23c4 : List Tiny := [⟨u73,u241,u1289,[]⟩,
⟨u73,u241,u1297,[]⟩,
⟨u73,u257,u281,[]⟩,
⟨u73,u257,u313,[]⟩,
⟨u73,u257,u337,[]⟩,
⟨u73,u257,u353,[]⟩,
⟨u73,u257,u401,[]⟩,
⟨u73,u257,u409,[]⟩,
⟨u73,u257,u433,[]⟩,
⟨u73,u257,u449,[]⟩,
⟨u73,u257,u457,[]⟩,
⟨u73,u257,u521,[]⟩,
⟨u73,u257,u569,[]⟩,
⟨u73,u257,u577,[]⟩,
⟨u73,u257,u593,[]⟩,
⟨u73,u257,u601,[]⟩,
⟨u73,u257,u617,[]⟩,
⟨u73,u257,u641,[]⟩,
⟨u73,u257,u673,[]⟩,
⟨u73,u257,u761,[]⟩,
⟨u73,u257,u769,[]⟩,
⟨u73,u257,u809,[]⟩,
⟨u73,u257,u857,[]⟩,
⟨u73,u257,u881,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t23c4 : t23c4.all Tiny.test=true := by decide +kernel
def t23c5 : List Tiny := [⟨u73,u257,u929,[]⟩,
⟨u73,u257,u937,[]⟩,
⟨u73,u257,u953,[]⟩,
⟨u73,u257,u977,[]⟩,
⟨u73,u257,u1009,[]⟩,
⟨u73,u257,u1033,[]⟩,
⟨u73,u257,u1049,[]⟩,
⟨u73,u257,u1097,[]⟩,
⟨u73,u257,u1129,[]⟩,
⟨u73,u257,u1153,[]⟩,
⟨u73,u257,u1193,[]⟩,
⟨u73,u257,u1201,[]⟩,
⟨u73,u257,u1217,[]⟩,
⟨u73,u257,u1249,[]⟩,
⟨u73,u281,u313,[]⟩,
⟨u73,u281,u337,[]⟩,
⟨u73,u281,u353,[]⟩,
⟨u73,u281,u401,[]⟩,
⟨u73,u281,u409,[f2]⟩,
⟨u73,u281,u433,[]⟩,
⟨u73,u281,u449,[f89]⟩,
⟨u73,u281,u457,[]⟩,
⟨u73,u281,u521,[]⟩,
⟨u73,u281,u569,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t23c5 : t23c5.all Tiny.test=true := by decide +kernel
def vals23 := ((t23c0.map Tiny.value++(t23c1.map Tiny.value++t23c2.map Tiny.value))++(t23c3.map Tiny.value++(t23c4.map Tiny.value++t23c5.map Tiny.value)))
theorem all23 : ∀ d∈vals23,ExcludesDivisor d := (append_table (append_table (tabulated ok_t23c0) (append_table (tabulated ok_t23c1) (tabulated ok_t23c2))) (append_table (tabulated ok_t23c3) (append_table (tabulated ok_t23c4) (tabulated ok_t23c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t24c0 : List Tiny := [⟨u73,u281,u577,[]⟩,
⟨u73,u281,u593,[]⟩,
⟨u73,u281,u601,[]⟩,
⟨u73,u281,u617,[]⟩,
⟨u73,u281,u641,[]⟩,
⟨u73,u281,u673,[]⟩,
⟨u73,u281,u761,[]⟩,
⟨u73,u281,u769,[]⟩,
⟨u73,u281,u809,[]⟩,
⟨u73,u281,u857,[]⟩,
⟨u73,u281,u881,[]⟩,
⟨u73,u281,u929,[]⟩,
⟨u73,u281,u937,[]⟩,
⟨u73,u281,u953,[]⟩,
⟨u73,u281,u977,[]⟩,
⟨u73,u281,u1009,[]⟩,
⟨u73,u281,u1033,[]⟩,
⟨u73,u281,u1049,[]⟩,
⟨u73,u281,u1097,[]⟩,
⟨u73,u281,u1129,[]⟩,
⟨u73,u281,u1153,[]⟩,
⟨u73,u281,u1193,[]⟩,
⟨u73,u281,u1201,[]⟩,
⟨u73,u313,u337,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t24c0 : t24c0.all Tiny.test=true := by decide +kernel
def t24c1 : List Tiny := [⟨u73,u313,u353,[]⟩,
⟨u73,u313,u401,[]⟩,
⟨u73,u313,u409,[]⟩,
⟨u73,u313,u433,[]⟩,
⟨u73,u313,u449,[]⟩,
⟨u73,u313,u457,[]⟩,
⟨u73,u313,u521,[]⟩,
⟨u73,u313,u569,[]⟩,
⟨u73,u313,u577,[]⟩,
⟨u73,u313,u593,[]⟩,
⟨u73,u313,u601,[]⟩,
⟨u73,u313,u617,[]⟩,
⟨u73,u313,u641,[]⟩,
⟨u73,u313,u673,[]⟩,
⟨u73,u313,u761,[]⟩,
⟨u73,u313,u769,[]⟩,
⟨u73,u313,u809,[]⟩,
⟨u73,u313,u857,[]⟩,
⟨u73,u313,u881,[]⟩,
⟨u73,u313,u929,[]⟩,
⟨u73,u313,u937,[]⟩,
⟨u73,u313,u953,[]⟩,
⟨u73,u313,u977,[]⟩,
⟨u73,u313,u1009,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t24c1 : t24c1.all Tiny.test=true := by decide +kernel
def t24c2 : List Tiny := [⟨u73,u313,u1033,[]⟩,
⟨u73,u313,u1049,[]⟩,
⟨u73,u313,u1097,[]⟩,
⟨u73,u313,u1129,[]⟩,
⟨u73,u337,u353,[]⟩,
⟨u73,u337,u401,[]⟩,
⟨u73,u337,u409,[]⟩,
⟨u73,u337,u433,[]⟩,
⟨u73,u337,u449,[]⟩,
⟨u73,u337,u457,[f401]⟩,
⟨u73,u337,u521,[]⟩,
⟨u73,u337,u569,[]⟩,
⟨u73,u337,u577,[]⟩,
⟨u73,u337,u593,[]⟩,
⟨u73,u337,u601,[]⟩,
⟨u73,u337,u617,[]⟩,
⟨u73,u337,u641,[]⟩,
⟨u73,u337,u673,[]⟩,
⟨u73,u337,u761,[]⟩,
⟨u73,u337,u769,[]⟩,
⟨u73,u337,u809,[]⟩,
⟨u73,u337,u857,[]⟩,
⟨u73,u337,u881,[]⟩,
⟨u73,u337,u929,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t24c2 : t24c2.all Tiny.test=true := by decide +kernel
def t24c3 : List Tiny := [⟨u73,u337,u937,[]⟩,
⟨u73,u337,u953,[]⟩,
⟨u73,u337,u977,[]⟩,
⟨u73,u337,u1009,[]⟩,
⟨u73,u337,u1033,[]⟩,
⟨u73,u337,u1049,[]⟩,
⟨u73,u337,u1097,[]⟩,
⟨u73,u353,u401,[f14369]⟩,
⟨u73,u353,u409,[f17]⟩,
⟨u73,u353,u433,[]⟩,
⟨u73,u353,u449,[]⟩,
⟨u73,u353,u457,[]⟩,
⟨u73,u353,u521,[]⟩,
⟨u73,u353,u569,[]⟩,
⟨u73,u353,u577,[]⟩,
⟨u73,u353,u593,[]⟩,
⟨u73,u353,u601,[]⟩,
⟨u73,u353,u617,[]⟩,
⟨u73,u353,u641,[]⟩,
⟨u73,u353,u673,[]⟩,
⟨u73,u353,u761,[]⟩,
⟨u73,u353,u769,[]⟩,
⟨u73,u353,u809,[]⟩,
⟨u73,u353,u857,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t24c3 : t24c3.all Tiny.test=true := by decide +kernel
def t24c4 : List Tiny := [⟨u73,u353,u881,[]⟩,
⟨u73,u353,u929,[]⟩,
⟨u73,u353,u937,[]⟩,
⟨u73,u353,u953,[]⟩,
⟨u73,u353,u977,[]⟩,
⟨u73,u353,u1009,[]⟩,
⟨u73,u353,u1033,[]⟩,
⟨u73,u353,u1049,[]⟩,
⟨u73,u401,u409,[]⟩,
⟨u73,u401,u433,[]⟩,
⟨u73,u401,u449,[]⟩,
⟨u73,u401,u457,[]⟩,
⟨u73,u401,u521,[]⟩,
⟨u73,u401,u569,[]⟩,
⟨u73,u401,u577,[]⟩,
⟨u73,u401,u593,[]⟩,
⟨u73,u401,u601,[]⟩,
⟨u73,u401,u617,[]⟩,
⟨u73,u401,u641,[]⟩,
⟨u73,u401,u673,[]⟩,
⟨u73,u401,u761,[]⟩,
⟨u73,u401,u769,[]⟩,
⟨u73,u401,u809,[]⟩,
⟨u73,u401,u857,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t24c4 : t24c4.all Tiny.test=true := by decide +kernel
def t24c5 : List Tiny := [⟨u73,u401,u881,[]⟩,
⟨u73,u401,u929,[]⟩,
⟨u73,u401,u937,[]⟩,
⟨u73,u401,u953,[]⟩,
⟨u73,u401,u977,[]⟩,
⟨u73,u401,u1009,[]⟩,
⟨u73,u409,u433,[]⟩,
⟨u73,u409,u449,[]⟩,
⟨u73,u409,u457,[]⟩,
⟨u73,u409,u521,[]⟩,
⟨u73,u409,u569,[]⟩,
⟨u73,u409,u577,[]⟩,
⟨u73,u409,u593,[]⟩,
⟨u73,u409,u601,[]⟩,
⟨u73,u409,u617,[]⟩,
⟨u73,u409,u641,[]⟩,
⟨u73,u409,u673,[]⟩,
⟨u73,u409,u761,[]⟩,
⟨u73,u409,u769,[]⟩,
⟨u73,u409,u809,[]⟩,
⟨u73,u409,u857,[]⟩,
⟨u73,u409,u881,[]⟩,
⟨u73,u409,u929,[]⟩,
⟨u73,u409,u937,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t24c5 : t24c5.all Tiny.test=true := by decide +kernel
def vals24 := ((t24c0.map Tiny.value++(t24c1.map Tiny.value++t24c2.map Tiny.value))++(t24c3.map Tiny.value++(t24c4.map Tiny.value++t24c5.map Tiny.value)))
theorem all24 : ∀ d∈vals24,ExcludesDivisor d := (append_table (append_table (tabulated ok_t24c0) (append_table (tabulated ok_t24c1) (tabulated ok_t24c2))) (append_table (tabulated ok_t24c3) (append_table (tabulated ok_t24c4) (tabulated ok_t24c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t25c0 : List Tiny := [⟨u73,u409,u953,[]⟩,
⟨u73,u409,u977,[]⟩,
⟨u73,u433,u449,[]⟩,
⟨u73,u433,u457,[]⟩,
⟨u73,u433,u521,[]⟩,
⟨u73,u433,u569,[]⟩,
⟨u73,u433,u577,[]⟩,
⟨u73,u433,u593,[]⟩,
⟨u73,u433,u601,[]⟩,
⟨u73,u433,u617,[]⟩,
⟨u73,u433,u641,[]⟩,
⟨u73,u433,u673,[]⟩,
⟨u73,u433,u761,[]⟩,
⟨u73,u433,u769,[]⟩,
⟨u73,u433,u809,[]⟩,
⟨u73,u433,u857,[]⟩,
⟨u73,u433,u881,[]⟩,
⟨u73,u433,u929,[]⟩,
⟨u73,u433,u937,[]⟩,
⟨u73,u433,u953,[]⟩,
⟨u73,u449,u457,[]⟩,
⟨u73,u449,u521,[]⟩,
⟨u73,u449,u569,[]⟩,
⟨u73,u449,u577,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t25c0 : t25c0.all Tiny.test=true := by decide +kernel
def t25c1 : List Tiny := [⟨u73,u449,u593,[]⟩,
⟨u73,u449,u601,[]⟩,
⟨u73,u449,u617,[]⟩,
⟨u73,u449,u641,[]⟩,
⟨u73,u449,u673,[]⟩,
⟨u73,u449,u761,[]⟩,
⟨u73,u449,u769,[]⟩,
⟨u73,u449,u809,[]⟩,
⟨u73,u449,u857,[]⟩,
⟨u73,u449,u881,[]⟩,
⟨u73,u449,u929,[]⟩,
⟨u73,u449,u937,[]⟩,
⟨u73,u449,u953,[]⟩,
⟨u73,u457,u521,[]⟩,
⟨u73,u457,u569,[]⟩,
⟨u73,u457,u577,[]⟩,
⟨u73,u457,u593,[]⟩,
⟨u73,u457,u601,[]⟩,
⟨u73,u457,u617,[]⟩,
⟨u73,u457,u641,[]⟩,
⟨u73,u457,u673,[]⟩,
⟨u73,u457,u761,[]⟩,
⟨u73,u457,u769,[]⟩,
⟨u73,u457,u809,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t25c1 : t25c1.all Tiny.test=true := by decide +kernel
def t25c2 : List Tiny := [⟨u73,u457,u857,[]⟩,
⟨u73,u457,u881,[]⟩,
⟨u73,u457,u929,[]⟩,
⟨u73,u457,u937,[]⟩,
⟨u73,u521,u569,[]⟩,
⟨u73,u521,u577,[]⟩,
⟨u73,u521,u593,[]⟩,
⟨u73,u521,u601,[]⟩,
⟨u73,u521,u617,[]⟩,
⟨u73,u521,u641,[]⟩,
⟨u73,u521,u673,[]⟩,
⟨u73,u521,u761,[]⟩,
⟨u73,u521,u769,[]⟩,
⟨u73,u521,u809,[]⟩,
⟨u73,u521,u857,[]⟩,
⟨u73,u521,u881,[]⟩,
⟨u73,u569,u577,[]⟩,
⟨u73,u569,u593,[]⟩,
⟨u73,u569,u601,[]⟩,
⟨u73,u569,u617,[]⟩,
⟨u73,u569,u641,[]⟩,
⟨u73,u569,u673,[]⟩,
⟨u73,u569,u761,[]⟩,
⟨u73,u569,u769,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t25c2 : t25c2.all Tiny.test=true := by decide +kernel
def t25c3 : List Tiny := [⟨u73,u569,u809,[]⟩,
⟨u73,u577,u593,[]⟩,
⟨u73,u577,u601,[]⟩,
⟨u73,u577,u617,[]⟩,
⟨u73,u577,u641,[]⟩,
⟨u73,u577,u673,[]⟩,
⟨u73,u577,u761,[]⟩,
⟨u73,u577,u769,[]⟩,
⟨u73,u577,u809,[]⟩,
⟨u73,u593,u601,[]⟩,
⟨u73,u593,u617,[]⟩,
⟨u73,u593,u641,[]⟩,
⟨u73,u593,u673,[]⟩,
⟨u73,u593,u761,[]⟩,
⟨u73,u593,u769,[]⟩,
⟨u73,u593,u809,[]⟩,
⟨u73,u601,u617,[]⟩,
⟨u73,u601,u641,[]⟩,
⟨u73,u601,u673,[]⟩,
⟨u73,u601,u761,[]⟩,
⟨u73,u601,u769,[]⟩,
⟨u73,u601,u809,[]⟩,
⟨u73,u617,u641,[]⟩,
⟨u73,u617,u673,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t25c3 : t25c3.all Tiny.test=true := by decide +kernel
def t25c4 : List Tiny := [⟨u73,u617,u761,[]⟩,
⟨u73,u617,u769,[]⟩,
⟨u73,u617,u809,[]⟩,
⟨u73,u641,u673,[]⟩,
⟨u73,u641,u761,[]⟩,
⟨u73,u641,u769,[]⟩,
⟨u73,u673,u761,[]⟩,
⟨u73,u673,u769,[]⟩,
⟨u89,u97,u193,[f2,f17,f16993,f82793,f210233]⟩,
⟨u89,u97,u233,[f2,f41,f193,f2833]⟩,
⟨u89,u97,u241,[f17,f430244729,f53808292162936121]⟩,
⟨u89,u97,u257,[f73,f193]⟩,
⟨u89,u97,u281,[f2,f17121833]⟩,
⟨u89,u97,u313,[f769]⟩,
⟨u89,u97,u337,[f2]⟩,
⟨u89,u97,u353,[f44465715415140809]⟩,
⟨u89,u97,u401,[f17]⟩,
⟨u89,u97,u409,[f17]⟩,
⟨u89,u97,u433,[f120677483039369]⟩,
⟨u89,u97,u449,[]⟩,
⟨u89,u97,u457,[f2]⟩,
⟨u89,u97,u521,[]⟩,
⟨u89,u97,u569,[]⟩,
⟨u89,u97,u577,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t25c4 : t25c4.all Tiny.test=true := by decide +kernel
def t25c5 : List Tiny := [⟨u89,u97,u593,[]⟩,
⟨u89,u97,u601,[]⟩,
⟨u89,u97,u617,[]⟩,
⟨u89,u97,u641,[]⟩,
⟨u89,u97,u673,[]⟩,
⟨u89,u97,u761,[]⟩,
⟨u89,u97,u769,[]⟩,
⟨u89,u97,u809,[]⟩,
⟨u89,u97,u857,[]⟩,
⟨u89,u97,u881,[]⟩,
⟨u89,u97,u929,[]⟩,
⟨u89,u97,u937,[]⟩,
⟨u89,u97,u953,[]⟩,
⟨u89,u97,u977,[]⟩,
⟨u89,u97,u1009,[]⟩,
⟨u89,u97,u1033,[]⟩,
⟨u89,u97,u1049,[]⟩,
⟨u89,u97,u1097,[]⟩,
⟨u89,u97,u1129,[]⟩,
⟨u89,u97,u1153,[]⟩,
⟨u89,u97,u1193,[]⟩,
⟨u89,u97,u1201,[]⟩,
⟨u89,u97,u1217,[]⟩,
⟨u89,u97,u1249,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t25c5 : t25c5.all Tiny.test=true := by decide +kernel
def vals25 := ((t25c0.map Tiny.value++(t25c1.map Tiny.value++t25c2.map Tiny.value))++(t25c3.map Tiny.value++(t25c4.map Tiny.value++t25c5.map Tiny.value)))
theorem all25 : ∀ d∈vals25,ExcludesDivisor d := (append_table (append_table (tabulated ok_t25c0) (append_table (tabulated ok_t25c1) (tabulated ok_t25c2))) (append_table (tabulated ok_t25c3) (append_table (tabulated ok_t25c4) (tabulated ok_t25c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t26c0 : List Tiny := [⟨u89,u97,u1289,[]⟩,
⟨u89,u97,u1297,[]⟩,
⟨u89,u97,u1321,[]⟩,
⟨u89,u97,u1361,[]⟩,
⟨u89,u97,u1409,[]⟩,
⟨u89,u97,u1433,[]⟩,
⟨u89,u97,u1481,[]⟩,
⟨u89,u97,u1489,[]⟩,
⟨u89,u97,u1553,[]⟩,
⟨u89,u97,u1601,[]⟩,
⟨u89,u97,u1609,[]⟩,
⟨u89,u97,u1657,[]⟩,
⟨u89,u97,u1697,[]⟩,
⟨u89,u97,u1721,[]⟩,
⟨u89,u97,u1753,[]⟩,
⟨u89,u97,u1777,[]⟩,
⟨u89,u97,u1801,[]⟩,
⟨u89,u113,u193,[f2,f17,f73]⟩,
⟨u89,u113,u233,[f17,f73,f38640937]⟩,
⟨u89,u113,u241,[f41,f8009]⟩,
⟨u89,u113,u257,[f353,f409,f241793]⟩,
⟨u89,u113,u281,[f646664652486289]⟩,
⟨u89,u113,u313,[f41,f16729]⟩,
⟨u89,u113,u337,[f73,f6793]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t26c0 : t26c0.all Tiny.test=true := by decide +kernel
def t26c1 : List Tiny := [⟨u89,u113,u353,[f2]⟩,
⟨u89,u113,u401,[]⟩,
⟨u89,u113,u409,[]⟩,
⟨u89,u113,u433,[]⟩,
⟨u89,u113,u449,[]⟩,
⟨u89,u113,u457,[]⟩,
⟨u89,u113,u521,[f2]⟩,
⟨u89,u113,u569,[]⟩,
⟨u89,u113,u577,[]⟩,
⟨u89,u113,u593,[]⟩,
⟨u89,u113,u601,[]⟩,
⟨u89,u113,u617,[]⟩,
⟨u89,u113,u641,[]⟩,
⟨u89,u113,u673,[]⟩,
⟨u89,u113,u761,[f73]⟩,
⟨u89,u113,u769,[]⟩,
⟨u89,u113,u809,[]⟩,
⟨u89,u113,u857,[]⟩,
⟨u89,u113,u881,[]⟩,
⟨u89,u113,u929,[]⟩,
⟨u89,u113,u937,[]⟩,
⟨u89,u113,u953,[]⟩,
⟨u89,u113,u977,[]⟩,
⟨u89,u113,u1009,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t26c1 : t26c1.all Tiny.test=true := by decide +kernel
def t26c2 : List Tiny := [⟨u89,u113,u1033,[]⟩,
⟨u89,u113,u1049,[]⟩,
⟨u89,u113,u1097,[]⟩,
⟨u89,u113,u1129,[]⟩,
⟨u89,u113,u1153,[]⟩,
⟨u89,u113,u1193,[]⟩,
⟨u89,u113,u1201,[]⟩,
⟨u89,u113,u1217,[]⟩,
⟨u89,u113,u1249,[]⟩,
⟨u89,u113,u1289,[]⟩,
⟨u89,u113,u1297,[]⟩,
⟨u89,u113,u1321,[]⟩,
⟨u89,u113,u1361,[]⟩,
⟨u89,u113,u1409,[]⟩,
⟨u89,u113,u1433,[]⟩,
⟨u89,u113,u1481,[]⟩,
⟨u89,u113,u1489,[]⟩,
⟨u89,u113,u1553,[]⟩,
⟨u89,u113,u1601,[]⟩,
⟨u89,u113,u1609,[]⟩,
⟨u89,u113,u1657,[]⟩,
⟨u89,u113,u1697,[]⟩,
⟨u89,u113,u1721,[]⟩,
⟨u89,u137,u193,[f17,f353,f4806649,f861871612530913,f155231945879801009]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t26c2 : t26c2.all Tiny.test=true := by decide +kernel
def t26c3 : List Tiny := [⟨u89,u137,u233,[]⟩,
⟨u89,u137,u241,[f2,f1153,f966443884409041]⟩,
⟨u89,u137,u257,[]⟩,
⟨u89,u137,u281,[f2,f18217]⟩,
⟨u89,u137,u313,[]⟩,
⟨u89,u137,u337,[]⟩,
⟨u89,u137,u353,[]⟩,
⟨u89,u137,u401,[]⟩,
⟨u89,u137,u409,[]⟩,
⟨u89,u137,u433,[]⟩,
⟨u89,u137,u449,[]⟩,
⟨u89,u137,u457,[]⟩,
⟨u89,u137,u521,[]⟩,
⟨u89,u137,u569,[]⟩,
⟨u89,u137,u577,[]⟩,
⟨u89,u137,u593,[]⟩,
⟨u89,u137,u601,[]⟩,
⟨u89,u137,u617,[f2]⟩,
⟨u89,u137,u641,[]⟩,
⟨u89,u137,u673,[]⟩,
⟨u89,u137,u761,[]⟩,
⟨u89,u137,u769,[]⟩,
⟨u89,u137,u809,[]⟩,
⟨u89,u137,u857,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t26c3 : t26c3.all Tiny.test=true := by decide +kernel
def t26c4 : List Tiny := [⟨u89,u137,u881,[]⟩,
⟨u89,u137,u929,[]⟩,
⟨u89,u137,u937,[]⟩,
⟨u89,u137,u953,[]⟩,
⟨u89,u137,u977,[]⟩,
⟨u89,u137,u1009,[]⟩,
⟨u89,u137,u1033,[]⟩,
⟨u89,u137,u1049,[]⟩,
⟨u89,u137,u1097,[]⟩,
⟨u89,u137,u1129,[]⟩,
⟨u89,u137,u1153,[]⟩,
⟨u89,u137,u1193,[]⟩,
⟨u89,u137,u1201,[]⟩,
⟨u89,u137,u1217,[]⟩,
⟨u89,u137,u1249,[f4241]⟩,
⟨u89,u137,u1289,[]⟩,
⟨u89,u137,u1297,[]⟩,
⟨u89,u137,u1321,[]⟩,
⟨u89,u137,u1361,[]⟩,
⟨u89,u137,u1409,[]⟩,
⟨u89,u137,u1433,[]⟩,
⟨u89,u137,u1481,[]⟩,
⟨u89,u137,u1489,[]⟩,
⟨u89,u137,u1553,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t26c4 : t26c4.all Tiny.test=true := by decide +kernel
def t26c5 : List Tiny := [⟨u89,u193,u233,[f7121]⟩,
⟨u89,u193,u241,[]⟩,
⟨u89,u193,u257,[]⟩,
⟨u89,u193,u281,[]⟩,
⟨u89,u193,u313,[]⟩,
⟨u89,u193,u337,[]⟩,
⟨u89,u193,u353,[]⟩,
⟨u89,u193,u401,[]⟩,
⟨u89,u193,u409,[]⟩,
⟨u89,u193,u433,[f41]⟩,
⟨u89,u193,u449,[]⟩,
⟨u89,u193,u457,[]⟩,
⟨u89,u193,u521,[]⟩,
⟨u89,u193,u569,[]⟩,
⟨u89,u193,u577,[]⟩,
⟨u89,u193,u593,[]⟩,
⟨u89,u193,u601,[]⟩,
⟨u89,u193,u617,[f257]⟩,
⟨u89,u193,u641,[]⟩,
⟨u89,u193,u673,[]⟩,
⟨u89,u193,u761,[]⟩,
⟨u89,u193,u769,[]⟩,
⟨u89,u193,u809,[]⟩,
⟨u89,u193,u857,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t26c5 : t26c5.all Tiny.test=true := by decide +kernel
def vals26 := ((t26c0.map Tiny.value++(t26c1.map Tiny.value++t26c2.map Tiny.value))++(t26c3.map Tiny.value++(t26c4.map Tiny.value++t26c5.map Tiny.value)))
theorem all26 : ∀ d∈vals26,ExcludesDivisor d := (append_table (append_table (tabulated ok_t26c0) (append_table (tabulated ok_t26c1) (tabulated ok_t26c2))) (append_table (tabulated ok_t26c3) (append_table (tabulated ok_t26c4) (tabulated ok_t26c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t27c0 : List Tiny := [⟨u89,u193,u881,[]⟩,
⟨u89,u193,u929,[]⟩,
⟨u89,u193,u937,[]⟩,
⟨u89,u193,u953,[]⟩,
⟨u89,u193,u977,[]⟩,
⟨u89,u193,u1009,[]⟩,
⟨u89,u193,u1033,[]⟩,
⟨u89,u193,u1049,[]⟩,
⟨u89,u193,u1097,[]⟩,
⟨u89,u193,u1129,[]⟩,
⟨u89,u193,u1153,[]⟩,
⟨u89,u193,u1193,[]⟩,
⟨u89,u193,u1201,[]⟩,
⟨u89,u193,u1217,[]⟩,
⟨u89,u193,u1249,[]⟩,
⟨u89,u193,u1289,[]⟩,
⟨u89,u193,u1297,[]⟩,
⟨u89,u193,u1321,[]⟩,
⟨u89,u233,u241,[]⟩,
⟨u89,u233,u257,[]⟩,
⟨u89,u233,u281,[]⟩,
⟨u89,u233,u313,[]⟩,
⟨u89,u233,u337,[f293473]⟩,
⟨u89,u233,u353,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t27c0 : t27c0.all Tiny.test=true := by decide +kernel
def t27c1 : List Tiny := [⟨u89,u233,u401,[]⟩,
⟨u89,u233,u409,[]⟩,
⟨u89,u233,u433,[]⟩,
⟨u89,u233,u449,[]⟩,
⟨u89,u233,u457,[]⟩,
⟨u89,u233,u521,[]⟩,
⟨u89,u233,u569,[]⟩,
⟨u89,u233,u577,[]⟩,
⟨u89,u233,u593,[]⟩,
⟨u89,u233,u601,[]⟩,
⟨u89,u233,u617,[f2]⟩,
⟨u89,u233,u641,[]⟩,
⟨u89,u233,u673,[]⟩,
⟨u89,u233,u761,[]⟩,
⟨u89,u233,u769,[]⟩,
⟨u89,u233,u809,[]⟩,
⟨u89,u233,u857,[]⟩,
⟨u89,u233,u881,[]⟩,
⟨u89,u233,u929,[]⟩,
⟨u89,u233,u937,[]⟩,
⟨u89,u233,u953,[]⟩,
⟨u89,u233,u977,[]⟩,
⟨u89,u233,u1009,[]⟩,
⟨u89,u233,u1033,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t27c1 : t27c1.all Tiny.test=true := by decide +kernel
def t27c2 : List Tiny := [⟨u89,u233,u1049,[]⟩,
⟨u89,u233,u1097,[]⟩,
⟨u89,u233,u1129,[]⟩,
⟨u89,u233,u1153,[]⟩,
⟨u89,u233,u1193,[]⟩,
⟨u89,u233,u1201,[]⟩,
⟨u89,u241,u257,[f2]⟩,
⟨u89,u241,u281,[f11531495847494033]⟩,
⟨u89,u241,u313,[]⟩,
⟨u89,u241,u337,[]⟩,
⟨u89,u241,u353,[]⟩,
⟨u89,u241,u401,[]⟩,
⟨u89,u241,u409,[]⟩,
⟨u89,u241,u433,[]⟩,
⟨u89,u241,u449,[]⟩,
⟨u89,u241,u457,[]⟩,
⟨u89,u241,u521,[]⟩,
⟨u89,u241,u569,[]⟩,
⟨u89,u241,u577,[]⟩,
⟨u89,u241,u593,[]⟩,
⟨u89,u241,u601,[]⟩,
⟨u89,u241,u617,[]⟩,
⟨u89,u241,u641,[]⟩,
⟨u89,u241,u673,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t27c2 : t27c2.all Tiny.test=true := by decide +kernel
def t27c3 : List Tiny := [⟨u89,u241,u761,[]⟩,
⟨u89,u241,u769,[]⟩,
⟨u89,u241,u809,[]⟩,
⟨u89,u241,u857,[]⟩,
⟨u89,u241,u881,[]⟩,
⟨u89,u241,u929,[]⟩,
⟨u89,u241,u937,[]⟩,
⟨u89,u241,u953,[]⟩,
⟨u89,u241,u977,[]⟩,
⟨u89,u241,u1009,[]⟩,
⟨u89,u241,u1033,[]⟩,
⟨u89,u241,u1049,[]⟩,
⟨u89,u241,u1097,[]⟩,
⟨u89,u241,u1129,[]⟩,
⟨u89,u241,u1153,[]⟩,
⟨u89,u257,u281,[]⟩,
⟨u89,u257,u313,[]⟩,
⟨u89,u257,u337,[]⟩,
⟨u89,u257,u353,[]⟩,
⟨u89,u257,u401,[]⟩,
⟨u89,u257,u409,[]⟩,
⟨u89,u257,u433,[]⟩,
⟨u89,u257,u449,[]⟩,
⟨u89,u257,u457,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t27c3 : t27c3.all Tiny.test=true := by decide +kernel
def t27c4 : List Tiny := [⟨u89,u257,u521,[]⟩,
⟨u89,u257,u569,[]⟩,
⟨u89,u257,u577,[]⟩,
⟨u89,u257,u593,[]⟩,
⟨u89,u257,u601,[]⟩,
⟨u89,u257,u617,[]⟩,
⟨u89,u257,u641,[]⟩,
⟨u89,u257,u673,[]⟩,
⟨u89,u257,u761,[]⟩,
⟨u89,u257,u769,[]⟩,
⟨u89,u257,u809,[]⟩,
⟨u89,u257,u857,[]⟩,
⟨u89,u257,u881,[]⟩,
⟨u89,u257,u929,[]⟩,
⟨u89,u257,u937,[]⟩,
⟨u89,u257,u953,[]⟩,
⟨u89,u257,u977,[]⟩,
⟨u89,u257,u1009,[]⟩,
⟨u89,u257,u1033,[]⟩,
⟨u89,u257,u1049,[]⟩,
⟨u89,u257,u1097,[]⟩,
⟨u89,u257,u1129,[]⟩,
⟨u89,u281,u313,[]⟩,
⟨u89,u281,u337,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t27c4 : t27c4.all Tiny.test=true := by decide +kernel
def t27c5 : List Tiny := [⟨u89,u281,u353,[]⟩,
⟨u89,u281,u401,[]⟩,
⟨u89,u281,u409,[]⟩,
⟨u89,u281,u433,[]⟩,
⟨u89,u281,u449,[]⟩,
⟨u89,u281,u457,[]⟩,
⟨u89,u281,u521,[]⟩,
⟨u89,u281,u569,[]⟩,
⟨u89,u281,u577,[]⟩,
⟨u89,u281,u593,[]⟩,
⟨u89,u281,u601,[]⟩,
⟨u89,u281,u617,[]⟩,
⟨u89,u281,u641,[]⟩,
⟨u89,u281,u673,[]⟩,
⟨u89,u281,u761,[]⟩,
⟨u89,u281,u769,[]⟩,
⟨u89,u281,u809,[]⟩,
⟨u89,u281,u857,[]⟩,
⟨u89,u281,u881,[]⟩,
⟨u89,u281,u929,[]⟩,
⟨u89,u281,u937,[]⟩,
⟨u89,u281,u953,[]⟩,
⟨u89,u281,u977,[]⟩,
⟨u89,u281,u1009,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t27c5 : t27c5.all Tiny.test=true := by decide +kernel
def vals27 := ((t27c0.map Tiny.value++(t27c1.map Tiny.value++t27c2.map Tiny.value))++(t27c3.map Tiny.value++(t27c4.map Tiny.value++t27c5.map Tiny.value)))
theorem all27 : ∀ d∈vals27,ExcludesDivisor d := (append_table (append_table (tabulated ok_t27c0) (append_table (tabulated ok_t27c1) (tabulated ok_t27c2))) (append_table (tabulated ok_t27c3) (append_table (tabulated ok_t27c4) (tabulated ok_t27c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t28c0 : List Tiny := [⟨u89,u281,u1033,[]⟩,
⟨u89,u281,u1049,[]⟩,
⟨u89,u313,u337,[]⟩,
⟨u89,u313,u353,[]⟩,
⟨u89,u313,u401,[f1496569]⟩,
⟨u89,u313,u409,[]⟩,
⟨u89,u313,u433,[]⟩,
⟨u89,u313,u449,[]⟩,
⟨u89,u313,u457,[]⟩,
⟨u89,u313,u521,[]⟩,
⟨u89,u313,u569,[]⟩,
⟨u89,u313,u577,[]⟩,
⟨u89,u313,u593,[]⟩,
⟨u89,u313,u601,[]⟩,
⟨u89,u313,u617,[]⟩,
⟨u89,u313,u641,[]⟩,
⟨u89,u313,u673,[]⟩,
⟨u89,u313,u761,[]⟩,
⟨u89,u313,u769,[]⟩,
⟨u89,u313,u809,[]⟩,
⟨u89,u313,u857,[]⟩,
⟨u89,u313,u881,[]⟩,
⟨u89,u313,u929,[]⟩,
⟨u89,u313,u937,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t28c0 : t28c0.all Tiny.test=true := by decide +kernel
def t28c1 : List Tiny := [⟨u89,u313,u953,[]⟩,
⟨u89,u313,u977,[]⟩,
⟨u89,u313,u1009,[]⟩,
⟨u89,u313,u1033,[]⟩,
⟨u89,u337,u353,[]⟩,
⟨u89,u337,u401,[]⟩,
⟨u89,u337,u409,[]⟩,
⟨u89,u337,u433,[]⟩,
⟨u89,u337,u449,[]⟩,
⟨u89,u337,u457,[]⟩,
⟨u89,u337,u521,[]⟩,
⟨u89,u337,u569,[]⟩,
⟨u89,u337,u577,[]⟩,
⟨u89,u337,u593,[]⟩,
⟨u89,u337,u601,[]⟩,
⟨u89,u337,u617,[]⟩,
⟨u89,u337,u641,[]⟩,
⟨u89,u337,u673,[]⟩,
⟨u89,u337,u761,[]⟩,
⟨u89,u337,u769,[]⟩,
⟨u89,u337,u809,[]⟩,
⟨u89,u337,u857,[]⟩,
⟨u89,u337,u881,[]⟩,
⟨u89,u337,u929,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t28c1 : t28c1.all Tiny.test=true := by decide +kernel
def t28c2 : List Tiny := [⟨u89,u337,u937,[]⟩,
⟨u89,u337,u953,[]⟩,
⟨u89,u337,u977,[]⟩,
⟨u89,u353,u401,[]⟩,
⟨u89,u353,u409,[]⟩,
⟨u89,u353,u433,[]⟩,
⟨u89,u353,u449,[]⟩,
⟨u89,u353,u457,[]⟩,
⟨u89,u353,u521,[]⟩,
⟨u89,u353,u569,[]⟩,
⟨u89,u353,u577,[]⟩,
⟨u89,u353,u593,[]⟩,
⟨u89,u353,u601,[]⟩,
⟨u89,u353,u617,[]⟩,
⟨u89,u353,u641,[]⟩,
⟨u89,u353,u673,[]⟩,
⟨u89,u353,u761,[]⟩,
⟨u89,u353,u769,[]⟩,
⟨u89,u353,u809,[]⟩,
⟨u89,u353,u857,[]⟩,
⟨u89,u353,u881,[]⟩,
⟨u89,u353,u929,[]⟩,
⟨u89,u353,u937,[]⟩,
⟨u89,u353,u953,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t28c2 : t28c2.all Tiny.test=true := by decide +kernel
def t28c3 : List Tiny := [⟨u89,u353,u977,[]⟩,
⟨u89,u401,u409,[]⟩,
⟨u89,u401,u433,[]⟩,
⟨u89,u401,u449,[]⟩,
⟨u89,u401,u457,[]⟩,
⟨u89,u401,u521,[]⟩,
⟨u89,u401,u569,[]⟩,
⟨u89,u401,u577,[]⟩,
⟨u89,u401,u593,[]⟩,
⟨u89,u401,u601,[]⟩,
⟨u89,u401,u617,[]⟩,
⟨u89,u401,u641,[]⟩,
⟨u89,u401,u673,[]⟩,
⟨u89,u401,u761,[]⟩,
⟨u89,u401,u769,[]⟩,
⟨u89,u401,u809,[]⟩,
⟨u89,u401,u857,[]⟩,
⟨u89,u401,u881,[]⟩,
⟨u89,u409,u433,[]⟩,
⟨u89,u409,u449,[]⟩,
⟨u89,u409,u457,[]⟩,
⟨u89,u409,u521,[]⟩,
⟨u89,u409,u569,[]⟩,
⟨u89,u409,u577,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t28c3 : t28c3.all Tiny.test=true := by decide +kernel
def t28c4 : List Tiny := [⟨u89,u409,u593,[]⟩,
⟨u89,u409,u601,[]⟩,
⟨u89,u409,u617,[]⟩,
⟨u89,u409,u641,[]⟩,
⟨u89,u409,u673,[]⟩,
⟨u89,u409,u761,[]⟩,
⟨u89,u409,u769,[]⟩,
⟨u89,u409,u809,[]⟩,
⟨u89,u409,u857,[]⟩,
⟨u89,u409,u881,[]⟩,
⟨u89,u433,u449,[]⟩,
⟨u89,u433,u457,[]⟩,
⟨u89,u433,u521,[]⟩,
⟨u89,u433,u569,[]⟩,
⟨u89,u433,u577,[]⟩,
⟨u89,u433,u593,[]⟩,
⟨u89,u433,u601,[]⟩,
⟨u89,u433,u617,[]⟩,
⟨u89,u433,u641,[]⟩,
⟨u89,u433,u673,[]⟩,
⟨u89,u433,u761,[]⟩,
⟨u89,u433,u769,[]⟩,
⟨u89,u433,u809,[]⟩,
⟨u89,u433,u857,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t28c4 : t28c4.all Tiny.test=true := by decide +kernel
def t28c5 : List Tiny := [⟨u89,u433,u881,[]⟩,
⟨u89,u449,u457,[]⟩,
⟨u89,u449,u521,[]⟩,
⟨u89,u449,u569,[]⟩,
⟨u89,u449,u577,[]⟩,
⟨u89,u449,u593,[]⟩,
⟨u89,u449,u601,[]⟩,
⟨u89,u449,u617,[]⟩,
⟨u89,u449,u641,[]⟩,
⟨u89,u449,u673,[]⟩,
⟨u89,u449,u761,[]⟩,
⟨u89,u449,u769,[]⟩,
⟨u89,u449,u809,[]⟩,
⟨u89,u449,u857,[]⟩,
⟨u89,u457,u521,[]⟩,
⟨u89,u457,u569,[]⟩,
⟨u89,u457,u577,[]⟩,
⟨u89,u457,u593,[]⟩,
⟨u89,u457,u601,[]⟩,
⟨u89,u457,u617,[]⟩,
⟨u89,u457,u641,[]⟩,
⟨u89,u457,u673,[]⟩,
⟨u89,u457,u761,[]⟩,
⟨u89,u457,u769,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t28c5 : t28c5.all Tiny.test=true := by decide +kernel
def vals28 := ((t28c0.map Tiny.value++(t28c1.map Tiny.value++t28c2.map Tiny.value))++(t28c3.map Tiny.value++(t28c4.map Tiny.value++t28c5.map Tiny.value)))
theorem all28 : ∀ d∈vals28,ExcludesDivisor d := (append_table (append_table (tabulated ok_t28c0) (append_table (tabulated ok_t28c1) (tabulated ok_t28c2))) (append_table (tabulated ok_t28c3) (append_table (tabulated ok_t28c4) (tabulated ok_t28c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t29c0 : List Tiny := [⟨u89,u457,u809,[]⟩,
⟨u89,u457,u857,[]⟩,
⟨u89,u521,u569,[]⟩,
⟨u89,u521,u577,[]⟩,
⟨u89,u521,u593,[]⟩,
⟨u89,u521,u601,[]⟩,
⟨u89,u521,u617,[]⟩,
⟨u89,u521,u641,[]⟩,
⟨u89,u521,u673,[]⟩,
⟨u89,u521,u761,[]⟩,
⟨u89,u521,u769,[]⟩,
⟨u89,u569,u577,[]⟩,
⟨u89,u569,u593,[]⟩,
⟨u89,u569,u601,[]⟩,
⟨u89,u569,u617,[]⟩,
⟨u89,u569,u641,[]⟩,
⟨u89,u569,u673,[]⟩,
⟨u89,u569,u761,[]⟩,
⟨u89,u569,u769,[]⟩,
⟨u89,u577,u593,[]⟩,
⟨u89,u577,u601,[]⟩,
⟨u89,u577,u617,[]⟩,
⟨u89,u577,u641,[]⟩,
⟨u89,u577,u673,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t29c0 : t29c0.all Tiny.test=true := by decide +kernel
def t29c1 : List Tiny := [⟨u89,u577,u761,[]⟩,
⟨u89,u593,u601,[]⟩,
⟨u89,u593,u617,[]⟩,
⟨u89,u593,u641,[]⟩,
⟨u89,u593,u673,[]⟩,
⟨u89,u601,u617,[]⟩,
⟨u89,u601,u641,[]⟩,
⟨u89,u601,u673,[]⟩,
⟨u89,u617,u641,[]⟩,
⟨u89,u617,u673,[]⟩,
⟨u89,u641,u673,[]⟩,
⟨u97,u113,u193,[f2,f17,f315887141761398401]⟩,
⟨u97,u113,u233,[]⟩,
⟨u97,u113,u241,[f521,f102378449458209137]⟩,
⟨u97,u113,u257,[f17,f673]⟩,
⟨u97,u113,u281,[f89]⟩,
⟨u97,u113,u313,[f2,f17,f73,f511033]⟩,
⟨u97,u113,u337,[]⟩,
⟨u97,u113,u353,[f521]⟩,
⟨u97,u113,u401,[f433]⟩,
⟨u97,u113,u409,[f2]⟩,
⟨u97,u113,u433,[]⟩,
⟨u97,u113,u449,[]⟩,
⟨u97,u113,u457,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t29c1 : t29c1.all Tiny.test=true := by decide +kernel
def t29c2 : List Tiny := [⟨u97,u113,u521,[f2,f25714361]⟩,
⟨u97,u113,u569,[]⟩,
⟨u97,u113,u577,[]⟩,
⟨u97,u113,u593,[]⟩,
⟨u97,u113,u601,[]⟩,
⟨u97,u113,u617,[]⟩,
⟨u97,u113,u641,[]⟩,
⟨u97,u113,u673,[f6141619900289281]⟩,
⟨u97,u113,u761,[]⟩,
⟨u97,u113,u769,[]⟩,
⟨u97,u113,u809,[]⟩,
⟨u97,u113,u857,[]⟩,
⟨u97,u113,u881,[]⟩,
⟨u97,u113,u929,[]⟩,
⟨u97,u113,u937,[]⟩,
⟨u97,u113,u953,[]⟩,
⟨u97,u113,u977,[]⟩,
⟨u97,u113,u1009,[]⟩,
⟨u97,u113,u1033,[]⟩,
⟨u97,u113,u1049,[]⟩,
⟨u97,u113,u1097,[]⟩,
⟨u97,u113,u1129,[]⟩,
⟨u97,u113,u1153,[]⟩,
⟨u97,u113,u1193,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t29c2 : t29c2.all Tiny.test=true := by decide +kernel
def t29c3 : List Tiny := [⟨u97,u113,u1201,[]⟩,
⟨u97,u113,u1217,[]⟩,
⟨u97,u113,u1249,[]⟩,
⟨u97,u113,u1289,[]⟩,
⟨u97,u113,u1297,[]⟩,
⟨u97,u113,u1321,[]⟩,
⟨u97,u113,u1361,[]⟩,
⟨u97,u113,u1409,[]⟩,
⟨u97,u113,u1433,[]⟩,
⟨u97,u113,u1481,[]⟩,
⟨u97,u113,u1489,[]⟩,
⟨u97,u113,u1553,[]⟩,
⟨u97,u113,u1601,[]⟩,
⟨u97,u113,u1609,[]⟩,
⟨u97,u137,u193,[f401]⟩,
⟨u97,u137,u233,[]⟩,
⟨u97,u137,u241,[f2,f29448169]⟩,
⟨u97,u137,u257,[f17]⟩,
⟨u97,u137,u281,[]⟩,
⟨u97,u137,u313,[f5799276371343569]⟩,
⟨u97,u137,u337,[f1321,f14537]⟩,
⟨u97,u137,u353,[]⟩,
⟨u97,u137,u401,[]⟩,
⟨u97,u137,u409,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t29c3 : t29c3.all Tiny.test=true := by decide +kernel
def t29c4 : List Tiny := [⟨u97,u137,u433,[]⟩,
⟨u97,u137,u449,[]⟩,
⟨u97,u137,u457,[]⟩,
⟨u97,u137,u521,[]⟩,
⟨u97,u137,u569,[]⟩,
⟨u97,u137,u577,[]⟩,
⟨u97,u137,u593,[]⟩,
⟨u97,u137,u601,[]⟩,
⟨u97,u137,u617,[]⟩,
⟨u97,u137,u641,[]⟩,
⟨u97,u137,u673,[]⟩,
⟨u97,u137,u761,[]⟩,
⟨u97,u137,u769,[]⟩,
⟨u97,u137,u809,[]⟩,
⟨u97,u137,u857,[]⟩,
⟨u97,u137,u881,[]⟩,
⟨u97,u137,u929,[]⟩,
⟨u97,u137,u937,[f2]⟩,
⟨u97,u137,u953,[]⟩,
⟨u97,u137,u977,[]⟩,
⟨u97,u137,u1009,[]⟩,
⟨u97,u137,u1033,[]⟩,
⟨u97,u137,u1049,[]⟩,
⟨u97,u137,u1097,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t29c4 : t29c4.all Tiny.test=true := by decide +kernel
def t29c5 : List Tiny := [⟨u97,u137,u1129,[]⟩,
⟨u97,u137,u1153,[]⟩,
⟨u97,u137,u1193,[]⟩,
⟨u97,u137,u1201,[]⟩,
⟨u97,u137,u1217,[]⟩,
⟨u97,u137,u1249,[]⟩,
⟨u97,u137,u1289,[]⟩,
⟨u97,u137,u1297,[]⟩,
⟨u97,u137,u1321,[]⟩,
⟨u97,u137,u1361,[]⟩,
⟨u97,u137,u1409,[]⟩,
⟨u97,u137,u1433,[]⟩,
⟨u97,u137,u1481,[]⟩,
⟨u97,u137,u1489,[]⟩,
⟨u97,u193,u233,[f14432456177221801]⟩,
⟨u97,u193,u241,[]⟩,
⟨u97,u193,u257,[]⟩,
⟨u97,u193,u281,[]⟩,
⟨u97,u193,u313,[]⟩,
⟨u97,u193,u337,[]⟩,
⟨u97,u193,u353,[]⟩,
⟨u97,u193,u401,[]⟩,
⟨u97,u193,u409,[]⟩,
⟨u97,u193,u433,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t29c5 : t29c5.all Tiny.test=true := by decide +kernel
def vals29 := ((t29c0.map Tiny.value++(t29c1.map Tiny.value++t29c2.map Tiny.value))++(t29c3.map Tiny.value++(t29c4.map Tiny.value++t29c5.map Tiny.value)))
theorem all29 : ∀ d∈vals29,ExcludesDivisor d := (append_table (append_table (tabulated ok_t29c0) (append_table (tabulated ok_t29c1) (tabulated ok_t29c2))) (append_table (tabulated ok_t29c3) (append_table (tabulated ok_t29c4) (tabulated ok_t29c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t30c0 : List Tiny := [⟨u97,u193,u449,[]⟩,
⟨u97,u193,u457,[]⟩,
⟨u97,u193,u521,[]⟩,
⟨u97,u193,u569,[]⟩,
⟨u97,u193,u577,[]⟩,
⟨u97,u193,u593,[]⟩,
⟨u97,u193,u601,[]⟩,
⟨u97,u193,u617,[]⟩,
⟨u97,u193,u641,[]⟩,
⟨u97,u193,u673,[]⟩,
⟨u97,u193,u761,[]⟩,
⟨u97,u193,u769,[]⟩,
⟨u97,u193,u809,[]⟩,
⟨u97,u193,u857,[]⟩,
⟨u97,u193,u881,[]⟩,
⟨u97,u193,u929,[]⟩,
⟨u97,u193,u937,[]⟩,
⟨u97,u193,u953,[]⟩,
⟨u97,u193,u977,[]⟩,
⟨u97,u193,u1009,[]⟩,
⟨u97,u193,u1033,[]⟩,
⟨u97,u193,u1049,[]⟩,
⟨u97,u193,u1097,[]⟩,
⟨u97,u193,u1129,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t30c0 : t30c0.all Tiny.test=true := by decide +kernel
def t30c1 : List Tiny := [⟨u97,u193,u1153,[]⟩,
⟨u97,u193,u1193,[]⟩,
⟨u97,u193,u1201,[]⟩,
⟨u97,u193,u1217,[]⟩,
⟨u97,u193,u1249,[]⟩,
⟨u97,u233,u241,[f17123116033658137]⟩,
⟨u97,u233,u257,[]⟩,
⟨u97,u233,u281,[]⟩,
⟨u97,u233,u313,[]⟩,
⟨u97,u233,u337,[]⟩,
⟨u97,u233,u353,[]⟩,
⟨u97,u233,u401,[]⟩,
⟨u97,u233,u409,[]⟩,
⟨u97,u233,u433,[]⟩,
⟨u97,u233,u449,[]⟩,
⟨u97,u233,u457,[]⟩,
⟨u97,u233,u521,[]⟩,
⟨u97,u233,u569,[]⟩,
⟨u97,u233,u577,[]⟩,
⟨u97,u233,u593,[]⟩,
⟨u97,u233,u601,[]⟩,
⟨u97,u233,u617,[]⟩,
⟨u97,u233,u641,[]⟩,
⟨u97,u233,u673,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t30c1 : t30c1.all Tiny.test=true := by decide +kernel
def t30c2 : List Tiny := [⟨u97,u233,u761,[]⟩,
⟨u97,u233,u769,[]⟩,
⟨u97,u233,u809,[]⟩,
⟨u97,u233,u857,[]⟩,
⟨u97,u233,u881,[]⟩,
⟨u97,u233,u929,[]⟩,
⟨u97,u233,u937,[]⟩,
⟨u97,u233,u953,[]⟩,
⟨u97,u233,u977,[]⟩,
⟨u97,u233,u1009,[]⟩,
⟨u97,u233,u1033,[]⟩,
⟨u97,u233,u1049,[]⟩,
⟨u97,u233,u1097,[]⟩,
⟨u97,u233,u1129,[]⟩,
⟨u97,u233,u1153,[]⟩,
⟨u97,u241,u257,[]⟩,
⟨u97,u241,u281,[]⟩,
⟨u97,u241,u313,[]⟩,
⟨u97,u241,u337,[]⟩,
⟨u97,u241,u353,[]⟩,
⟨u97,u241,u401,[]⟩,
⟨u97,u241,u409,[]⟩,
⟨u97,u241,u433,[]⟩,
⟨u97,u241,u449,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t30c2 : t30c2.all Tiny.test=true := by decide +kernel
def t30c3 : List Tiny := [⟨u97,u241,u457,[]⟩,
⟨u97,u241,u521,[]⟩,
⟨u97,u241,u569,[]⟩,
⟨u97,u241,u577,[]⟩,
⟨u97,u241,u593,[f2]⟩,
⟨u97,u241,u601,[]⟩,
⟨u97,u241,u617,[]⟩,
⟨u97,u241,u641,[]⟩,
⟨u97,u241,u673,[]⟩,
⟨u97,u241,u761,[]⟩,
⟨u97,u241,u769,[]⟩,
⟨u97,u241,u809,[]⟩,
⟨u97,u241,u857,[]⟩,
⟨u97,u241,u881,[]⟩,
⟨u97,u241,u929,[]⟩,
⟨u97,u241,u937,[]⟩,
⟨u97,u241,u953,[]⟩,
⟨u97,u241,u977,[]⟩,
⟨u97,u241,u1009,[]⟩,
⟨u97,u241,u1033,[]⟩,
⟨u97,u241,u1049,[]⟩,
⟨u97,u241,u1097,[]⟩,
⟨u97,u241,u1129,[]⟩,
⟨u97,u257,u281,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t30c3 : t30c3.all Tiny.test=true := by decide +kernel
def t30c4 : List Tiny := [⟨u97,u257,u313,[]⟩,
⟨u97,u257,u337,[]⟩,
⟨u97,u257,u353,[]⟩,
⟨u97,u257,u401,[]⟩,
⟨u97,u257,u409,[]⟩,
⟨u97,u257,u433,[]⟩,
⟨u97,u257,u449,[]⟩,
⟨u97,u257,u457,[]⟩,
⟨u97,u257,u521,[]⟩,
⟨u97,u257,u569,[]⟩,
⟨u97,u257,u577,[]⟩,
⟨u97,u257,u593,[f881]⟩,
⟨u97,u257,u601,[]⟩,
⟨u97,u257,u617,[]⟩,
⟨u97,u257,u641,[]⟩,
⟨u97,u257,u673,[]⟩,
⟨u97,u257,u761,[]⟩,
⟨u97,u257,u769,[]⟩,
⟨u97,u257,u809,[]⟩,
⟨u97,u257,u857,[]⟩,
⟨u97,u257,u881,[]⟩,
⟨u97,u257,u929,[f4201]⟩,
⟨u97,u257,u937,[]⟩,
⟨u97,u257,u953,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t30c4 : t30c4.all Tiny.test=true := by decide +kernel
def t30c5 : List Tiny := [⟨u97,u257,u977,[]⟩,
⟨u97,u257,u1009,[]⟩,
⟨u97,u257,u1033,[]⟩,
⟨u97,u257,u1049,[]⟩,
⟨u97,u257,u1097,[]⟩,
⟨u97,u281,u313,[]⟩,
⟨u97,u281,u337,[]⟩,
⟨u97,u281,u353,[]⟩,
⟨u97,u281,u401,[]⟩,
⟨u97,u281,u409,[]⟩,
⟨u97,u281,u433,[]⟩,
⟨u97,u281,u449,[]⟩,
⟨u97,u281,u457,[]⟩,
⟨u97,u281,u521,[]⟩,
⟨u97,u281,u569,[]⟩,
⟨u97,u281,u577,[]⟩,
⟨u97,u281,u593,[]⟩,
⟨u97,u281,u601,[]⟩,
⟨u97,u281,u617,[]⟩,
⟨u97,u281,u641,[]⟩,
⟨u97,u281,u673,[]⟩,
⟨u97,u281,u761,[]⟩,
⟨u97,u281,u769,[]⟩,
⟨u97,u281,u809,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t30c5 : t30c5.all Tiny.test=true := by decide +kernel
def vals30 := ((t30c0.map Tiny.value++(t30c1.map Tiny.value++t30c2.map Tiny.value))++(t30c3.map Tiny.value++(t30c4.map Tiny.value++t30c5.map Tiny.value)))
theorem all30 : ∀ d∈vals30,ExcludesDivisor d := (append_table (append_table (tabulated ok_t30c0) (append_table (tabulated ok_t30c1) (tabulated ok_t30c2))) (append_table (tabulated ok_t30c3) (append_table (tabulated ok_t30c4) (tabulated ok_t30c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t31c0 : List Tiny := [⟨u97,u281,u857,[]⟩,
⟨u97,u281,u881,[]⟩,
⟨u97,u281,u929,[]⟩,
⟨u97,u281,u937,[]⟩,
⟨u97,u281,u953,[]⟩,
⟨u97,u281,u977,[]⟩,
⟨u97,u281,u1009,[]⟩,
⟨u97,u281,u1033,[]⟩,
⟨u97,u281,u1049,[]⟩,
⟨u97,u313,u337,[]⟩,
⟨u97,u313,u353,[f17]⟩,
⟨u97,u313,u401,[]⟩,
⟨u97,u313,u409,[]⟩,
⟨u97,u313,u433,[]⟩,
⟨u97,u313,u449,[]⟩,
⟨u97,u313,u457,[]⟩,
⟨u97,u313,u521,[]⟩,
⟨u97,u313,u569,[]⟩,
⟨u97,u313,u577,[]⟩,
⟨u97,u313,u593,[]⟩,
⟨u97,u313,u601,[]⟩,
⟨u97,u313,u617,[]⟩,
⟨u97,u313,u641,[]⟩,
⟨u97,u313,u673,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t31c0 : t31c0.all Tiny.test=true := by decide +kernel
def t31c1 : List Tiny := [⟨u97,u313,u761,[]⟩,
⟨u97,u313,u769,[]⟩,
⟨u97,u313,u809,[]⟩,
⟨u97,u313,u857,[]⟩,
⟨u97,u313,u881,[]⟩,
⟨u97,u313,u929,[]⟩,
⟨u97,u313,u937,[]⟩,
⟨u97,u313,u953,[]⟩,
⟨u97,u313,u977,[]⟩,
⟨u97,u337,u353,[]⟩,
⟨u97,u337,u401,[]⟩,
⟨u97,u337,u409,[]⟩,
⟨u97,u337,u433,[]⟩,
⟨u97,u337,u449,[]⟩,
⟨u97,u337,u457,[]⟩,
⟨u97,u337,u521,[]⟩,
⟨u97,u337,u569,[]⟩,
⟨u97,u337,u577,[]⟩,
⟨u97,u337,u593,[]⟩,
⟨u97,u337,u601,[]⟩,
⟨u97,u337,u617,[]⟩,
⟨u97,u337,u641,[]⟩,
⟨u97,u337,u673,[]⟩,
⟨u97,u337,u761,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t31c1 : t31c1.all Tiny.test=true := by decide +kernel
def t31c2 : List Tiny := [⟨u97,u337,u769,[]⟩,
⟨u97,u337,u809,[]⟩,
⟨u97,u337,u857,[]⟩,
⟨u97,u337,u881,[]⟩,
⟨u97,u337,u929,[]⟩,
⟨u97,u337,u937,[]⟩,
⟨u97,u337,u953,[]⟩,
⟨u97,u353,u401,[]⟩,
⟨u97,u353,u409,[]⟩,
⟨u97,u353,u433,[]⟩,
⟨u97,u353,u449,[]⟩,
⟨u97,u353,u457,[]⟩,
⟨u97,u353,u521,[]⟩,
⟨u97,u353,u569,[]⟩,
⟨u97,u353,u577,[]⟩,
⟨u97,u353,u593,[]⟩,
⟨u97,u353,u601,[]⟩,
⟨u97,u353,u617,[]⟩,
⟨u97,u353,u641,[]⟩,
⟨u97,u353,u673,[]⟩,
⟨u97,u353,u761,[]⟩,
⟨u97,u353,u769,[]⟩,
⟨u97,u353,u809,[]⟩,
⟨u97,u353,u857,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t31c2 : t31c2.all Tiny.test=true := by decide +kernel
def t31c3 : List Tiny := [⟨u97,u353,u881,[]⟩,
⟨u97,u353,u929,[]⟩,
⟨u97,u353,u937,[]⟩,
⟨u97,u401,u409,[f2]⟩,
⟨u97,u401,u433,[]⟩,
⟨u97,u401,u449,[]⟩,
⟨u97,u401,u457,[]⟩,
⟨u97,u401,u521,[]⟩,
⟨u97,u401,u569,[]⟩,
⟨u97,u401,u577,[]⟩,
⟨u97,u401,u593,[]⟩,
⟨u97,u401,u601,[]⟩,
⟨u97,u401,u617,[]⟩,
⟨u97,u401,u641,[]⟩,
⟨u97,u401,u673,[]⟩,
⟨u97,u401,u761,[]⟩,
⟨u97,u401,u769,[]⟩,
⟨u97,u401,u809,[]⟩,
⟨u97,u401,u857,[]⟩,
⟨u97,u409,u433,[]⟩,
⟨u97,u409,u449,[]⟩,
⟨u97,u409,u457,[]⟩,
⟨u97,u409,u521,[]⟩,
⟨u97,u409,u569,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t31c3 : t31c3.all Tiny.test=true := by decide +kernel
def t31c4 : List Tiny := [⟨u97,u409,u577,[]⟩,
⟨u97,u409,u593,[]⟩,
⟨u97,u409,u601,[]⟩,
⟨u97,u409,u617,[]⟩,
⟨u97,u409,u641,[]⟩,
⟨u97,u409,u673,[]⟩,
⟨u97,u409,u761,[]⟩,
⟨u97,u409,u769,[]⟩,
⟨u97,u409,u809,[]⟩,
⟨u97,u409,u857,[]⟩,
⟨u97,u433,u449,[]⟩,
⟨u97,u433,u457,[]⟩,
⟨u97,u433,u521,[]⟩,
⟨u97,u433,u569,[]⟩,
⟨u97,u433,u577,[]⟩,
⟨u97,u433,u593,[]⟩,
⟨u97,u433,u601,[]⟩,
⟨u97,u433,u617,[]⟩,
⟨u97,u433,u641,[]⟩,
⟨u97,u433,u673,[]⟩,
⟨u97,u433,u761,[]⟩,
⟨u97,u433,u769,[]⟩,
⟨u97,u433,u809,[]⟩,
⟨u97,u449,u457,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t31c4 : t31c4.all Tiny.test=true := by decide +kernel
def t31c5 : List Tiny := [⟨u97,u449,u521,[]⟩,
⟨u97,u449,u569,[]⟩,
⟨u97,u449,u577,[]⟩,
⟨u97,u449,u593,[]⟩,
⟨u97,u449,u601,[]⟩,
⟨u97,u449,u617,[]⟩,
⟨u97,u449,u641,[]⟩,
⟨u97,u449,u673,[]⟩,
⟨u97,u449,u761,[]⟩,
⟨u97,u449,u769,[]⟩,
⟨u97,u449,u809,[]⟩,
⟨u97,u457,u521,[]⟩,
⟨u97,u457,u569,[]⟩,
⟨u97,u457,u577,[]⟩,
⟨u97,u457,u593,[]⟩,
⟨u97,u457,u601,[]⟩,
⟨u97,u457,u617,[]⟩,
⟨u97,u457,u641,[]⟩,
⟨u97,u457,u673,[]⟩,
⟨u97,u457,u761,[]⟩,
⟨u97,u457,u769,[]⟩,
⟨u97,u457,u809,[]⟩,
⟨u97,u521,u569,[]⟩,
⟨u97,u521,u577,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t31c5 : t31c5.all Tiny.test=true := by decide +kernel
def vals31 := ((t31c0.map Tiny.value++(t31c1.map Tiny.value++t31c2.map Tiny.value))++(t31c3.map Tiny.value++(t31c4.map Tiny.value++t31c5.map Tiny.value)))
theorem all31 : ∀ d∈vals31,ExcludesDivisor d := (append_table (append_table (tabulated ok_t31c0) (append_table (tabulated ok_t31c1) (tabulated ok_t31c2))) (append_table (tabulated ok_t31c3) (append_table (tabulated ok_t31c4) (tabulated ok_t31c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t32c0 : List Tiny := [⟨u97,u521,u593,[]⟩,
⟨u97,u521,u601,[]⟩,
⟨u97,u521,u617,[]⟩,
⟨u97,u521,u641,[]⟩,
⟨u97,u521,u673,[]⟩,
⟨u97,u521,u761,[]⟩,
⟨u97,u521,u769,[]⟩,
⟨u97,u569,u577,[]⟩,
⟨u97,u569,u593,[]⟩,
⟨u97,u569,u601,[]⟩,
⟨u97,u569,u617,[]⟩,
⟨u97,u569,u641,[]⟩,
⟨u97,u569,u673,[]⟩,
⟨u97,u577,u593,[]⟩,
⟨u97,u577,u601,[]⟩,
⟨u97,u577,u617,[]⟩,
⟨u97,u577,u641,[]⟩,
⟨u97,u577,u673,[]⟩,
⟨u97,u593,u601,[]⟩,
⟨u97,u593,u617,[]⟩,
⟨u97,u593,u641,[]⟩,
⟨u97,u593,u673,[]⟩,
⟨u97,u601,u617,[]⟩,
⟨u97,u601,u641,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t32c0 : t32c0.all Tiny.test=true := by decide +kernel
def t32c1 : List Tiny := [⟨u97,u601,u673,[]⟩,
⟨u97,u617,u641,[]⟩,
⟨u97,u617,u673,[]⟩,
⟨u97,u641,u673,[]⟩,
⟨u113,u137,u193,[f2]⟩,
⟨u113,u137,u233,[f17]⟩,
⟨u113,u137,u241,[f2]⟩,
⟨u113,u137,u257,[]⟩,
⟨u113,u137,u281,[f17]⟩,
⟨u113,u137,u313,[]⟩,
⟨u113,u137,u337,[]⟩,
⟨u113,u137,u353,[f2]⟩,
⟨u113,u137,u401,[]⟩,
⟨u113,u137,u409,[]⟩,
⟨u113,u137,u433,[]⟩,
⟨u113,u137,u449,[]⟩,
⟨u113,u137,u457,[]⟩,
⟨u113,u137,u521,[]⟩,
⟨u113,u137,u569,[]⟩,
⟨u113,u137,u577,[]⟩,
⟨u113,u137,u593,[]⟩,
⟨u113,u137,u601,[]⟩,
⟨u113,u137,u617,[]⟩,
⟨u113,u137,u641,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t32c1 : t32c1.all Tiny.test=true := by decide +kernel
def t32c2 : List Tiny := [⟨u113,u137,u673,[]⟩,
⟨u113,u137,u761,[]⟩,
⟨u113,u137,u769,[]⟩,
⟨u113,u137,u809,[]⟩,
⟨u113,u137,u857,[]⟩,
⟨u113,u137,u881,[]⟩,
⟨u113,u137,u929,[]⟩,
⟨u113,u137,u937,[]⟩,
⟨u113,u137,u953,[]⟩,
⟨u113,u137,u977,[]⟩,
⟨u113,u137,u1009,[]⟩,
⟨u113,u137,u1033,[]⟩,
⟨u113,u137,u1049,[]⟩,
⟨u113,u137,u1097,[]⟩,
⟨u113,u137,u1129,[]⟩,
⟨u113,u137,u1153,[]⟩,
⟨u113,u137,u1193,[]⟩,
⟨u113,u137,u1201,[]⟩,
⟨u113,u137,u1217,[]⟩,
⟨u113,u137,u1249,[]⟩,
⟨u113,u137,u1289,[]⟩,
⟨u113,u137,u1297,[]⟩,
⟨u113,u137,u1321,[]⟩,
⟨u113,u137,u1361,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t32c2 : t32c2.all Tiny.test=true := by decide +kernel
def t32c3 : List Tiny := [⟨u113,u193,u233,[]⟩,
⟨u113,u193,u241,[f2881756753242673]⟩,
⟨u113,u193,u257,[]⟩,
⟨u113,u193,u281,[]⟩,
⟨u113,u193,u313,[]⟩,
⟨u113,u193,u337,[]⟩,
⟨u113,u193,u353,[f1009]⟩,
⟨u113,u193,u401,[]⟩,
⟨u113,u193,u409,[]⟩,
⟨u113,u193,u433,[]⟩,
⟨u113,u193,u449,[]⟩,
⟨u113,u193,u457,[]⟩,
⟨u113,u193,u521,[]⟩,
⟨u113,u193,u569,[]⟩,
⟨u113,u193,u577,[]⟩,
⟨u113,u193,u593,[]⟩,
⟨u113,u193,u601,[]⟩,
⟨u113,u193,u617,[]⟩,
⟨u113,u193,u641,[]⟩,
⟨u113,u193,u673,[]⟩,
⟨u113,u193,u761,[]⟩,
⟨u113,u193,u769,[]⟩,
⟨u113,u193,u809,[]⟩,
⟨u113,u193,u857,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t32c3 : t32c3.all Tiny.test=true := by decide +kernel
def t32c4 : List Tiny := [⟨u113,u193,u881,[]⟩,
⟨u113,u193,u929,[]⟩,
⟨u113,u193,u937,[]⟩,
⟨u113,u193,u953,[]⟩,
⟨u113,u193,u977,[]⟩,
⟨u113,u193,u1009,[]⟩,
⟨u113,u193,u1033,[]⟩,
⟨u113,u193,u1049,[]⟩,
⟨u113,u193,u1097,[]⟩,
⟨u113,u193,u1129,[]⟩,
⟨u113,u193,u1153,[]⟩,
⟨u113,u233,u241,[]⟩,
⟨u113,u233,u257,[f17]⟩,
⟨u113,u233,u281,[]⟩,
⟨u113,u233,u313,[]⟩,
⟨u113,u233,u337,[]⟩,
⟨u113,u233,u353,[]⟩,
⟨u113,u233,u401,[]⟩,
⟨u113,u233,u409,[]⟩,
⟨u113,u233,u433,[]⟩,
⟨u113,u233,u449,[f2]⟩,
⟨u113,u233,u457,[]⟩,
⟨u113,u233,u521,[]⟩,
⟨u113,u233,u569,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t32c4 : t32c4.all Tiny.test=true := by decide +kernel
def t32c5 : List Tiny := [⟨u113,u233,u577,[]⟩,
⟨u113,u233,u593,[]⟩,
⟨u113,u233,u601,[]⟩,
⟨u113,u233,u617,[]⟩,
⟨u113,u233,u641,[]⟩,
⟨u113,u233,u673,[]⟩,
⟨u113,u233,u761,[]⟩,
⟨u113,u233,u769,[]⟩,
⟨u113,u233,u809,[]⟩,
⟨u113,u233,u857,[]⟩,
⟨u113,u233,u881,[]⟩,
⟨u113,u233,u929,[]⟩,
⟨u113,u233,u937,[]⟩,
⟨u113,u233,u953,[]⟩,
⟨u113,u233,u977,[]⟩,
⟨u113,u233,u1009,[]⟩,
⟨u113,u233,u1033,[]⟩,
⟨u113,u233,u1049,[]⟩,
⟨u113,u241,u257,[]⟩,
⟨u113,u241,u281,[]⟩,
⟨u113,u241,u313,[]⟩,
⟨u113,u241,u337,[]⟩,
⟨u113,u241,u353,[]⟩,
⟨u113,u241,u401,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t32c5 : t32c5.all Tiny.test=true := by decide +kernel
def vals32 := ((t32c0.map Tiny.value++(t32c1.map Tiny.value++t32c2.map Tiny.value))++(t32c3.map Tiny.value++(t32c4.map Tiny.value++t32c5.map Tiny.value)))
theorem all32 : ∀ d∈vals32,ExcludesDivisor d := (append_table (append_table (tabulated ok_t32c0) (append_table (tabulated ok_t32c1) (tabulated ok_t32c2))) (append_table (tabulated ok_t32c3) (append_table (tabulated ok_t32c4) (tabulated ok_t32c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t33c0 : List Tiny := [⟨u113,u241,u409,[]⟩,
⟨u113,u241,u433,[]⟩,
⟨u113,u241,u449,[]⟩,
⟨u113,u241,u457,[]⟩,
⟨u113,u241,u521,[]⟩,
⟨u113,u241,u569,[]⟩,
⟨u113,u241,u577,[]⟩,
⟨u113,u241,u593,[]⟩,
⟨u113,u241,u601,[]⟩,
⟨u113,u241,u617,[]⟩,
⟨u113,u241,u641,[]⟩,
⟨u113,u241,u673,[]⟩,
⟨u113,u241,u761,[]⟩,
⟨u113,u241,u769,[]⟩,
⟨u113,u241,u809,[]⟩,
⟨u113,u241,u857,[]⟩,
⟨u113,u241,u881,[]⟩,
⟨u113,u241,u929,[]⟩,
⟨u113,u241,u937,[]⟩,
⟨u113,u241,u953,[]⟩,
⟨u113,u241,u977,[]⟩,
⟨u113,u241,u1009,[]⟩,
⟨u113,u241,u1033,[]⟩,
⟨u113,u241,u1049,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t33c0 : t33c0.all Tiny.test=true := by decide +kernel
def t33c1 : List Tiny := [⟨u113,u257,u281,[]⟩,
⟨u113,u257,u313,[]⟩,
⟨u113,u257,u337,[f97]⟩,
⟨u113,u257,u353,[]⟩,
⟨u113,u257,u401,[]⟩,
⟨u113,u257,u409,[]⟩,
⟨u113,u257,u433,[]⟩,
⟨u113,u257,u449,[]⟩,
⟨u113,u257,u457,[]⟩,
⟨u113,u257,u521,[]⟩,
⟨u113,u257,u569,[]⟩,
⟨u113,u257,u577,[]⟩,
⟨u113,u257,u593,[]⟩,
⟨u113,u257,u601,[]⟩,
⟨u113,u257,u617,[]⟩,
⟨u113,u257,u641,[]⟩,
⟨u113,u257,u673,[]⟩,
⟨u113,u257,u761,[]⟩,
⟨u113,u257,u769,[f2]⟩,
⟨u113,u257,u809,[]⟩,
⟨u113,u257,u857,[]⟩,
⟨u113,u257,u881,[]⟩,
⟨u113,u257,u929,[]⟩,
⟨u113,u257,u937,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t33c1 : t33c1.all Tiny.test=true := by decide +kernel
def t33c2 : List Tiny := [⟨u113,u257,u953,[]⟩,
⟨u113,u257,u977,[]⟩,
⟨u113,u257,u1009,[]⟩,
⟨u113,u281,u313,[]⟩,
⟨u113,u281,u337,[]⟩,
⟨u113,u281,u353,[f2]⟩,
⟨u113,u281,u401,[]⟩,
⟨u113,u281,u409,[]⟩,
⟨u113,u281,u433,[]⟩,
⟨u113,u281,u449,[]⟩,
⟨u113,u281,u457,[]⟩,
⟨u113,u281,u521,[]⟩,
⟨u113,u281,u569,[]⟩,
⟨u113,u281,u577,[]⟩,
⟨u113,u281,u593,[]⟩,
⟨u113,u281,u601,[f17]⟩,
⟨u113,u281,u617,[]⟩,
⟨u113,u281,u641,[]⟩,
⟨u113,u281,u673,[]⟩,
⟨u113,u281,u761,[]⟩,
⟨u113,u281,u769,[]⟩,
⟨u113,u281,u809,[]⟩,
⟨u113,u281,u857,[]⟩,
⟨u113,u281,u881,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t33c2 : t33c2.all Tiny.test=true := by decide +kernel
def t33c3 : List Tiny := [⟨u113,u281,u929,[]⟩,
⟨u113,u281,u937,[]⟩,
⟨u113,u281,u953,[]⟩,
⟨u113,u313,u337,[]⟩,
⟨u113,u313,u353,[]⟩,
⟨u113,u313,u401,[]⟩,
⟨u113,u313,u409,[]⟩,
⟨u113,u313,u433,[]⟩,
⟨u113,u313,u449,[]⟩,
⟨u113,u313,u457,[]⟩,
⟨u113,u313,u521,[]⟩,
⟨u113,u313,u569,[]⟩,
⟨u113,u313,u577,[]⟩,
⟨u113,u313,u593,[]⟩,
⟨u113,u313,u601,[]⟩,
⟨u113,u313,u617,[]⟩,
⟨u113,u313,u641,[]⟩,
⟨u113,u313,u673,[]⟩,
⟨u113,u313,u761,[]⟩,
⟨u113,u313,u769,[]⟩,
⟨u113,u313,u809,[]⟩,
⟨u113,u313,u857,[]⟩,
⟨u113,u313,u881,[]⟩,
⟨u113,u337,u353,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t33c3 : t33c3.all Tiny.test=true := by decide +kernel
def t33c4 : List Tiny := [⟨u113,u337,u401,[]⟩,
⟨u113,u337,u409,[]⟩,
⟨u113,u337,u433,[]⟩,
⟨u113,u337,u449,[]⟩,
⟨u113,u337,u457,[]⟩,
⟨u113,u337,u521,[]⟩,
⟨u113,u337,u569,[]⟩,
⟨u113,u337,u577,[]⟩,
⟨u113,u337,u593,[]⟩,
⟨u113,u337,u601,[]⟩,
⟨u113,u337,u617,[]⟩,
⟨u113,u337,u641,[]⟩,
⟨u113,u337,u673,[]⟩,
⟨u113,u337,u761,[]⟩,
⟨u113,u337,u769,[]⟩,
⟨u113,u337,u809,[]⟩,
⟨u113,u337,u857,[]⟩,
⟨u113,u337,u881,[]⟩,
⟨u113,u353,u401,[]⟩,
⟨u113,u353,u409,[]⟩,
⟨u113,u353,u433,[]⟩,
⟨u113,u353,u449,[]⟩,
⟨u113,u353,u457,[]⟩,
⟨u113,u353,u521,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t33c4 : t33c4.all Tiny.test=true := by decide +kernel
def t33c5 : List Tiny := [⟨u113,u353,u569,[]⟩,
⟨u113,u353,u577,[]⟩,
⟨u113,u353,u593,[]⟩,
⟨u113,u353,u601,[]⟩,
⟨u113,u353,u617,[]⟩,
⟨u113,u353,u641,[]⟩,
⟨u113,u353,u673,[]⟩,
⟨u113,u353,u761,[]⟩,
⟨u113,u353,u769,[]⟩,
⟨u113,u353,u809,[]⟩,
⟨u113,u353,u857,[]⟩,
⟨u113,u401,u409,[]⟩,
⟨u113,u401,u433,[]⟩,
⟨u113,u401,u449,[]⟩,
⟨u113,u401,u457,[]⟩,
⟨u113,u401,u521,[]⟩,
⟨u113,u401,u569,[]⟩,
⟨u113,u401,u577,[]⟩,
⟨u113,u401,u593,[]⟩,
⟨u113,u401,u601,[]⟩,
⟨u113,u401,u617,[]⟩,
⟨u113,u401,u641,[]⟩,
⟨u113,u401,u673,[]⟩,
⟨u113,u401,u761,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t33c5 : t33c5.all Tiny.test=true := by decide +kernel
def vals33 := ((t33c0.map Tiny.value++(t33c1.map Tiny.value++t33c2.map Tiny.value))++(t33c3.map Tiny.value++(t33c4.map Tiny.value++t33c5.map Tiny.value)))
theorem all33 : ∀ d∈vals33,ExcludesDivisor d := (append_table (append_table (tabulated ok_t33c0) (append_table (tabulated ok_t33c1) (tabulated ok_t33c2))) (append_table (tabulated ok_t33c3) (append_table (tabulated ok_t33c4) (tabulated ok_t33c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t34c0 : List Tiny := [⟨u113,u401,u769,[]⟩,
⟨u113,u401,u809,[]⟩,
⟨u113,u409,u433,[]⟩,
⟨u113,u409,u449,[]⟩,
⟨u113,u409,u457,[]⟩,
⟨u113,u409,u521,[]⟩,
⟨u113,u409,u569,[]⟩,
⟨u113,u409,u577,[]⟩,
⟨u113,u409,u593,[]⟩,
⟨u113,u409,u601,[]⟩,
⟨u113,u409,u617,[]⟩,
⟨u113,u409,u641,[]⟩,
⟨u113,u409,u673,[]⟩,
⟨u113,u409,u761,[]⟩,
⟨u113,u409,u769,[]⟩,
⟨u113,u433,u449,[]⟩,
⟨u113,u433,u457,[]⟩,
⟨u113,u433,u521,[]⟩,
⟨u113,u433,u569,[]⟩,
⟨u113,u433,u577,[]⟩,
⟨u113,u433,u593,[]⟩,
⟨u113,u433,u601,[]⟩,
⟨u113,u433,u617,[]⟩,
⟨u113,u433,u641,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t34c0 : t34c0.all Tiny.test=true := by decide +kernel
def t34c1 : List Tiny := [⟨u113,u433,u673,[]⟩,
⟨u113,u433,u761,[]⟩,
⟨u113,u433,u769,[]⟩,
⟨u113,u449,u457,[]⟩,
⟨u113,u449,u521,[]⟩,
⟨u113,u449,u569,[]⟩,
⟨u113,u449,u577,[]⟩,
⟨u113,u449,u593,[]⟩,
⟨u113,u449,u601,[]⟩,
⟨u113,u449,u617,[]⟩,
⟨u113,u449,u641,[]⟩,
⟨u113,u449,u673,[]⟩,
⟨u113,u449,u761,[]⟩,
⟨u113,u449,u769,[]⟩,
⟨u113,u457,u521,[]⟩,
⟨u113,u457,u569,[]⟩,
⟨u113,u457,u577,[]⟩,
⟨u113,u457,u593,[]⟩,
⟨u113,u457,u601,[]⟩,
⟨u113,u457,u617,[]⟩,
⟨u113,u457,u641,[]⟩,
⟨u113,u457,u673,[]⟩,
⟨u113,u457,u761,[]⟩,
⟨u113,u521,u569,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t34c1 : t34c1.all Tiny.test=true := by decide +kernel
def t34c2 : List Tiny := [⟨u113,u521,u577,[]⟩,
⟨u113,u521,u593,[]⟩,
⟨u113,u521,u601,[]⟩,
⟨u113,u521,u617,[]⟩,
⟨u113,u521,u641,[]⟩,
⟨u113,u521,u673,[]⟩,
⟨u113,u569,u577,[]⟩,
⟨u113,u569,u593,[]⟩,
⟨u113,u569,u601,[]⟩,
⟨u113,u569,u617,[]⟩,
⟨u113,u569,u641,[]⟩,
⟨u113,u569,u673,[]⟩,
⟨u113,u577,u593,[]⟩,
⟨u113,u577,u601,[]⟩,
⟨u113,u577,u617,[]⟩,
⟨u113,u577,u641,[]⟩,
⟨u113,u577,u673,[]⟩,
⟨u113,u593,u601,[]⟩,
⟨u113,u593,u617,[]⟩,
⟨u113,u593,u641,[]⟩,
⟨u113,u601,u617,[]⟩,
⟨u113,u601,u641,[]⟩,
⟨u113,u617,u641,[]⟩,
⟨u137,u193,u233,[f2]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t34c2 : t34c2.all Tiny.test=true := by decide +kernel
def t34c3 : List Tiny := [⟨u137,u193,u241,[]⟩,
⟨u137,u193,u257,[f2]⟩,
⟨u137,u193,u281,[]⟩,
⟨u137,u193,u313,[f29761]⟩,
⟨u137,u193,u337,[]⟩,
⟨u137,u193,u353,[]⟩,
⟨u137,u193,u401,[]⟩,
⟨u137,u193,u409,[]⟩,
⟨u137,u193,u433,[]⟩,
⟨u137,u193,u449,[]⟩,
⟨u137,u193,u457,[]⟩,
⟨u137,u193,u521,[]⟩,
⟨u137,u193,u569,[]⟩,
⟨u137,u193,u577,[]⟩,
⟨u137,u193,u593,[]⟩,
⟨u137,u193,u601,[]⟩,
⟨u137,u193,u617,[]⟩,
⟨u137,u193,u641,[]⟩,
⟨u137,u193,u673,[]⟩,
⟨u137,u193,u761,[]⟩,
⟨u137,u193,u769,[]⟩,
⟨u137,u193,u809,[]⟩,
⟨u137,u193,u857,[]⟩,
⟨u137,u193,u881,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t34c3 : t34c3.all Tiny.test=true := by decide +kernel
def t34c4 : List Tiny := [⟨u137,u193,u929,[]⟩,
⟨u137,u193,u937,[]⟩,
⟨u137,u193,u953,[]⟩,
⟨u137,u193,u977,[]⟩,
⟨u137,u193,u1009,[]⟩,
⟨u137,u193,u1033,[]⟩,
⟨u137,u193,u1049,[]⟩,
⟨u137,u233,u241,[]⟩,
⟨u137,u233,u257,[]⟩,
⟨u137,u233,u281,[]⟩,
⟨u137,u233,u313,[]⟩,
⟨u137,u233,u337,[]⟩,
⟨u137,u233,u353,[]⟩,
⟨u137,u233,u401,[]⟩,
⟨u137,u233,u409,[]⟩,
⟨u137,u233,u433,[]⟩,
⟨u137,u233,u449,[]⟩,
⟨u137,u233,u457,[]⟩,
⟨u137,u233,u521,[]⟩,
⟨u137,u233,u569,[]⟩,
⟨u137,u233,u577,[]⟩,
⟨u137,u233,u593,[]⟩,
⟨u137,u233,u601,[]⟩,
⟨u137,u233,u617,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t34c4 : t34c4.all Tiny.test=true := by decide +kernel
def t34c5 : List Tiny := [⟨u137,u233,u641,[]⟩,
⟨u137,u233,u673,[]⟩,
⟨u137,u233,u761,[]⟩,
⟨u137,u233,u769,[]⟩,
⟨u137,u233,u809,[]⟩,
⟨u137,u233,u857,[]⟩,
⟨u137,u233,u881,[]⟩,
⟨u137,u233,u929,[]⟩,
⟨u137,u233,u937,[]⟩,
⟨u137,u233,u953,[]⟩,
⟨u137,u241,u257,[]⟩,
⟨u137,u241,u281,[]⟩,
⟨u137,u241,u313,[]⟩,
⟨u137,u241,u337,[]⟩,
⟨u137,u241,u353,[]⟩,
⟨u137,u241,u401,[]⟩,
⟨u137,u241,u409,[]⟩,
⟨u137,u241,u433,[f2]⟩,
⟨u137,u241,u449,[]⟩,
⟨u137,u241,u457,[]⟩,
⟨u137,u241,u521,[]⟩,
⟨u137,u241,u569,[]⟩,
⟨u137,u241,u577,[]⟩,
⟨u137,u241,u593,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t34c5 : t34c5.all Tiny.test=true := by decide +kernel
def vals34 := ((t34c0.map Tiny.value++(t34c1.map Tiny.value++t34c2.map Tiny.value))++(t34c3.map Tiny.value++(t34c4.map Tiny.value++t34c5.map Tiny.value)))
theorem all34 : ∀ d∈vals34,ExcludesDivisor d := (append_table (append_table (tabulated ok_t34c0) (append_table (tabulated ok_t34c1) (tabulated ok_t34c2))) (append_table (tabulated ok_t34c3) (append_table (tabulated ok_t34c4) (tabulated ok_t34c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t35c0 : List Tiny := [⟨u137,u241,u601,[]⟩,
⟨u137,u241,u617,[]⟩,
⟨u137,u241,u641,[]⟩,
⟨u137,u241,u673,[]⟩,
⟨u137,u241,u761,[]⟩,
⟨u137,u241,u769,[]⟩,
⟨u137,u241,u809,[]⟩,
⟨u137,u241,u857,[]⟩,
⟨u137,u241,u881,[]⟩,
⟨u137,u241,u929,[]⟩,
⟨u137,u241,u937,[]⟩,
⟨u137,u241,u953,[]⟩,
⟨u137,u257,u281,[]⟩,
⟨u137,u257,u313,[f241]⟩,
⟨u137,u257,u337,[]⟩,
⟨u137,u257,u353,[]⟩,
⟨u137,u257,u401,[]⟩,
⟨u137,u257,u409,[]⟩,
⟨u137,u257,u433,[]⟩,
⟨u137,u257,u449,[]⟩,
⟨u137,u257,u457,[]⟩,
⟨u137,u257,u521,[]⟩,
⟨u137,u257,u569,[]⟩,
⟨u137,u257,u577,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t35c0 : t35c0.all Tiny.test=true := by decide +kernel
def t35c1 : List Tiny := [⟨u137,u257,u593,[]⟩,
⟨u137,u257,u601,[]⟩,
⟨u137,u257,u617,[]⟩,
⟨u137,u257,u641,[]⟩,
⟨u137,u257,u673,[]⟩,
⟨u137,u257,u761,[]⟩,
⟨u137,u257,u769,[]⟩,
⟨u137,u257,u809,[]⟩,
⟨u137,u257,u857,[]⟩,
⟨u137,u257,u881,[]⟩,
⟨u137,u281,u313,[]⟩,
⟨u137,u281,u337,[]⟩,
⟨u137,u281,u353,[]⟩,
⟨u137,u281,u401,[]⟩,
⟨u137,u281,u409,[]⟩,
⟨u137,u281,u433,[]⟩,
⟨u137,u281,u449,[]⟩,
⟨u137,u281,u457,[]⟩,
⟨u137,u281,u521,[]⟩,
⟨u137,u281,u569,[]⟩,
⟨u137,u281,u577,[]⟩,
⟨u137,u281,u593,[]⟩,
⟨u137,u281,u601,[]⟩,
⟨u137,u281,u617,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t35c1 : t35c1.all Tiny.test=true := by decide +kernel
def t35c2 : List Tiny := [⟨u137,u281,u641,[]⟩,
⟨u137,u281,u673,[]⟩,
⟨u137,u281,u761,[]⟩,
⟨u137,u281,u769,[]⟩,
⟨u137,u281,u809,[]⟩,
⟨u137,u281,u857,[]⟩,
⟨u137,u281,u881,[]⟩,
⟨u137,u313,u337,[]⟩,
⟨u137,u313,u353,[]⟩,
⟨u137,u313,u401,[]⟩,
⟨u137,u313,u409,[]⟩,
⟨u137,u313,u433,[]⟩,
⟨u137,u313,u449,[]⟩,
⟨u137,u313,u457,[]⟩,
⟨u137,u313,u521,[]⟩,
⟨u137,u313,u569,[]⟩,
⟨u137,u313,u577,[]⟩,
⟨u137,u313,u593,[]⟩,
⟨u137,u313,u601,[]⟩,
⟨u137,u313,u617,[]⟩,
⟨u137,u313,u641,[]⟩,
⟨u137,u313,u673,[]⟩,
⟨u137,u313,u761,[]⟩,
⟨u137,u313,u769,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t35c2 : t35c2.all Tiny.test=true := by decide +kernel
def t35c3 : List Tiny := [⟨u137,u313,u809,[]⟩,
⟨u137,u337,u353,[]⟩,
⟨u137,u337,u401,[]⟩,
⟨u137,u337,u409,[]⟩,
⟨u137,u337,u433,[]⟩,
⟨u137,u337,u449,[]⟩,
⟨u137,u337,u457,[]⟩,
⟨u137,u337,u521,[]⟩,
⟨u137,u337,u569,[]⟩,
⟨u137,u337,u577,[]⟩,
⟨u137,u337,u593,[]⟩,
⟨u137,u337,u601,[]⟩,
⟨u137,u337,u617,[]⟩,
⟨u137,u337,u641,[]⟩,
⟨u137,u337,u673,[]⟩,
⟨u137,u337,u761,[]⟩,
⟨u137,u337,u769,[]⟩,
⟨u137,u353,u401,[]⟩,
⟨u137,u353,u409,[]⟩,
⟨u137,u353,u433,[]⟩,
⟨u137,u353,u449,[]⟩,
⟨u137,u353,u457,[]⟩,
⟨u137,u353,u521,[]⟩,
⟨u137,u353,u569,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t35c3 : t35c3.all Tiny.test=true := by decide +kernel
def t35c4 : List Tiny := [⟨u137,u353,u577,[]⟩,
⟨u137,u353,u593,[]⟩,
⟨u137,u353,u601,[]⟩,
⟨u137,u353,u617,[]⟩,
⟨u137,u353,u641,[]⟩,
⟨u137,u353,u673,[]⟩,
⟨u137,u353,u761,[]⟩,
⟨u137,u353,u769,[]⟩,
⟨u137,u401,u409,[]⟩,
⟨u137,u401,u433,[]⟩,
⟨u137,u401,u449,[]⟩,
⟨u137,u401,u457,[]⟩,
⟨u137,u401,u521,[]⟩,
⟨u137,u401,u569,[]⟩,
⟨u137,u401,u577,[]⟩,
⟨u137,u401,u593,[]⟩,
⟨u137,u401,u601,[]⟩,
⟨u137,u401,u617,[]⟩,
⟨u137,u401,u641,[]⟩,
⟨u137,u401,u673,[]⟩,
⟨u137,u409,u433,[]⟩,
⟨u137,u409,u449,[]⟩,
⟨u137,u409,u457,[]⟩,
⟨u137,u409,u521,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t35c4 : t35c4.all Tiny.test=true := by decide +kernel
def t35c5 : List Tiny := [⟨u137,u409,u569,[]⟩,
⟨u137,u409,u577,[]⟩,
⟨u137,u409,u593,[]⟩,
⟨u137,u409,u601,[]⟩,
⟨u137,u409,u617,[]⟩,
⟨u137,u409,u641,[]⟩,
⟨u137,u409,u673,[]⟩,
⟨u137,u433,u449,[]⟩,
⟨u137,u433,u457,[]⟩,
⟨u137,u433,u521,[]⟩,
⟨u137,u433,u569,[]⟩,
⟨u137,u433,u577,[]⟩,
⟨u137,u433,u593,[]⟩,
⟨u137,u433,u601,[]⟩,
⟨u137,u433,u617,[]⟩,
⟨u137,u433,u641,[]⟩,
⟨u137,u433,u673,[]⟩,
⟨u137,u449,u457,[]⟩,
⟨u137,u449,u521,[]⟩,
⟨u137,u449,u569,[]⟩,
⟨u137,u449,u577,[]⟩,
⟨u137,u449,u593,[]⟩,
⟨u137,u449,u601,[]⟩,
⟨u137,u449,u617,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t35c5 : t35c5.all Tiny.test=true := by decide +kernel
def vals35 := ((t35c0.map Tiny.value++(t35c1.map Tiny.value++t35c2.map Tiny.value))++(t35c3.map Tiny.value++(t35c4.map Tiny.value++t35c5.map Tiny.value)))
theorem all35 : ∀ d∈vals35,ExcludesDivisor d := (append_table (append_table (tabulated ok_t35c0) (append_table (tabulated ok_t35c1) (tabulated ok_t35c2))) (append_table (tabulated ok_t35c3) (append_table (tabulated ok_t35c4) (tabulated ok_t35c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t36c0 : List Tiny := [⟨u137,u449,u641,[]⟩,
⟨u137,u449,u673,[]⟩,
⟨u137,u457,u521,[]⟩,
⟨u137,u457,u569,[]⟩,
⟨u137,u457,u577,[]⟩,
⟨u137,u457,u593,[]⟩,
⟨u137,u457,u601,[]⟩,
⟨u137,u457,u617,[]⟩,
⟨u137,u457,u641,[]⟩,
⟨u137,u457,u673,[]⟩,
⟨u137,u521,u569,[]⟩,
⟨u137,u521,u577,[]⟩,
⟨u137,u521,u593,[]⟩,
⟨u137,u521,u601,[]⟩,
⟨u137,u521,u617,[]⟩,
⟨u137,u521,u641,[]⟩,
⟨u137,u569,u577,[]⟩,
⟨u137,u569,u593,[]⟩,
⟨u137,u569,u601,[]⟩,
⟨u137,u569,u617,[]⟩,
⟨u137,u577,u593,[]⟩,
⟨u137,u577,u601,[]⟩,
⟨u137,u593,u601,[]⟩,
⟨u193,u233,u241,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t36c0 : t36c0.all Tiny.test=true := by decide +kernel
def t36c1 : List Tiny := [⟨u193,u233,u257,[]⟩,
⟨u193,u233,u281,[]⟩,
⟨u193,u233,u313,[]⟩,
⟨u193,u233,u337,[]⟩,
⟨u193,u233,u353,[]⟩,
⟨u193,u233,u401,[]⟩,
⟨u193,u233,u409,[]⟩,
⟨u193,u233,u433,[]⟩,
⟨u193,u233,u449,[]⟩,
⟨u193,u233,u457,[]⟩,
⟨u193,u233,u521,[]⟩,
⟨u193,u233,u569,[]⟩,
⟨u193,u233,u577,[]⟩,
⟨u193,u233,u593,[]⟩,
⟨u193,u233,u601,[]⟩,
⟨u193,u233,u617,[]⟩,
⟨u193,u233,u641,[]⟩,
⟨u193,u233,u673,[]⟩,
⟨u193,u233,u761,[]⟩,
⟨u193,u233,u769,[]⟩,
⟨u193,u233,u809,[]⟩,
⟨u193,u241,u257,[]⟩,
⟨u193,u241,u281,[]⟩,
⟨u193,u241,u313,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t36c1 : t36c1.all Tiny.test=true := by decide +kernel
def t36c2 : List Tiny := [⟨u193,u241,u337,[]⟩,
⟨u193,u241,u353,[]⟩,
⟨u193,u241,u401,[]⟩,
⟨u193,u241,u409,[]⟩,
⟨u193,u241,u433,[]⟩,
⟨u193,u241,u449,[]⟩,
⟨u193,u241,u457,[]⟩,
⟨u193,u241,u521,[]⟩,
⟨u193,u241,u569,[]⟩,
⟨u193,u241,u577,[]⟩,
⟨u193,u241,u593,[]⟩,
⟨u193,u241,u601,[]⟩,
⟨u193,u241,u617,[]⟩,
⟨u193,u241,u641,[]⟩,
⟨u193,u241,u673,[]⟩,
⟨u193,u241,u761,[]⟩,
⟨u193,u241,u769,[]⟩,
⟨u193,u257,u281,[]⟩,
⟨u193,u257,u313,[]⟩,
⟨u193,u257,u337,[]⟩,
⟨u193,u257,u353,[]⟩,
⟨u193,u257,u401,[]⟩,
⟨u193,u257,u409,[]⟩,
⟨u193,u257,u433,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t36c2 : t36c2.all Tiny.test=true := by decide +kernel
def t36c3 : List Tiny := [⟨u193,u257,u449,[]⟩,
⟨u193,u257,u457,[]⟩,
⟨u193,u257,u521,[]⟩,
⟨u193,u257,u569,[]⟩,
⟨u193,u257,u577,[]⟩,
⟨u193,u257,u593,[]⟩,
⟨u193,u257,u601,[]⟩,
⟨u193,u257,u617,[]⟩,
⟨u193,u257,u641,[]⟩,
⟨u193,u257,u673,[]⟩,
⟨u193,u257,u761,[]⟩,
⟨u193,u257,u769,[]⟩,
⟨u193,u281,u313,[]⟩,
⟨u193,u281,u337,[]⟩,
⟨u193,u281,u353,[]⟩,
⟨u193,u281,u401,[]⟩,
⟨u193,u281,u409,[]⟩,
⟨u193,u281,u433,[]⟩,
⟨u193,u281,u449,[]⟩,
⟨u193,u281,u457,[]⟩,
⟨u193,u281,u521,[]⟩,
⟨u193,u281,u569,[]⟩,
⟨u193,u281,u577,[]⟩,
⟨u193,u281,u593,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t36c3 : t36c3.all Tiny.test=true := by decide +kernel
def t36c4 : List Tiny := [⟨u193,u281,u601,[]⟩,
⟨u193,u281,u617,[]⟩,
⟨u193,u281,u641,[]⟩,
⟨u193,u281,u673,[]⟩,
⟨u193,u313,u337,[]⟩,
⟨u193,u313,u353,[]⟩,
⟨u193,u313,u401,[]⟩,
⟨u193,u313,u409,[]⟩,
⟨u193,u313,u433,[]⟩,
⟨u193,u313,u449,[]⟩,
⟨u193,u313,u457,[]⟩,
⟨u193,u313,u521,[]⟩,
⟨u193,u313,u569,[]⟩,
⟨u193,u313,u577,[]⟩,
⟨u193,u313,u593,[]⟩,
⟨u193,u313,u601,[]⟩,
⟨u193,u313,u617,[]⟩,
⟨u193,u313,u641,[]⟩,
⟨u193,u313,u673,[]⟩,
⟨u193,u337,u353,[]⟩,
⟨u193,u337,u401,[]⟩,
⟨u193,u337,u409,[]⟩,
⟨u193,u337,u433,[]⟩,
⟨u193,u337,u449,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t36c4 : t36c4.all Tiny.test=true := by decide +kernel
def t36c5 : List Tiny := [⟨u193,u337,u457,[]⟩,
⟨u193,u337,u521,[]⟩,
⟨u193,u337,u569,[]⟩,
⟨u193,u337,u577,[]⟩,
⟨u193,u337,u593,[]⟩,
⟨u193,u337,u601,[]⟩,
⟨u193,u337,u617,[]⟩,
⟨u193,u337,u641,[]⟩,
⟨u193,u337,u673,[]⟩,
⟨u193,u353,u401,[]⟩,
⟨u193,u353,u409,[]⟩,
⟨u193,u353,u433,[]⟩,
⟨u193,u353,u449,[]⟩,
⟨u193,u353,u457,[]⟩,
⟨u193,u353,u521,[]⟩,
⟨u193,u353,u569,[]⟩,
⟨u193,u353,u577,[]⟩,
⟨u193,u353,u593,[]⟩,
⟨u193,u353,u601,[]⟩,
⟨u193,u353,u617,[]⟩,
⟨u193,u353,u641,[]⟩,
⟨u193,u401,u409,[]⟩,
⟨u193,u401,u433,[]⟩,
⟨u193,u401,u449,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t36c5 : t36c5.all Tiny.test=true := by decide +kernel
def vals36 := ((t36c0.map Tiny.value++(t36c1.map Tiny.value++t36c2.map Tiny.value))++(t36c3.map Tiny.value++(t36c4.map Tiny.value++t36c5.map Tiny.value)))
theorem all36 : ∀ d∈vals36,ExcludesDivisor d := (append_table (append_table (tabulated ok_t36c0) (append_table (tabulated ok_t36c1) (tabulated ok_t36c2))) (append_table (tabulated ok_t36c3) (append_table (tabulated ok_t36c4) (tabulated ok_t36c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t37c0 : List Tiny := [⟨u193,u401,u457,[]⟩,
⟨u193,u401,u521,[]⟩,
⟨u193,u401,u569,[]⟩,
⟨u193,u401,u577,[]⟩,
⟨u193,u401,u593,[]⟩,
⟨u193,u401,u601,[]⟩,
⟨u193,u401,u617,[]⟩,
⟨u193,u409,u433,[]⟩,
⟨u193,u409,u449,[]⟩,
⟨u193,u409,u457,[]⟩,
⟨u193,u409,u521,[]⟩,
⟨u193,u409,u569,[]⟩,
⟨u193,u409,u577,[]⟩,
⟨u193,u409,u593,[]⟩,
⟨u193,u409,u601,[]⟩,
⟨u193,u409,u617,[]⟩,
⟨u193,u433,u449,[]⟩,
⟨u193,u433,u457,[]⟩,
⟨u193,u433,u521,[]⟩,
⟨u193,u433,u569,[]⟩,
⟨u193,u433,u577,[]⟩,
⟨u193,u433,u593,[]⟩,
⟨u193,u449,u457,[]⟩,
⟨u193,u449,u521,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t37c0 : t37c0.all Tiny.test=true := by decide +kernel
def t37c1 : List Tiny := [⟨u193,u449,u569,[]⟩,
⟨u193,u449,u577,[]⟩,
⟨u193,u457,u521,[]⟩,
⟨u193,u457,u569,[]⟩,
⟨u193,u457,u577,[]⟩,
⟨u233,u241,u257,[]⟩,
⟨u233,u241,u281,[]⟩,
⟨u233,u241,u313,[]⟩,
⟨u233,u241,u337,[]⟩,
⟨u233,u241,u353,[]⟩,
⟨u233,u241,u401,[]⟩,
⟨u233,u241,u409,[]⟩,
⟨u233,u241,u433,[]⟩,
⟨u233,u241,u449,[]⟩,
⟨u233,u241,u457,[]⟩,
⟨u233,u241,u521,[]⟩,
⟨u233,u241,u569,[]⟩,
⟨u233,u241,u577,[]⟩,
⟨u233,u241,u593,[]⟩,
⟨u233,u241,u601,[]⟩,
⟨u233,u241,u617,[]⟩,
⟨u233,u241,u641,[]⟩,
⟨u233,u241,u673,[]⟩,
⟨u233,u257,u281,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t37c1 : t37c1.all Tiny.test=true := by decide +kernel
def t37c2 : List Tiny := [⟨u233,u257,u313,[]⟩,
⟨u233,u257,u337,[]⟩,
⟨u233,u257,u353,[]⟩,
⟨u233,u257,u401,[]⟩,
⟨u233,u257,u409,[]⟩,
⟨u233,u257,u433,[]⟩,
⟨u233,u257,u449,[]⟩,
⟨u233,u257,u457,[]⟩,
⟨u233,u257,u521,[]⟩,
⟨u233,u257,u569,[]⟩,
⟨u233,u257,u577,[]⟩,
⟨u233,u257,u593,[]⟩,
⟨u233,u257,u601,[]⟩,
⟨u233,u257,u617,[]⟩,
⟨u233,u257,u641,[]⟩,
⟨u233,u257,u673,[]⟩,
⟨u233,u281,u313,[]⟩,
⟨u233,u281,u337,[]⟩,
⟨u233,u281,u353,[]⟩,
⟨u233,u281,u401,[]⟩,
⟨u233,u281,u409,[]⟩,
⟨u233,u281,u433,[]⟩,
⟨u233,u281,u449,[]⟩,
⟨u233,u281,u457,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t37c2 : t37c2.all Tiny.test=true := by decide +kernel
def t37c3 : List Tiny := [⟨u233,u281,u521,[]⟩,
⟨u233,u281,u569,[]⟩,
⟨u233,u281,u577,[]⟩,
⟨u233,u281,u593,[]⟩,
⟨u233,u281,u601,[]⟩,
⟨u233,u281,u617,[]⟩,
⟨u233,u281,u641,[]⟩,
⟨u233,u281,u673,[]⟩,
⟨u233,u313,u337,[]⟩,
⟨u233,u313,u353,[]⟩,
⟨u233,u313,u401,[]⟩,
⟨u233,u313,u409,[]⟩,
⟨u233,u313,u433,[]⟩,
⟨u233,u313,u449,[]⟩,
⟨u233,u313,u457,[]⟩,
⟨u233,u313,u521,[]⟩,
⟨u233,u313,u569,[]⟩,
⟨u233,u313,u577,[]⟩,
⟨u233,u313,u593,[]⟩,
⟨u233,u313,u601,[]⟩,
⟨u233,u313,u617,[]⟩,
⟨u233,u313,u641,[]⟩,
⟨u233,u337,u353,[]⟩,
⟨u233,u337,u401,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t37c3 : t37c3.all Tiny.test=true := by decide +kernel
def t37c4 : List Tiny := [⟨u233,u337,u409,[]⟩,
⟨u233,u337,u433,[]⟩,
⟨u233,u337,u449,[]⟩,
⟨u233,u337,u457,[]⟩,
⟨u233,u337,u521,[]⟩,
⟨u233,u337,u569,[]⟩,
⟨u233,u337,u577,[]⟩,
⟨u233,u337,u593,[]⟩,
⟨u233,u337,u601,[]⟩,
⟨u233,u337,u617,[]⟩,
⟨u233,u353,u401,[]⟩,
⟨u233,u353,u409,[]⟩,
⟨u233,u353,u433,[]⟩,
⟨u233,u353,u449,[]⟩,
⟨u233,u353,u457,[]⟩,
⟨u233,u353,u521,[]⟩,
⟨u233,u353,u569,[]⟩,
⟨u233,u353,u577,[]⟩,
⟨u233,u353,u593,[]⟩,
⟨u233,u353,u601,[]⟩,
⟨u233,u401,u409,[]⟩,
⟨u233,u401,u433,[]⟩,
⟨u233,u401,u449,[]⟩,
⟨u233,u401,u457,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t37c4 : t37c4.all Tiny.test=true := by decide +kernel
def t37c5 : List Tiny := [⟨u233,u401,u521,[]⟩,
⟨u233,u409,u433,[]⟩,
⟨u233,u409,u449,[]⟩,
⟨u233,u409,u457,[]⟩,
⟨u233,u409,u521,[]⟩,
⟨u233,u433,u449,[]⟩,
⟨u233,u433,u457,[]⟩,
⟨u233,u433,u521,[]⟩,
⟨u233,u449,u457,[]⟩,
⟨u233,u449,u521,[]⟩,
⟨u233,u457,u521,[]⟩,
⟨u241,u257,u281,[]⟩,
⟨u241,u257,u313,[]⟩,
⟨u241,u257,u337,[]⟩,
⟨u241,u257,u353,[]⟩,
⟨u241,u257,u401,[]⟩,
⟨u241,u257,u409,[]⟩,
⟨u241,u257,u433,[]⟩,
⟨u241,u257,u449,[]⟩,
⟨u241,u257,u457,[]⟩,
⟨u241,u257,u521,[]⟩,
⟨u241,u257,u569,[]⟩,
⟨u241,u257,u577,[]⟩,
⟨u241,u257,u593,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t37c5 : t37c5.all Tiny.test=true := by decide +kernel
def vals37 := ((t37c0.map Tiny.value++(t37c1.map Tiny.value++t37c2.map Tiny.value))++(t37c3.map Tiny.value++(t37c4.map Tiny.value++t37c5.map Tiny.value)))
theorem all37 : ∀ d∈vals37,ExcludesDivisor d := (append_table (append_table (tabulated ok_t37c0) (append_table (tabulated ok_t37c1) (tabulated ok_t37c2))) (append_table (tabulated ok_t37c3) (append_table (tabulated ok_t37c4) (tabulated ok_t37c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t38c0 : List Tiny := [⟨u241,u257,u601,[]⟩,
⟨u241,u257,u617,[]⟩,
⟨u241,u257,u641,[]⟩,
⟨u241,u257,u673,[]⟩,
⟨u241,u281,u313,[]⟩,
⟨u241,u281,u337,[]⟩,
⟨u241,u281,u353,[]⟩,
⟨u241,u281,u401,[]⟩,
⟨u241,u281,u409,[]⟩,
⟨u241,u281,u433,[]⟩,
⟨u241,u281,u449,[]⟩,
⟨u241,u281,u457,[]⟩,
⟨u241,u281,u521,[]⟩,
⟨u241,u281,u569,[]⟩,
⟨u241,u281,u577,[]⟩,
⟨u241,u281,u593,[]⟩,
⟨u241,u281,u601,[]⟩,
⟨u241,u281,u617,[]⟩,
⟨u241,u281,u641,[]⟩,
⟨u241,u313,u337,[]⟩,
⟨u241,u313,u353,[]⟩,
⟨u241,u313,u401,[]⟩,
⟨u241,u313,u409,[]⟩,
⟨u241,u313,u433,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t38c0 : t38c0.all Tiny.test=true := by decide +kernel
def t38c1 : List Tiny := [⟨u241,u313,u449,[]⟩,
⟨u241,u313,u457,[]⟩,
⟨u241,u313,u521,[]⟩,
⟨u241,u313,u569,[]⟩,
⟨u241,u313,u577,[]⟩,
⟨u241,u313,u593,[]⟩,
⟨u241,u313,u601,[]⟩,
⟨u241,u313,u617,[]⟩,
⟨u241,u337,u353,[]⟩,
⟨u241,u337,u401,[]⟩,
⟨u241,u337,u409,[]⟩,
⟨u241,u337,u433,[]⟩,
⟨u241,u337,u449,[]⟩,
⟨u241,u337,u457,[]⟩,
⟨u241,u337,u521,[]⟩,
⟨u241,u337,u569,[]⟩,
⟨u241,u337,u577,[]⟩,
⟨u241,u337,u593,[]⟩,
⟨u241,u337,u601,[]⟩,
⟨u241,u353,u401,[]⟩,
⟨u241,u353,u409,[]⟩,
⟨u241,u353,u433,[]⟩,
⟨u241,u353,u449,[]⟩,
⟨u241,u353,u457,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t38c1 : t38c1.all Tiny.test=true := by decide +kernel
def t38c2 : List Tiny := [⟨u241,u353,u521,[]⟩,
⟨u241,u353,u569,[]⟩,
⟨u241,u353,u577,[]⟩,
⟨u241,u353,u593,[]⟩,
⟨u241,u401,u409,[]⟩,
⟨u241,u401,u433,[]⟩,
⟨u241,u401,u449,[]⟩,
⟨u241,u401,u457,[]⟩,
⟨u241,u401,u521,[]⟩,
⟨u241,u409,u433,[]⟩,
⟨u241,u409,u449,[]⟩,
⟨u241,u409,u457,[]⟩,
⟨u241,u409,u521,[]⟩,
⟨u241,u433,u449,[]⟩,
⟨u241,u433,u457,[]⟩,
⟨u241,u433,u521,[]⟩,
⟨u241,u449,u457,[]⟩,
⟨u241,u449,u521,[]⟩,
⟨u241,u457,u521,[]⟩,
⟨u257,u281,u313,[]⟩,
⟨u257,u281,u337,[]⟩,
⟨u257,u281,u353,[]⟩,
⟨u257,u281,u401,[]⟩,
⟨u257,u281,u409,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t38c2 : t38c2.all Tiny.test=true := by decide +kernel
def t38c3 : List Tiny := [⟨u257,u281,u433,[]⟩,
⟨u257,u281,u449,[]⟩,
⟨u257,u281,u457,[]⟩,
⟨u257,u281,u521,[]⟩,
⟨u257,u281,u569,[]⟩,
⟨u257,u281,u577,[]⟩,
⟨u257,u281,u593,[]⟩,
⟨u257,u281,u601,[]⟩,
⟨u257,u281,u617,[]⟩,
⟨u257,u281,u641,[]⟩,
⟨u257,u313,u337,[]⟩,
⟨u257,u313,u353,[]⟩,
⟨u257,u313,u401,[]⟩,
⟨u257,u313,u409,[]⟩,
⟨u257,u313,u433,[]⟩,
⟨u257,u313,u449,[]⟩,
⟨u257,u313,u457,[]⟩,
⟨u257,u313,u521,[]⟩,
⟨u257,u313,u569,[]⟩,
⟨u257,u313,u577,[]⟩,
⟨u257,u313,u593,[]⟩,
⟨u257,u313,u601,[]⟩,
⟨u257,u337,u353,[]⟩,
⟨u257,u337,u401,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t38c3 : t38c3.all Tiny.test=true := by decide +kernel
def t38c4 : List Tiny := [⟨u257,u337,u409,[]⟩,
⟨u257,u337,u433,[]⟩,
⟨u257,u337,u449,[]⟩,
⟨u257,u337,u457,[]⟩,
⟨u257,u337,u521,[]⟩,
⟨u257,u337,u569,[]⟩,
⟨u257,u337,u577,[]⟩,
⟨u257,u353,u401,[]⟩,
⟨u257,u353,u409,[]⟩,
⟨u257,u353,u433,[]⟩,
⟨u257,u353,u449,[]⟩,
⟨u257,u353,u457,[]⟩,
⟨u257,u353,u521,[]⟩,
⟨u257,u353,u569,[]⟩,
⟨u257,u401,u409,[]⟩,
⟨u257,u401,u433,[]⟩,
⟨u257,u401,u449,[]⟩,
⟨u257,u401,u457,[]⟩,
⟨u257,u401,u521,[]⟩,
⟨u257,u409,u433,[]⟩,
⟨u257,u409,u449,[]⟩,
⟨u257,u409,u457,[]⟩,
⟨u257,u409,u521,[]⟩,
⟨u257,u433,u449,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t38c4 : t38c4.all Tiny.test=true := by decide +kernel
def t38c5 : List Tiny := [⟨u257,u433,u457,[]⟩,
⟨u257,u449,u457,[]⟩,
⟨u281,u313,u337,[]⟩,
⟨u281,u313,u353,[]⟩,
⟨u281,u313,u401,[]⟩,
⟨u281,u313,u409,[]⟩,
⟨u281,u313,u433,[]⟩,
⟨u281,u313,u449,[]⟩,
⟨u281,u313,u457,[]⟩,
⟨u281,u313,u521,[]⟩,
⟨u281,u313,u569,[]⟩,
⟨u281,u313,u577,[]⟩,
⟨u281,u337,u353,[]⟩,
⟨u281,u337,u401,[]⟩,
⟨u281,u337,u409,[]⟩,
⟨u281,u337,u433,[]⟩,
⟨u281,u337,u449,[]⟩,
⟨u281,u337,u457,[]⟩,
⟨u281,u337,u521,[]⟩,
⟨u281,u353,u401,[]⟩,
⟨u281,u353,u409,[]⟩,
⟨u281,u353,u433,[]⟩,
⟨u281,u353,u449,[]⟩,
⟨u281,u353,u457,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t38c5 : t38c5.all Tiny.test=true := by decide +kernel
def vals38 := ((t38c0.map Tiny.value++(t38c1.map Tiny.value++t38c2.map Tiny.value))++(t38c3.map Tiny.value++(t38c4.map Tiny.value++t38c5.map Tiny.value)))
theorem all38 : ∀ d∈vals38,ExcludesDivisor d := (append_table (append_table (tabulated ok_t38c0) (append_table (tabulated ok_t38c1) (tabulated ok_t38c2))) (append_table (tabulated ok_t38c3) (append_table (tabulated ok_t38c4) (tabulated ok_t38c5))))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def t39c0 : List Tiny := [⟨u281,u353,u521,[]⟩,
⟨u281,u401,u409,[]⟩,
⟨u281,u401,u433,[]⟩,
⟨u281,u401,u449,[]⟩,
⟨u281,u401,u457,[]⟩,
⟨u281,u409,u433,[]⟩,
⟨u281,u409,u449,[]⟩,
⟨u281,u409,u457,[]⟩,
⟨u281,u433,u449,[]⟩,
⟨u281,u433,u457,[]⟩,
⟨u281,u449,u457,[]⟩,
⟨u313,u337,u353,[]⟩,
⟨u313,u337,u401,[]⟩,
⟨u313,u337,u409,[]⟩,
⟨u313,u337,u433,[]⟩,
⟨u313,u337,u449,[]⟩,
⟨u313,u337,u457,[]⟩,
⟨u313,u337,u521,[]⟩,
⟨u313,u353,u401,[]⟩,
⟨u313,u353,u409,[]⟩,
⟨u313,u353,u433,[]⟩,
⟨u313,u353,u449,[]⟩,
⟨u313,u353,u457,[]⟩,
⟨u313,u353,u521,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t39c0 : t39c0.all Tiny.test=true := by decide +kernel
def t39c1 : List Tiny := [⟨u313,u401,u409,[]⟩,
⟨u313,u401,u433,[]⟩,
⟨u313,u401,u449,[]⟩,
⟨u313,u401,u457,[]⟩,
⟨u313,u409,u433,[]⟩,
⟨u313,u409,u449,[]⟩,
⟨u313,u409,u457,[]⟩,
⟨u313,u433,u449,[]⟩,
⟨u313,u433,u457,[]⟩,
⟨u313,u449,u457,[]⟩,
⟨u337,u353,u401,[]⟩,
⟨u337,u353,u409,[]⟩,
⟨u337,u353,u433,[]⟩,
⟨u337,u353,u449,[]⟩,
⟨u337,u353,u457,[]⟩,
⟨u337,u401,u409,[]⟩,
⟨u337,u401,u433,[]⟩,
⟨u337,u401,u449,[]⟩,
⟨u337,u401,u457,[]⟩,
⟨u337,u409,u433,[]⟩,
⟨u337,u409,u449,[]⟩,
⟨u337,u409,u457,[]⟩,
⟨u337,u433,u449,[]⟩,
⟨u353,u401,u409,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t39c1 : t39c1.all Tiny.test=true := by decide +kernel
def t39c2 : List Tiny := [⟨u353,u401,u433,[]⟩,
⟨u353,u401,u449,[]⟩,
⟨u353,u401,u457,[]⟩,
⟨u353,u409,u433,[]⟩,
⟨u353,u409,u449,[]⟩]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private def ok_t39c2 : t39c2.all Tiny.test=true := by decide +kernel
def vals39 := (t39c0.map Tiny.value++(t39c1.map Tiny.value++t39c2.map Tiny.value))
theorem all39 : ∀ d∈vals39,ExcludesDivisor d := (append_table (tabulated ok_t39c0) (append_table (tabulated ok_t39c1) (tabulated ok_t39c2)))
end PowerfulEuclid.Three

namespace PowerfulEuclid.Three
def tested := (((((vals0++vals1)++(vals2++(vals3++vals4)))++((vals5++vals6)++(vals7++(vals8++vals9))))++(((vals10++vals11)++(vals12++(vals13++vals14)))++((vals15++vals16)++(vals17++(vals18++vals19)))))++((((vals20++vals21)++(vals22++(vals23++vals24)))++((vals25++vals26)++(vals27++(vals28++vals29))))++(((vals30++vals31)++(vals32++(vals33++vals34)))++((vals35++vals36)++(vals37++(vals38++vals39))))))
private theorem known : ∀ d∈tested,ExcludesDivisor d := (append_table (append_table (append_table (append_table (append_table all0 all1) (append_table all2 (append_table all3 all4))) (append_table (append_table all5 all6) (append_table all7 (append_table all8 all9)))) (append_table (append_table (append_table all10 all11) (append_table all12 (append_table all13 all14))) (append_table (append_table all15 all16) (append_table all17 (append_table all18 all19))))) (append_table (append_table (append_table (append_table all20 all21) (append_table all22 (append_table all23 all24))) (append_table (append_table all25 all26) (append_table all27 (append_table all28 all29)))) (append_table (append_table (append_table all30 all31) (append_table all32 (append_table all33 all34))) (append_table (append_table all35 all36) (append_table all37 (append_table all38 all39))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 24000000 in
def table_eq : PowerfulEuclid.Four.large=tested := by decide +kernel
theorem large_core {a b c : ℕ} (ha : Five.Good a) (hb : Five.Good b) (hc : Five.Good c)
    (ab : a<b) (bc : b<c) (small : c≤6569) (cap : a*b*c*c≤30071232849)
    (big : 2*1325648472^2<(a*b*c)^3) : ExcludesDivisor (a*b*c) :=
  known _ (table_eq ▸ Four.enumerated ha hb hc ab bc small cap big)
end PowerfulEuclid.Three

theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R4.H2 := by
  intro a c d ha am hc cm hd dm ac cd small fit large
  exact PowerfulEuclid.Three.large_core ⟨ha,am⟩ ⟨hc,cm⟩ ⟨hd,dm⟩ ac cd small fit large
