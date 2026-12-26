import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Source: proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.lean
-- Credit: @SkylerIreland (adaptive quadtree certification engine), adapted for H3 with precomputed cell witnesses

-- Golf: one kernel-checked adaptive quadtree over the t-box; each cell finds a, b, R by reweighted least squares and Newton and certifies both sums with first-order Taylor bounds.

namespace A
def nf {α:Type} (n:ℕ) (f:ℕ→α):α:=n.rec (f 0) fun m _=>f m.succ
lemma nf_ {α} (n) (f:ℕ→α):nf n f=f n:=by cases n<;>rfl
def fr (x:ℚ) {α:Type} (f:ℚ→α):α:=(match x.num with|.ofNat n=>nf n fun n=>nf x.den fun d=>f (mkRat (.ofNat n) d)|.negSucc n=>nf n fun n=>nf x.den fun d=>f (mkRat (.negSucc n) d))
lemma fr_ (x) {α} (f:ℚ→α):fr x f=f x:=by
  have:=Rat.mkRat_self x
  rw [fr]
  split<;>rw [nf_,nf_]<;>simp_all
abbrev G:=ℚ×ℚ
def fg (x:G) {α:Type} (f:G→α):α:=fr x.1 fun a=>fr x.2 fun b=>f (a,b)
lemma fg_ (x) {α} (f:G→α):fg x f=f x:=by rw [fg,fr_,fr_]
def ad (x y:G):G:=(x.1+y.1,x.2+y.2)
def ml (x y:G):G:=(x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def sc (q:ℚ) (x:G):G:=(q*x.1,q*x.2)
def pw (z:G) (n:ℕ):G:=n.rec (1,0) fun _ r=>fg (ml r z) id
def su (n:ℕ) (f:ℕ→ℚ):ℚ:=n.rec 0 fun i r=>fr (r+f i) id
def sq (n:ℕ):ℕ:=nf (2^(n.log2/2+1)) fun s=>nf ((s+n/s)/2+1) fun s=>nf ((s+n/s)/2+1) fun s=>(s+n/s)/2+1
def nu (x:G):ℚ:=fr (sq ⌈(x.1*x.1+x.2*x.2)*2^24⌉.toNat/2^12) id
def rh (s r:ℚ) (j:ℕ):ℚ:=fr ((s+r)^j-s^j-j*s^(j-1)*r) id
section
variable (N:ℕ) (c:ℕ→ℚ) (z:G) (r:ℚ)
def vv (j:ℕ):G:=ad (pw z j) (sc (-1) (pw z (N-1)))
def dd (j:ℕ):G:=ad (sc j (pw z (j-1))) (sc (-(N-1:ℕ)) (pw z (N-1-1)))
def rr (j:ℕ):ℚ:=rh (nu z) r j+rh (nu z) r (N-1)
def Qb (b:G) (j:ℕ):ℚ:=fr (nu (ad (1,0) (ml b (vv N z j)))+nu b*(r*nu (dd N z j)+rr N z r j)) id
def uu (j:ℕ):G:=ad (sc N (ad (1,0) (sc (-1) (pw z (j+1))))) (sc (-(j+1:ℕ)) (ad (1,0) (sc (-1) (pw z N))))
def Pb (a:G) (j:ℕ):ℚ:=fr (nu (ad (uu N z j) (sc (-(j+1:ℕ)) (ml a (vv N z j))))+r*nu (ad (sc (-(N*(j+1:ℕ))) (pw z j)) (sc (j+1:ℕ) (ad (sc N (pw z (N-1))) (sc (-1) (ml a (dd N z j))))))+(N*rh (nu z) r (j+1)+(j+1:ℕ)*(rh (nu z) r N+nu a*rr N z r j))) id
def c1 (b:G) (R:ℚ):Bool:=su (N-1) (fun j=>(j+1:ℕ)*c (j+1)*Qb N z r b j*R^j)<N*R^(N-1)
def c2 (a:G) (R:ℚ):Bool:=su (N-1) (fun j=>c (j+1)*Pb N z r a j*R^(j+1))≤N*(1999/1000)
end
def ou (z:G) (w:ℚ):Bool:=1 < max (|z.1|-w) 0^2+max (|z.2|-w) 0^2
def K (x:G):ℂ:=⟨x.1,x.2⟩
lemma Ka (x y):K (ad x y)=K x+K y:=by apply Complex.ext<;>simp [K,ad]
lemma Km (x y):K (ml x y)=K x*K y:=by apply Complex.ext<;>simp [K,ml]
lemma Ks (q x):K (sc q x)=q*K x:=by apply Complex.ext<;>simp [K,sc]
lemma Kp (z n):K (pw z n)=K z^n:=by
  induction n with
  | zero=>apply Complex.ext<;>simp [K,pw]
  | succ n h=>rw [pow_succ,←h,←Km];exact congrArg K (fg_ _ _)
lemma K1:K (1,0)=1:=by apply Complex.ext<;>simp [K]
lemma su_ (n f):su n f=∑ i∈Finset.range n,f i:=by
  induction n with
  | zero=>rfl
  | succ n h=>rw [Finset.sum_range_succ,←h];exact fr_ _ _
lemma s1 {s:ℕ} (n:ℕ) (h:0<s):n≤((s+n/s)/2+1)^2:=by
  have a:=Nat.lt_mul_div_succ n h
  have b:s+n/s≤2*((s+n/s)/2)+1:=by omega
  generalize (s+n/s)/2=m at *
  generalize n/s=q at *
  nlinarith [sq_nonneg ((s:ℤ)-q-1)]
lemma sq_ (n):n≤ sq n^2:=by
  rw [sq,nf_,nf_,nf_]
  exact s1 n (Nat.succ_pos _)
lemma nu_ (x):‖K x‖≤nu x:=by
  have h:(x.1*x.1+x.2*x.2)*2^24≤(sq ⌈(x.1*x.1+x.2*x.2)*2^24⌉.toNat:ℚ)^2:=by
    refine (Int.le_ceil _).trans ?_
    refine le_trans ?_ (Nat.cast_le.2 (sq_ _)|>.trans_eq (Nat.cast_pow _ _))
    exact_mod_cast Int.self_le_toNat _
  have e:nu x=sq ⌈(x.1*x.1+x.2*x.2)*2^24⌉.toNat/2^12:=fr_ _ _
  rw [Complex.norm_def,e]
  generalize sq _=s at *
  refine Real.sqrt_le_iff.2 ⟨by positivity,?_⟩
  rify at h
  simp only [K,Complex.normSq_mk]
  push_cast
  rw [div_pow,le_div_iff₀ (by positivity)]
  linarith
lemma ex {z d:ℂ} {s r:ℝ} (h:‖z‖≤ s) (k:‖d‖≤r) (j:ℕ):‖(z+d)^j-z^j-j*z^(j-1)*d‖≤(s+r)^j-s^j-j*s^(j-1)*r:=by
  have s0:=(norm_nonneg z).trans h
  have r0:=(norm_nonneg d).trans k
  rcases j with _|j
  · simp
  induction j with
  | zero=>simp
  | succ j i=>
    simp only [Nat.add_sub_cancel] at *
    rw [show (z+d)^(j+1+1)-z^(j+1+1)-(j+1+1:ℕ)*z^(j+1)*d=(z+d)*((z+d)^(j+1)-z^(j+1)-(j+1:ℕ)*z^j*d)+(j+1:ℕ)*z^j*d*d by push_cast;ring]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_pow,Complex.norm_natCast]
    calc
      _≤(s+r)*((s+r)^(j+1)-s^(j+1)-(j+1:ℕ)*s^j*r)+(j+1:ℕ)*s^j*r*r:=by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h k)
      _=_:=by push_cast;ring
section
variable {N:ℕ} {c:ℕ→ℚ} {z:G} {r:ℚ} {t:ℂ} (h:‖t-K z‖≤r)
include h
lemma rj (j:ℕ):‖t^j-K z^j-j*K z^(j-1)*(t-K z)‖≤rh (nu z) r j:=by
  have:=ex (nu_ z) h j
  rw [add_sub_cancel] at this
  rw [rh,fr_]
  exact_mod_cast this
lemma vr (j:ℕ):‖t^j-t^(N-1)-K (vv N z j)-K (dd N z j)*(t-K z)‖≤rr N z r j:=by
  have a:=norm_sub_le_of_le (rj h j) (rj h (N-1))
  rw [rr,Rat.cast_add]
  refine le_of_eq_of_le (congrArg _ ?_) a
  simp only [vv,dd,Ka,Ks,Kp]
  push_cast
  ring
lemma Q_ (b:G) (j:ℕ):‖1+K b*(t^j-t^(N-1))‖≤Qb N z r b j:=by
  rw [Qb,fr_,id]
  push_cast
  have a:=nu_ (ad (1,0) (ml b (vv N z j)))
  rw [Ka,Km,K1] at a
  have e:1+K b*(t^j-t^(N-1))=1+K b*K (vv N z j)+K b*(K (dd N z j)*(t-K z)+(t^j-t^(N-1)-K (vv N z j)-K (dd N z j)*(t-K z))):=by ring
  rw [e]
  have k:=(norm_add_le_of_le a ((norm_mul_le _ _).trans (mul_le_mul (nu_ b) (norm_add_le_of_le ((norm_mul_le _ _).trans ((mul_comm _ _).trans_le (mul_le_mul h (nu_ (dd N z j)) (norm_nonneg _) ((norm_nonneg _).trans h)))) (vr (N:=N) h j)) (norm_nonneg _) ((norm_nonneg _).trans (nu_ b)))))
  exact k.trans_eq (by ring)
lemma P_ (a:G) (j:ℕ):‖(N:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^N+K a*(t^j-t^(N-1)))‖≤Pb N z r a j:=by
  rw [Pb,fr_,id]
  push_cast
  have A:=nu_ (ad (uu N z j) (sc (-(j+1:ℕ)) (ml a (vv N z j))))
  have B:=mul_le_mul h (nu_ (ad (sc (-(N*(j+1:ℕ))) (pw z j)) (sc (j+1:ℕ) (ad (sc N (pw z (N-1))) (sc (-1) (ml a (dd N z j))))))) (norm_nonneg _) ((norm_nonneg _).trans h)
  have C:=mul_le_mul_of_nonneg_left (rj h (j+1)) N.cast_nonneg
  have D:=mul_le_mul_of_nonneg_left (norm_sub_le_of_le (rj h N) ((norm_mul_le _ _).trans (mul_le_mul (nu_ a) (vr (N:=N) h j) (norm_nonneg _) ((norm_nonneg _).trans (nu_ a))))) (j+1).cast_nonneg
  rw [←norm_mul] at B
  rw [←Complex.norm_natCast,←norm_mul] at C D
  simp only [Complex.norm_natCast] at C D
  have k:=norm_add_le_of_le (norm_add_le_of_le A B) (norm_sub_le_of_le D C)
  refine le_of_eq_of_le ?_ (k.trans_eq (by push_cast;ring))
  congr 1
  simp only [uu,Ka,Ks,Km,Kp,K1,Nat.add_sub_cancel]
  push_cast
  ring
end
def P (N:ℕ) (c:ℕ→ℝ) (w:ℚ) (z:G):Prop:=∀t:ℂ,‖t‖≤1→|t.re-z.1|≤w→|t.im-z.2|≤w→∃(R:ℝ) (b a:ℂ),0<R∧(∑ j∈Finset.range (N-1),((j+1:ℕ):ℝ)*c (j+1)*‖1+b*(t^j-t^(N-1))‖*R^j)<N*R^(N-1)∧(∑ j∈Finset.range (N-1),c (j+1)*‖(N:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^N+a*(t^j-t^(N-1)))‖*R^(j+1))≤N*(1999/1000:ℝ)
lemma sp {N c w x y} (a:P N c (w/2) (x+w/2,y+w/2)) (b:P N c (w/2) (x-w/2,y+w/2)) (d:P N c (w/2) (x+w/2,y-w/2)) (e:P N c (w/2) (x-w/2,y-w/2)):P N c w (x,y):=by
  intro t h i j
  rw [abs_le] at i j
  dsimp only at i j
  rcases le_total (x:ℝ) t.re with k|k<;>rcases le_total (y:ℝ) t.im with l|l
  · apply a t h<;>rw [abs_le]<;>push_cast<;>constructor<;>linarith
  · apply d t h<;>rw [abs_le]<;>push_cast<;>constructor<;>linarith
  · apply b t h<;>rw [abs_le]<;>push_cast<;>constructor<;>linarith
  · apply e t h<;>rw [abs_le]<;>push_cast<;>constructor<;>linarith
lemma ck {N:ℕ} {c:ℕ→ℚ} (hc:∀j,0≤c j) {w:ℚ} {z b a:G} {R:ℚ} (p:0<R) (h:c1 N c z (17/12*w) b R) (k:c2 N c z (17/12*w) a R):P N (c ·) w z:=by
  intro t _ i j
  have H:‖t-K z‖≤(17/12*w:ℚ):=by
    have w0:=(abs_nonneg _).trans i
    refine (sq_le_sq₀ (norm_nonneg _) (by push_cast;positivity)).1 ?_
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have a:=sq_le_sq' (by linarith [(abs_le.1 i).1]) (abs_le.1 i).2
    have b:=sq_le_sq' (by linarith [(abs_le.1 j).1]) (abs_le.1 j).2
    simp only [K,Complex.sub_re,Complex.sub_im]
    push_cast
    nlinarith
  have C j:(0:ℝ)≤c j:=by exact_mod_cast hc j
  have R0:(0:ℝ)<R:=by exact_mod_cast p
  rw [c1,su_,decide_eq_true_eq] at h
  rw [c2,su_,decide_eq_true_eq] at k
  rify at h k
  refine ⟨R,K b,K a,R0,h.trans_le' (Finset.sum_le_sum fun j _=>?_),k.trans' (Finset.sum_le_sum fun j _=>?_)⟩
  · have:=Q_ (N:=N) H b j
    have:=C (j+1)
    push_cast at *
    gcongr
  · have:=P_ (N:=N) H a j
    have:=C (j+1)
    gcongr
inductive Cert where
  | out
  | cell (b a : G) (R : ℚ)
  | sp (ne nw se sw : Cert)

def checkCert (N : ℕ) (c : ℕ → ℚ) : Cert → ℚ → G → Bool
  | .out, w, z => ou z w
  | .cell b a R, w, z => decide (0 < R) && fr (17/12*w) fun r => c1 N c z r b R && c2 N c z r a R
  | .sp ne nw se sw, w, z => fr (w/2) fun w =>
      checkCert N c ne w (z.1+w, z.2+w) && checkCert N c nw w (z.1-w, z.2+w) &&
      checkCert N c se w (z.1+w, z.2-w) && checkCert N c sw w (z.1-w, z.2-w)

lemma checkCert_ok {N : ℕ} {c : ℕ → ℚ} (hc : ∀ j, 0 ≤ c j) (t : Cert) :
    ∀ {w z}, checkCert N c t w z = true → P N (c ·) w z := by
  induction t with
  | out =>
    intro w z h t u j k
    simp only [checkCert, ou, decide_eq_true_eq] at h
    rify at h
    have a : max (|(z.1:ℝ)|-w) 0 ≤ |t.re| := max_le (by have := abs_sub_abs_le_abs_sub (z.1:ℝ) t.re; rw [abs_sub_comm] at this; linarith) (abs_nonneg _)
    have b : max (|(z.2:ℝ)|-w) 0 ≤ |t.im| := max_le (by have := abs_sub_abs_le_abs_sub (z.2:ℝ) t.im; rw [abs_sub_comm] at this; linarith) (abs_nonneg _)
    have a := pow_le_pow_left₀ (le_max_right _ _) a 2
    have b := pow_le_pow_left₀ (le_max_right _ _) b 2
    rw [sq_abs] at a b
    have := pow_le_one₀ (n:=2) (norm_nonneg t) u
    rw [←Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    linarith
  | cell b a R =>
    intro w z h
    simp only [checkCert, fr_, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ck hc h.1 h.2.1 h.2.2
  | sp ne nw se sw i1 i2 i3 i4 =>
    intro w z h
    simp only [checkCert, fr_, Bool.and_eq_true] at h
    exact sp (i1 h.1.1.1) (i2 h.1.1.2) (i3 h.1.2) (i4 h.2)

def c : ℕ → ℚ := fun k => ([0, 2/5, 17/40, 271/1000, 33/50, 853/1000] : List ℚ).getD k 0
lemma hc (j) : 0 ≤ c j := by rcases j with _|_|_|_|_|_|_|j <;> norm_num [c]

def cert1 : Cert := (.sp (.sp .out .out (.sp (.cell ((9/16),(3/16)) ((5/16),(-37/32)) (61/64)) (.cell ((17/32),(1/32)) ((3/8),(-35/32)) (61/64)) (.cell ((25/32),(5/32)) ((7/32),(-35/32)) (63/64)) (.cell ((87/128),(-9/128)) ((41/128),(-129/128)) (251/256))) (.sp .out .out (.sp .out .out (.cell ((5/8),(-7/32)) ((13/32),(-15/16)) (61/64)) (.cell ((17/32),(-9/32)) ((15/32),(-29/32)) (61/64))) .out)) .out (.sp (.sp (.cell ((17/16),(1/32)) ((1/8),(-31/32)) (65/64)) (.sp (.cell ((7/8),(-1/8)) ((1/4),(-15/16)) (31/32)) (.cell ((25/32),(-7/32)) ((5/16),(-29/32)) (31/32)) (.cell (1,(-7/32)) ((7/32),(-7/8)) (63/64)) (.cell ((7/8),(-11/32)) ((9/32),(-13/16)) (63/64))) (.sp (.cell ((11/8),0) (0,(-29/32)) (65/64)) (.cell ((5/4),(-7/32)) ((1/16),(-27/32)) (65/64)) (.cell ((49/32),(-5/32)) ((-3/32),(-13/16)) (33/32)) (.cell ((45/32),(-3/8)) ((1/32),(-3/4)) (33/32))) (.sp (.cell ((35/32),(-11/32)) ((5/32),(-25/32)) 1) (.cell ((15/16),(-15/32)) ((1/4),(-3/4)) 1) (.cell ((39/32),(-17/32)) ((1/8),(-11/16)) (33/32)) (.cell ((33/32),(-21/32)) ((1/4),(-21/32)) (33/32)))) (.sp (.sp (.cell ((11/16),(-5/16)) ((3/8),(-7/8)) (31/32)) (.cell ((9/16),(-3/8)) ((7/16),(-27/32)) (31/32)) (.cell ((3/4),(-13/32)) ((3/8),(-13/16)) (63/64)) (.cell ((5/8),(-15/32)) ((7/16),(-25/32)) (63/64))) (.sp (.cell ((15/32),(-13/32)) ((17/32),(-27/32)) (31/32)) .out (.cell ((1/2),(-1/2)) ((17/32),(-25/32)) (63/64)) (.cell ((3/8),(-17/32)) ((19/32),(-25/32)) (63/64))) (.sp (.cell ((13/16),(-9/16)) ((11/32),(-23/32)) 1) (.cell ((21/32),(-19/32)) ((7/16),(-23/32)) 1) (.cell ((27/32),(-23/32)) ((11/32),(-5/8)) (65/64)) (.cell ((21/32),(-3/4)) ((7/16),(-5/8)) (65/64))) (.sp (.cell ((1/2),(-5/8)) ((17/32),(-11/16)) 1) (.cell ((3/8),(-5/8)) ((19/32),(-23/32)) 1) (.cell ((1/2),(-3/4)) ((9/16),(-5/8)) (65/64)) (.cell ((3/8),(-97/128)) ((77/128),(-81/128)) (257/256)))) (.sp (.sp (.cell ((3/2),(-9/32)) ((-5/32),(-23/32)) (17/16)) (.cell ((23/16),(-17/32)) ((-1/32),(-5/8)) (67/64)) (.cell ((173/128),(-27/64)) ((-31/128),(-75/128)) (273/256)) (.cell ((5/4),(-21/32)) ((-3/32),(-1/2)) (17/16))) (.sp (.cell ((5/4),(-11/16)) ((3/32),(-9/16)) (67/64)) (.cell ((35/32),(-27/32)) ((7/32),(-17/32)) (67/64)) (.cell ((35/32),(-27/32)) ((3/32),(-7/16)) (17/16)) (.sp (.cell ((33/32),(-29/32)) ((3/16),(-7/16)) (67/64)) (.cell (1,(-1)) ((7/32),(-7/16)) (67/64)) (.cell ((31/32),(-31/32)) ((3/16),(-3/8)) (67/64)) (.cell ((29/32),(-17/16)) ((7/32),(-3/8)) (67/64)))) (.sp (.cell (1,(-33/64)) ((-11/64),(-59/128)) (275/256)) (.sp (.cell ((31/32),(-21/32)) ((-1/8),(-13/32)) (17/16)) (.cell ((7/8),(-3/4)) ((-1/16),(-3/8)) (17/16)) (.cell ((27/32),(-23/32)) ((-1/16),(-11/32)) (69/64)) (.cell ((3/4),(-25/32)) ((-1/32),(-9/32)) (69/64))) (.sp (.cell ((13/16),(-17/32)) ((-1/32),(-7/16)) (69/64)) (.cell ((23/32),(-5/8)) (0,(-11/32)) (69/64)) (.cell ((11/16),(-17/32)) ((1/32),(-3/8)) (69/64)) (.cell ((19/32),(-5/8)) ((1/8),(-5/16)) (69/64))) (.sp (.cell ((19/32),(-23/32)) ((1/8),(-5/16)) (69/64)) (.cell ((17/32),(-25/32)) ((5/32),(-1/4)) (69/64)) (.cell ((1/2),(-3/4)) ((1/4),(-9/32)) (69/64)) (.cell ((13/32),(-13/16)) ((5/16),(-1/4)) (69/64)))) (.sp (.sp (.cell ((3/4),(-13/16)) ((1/8),(-3/8)) (17/16)) (.cell ((5/8),(-27/32)) ((3/16),(-11/32)) (17/16)) (.cell ((19/32),(-27/32)) ((3/16),(-5/16)) (17/16)) (.cell ((17/32),(-7/8)) ((7/32),(-9/32)) (17/16))) (.sp (.cell ((1/2),(-7/8)) ((9/32),(-5/16)) (17/16)) (.cell ((7/16),(-29/32)) ((9/32),(-5/16)) (17/16)) (.cell ((13/32),(-29/32)) ((9/32),(-1/4)) (17/16)) (.cell ((9/32),(-29/32)) ((5/16),(-1/4)) (17/16))) (.sp (.cell ((3/8),(-27/32)) ((3/8),(-9/32)) (69/64)) (.cell ((5/16),(-7/8)) ((13/32),(-1/4)) (69/64)) (.cell ((9/32),(-7/8)) ((7/16),(-7/32)) (69/64)) (.cell ((3/16),(-7/8)) ((9/16),(-7/32)) (69/64))) (.sp (.cell ((5/32),(-29/32)) ((15/32),(-1/4)) (17/16)) (.cell ((1/8),(-29/32)) ((1/2),(-7/32)) (17/16)) (.cell ((3/32),(-29/32)) ((5/8),(-7/32)) (69/64)) (.cell (0,(-29/32)) ((21/32),(-7/32)) (69/64))))) (.sp (.sp (.cell ((93/128),(-107/128)) ((47/128),(-67/128)) (265/256)) (.cell ((19/32),(-29/32)) ((1/2),(-17/32)) (33/32)) (.cell ((71/128),(-119/128)) ((27/64),(-53/128)) (269/256)) (.cell ((13/32),(-15/16)) ((17/32),(-13/32)) (67/64))) (.sp (.cell ((13/32),(-7/8)) ((5/8),(-17/32)) (33/32)) (.cell ((41/128),(-57/64)) ((43/64),(-71/128)) (131/128)) (.cell ((33/128),(-15/16)) ((87/128),(-57/128)) (267/256)) (.cell ((23/128),(-61/64)) ((91/128),(-15/32)) (133/128))) (.sp (.cell ((5/64),(-55/64)) ((23/32),(-11/32)) (271/256)) (.cell ((-3/64),(-105/128)) ((13/16),(-23/64)) (135/128)) (.cell ((-15/128),(-7/8)) ((59/64),(-19/64)) (137/128)) (.cell ((-1/4),(-13/16)) (1,(-5/16)) (17/16))) (.sp (.cell ((-3/16),(-3/4)) ((7/8),(-3/8)) (67/64)) (.cell ((-5/16),(-21/32)) (1,(-7/16)) (67/64)) (.cell ((-11/32),(-3/4)) ((9/8),(-3/8)) (17/16)) (.cell ((-13/32),(-21/32)) ((17/16),(-3/8)) (67/64))))) (.sp (.sp .out .out (.sp (.cell ((7/32),(-19/32)) ((11/16),(-23/32)) (63/64)) .out (.cell ((5/32),(-21/32)) ((3/4),(-21/32)) 1) .out) .out) .out (.sp (.sp (.cell ((-7/32),(-17/32)) ((37/32),(-9/16)) (65/64)) (.cell ((-29/128),(-61/128)) ((167/128),(-37/64)) (257/256)) (.cell ((-9/32),(-17/32)) ((21/16),(-17/32)) (33/32)) (.cell ((-9/32),(-1/2)) ((47/32),(-9/16)) (65/64))) (.sp .out .out (.cell ((-11/32),(-13/32)) ((25/16),(-5/8)) (65/64)) .out) (.sp (.cell ((-3/8),(-17/32)) ((51/32),(-17/32)) (33/32)) (.cell ((-3/8),(-15/32)) ((27/16),(-19/32)) (33/32)) (.cell ((-15/32),(-9/16)) ((53/32),(-19/32)) (67/64)) (.cell ((-15/32),(-15/32)) ((7/4),(-21/32)) (33/32))) (.sp (.cell ((-13/32),(-13/32)) ((7/4),(-21/32)) (65/64)) (.cell ((-13/32),(-5/16)) ((55/32),(-21/32)) (65/64)) (.cell ((-15/32),(-3/8)) ((29/16),(-23/32)) (33/32)) (.cell ((-15/32),(-5/16)) ((57/32),(-23/32)) (65/64)))) .out))
def cert2 : Cert := (.sp (.sp (.sp (.cell ((-9/16),(3/32)) ((1/4),(-19/16)) (15/16)) (.cell ((-1/2),(1/4)) ((5/16),(-41/32)) (15/16)) (.cell ((-25/32),(1/8)) ((11/32),(-37/32)) (61/64)) (.cell ((-11/16),(3/8)) ((3/8),(-5/4)) (61/64))) (.sp (.cell ((-3/8),(13/32)) ((11/32),(-43/32)) (15/16)) (.cell ((-1/4),(15/32)) ((5/16),(-11/8)) (15/16)) (.cell ((-1/2),(9/16)) ((3/8),(-43/32)) (61/64)) (.cell ((-9/32),(21/32)) ((11/32),(-11/8)) (61/64))) (.sp (.cell ((-9/8),(3/16)) ((1/2),(-9/8)) 1) (.cell ((-31/32),(9/16)) ((1/2),(-41/32)) 1) (.cell ((-49/32),(1/4)) ((11/16),(-35/32)) (33/32)) (.cell ((-21/16),(13/16)) ((21/32),(-21/16)) (33/32))) (.sp (.cell ((-11/16),(13/16)) ((7/16),(-11/8)) (63/64)) (.cell ((-11/32),(15/16)) ((3/8),(-23/16)) (63/64)) (.cell ((-29/32),(39/32)) ((17/32),(-47/32)) (33/32)) (.cell ((-3/8),(11/8)) ((3/8),(-25/16)) (65/64)))) (.sp (.sp (.cell ((-1/16),(1/2)) ((5/16),(-11/8)) (59/64)) (.cell ((1/16),(15/32)) ((5/16),(-11/8)) (59/64)) (.cell ((-1/16),(11/16)) ((5/16),(-45/32)) (61/64)) (.cell ((5/32),(19/32)) ((9/32),(-11/8)) (15/16))) (.sp .out .out (.cell ((9/32),(15/32)) ((9/32),(-21/16)) (15/16)) (.cell ((3/8),(11/32)) ((5/16),(-41/32)) (15/16))) (.sp (.cell (0,(15/16)) ((9/32),(-23/16)) (63/64)) (.cell ((9/32),(13/16)) ((1/4),(-45/32)) (31/32)) (.cell ((1/8),(41/32)) ((1/4),(-49/32)) (65/64)) (.cell ((1/2),(17/16)) ((5/32),(-23/16)) 1)) (.sp (.cell ((15/32),(19/32)) ((7/32),(-21/16)) (31/32)) (.cell ((17/32),(3/8)) ((1/4),(-39/32)) (61/64)) (.cell ((23/32),(3/4)) ((1/8),(-21/16)) 1) (.cell ((13/16),(7/16)) ((5/32),(-19/16)) (63/64)))) (.sp (.sp (.cell ((-57/32),(3/16)) (1,(-35/32)) (17/16)) (.cell ((-3/2),(7/8)) ((7/8),(-47/32)) (17/16)) (.cell ((-11/8),(1/16)) ((3/2),(-37/32)) (69/64)) (.cell ((-41/32),(5/8)) ((5/4),(-55/32)) (69/64))) (.sp (.cell ((-33/32),(3/2)) ((21/32),(-27/16)) (17/16)) (.cell ((-11/32),(7/4)) ((3/8),(-7/4)) (17/16)) (.cell ((-27/32),(21/16)) ((13/16),(-65/32)) (69/64)) (.cell ((-5/32),(49/32)) ((11/32),(-67/32)) (69/64))) (.sp (.cell ((-1),(1/32)) ((37/16),(-43/32)) (69/64)) (.cell ((-1),(1/8)) ((59/32),(-9/4)) (35/32)) (.cell ((-31/32),(1/32)) ((7/2),(-15/8)) (35/32)) (.cell ((-1),(3/32)) ((87/32),(-105/32)) (35/32))) (.sp (.cell ((-9/16),(37/32)) (1,(-87/32)) (35/32)) (.cell ((3/16),(11/8)) ((3/16),(-85/32)) (35/32)) (.cell ((-13/32),(35/32)) ((37/32),(-125/32)) (35/32)) (.cell ((11/32),(45/32)) ((-1/8),(-57/16)) (35/32)))) (.sp (.sp (.cell ((9/32),(25/16)) ((5/32),(-53/32)) (67/64)) (.cell ((13/16),(21/16)) ((1/32),(-3/2)) (67/64)) (.cell ((15/32),(5/4)) ((-1/32),(-61/32)) (17/16)) (.cell ((13/16),(35/32)) ((-7/32),(-13/8)) (17/16))) (.sp (.cell ((35/32),(7/8)) ((-1/32),(-21/16)) (33/32)) (.cell ((37/32),(7/16)) ((1/32),(-9/8)) (33/32)) (.cell ((5/4),(13/16)) ((-1/4),(-41/32)) (17/16)) (.sp (.cell ((3/2),(1/2)) ((-1/8),(-9/8)) (65/64)) (.cell ((47/32),(7/32)) ((-3/32),(-1)) (65/64)) (.cell ((51/32),(13/32)) ((-1/4),(-17/16)) (67/64)) (.cell ((51/32),(1/8)) ((-3/16),(-15/16)) (33/32)))) (.sp (.cell ((21/32),(39/32)) ((-3/8),(-9/4)) (69/64)) (.cell ((13/16),(17/16)) ((-19/32),(-7/4)) (69/64)) (.cell ((25/32),(43/32)) ((-11/16),(-89/32)) (35/32)) (.sp (.cell ((7/8),(19/16)) ((-7/8),(-65/32)) (69/64)) (.cell ((15/16),(35/32)) ((-27/32),(-53/32)) (69/64)) (.cell ((15/16),(5/4)) ((-3/4),(-71/32)) (69/64)) (.cell (1,(37/32)) ((-11/16),(-57/32)) (69/64)))) (.sp (.sp (.cell (1,(7/8)) ((-17/32),(-43/32)) (17/16)) (.cell ((39/32),(5/8)) ((-15/32),(-37/32)) (17/16)) (.cell (1,(29/32)) ((-23/32),(-21/16)) (17/16)) (.cell ((37/32),(5/8)) ((-21/32),(-35/32)) (69/64))) (.sp (.cell ((23/16),(9/32)) ((-13/32),(-31/32)) (17/16)) (.cell ((25/16),0) ((-9/32),(-27/32)) (17/16)) (.cell ((11/8),(3/16)) ((-17/32),(-7/8)) (69/64)) (.cell ((11/8),(-1/8)) ((-13/32),(-23/32)) (69/64))) (.sp (.cell ((33/32),(15/16)) ((-27/32),(-21/16)) (69/64)) (.cell ((9/8),(19/32)) ((-3/4),(-1)) (69/64)) (.cell ((33/32),(7/8)) ((-21/32),(-43/32)) (35/32)) (.cell ((135/128),(67/128)) ((-17/32),(-1)) (139/128))) (.sp (.cell ((37/32),(1/8)) ((-19/32),(-25/32)) (69/64)) (.cell ((9/8),(-7/32)) ((-13/32),(-19/32)) (69/64)) (.sp (.cell ((33/32),(5/32)) ((-7/16),(-13/16)) (69/64)) (.cell (1,0) ((-3/8),(-11/16)) (69/64)) (.cell ((31/32),(1/8)) ((-5/16),(-25/32)) (35/32)) (.cell ((29/32),(-1/32)) ((-1/4),(-21/32)) (35/32))) (.sp (.cell ((15/16),(-7/32)) ((-9/32),(-9/16)) (69/64)) (.cell ((29/32),(-11/32)) ((-1/4),(-15/32)) (69/64)) (.cell ((27/32),(-31/128)) ((-21/128),(-69/128)) (277/256)) (.cell ((25/32),(-3/8)) ((-3/32),(-7/16)) (69/64)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b1 : P 7 (c ·) (1/4) ((-3/4), (3/4)) := checkCert_ok hc cert1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma b2 : P 7 (c ·) (1/4) ((-1/4), (3/4)) := checkCert_ok hc cert2 (by decide +kernel)
end A

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro t h x0 x1 y0 y1
  have H := (le_total t.re (-1/2)).elim
    (fun k => A.b1 t h (by rw [abs_le]; push_cast; constructor <;> linarith) (by rw [abs_le]; push_cast; constructor <;> linarith))
    (fun k => A.b2 t h (by rw [abs_le]; push_cast; constructor <;> linarith) (by rw [abs_le]; push_cast; constructor <;> linarith))
  obtain ⟨R, b, a, r, p, q⟩ := H
  refine ⟨R, b, a, r, ?_, ?_⟩
  · convert p using 1 <;> norm_num [Finset.sum_range_succ, A.c]
  · convert q using 1 <;> norm_num [Finset.sum_range_succ, A.c]
