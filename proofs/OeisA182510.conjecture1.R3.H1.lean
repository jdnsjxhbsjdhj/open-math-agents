import OMAReductions.R_OeisA182510_conjecture1_R3
import Mathlib.Data.Int.Bitwise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! Verify the 50 possible zero classes modulo 196608 by dyadic periodicity. -/

namespace A182510

private theorem xor_parity (u v : ℤ) : 2 ∣ Int.xor u v - (u + v) := by
  obtain ⟨b, m, rfl⟩ : ∃ b m, u = Int.bit b m := ⟨_, _, (Int.bit_decomp u).symm⟩
  obtain ⟨c, n, rfl⟩ : ∃ c n, v = Int.bit c n := ⟨_, _, (Int.bit_decomp v).symm⟩
  rw [Int.lxor_bit]
  cases b <;> cases c <;> simp only [Int.bit_val] <;> simp <;> omega

theorem xor_shift (k : ℕ) (u v s t : ℤ) :
    ∃ z : ℤ, Int.xor (u+2^k*s) (v+2^k*t) =
      Int.xor u v + 2^k*(s+t) + 2^(k+1)*z := by
  induction k generalizing u v with
  | zero =>
    obtain ⟨x, hx⟩ := xor_parity (u+s) (v+t)
    obtain ⟨y, hy⟩ := xor_parity u v
    refine ⟨x-y, ?_⟩
    simp only [pow_zero, one_mul]
    omega
  | succ k ih =>
    obtain ⟨b, m, rfl⟩ : ∃ b m, u = Int.bit b m := ⟨_, _, (Int.bit_decomp u).symm⟩
    obtain ⟨c, n, rfl⟩ : ∃ c n, v = Int.bit c n := ⟨_, _, (Int.bit_decomp v).symm⟩
    have shift (b : Bool) (x h : ℤ) :
        Int.bit b x + 2^(k+1)*h = Int.bit b (x+2^k*h) := by
      simp only [Int.bit_val, pow_succ]
      ring
    rw [shift, shift, Int.lxor_bit, Int.lxor_bit]
    obtain ⟨z, hz⟩ := ih m n
    refine ⟨z, ?_⟩
    simp only [Int.bit_val, hz, pow_succ]
    ring

theorem period (a : ℕ → ℤ)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n)
    (k n : ℕ) : (2:ℤ)^k ∣ a (n+3*2^k) - a n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    let T : ℕ := 3*2^k
    let q : ℤ := 2^k
    let D (i : ℕ) := a (i+T) - a i
    have ht : (T : ℤ) = q*3 := by dsimp [T,q]; ring
    have hd (i : ℕ) : q ∣ D i := ih i
    have step (i : ℕ) : 2*q ∣ D (i+2) - D (i+1) + D i - T := by
      obtain ⟨s,hs⟩ := hd (i+1)
      obtain ⟨z,hz⟩ := xor_shift k (a (i+1)) ((i:ℤ)+2) s 3
      change a (i+1+T) - a (i+1) = q*s at hs
      change Int.xor (a (i+1)+q*s) ((i:ℤ)+2+q*3) =
        Int.xor (a (i+1)) ((i:ℤ)+2) + q*(s+3) + 2^(k+1)*z at hz
      have h1 : a (i+T+1) = a (i+1)+q*s := by rw [show i+T+1=i+1+T by omega]; omega
      have h2 : ((i+T : ℕ):ℤ)+2 = (i:ℤ)+2+q*3 := by push_cast; rw [ht]; ring
      refine ⟨z, ?_⟩
      dsimp only [D]
      rw [show i+2+T=i+T+2 by omega, rec (i+T), rec i, h1, h2, hz,
        show i+1+T=i+T+1 by omega, h1, ht, pow_succ]
      dsimp only [q]
      ring
    have three (i : ℕ) : 2*q ∣ D (i+3) - D i := by
      obtain ⟨x,hx⟩ := step i
      obtain ⟨y,hy⟩ := step (i+1)
      obtain ⟨v,hv⟩ := hd i
      refine ⟨x+y+3-v, ?_⟩
      rw [ht] at hx hy
      change D (i+3) - D (i+2) + D (i+1) - q*3 = 2*q*y at hy
      nlinarith only [hx,hy,hv]
    have mult (j : ℕ) : 2*q ∣ D (n+3*j)-D n := by
      induction j with
      | zero => simp
      | succ j ihj =>
        obtain ⟨x,hx⟩ := three (n+3*j)
        obtain ⟨y,hy⟩ := ihj
        refine ⟨x+y, ?_⟩
        rw [show n+3*(j+1) = n+3*j+3 by omega]
        nlinarith only [hx,hy]
    obtain ⟨x,hx⟩ := mult (2^k)
    obtain ⟨y,hy⟩ := hd n
    refine ⟨x+y, ?_⟩
    change D (n+T) - D n = 2*q*x at hx
    dsimp only [D] at hx hy
    have hlen : n+3*2^(k+1)=n+T+T := by dsimp only [T]; rw [pow_succ]; omega
    rw [hlen, pow_succ]
    change a (n+T+T)-a n = (q*2)*(x+y)
    nlinarith only [hx,hy]

def zeroClasses : List ℕ :=
  [0, 6, 11, 23, 36, 42, 48, 54, 33024, 33030, 36851, 36863, 36875, 36887, 49139, 49151, 49163, 49175, 86003, 86015, 86027, 86039, 98291, 98302, 98303, 98315, 98327, 99060, 99066, 135155, 135167, 135179, 135191, 147443, 147455, 147467, 147479, 171300, 171306, 171312, 171318, 184307, 184319, 184331, 184343, 196595, 196596, 196602, 196606, 196607]



private def block (q : ℤ) (classes : List ℕ) (ex ey : ℤ) :
    ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, x, y => decide (x=ex ∧ y=ey)
  | n+1, i, x, y => (decide (x%q ≠ 0) || classes.contains i) &&
      block q classes ex ey n (i+1) y (Int.xor y ((i:ℤ)+2)-x)

private theorem block_sound (a : ℕ → ℤ)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n)
    (q : ℤ) (classes : List ℕ) (ex ey : ℤ) (n i : ℕ)
    (h : block q classes ex ey n i (a i) (a (i+1)) = true) :
    a (i+n) = ex ∧ a (i+n+1) = ey ∧
      ∀ r, i ≤ r → r < i+n → a r % q = 0 → r ∈ classes := by
  induction n generalizing i with
  | zero =>
    simp only [block, decide_eq_true_eq] at h
    exact ⟨by simpa using h.1, by simpa using h.2, by omega⟩
  | succ n ih =>
    simp only [block, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem] at h
    obtain ⟨hi,next⟩ := h
    rw [← rec i] at next
    obtain ⟨hx,hy,hr⟩ := ih (i+1) next
    rw [show i+1+n=i+(n+1) by omega] at hx hy hr
    refine ⟨hx,hy,?_⟩
    intro r lo up hz
    by_cases hri : i=r
    · subst r
      exact hi.resolve_left (by simpa using hz)
    · exact hr r (by omega) up hz




set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked0 : block 65536 zeroClasses 16772 48206 1024 0 0 1 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked1 : block 65536 zeroClasses (-237999) (-92889) 1024 1024 16772 48206 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked2 : block 65536 zeroClasses (-218112) (-247807) 1024 2048 (-237999) (-92889) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked3 : block 65536 zeroClasses 240004 117838 1024 3072 (-218112) (-247807) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked4 : block 65536 zeroClasses (-397743) 325927 1024 4096 240004 117838 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked5 : block 65536 zeroClasses (-280576) (-972799) 1024 5120 (-397743) 325927 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked6 : block 65536 zeroClasses 1149316 898126 1024 6144 (-280576) (-972799) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked7 : block 65536 zeroClasses (-1218991) 204071 1024 7168 1149316 898126 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked8 : block 65536 zeroClasses 2229248 (-1519615) 1024 8192 (-1218991) 204071 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked9 : block 65536 zeroClasses 1315204 3490894 1024 9216 2229248 (-1519615) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked10 : block 65536 zeroClasses (-4880815) (-2940633) 1024 10240 1315204 3490894 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked11 : block 65536 zeroClasses 3747840 (-1286143) 1024 11264 (-4880815) (-2940633) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked12 : block 65536 zeroClasses 1597828 5102670 1024 12288 3747840 (-1286143) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked13 : block 65536 zeroClasses (-5218735) (-3783385) 1024 13312 1597828 5102670 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked14 : block 65536 zeroClasses 3316736 (-2123775) 1024 14336 (-5218735) (-3783385) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked15 : block 65536 zeroClasses 1894788 5393486 1024 15360 3316736 (-2123775) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked16 : block 65536 zeroClasses 1027665 (-849625) 1024 16384 1894788 5393486 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked17 : block 65536 zeroClasses 1894400 1107969 1024 17408 1027665 (-849625) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked18 : block 65536 zeroClasses (-849532) 2511950 1024 18432 1894400 1107969 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked19 : block 65536 zeroClasses (-2292143) (-2831065) 1024 19456 (-849532) 2511950 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked20 : block 65536 zeroClasses 3167232 1306625 1024 20480 (-2292143) (-2831065) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked21 : block 65536 zeroClasses (-814716) 3163214 1024 21504 3167232 1306625 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked22 : block 65536 zeroClasses (-3627439) (-5041881) 1024 22528 (-814716) 3163214 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked23 : block 65536 zeroClasses 3481600 (-630783) 1024 23552 (-3627439) (-5041881) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked24 : block 65536 zeroClasses (-1154684) 4168782 1024 24576 3481600 (-630783) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked25 : block 65536 zeroClasses (-4948399) (-5589721) 1024 25600 (-1154684) 4168782 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked26 : block 65536 zeroClasses 6786048 1628161 1024 26624 (-4948399) (-5589721) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked27 : block 65536 zeroClasses (-1275516) 5811278 1024 27648 6786048 1628161 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked28 : block 65536 zeroClasses (-7106991) (-8300249) 1024 28672 (-1275516) 5811278 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked29 : block 65536 zeroClasses 8755200 1312769 1024 29696 (-7106991) (-8300249) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked30 : block 65536 zeroClasses (-1349244) 7148622 1024 30720 8755200 1312769 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked31 : block 65536 zeroClasses (-8190383) (-8454873) 1024 31744 (-1349244) 7148622 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked32 : block 65536 zeroClasses 1418240 (-9621503) 1024 32768 (-8190383) (-8454873) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked33 : block 65536 zeroClasses 8450436 12411982 1024 33792 1418240 (-9621503) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked34 : block 65536 zeroClasses (-7641519) 1065255 1024 34816 8450436 12411982 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked35 : block 65536 zeroClasses (-4304896) (-11943935) 1024 35840 (-7641519) 1065255 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked36 : block 65536 zeroClasses 15794564 8862798 1024 36864 (-4304896) (-11943935) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked37 : block 65536 zeroClasses (-11223471) 2991399 1024 37888 15794564 8862798 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked38 : block 65536 zeroClasses (-590848) (-9619455) 1024 38912 (-11223471) 2991399 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked39 : block 65536 zeroClasses 17516932 20098126 1024 39936 (-590848) (-9619455) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked40 : block 65536 zeroClasses (-26948015) (-6706905) 1024 40960 17516932 20098126 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked41 : block 65536 zeroClasses 9062400 (-17807359) 1024 41984 (-26948015) (-6706905) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked42 : block 65536 zeroClasses 17459588 27948110 1024 43008 9062400 (-17807359) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked43 : block 65536 zeroClasses (-30775727) (-10195673) 1024 44032 17459588 27948110 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked44 : block 65536 zeroClasses 10564608 (-20754431) 1024 45056 (-30775727) (-10195673) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked45 : block 65536 zeroClasses 20164996 31450190 1024 46080 10564608 (-20754431) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked46 : block 65536 zeroClasses (-31914415) (-5164761) 1024 47104 20164996 31450190 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked47 : block 65536 zeroClasses 10567680 (-22970367) 1024 48128 (-31914415) (-5164761) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked48 : block 65536 zeroClasses 22266244 30719054 1024 49152 10567680 (-22970367) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked49 : block 65536 zeroClasses (-32645551) (-12004057) 1024 50176 22266244 30719054 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked50 : block 65536 zeroClasses 12577792 (-19646463) 1024 51200 (-32645551) (-12004057) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked51 : block 65536 zeroClasses 19868036 34720846 1024 52224 12577792 (-19646463) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked52 : block 65536 zeroClasses (-34116015) (-13715161) 1024 53248 19868036 34720846 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked53 : block 65536 zeroClasses 12875776 (-20076543) 1024 54272 (-34116015) (-13715161) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked54 : block 65536 zeroClasses 21072260 32912462 1024 55296 12875776 (-20076543) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked55 : block 65536 zeroClasses (-34576815) (-10592985) 1024 56320 21072260 32912462 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked56 : block 65536 zeroClasses 10830848 (-23441407) 1024 57344 (-34576815) (-10592985) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked57 : block 65536 zeroClasses 23466372 36652110 1024 58368 10830848 (-23441407) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked58 : block 65536 zeroClasses (-37222831) (-14098137) 1024 59392 23466372 36652110 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked59 : block 65536 zeroClasses 14446592 (-22749183) 1024 60416 (-37222831) (-14098137) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked60 : block 65536 zeroClasses 22700420 37575758 1024 61440 14446592 (-22749183) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked61 : block 65536 zeroClasses (-37462447) (-15432409) 1024 62464 22700420 37575758 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked62 : block 65536 zeroClasses 14769152 (-22013951) 1024 63488 (-37462447) (-15432409) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked63 : block 65536 zeroClasses 21916036 36719694 1024 64512 14769152 (-22013951) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked64 : block 65536 zeroClasses (-34132399) (-56932057) 1024 65536 21916036 36719694 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked65 : block 65536 zeroClasses 57223168 34367489 1024 66560 (-34132399) (-56932057) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked66 : block 65536 zeroClasses (-43447932) 24859726 1024 67584 57223168 34367489 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked67 : block 65536 zeroClasses 34385 (-54162137) 1024 68608 (-43447932) 24859726 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked68 : block 65536 zeroClasses 53515264 53735425 1024 69632 34385 (-54162137) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked69 : block 65536 zeroClasses (-49475196) 12993614 1024 70656 53515264 53735425 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked70 : block 65536 zeroClasses (-3561903) (-69283545) 1024 71680 (-49475196) 12993614 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked71 : block 65536 zeroClasses 69001216 49930241 1024 72704 (-3561903) (-69283545) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked72 : block 65536 zeroClasses (-49815164) 30907470 1024 73728 69001216 49930241 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked73 : block 65536 zeroClasses (-28246447) (-76188377) 1024 74752 (-49815164) 30907470 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked74 : block 65536 zeroClasses 68766720 44488705 1024 75776 (-28246447) (-76188377) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked75 : block 65536 zeroClasses (-37484156) 31861838 1024 76800 68766720 44488705 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked76 : block 65536 zeroClasses (-37515695) (-68642521) 1024 77824 (-37484156) 31861838 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked77 : block 65536 zeroClasses 65492992 25364481 1024 78848 (-37515695) (-68642521) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked78 : block 65536 zeroClasses (-24254076) 27726926 1024 79872 65492992 25364481 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked79 : block 65536 zeroClasses (-3897775) (-37995225) 1024 80896 (-24254076) 27726926 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked80 : block 65536 zeroClasses 29189120 28782593 1024 81920 (-3897775) (-37995225) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked81 : block 65536 zeroClasses (-29986428) 746574 1024 82944 29189120 28782593 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked82 : block 65536 zeroClasses (-9410991) (-31260377) 1024 83968 (-29986428) 746574 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked83 : block 65536 zeroClasses 30248960 25673729 1024 84992 (-9410991) (-31260377) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked84 : block 65536 zeroClasses (-29261436) 3619918 1024 86016 30248960 25673729 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked85 : block 65536 zeroClasses (-2048431) (-33495769) 1024 87040 (-29261436) 3619918 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked86 : block 65536 zeroClasses 35011584 33077249 1024 88064 (-2048431) (-33495769) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked87 : block 65536 zeroClasses (-40449660) (-7721906) 1024 89088 35011584 33077249 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked88 : block 65536 zeroClasses 17092177 (-32773849) 1024 90112 (-40449660) (-7721906) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked89 : block 65536 zeroClasses 32671744 47499265 1024 91136 17092177 (-32773849) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked90 : block 65536 zeroClasses (-50468476) (-13929394) 1024 92160 32671744 47499265 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked91 : block 65536 zeroClasses 13166161 (-36754137) 1024 93184 (-50468476) (-13929394) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked92 : block 65536 zeroClasses 30962688 54382593 1024 94208 13166161 (-36754137) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked93 : block 65536 zeroClasses (-55463548) (-25107378) 1024 95232 30962688 54382593 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked94 : block 65536 zeroClasses 23430737 (-33525465) 1024 96256 (-55463548) (-25107378) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked95 : block 65536 zeroClasses 51085312 55115777 1024 97280 23430737 (-33525465) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked96 : block 65536 zeroClasses (-52346492) (-2769842) 1024 98304 51085312 55115777 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked97 : block 65536 zeroClasses (-12034479) (-57862873) 1024 99328 (-52346492) (-2769842) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked98 : block 65536 zeroClasses 60763136 52377601 1024 100352 (-12034479) (-57862873) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked99 : block 65536 zeroClasses (-51598972) 9227342 1024 101376 60763136 52377601 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked100 : block 65536 zeroClasses (-7016879) (-56854233) 1024 102400 (-51598972) 9227342 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked101 : block 65536 zeroClasses 53819392 48244737 1024 103424 (-7016879) (-56854233) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked102 : block 65536 zeroClasses (-46954108) 5616718 1024 104448 53819392 48244737 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked103 : block 65536 zeroClasses (-8100271) (-54289113) 1024 105472 (-46954108) 5616718 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked104 : block 65536 zeroClasses 58754048 50122753 1024 106496 (-8100271) (-54289113) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked105 : block 65536 zeroClasses (-48819836) 9651278 1024 107520 58754048 50122753 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked106 : block 65536 zeroClasses (-12810671) (-61562585) 1024 108544 (-48819836) 9651278 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked107 : block 65536 zeroClasses 62042112 48914433 1024 109568 (-12810671) (-61562585) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked108 : block 65536 zeroClasses (-48209532) 10607694 1024 110592 62042112 48914433 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked109 : block 65536 zeroClasses (-8298927) (-59587289) 1024 111616 (-48209532) 10607694 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked110 : block 65536 zeroClasses 62528512 55154689 1024 112640 (-8298927) (-59587289) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked111 : block 65536 zeroClasses (-51254908) 7818318 1024 113664 62528512 55154689 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked112 : block 65536 zeroClasses 12889681 (-50362073) 1024 114688 (-51254908) 7818318 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked113 : block 65536 zeroClasses 59074560 65136641 1024 115712 12889681 (-50362073) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked114 : block 65536 zeroClasses (-64878204) (-2599858) 1024 116736 59074560 65136641 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked115 : block 65536 zeroClasses 4916817 (-58962649) 1024 117760 (-64878204) (-2599858) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked116 : block 65536 zeroClasses 61461504 67301377 1024 118784 4916817 (-58962649) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked117 : block 65536 zeroClasses (-65891964) (-4242354) 1024 119808 61461504 67301377 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked118 : block 65536 zeroClasses 4171345 (-62746329) 1024 120832 (-65891964) (-4242354) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked119 : block 65536 zeroClasses 61579264 64249857 1024 121856 4171345 (-62746329) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked120 : block 65536 zeroClasses (-69312124) (-1467314) 1024 122880 61579264 64249857 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked121 : block 65536 zeroClasses 1670737 (-66702041) 1024 123904 (-69312124) (-1467314) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked122 : block 65536 zeroClasses 65932288 68868097 1024 124928 1670737 (-66702041) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked123 : block 65536 zeroClasses (-67794556) (-1594290) 1024 125952 65932288 68868097 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked124 : block 65536 zeroClasses 1674833 (-65742553) 1024 126976 (-67794556) (-1594290) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked125 : block 65536 zeroClasses 65935360 66848769 1024 128000 1674833 (-65742553) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked126 : block 65536 zeroClasses (-67606140) (-1764274) 1024 129024 65935360 66848769 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked127 : block 65536 zeroClasses 1967697 (-65831641) 1024 130048 (-67606140) (-1764274) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked128 : block 65536 zeroClasses 46670848 138162177 1024 131072 1967697 (-65831641) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked129 : block 65536 zeroClasses (-144182908) (-114138034) 1024 132096 46670848 138162177 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked130 : block 65536 zeroClasses 85157457 (-57491161) 1024 133120 (-144182908) (-114138034) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked131 : block 65536 zeroClasses 103010304 205111297 1024 134144 85157457 (-57491161) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked132 : block 65536 zeroClasses (-210239100) (-100778930) 1024 135168 103010304 205111297 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked133 : block 65536 zeroClasses 132300369 (-103930585) 1024 136192 (-210239100) (-100778930) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked134 : block 65536 zeroClasses 123436032 223295489 1024 137216 132300369 (-103930585) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked135 : block 65536 zeroClasses (-206157436) (-108876722) 1024 138240 123436032 223295489 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked136 : block 65536 zeroClasses 104844881 (-89315033) 1024 139264 (-206157436) (-108876722) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked137 : block 65536 zeroClasses 86689792 187582465 1024 140288 104844881 (-89315033) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked138 : block 65536 zeroClasses (-193959548) (-106073010) 1024 141312 86689792 187582465 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked139 : block 65536 zeroClasses 91645521 (-98243289) 1024 142336 (-193959548) (-106073010) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked140 : block 65536 zeroClasses 101364736 178802689 1024 143360 91645521 (-98243289) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked141 : block 65536 zeroClasses (-167399036) (-66591666) 1024 144384 101364736 178802689 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked142 : block 65536 zeroClasses 58000977 (-70340313) 1024 145408 (-167399036) (-66591666) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked143 : block 65536 zeroClasses 41074688 74219521 1024 146432 58000977 (-70340313) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked144 : block 65536 zeroClasses (-76496508) (-31671218) 1024 147456 41074688 74219521 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked145 : block 65536 zeroClasses 41082449 (-34187993) 1024 148480 (-76496508) (-31671218) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked146 : block 65536 zeroClasses 47213568 85604353 1024 149504 41082449 (-34187993) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked147 : block 65536 zeroClasses (-85251708) (-32453554) 1024 150528 47213568 85604353 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked148 : block 65536 zeroClasses 36138577 (-59557593) 1024 151552 (-85251708) (-32453554) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked149 : block 65536 zeroClasses 47904768 94349313 1024 152576 36138577 (-59557593) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked150 : block 65536 zeroClasses (-100562556) (-44878770) 1024 153600 47904768 94349313 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked151 : block 65536 zeroClasses 45835857 (-75899609) 1024 154624 (-100562556) (-44878770) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked152 : block 65536 zeroClasses 84263936 109989889 1024 155648 45835857 (-75899609) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked153 : block 65536 zeroClasses (-107933308) (-18135986) 1024 156672 84263936 109989889 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked154 : block 65536 zeroClasses 1050193 (-95985369) 1024 157696 (-107933308) (-18135986) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked155 : block 65536 zeroClasses 97447936 93446145 1024 158720 1050193 (-95985369) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked156 : block 65536 zeroClasses (-55090812) 10247246 1024 159744 97447936 93446145 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked157 : block 65536 zeroClasses (-13345199) (-42990297) 1024 160768 (-55090812) 10247246 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked158 : block 65536 zeroClasses 43047936 49158145 1024 161792 (-13345199) (-42990297) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked159 : block 65536 zeroClasses (-128358012) (-47428530) 1024 162816 43047936 49158145 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked160 : block 65536 zeroClasses 49032785 (-113260249) 1024 163840 (-128358012) (-47428530) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked161 : block 65536 zeroClasses 106866688 147417089 1024 164864 49032785 (-113260249) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked162 : block 65536 zeroClasses (-136377980) (-19835826) 1024 165888 106866688 147417089 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked163 : block 65536 zeroClasses 18843217 (-121762521) 1024 166912 (-136377980) (-19835826) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked164 : block 65536 zeroClasses 127013888 144240641 1024 167936 18843217 (-121762521) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked165 : block 65536 zeroClasses (-141028988) (-17939378) 1024 168960 127013888 144240641 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked166 : block 65536 zeroClasses 24290897 (-121614041) 1024 169984 (-141028988) (-17939378) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked167 : block 65536 zeroClasses 119562240 159178753 1024 171008 24290897 (-121614041) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked168 : block 65536 zeroClasses (-163520124) (-48456626) 1024 172032 119562240 159178753 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked169 : block 65536 zeroClasses 51314257 (-111545049) 1024 173056 (-163520124) (-48456626) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked170 : block 65536 zeroClasses 120441856 167041025 1024 174080 51314257 (-111545049) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked171 : block 65536 zeroClasses (-160822908) (-42193842) 1024 175104 120441856 167041025 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked172 : block 65536 zeroClasses 50761297 (-112256729) 1024 176128 (-160822908) (-42193842) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked173 : block 65536 zeroClasses 108779520 164890625 1024 177152 50761297 (-112256729) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked174 : block 65536 zeroClasses (-167188092) (-61467570) 1024 178176 108779520 164890625 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked175 : block 65536 zeroClasses 71075409 (-101401305) 1024 179200 (-167188092) (-61467570) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked176 : block 65536 zeroClasses 85844992 151728129 1024 180224 71075409 (-101401305) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked177 : block 65536 zeroClasses (-150572668) (-76127154) 1024 181248 85844992 151728129 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked178 : block 65536 zeroClasses 81618513 (-64126681) 1024 182272 (-150572668) (-76127154) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked179 : block 65536 zeroClasses 70324224 154058753 1024 183296 81618513 (-64126681) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked180 : block 65536 zeroClasses (-165379708) (-83018674) 1024 184320 70324224 154058753 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked181 : block 65536 zeroClasses 74694225 (-87136985) 1024 185344 (-165379708) (-83018674) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked182 : block 65536 zeroClasses 113163264 178698241 1024 186368 74694225 (-87136985) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked183 : block 65536 zeroClasses (-170800764) (-60674994) 1024 187392 113163264 178698241 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked184 : block 65536 zeroClasses 39767633 (-110466777) 1024 188416 (-170800764) (-60674994) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked185 : block 65536 zeroClasses 127207424 155109377 1024 189440 39767633 (-110466777) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked186 : block 65536 zeroClasses (-140711548) (-23956402) 1024 190464 127207424 155109377 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked187 : block 65536 zeroClasses 24372817 (-115626713) 1024 191488 (-140711548) (-23956402) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked188 : block 65536 zeroClasses 105051136 146591745 1024 192512 24372817 (-115626713) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked189 : block 65536 zeroClasses (-127618684) (-22748082) 1024 193536 105051136 146591745 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked190 : block 65536 zeroClasses 17270353 (-129240793) 1024 194560 (-127618684) (-22748082) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem checked191 : block 65536 zeroClasses 125698048 165150721 1024 195584 17270353 (-129240793) = true := by decide

private theorem bound0 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (_rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 0 = 0 ∧ a 1 = 1) ∧ ∀ r, 0 ≤ r → r < 0 → a r % 65536 = 0 → r ∈ zeroClasses := by

  exact ⟨⟨h0,h1⟩,by omega⟩

private theorem bound1 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 1024 = 16772 ∧ a 1025 = 48206) ∧ ∀ r, 0 ≤ r → r < 1024 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound0 a h0 h1 rec
  have hc := checked0
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 16772 48206 1024 0 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 0
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound2 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 2048 = (-237999) ∧ a 2049 = (-92889)) ∧ ∀ r, 0 ≤ r → r < 2048 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound1 a h0 h1 rec
  have hc := checked1
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-237999) (-92889) 1024 1024 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 1024
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound3 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 3072 = (-218112) ∧ a 3073 = (-247807)) ∧ ∀ r, 0 ≤ r → r < 3072 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound2 a h0 h1 rec
  have hc := checked2
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-218112) (-247807) 1024 2048 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 2048
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound4 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 4096 = 240004 ∧ a 4097 = 117838) ∧ ∀ r, 0 ≤ r → r < 4096 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound3 a h0 h1 rec
  have hc := checked3
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 240004 117838 1024 3072 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 3072
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound5 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 5120 = (-397743) ∧ a 5121 = 325927) ∧ ∀ r, 0 ≤ r → r < 5120 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound4 a h0 h1 rec
  have hc := checked4
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-397743) 325927 1024 4096 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 4096
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound6 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 6144 = (-280576) ∧ a 6145 = (-972799)) ∧ ∀ r, 0 ≤ r → r < 6144 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound5 a h0 h1 rec
  have hc := checked5
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-280576) (-972799) 1024 5120 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 5120
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound7 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 7168 = 1149316 ∧ a 7169 = 898126) ∧ ∀ r, 0 ≤ r → r < 7168 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound6 a h0 h1 rec
  have hc := checked6
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1149316 898126 1024 6144 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 6144
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound8 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 8192 = (-1218991) ∧ a 8193 = 204071) ∧ ∀ r, 0 ≤ r → r < 8192 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound7 a h0 h1 rec
  have hc := checked7
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-1218991) 204071 1024 7168 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 7168
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound9 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 9216 = 2229248 ∧ a 9217 = (-1519615)) ∧ ∀ r, 0 ≤ r → r < 9216 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound8 a h0 h1 rec
  have hc := checked8
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 2229248 (-1519615) 1024 8192 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 8192
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound10 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 10240 = 1315204 ∧ a 10241 = 3490894) ∧ ∀ r, 0 ≤ r → r < 10240 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound9 a h0 h1 rec
  have hc := checked9
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1315204 3490894 1024 9216 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 9216
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound11 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 11264 = (-4880815) ∧ a 11265 = (-2940633)) ∧ ∀ r, 0 ≤ r → r < 11264 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound10 a h0 h1 rec
  have hc := checked10
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-4880815) (-2940633) 1024 10240 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 10240
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound12 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 12288 = 3747840 ∧ a 12289 = (-1286143)) ∧ ∀ r, 0 ≤ r → r < 12288 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound11 a h0 h1 rec
  have hc := checked11
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 3747840 (-1286143) 1024 11264 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 11264
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound13 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 13312 = 1597828 ∧ a 13313 = 5102670) ∧ ∀ r, 0 ≤ r → r < 13312 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound12 a h0 h1 rec
  have hc := checked12
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1597828 5102670 1024 12288 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 12288
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound14 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 14336 = (-5218735) ∧ a 14337 = (-3783385)) ∧ ∀ r, 0 ≤ r → r < 14336 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound13 a h0 h1 rec
  have hc := checked13
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-5218735) (-3783385) 1024 13312 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 13312
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound15 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 15360 = 3316736 ∧ a 15361 = (-2123775)) ∧ ∀ r, 0 ≤ r → r < 15360 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound14 a h0 h1 rec
  have hc := checked14
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 3316736 (-2123775) 1024 14336 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 14336
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound16 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 16384 = 1894788 ∧ a 16385 = 5393486) ∧ ∀ r, 0 ≤ r → r < 16384 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound15 a h0 h1 rec
  have hc := checked15
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1894788 5393486 1024 15360 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 15360
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound17 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 17408 = 1027665 ∧ a 17409 = (-849625)) ∧ ∀ r, 0 ≤ r → r < 17408 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound16 a h0 h1 rec
  have hc := checked16
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1027665 (-849625) 1024 16384 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 16384
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound18 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 18432 = 1894400 ∧ a 18433 = 1107969) ∧ ∀ r, 0 ≤ r → r < 18432 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound17 a h0 h1 rec
  have hc := checked17
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1894400 1107969 1024 17408 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 17408
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound19 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 19456 = (-849532) ∧ a 19457 = 2511950) ∧ ∀ r, 0 ≤ r → r < 19456 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound18 a h0 h1 rec
  have hc := checked18
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-849532) 2511950 1024 18432 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 18432
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound20 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 20480 = (-2292143) ∧ a 20481 = (-2831065)) ∧ ∀ r, 0 ≤ r → r < 20480 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound19 a h0 h1 rec
  have hc := checked19
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-2292143) (-2831065) 1024 19456 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 19456
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound21 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 21504 = 3167232 ∧ a 21505 = 1306625) ∧ ∀ r, 0 ≤ r → r < 21504 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound20 a h0 h1 rec
  have hc := checked20
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 3167232 1306625 1024 20480 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 20480
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound22 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 22528 = (-814716) ∧ a 22529 = 3163214) ∧ ∀ r, 0 ≤ r → r < 22528 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound21 a h0 h1 rec
  have hc := checked21
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-814716) 3163214 1024 21504 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 21504
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound23 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 23552 = (-3627439) ∧ a 23553 = (-5041881)) ∧ ∀ r, 0 ≤ r → r < 23552 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound22 a h0 h1 rec
  have hc := checked22
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-3627439) (-5041881) 1024 22528 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 22528
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound24 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 24576 = 3481600 ∧ a 24577 = (-630783)) ∧ ∀ r, 0 ≤ r → r < 24576 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound23 a h0 h1 rec
  have hc := checked23
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 3481600 (-630783) 1024 23552 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 23552
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound25 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 25600 = (-1154684) ∧ a 25601 = 4168782) ∧ ∀ r, 0 ≤ r → r < 25600 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound24 a h0 h1 rec
  have hc := checked24
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-1154684) 4168782 1024 24576 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 24576
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound26 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 26624 = (-4948399) ∧ a 26625 = (-5589721)) ∧ ∀ r, 0 ≤ r → r < 26624 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound25 a h0 h1 rec
  have hc := checked25
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-4948399) (-5589721) 1024 25600 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 25600
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound27 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 27648 = 6786048 ∧ a 27649 = 1628161) ∧ ∀ r, 0 ≤ r → r < 27648 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound26 a h0 h1 rec
  have hc := checked26
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 6786048 1628161 1024 26624 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 26624
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound28 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 28672 = (-1275516) ∧ a 28673 = 5811278) ∧ ∀ r, 0 ≤ r → r < 28672 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound27 a h0 h1 rec
  have hc := checked27
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-1275516) 5811278 1024 27648 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 27648
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound29 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 29696 = (-7106991) ∧ a 29697 = (-8300249)) ∧ ∀ r, 0 ≤ r → r < 29696 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound28 a h0 h1 rec
  have hc := checked28
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-7106991) (-8300249) 1024 28672 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 28672
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound30 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 30720 = 8755200 ∧ a 30721 = 1312769) ∧ ∀ r, 0 ≤ r → r < 30720 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound29 a h0 h1 rec
  have hc := checked29
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 8755200 1312769 1024 29696 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 29696
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound31 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 31744 = (-1349244) ∧ a 31745 = 7148622) ∧ ∀ r, 0 ≤ r → r < 31744 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound30 a h0 h1 rec
  have hc := checked30
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-1349244) 7148622 1024 30720 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 30720
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound32 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 32768 = (-8190383) ∧ a 32769 = (-8454873)) ∧ ∀ r, 0 ≤ r → r < 32768 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound31 a h0 h1 rec
  have hc := checked31
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-8190383) (-8454873) 1024 31744 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 31744
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound33 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 33792 = 1418240 ∧ a 33793 = (-9621503)) ∧ ∀ r, 0 ≤ r → r < 33792 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound32 a h0 h1 rec
  have hc := checked32
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1418240 (-9621503) 1024 32768 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 32768
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound34 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 34816 = 8450436 ∧ a 34817 = 12411982) ∧ ∀ r, 0 ≤ r → r < 34816 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound33 a h0 h1 rec
  have hc := checked33
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 8450436 12411982 1024 33792 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 33792
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound35 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 35840 = (-7641519) ∧ a 35841 = 1065255) ∧ ∀ r, 0 ≤ r → r < 35840 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound34 a h0 h1 rec
  have hc := checked34
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-7641519) 1065255 1024 34816 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 34816
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound36 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 36864 = (-4304896) ∧ a 36865 = (-11943935)) ∧ ∀ r, 0 ≤ r → r < 36864 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound35 a h0 h1 rec
  have hc := checked35
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-4304896) (-11943935) 1024 35840 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 35840
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound37 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 37888 = 15794564 ∧ a 37889 = 8862798) ∧ ∀ r, 0 ≤ r → r < 37888 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound36 a h0 h1 rec
  have hc := checked36
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 15794564 8862798 1024 36864 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 36864
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound38 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 38912 = (-11223471) ∧ a 38913 = 2991399) ∧ ∀ r, 0 ≤ r → r < 38912 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound37 a h0 h1 rec
  have hc := checked37
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-11223471) 2991399 1024 37888 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 37888
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound39 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 39936 = (-590848) ∧ a 39937 = (-9619455)) ∧ ∀ r, 0 ≤ r → r < 39936 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound38 a h0 h1 rec
  have hc := checked38
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-590848) (-9619455) 1024 38912 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 38912
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound40 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 40960 = 17516932 ∧ a 40961 = 20098126) ∧ ∀ r, 0 ≤ r → r < 40960 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound39 a h0 h1 rec
  have hc := checked39
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 17516932 20098126 1024 39936 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 39936
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound41 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 41984 = (-26948015) ∧ a 41985 = (-6706905)) ∧ ∀ r, 0 ≤ r → r < 41984 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound40 a h0 h1 rec
  have hc := checked40
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-26948015) (-6706905) 1024 40960 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 40960
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound42 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 43008 = 9062400 ∧ a 43009 = (-17807359)) ∧ ∀ r, 0 ≤ r → r < 43008 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound41 a h0 h1 rec
  have hc := checked41
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 9062400 (-17807359) 1024 41984 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 41984
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound43 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 44032 = 17459588 ∧ a 44033 = 27948110) ∧ ∀ r, 0 ≤ r → r < 44032 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound42 a h0 h1 rec
  have hc := checked42
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 17459588 27948110 1024 43008 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 43008
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound44 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 45056 = (-30775727) ∧ a 45057 = (-10195673)) ∧ ∀ r, 0 ≤ r → r < 45056 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound43 a h0 h1 rec
  have hc := checked43
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-30775727) (-10195673) 1024 44032 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 44032
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound45 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 46080 = 10564608 ∧ a 46081 = (-20754431)) ∧ ∀ r, 0 ≤ r → r < 46080 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound44 a h0 h1 rec
  have hc := checked44
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 10564608 (-20754431) 1024 45056 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 45056
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound46 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 47104 = 20164996 ∧ a 47105 = 31450190) ∧ ∀ r, 0 ≤ r → r < 47104 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound45 a h0 h1 rec
  have hc := checked45
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 20164996 31450190 1024 46080 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 46080
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound47 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 48128 = (-31914415) ∧ a 48129 = (-5164761)) ∧ ∀ r, 0 ≤ r → r < 48128 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound46 a h0 h1 rec
  have hc := checked46
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-31914415) (-5164761) 1024 47104 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 47104
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound48 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 49152 = 10567680 ∧ a 49153 = (-22970367)) ∧ ∀ r, 0 ≤ r → r < 49152 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound47 a h0 h1 rec
  have hc := checked47
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 10567680 (-22970367) 1024 48128 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 48128
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound49 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 50176 = 22266244 ∧ a 50177 = 30719054) ∧ ∀ r, 0 ≤ r → r < 50176 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound48 a h0 h1 rec
  have hc := checked48
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 22266244 30719054 1024 49152 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 49152
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound50 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 51200 = (-32645551) ∧ a 51201 = (-12004057)) ∧ ∀ r, 0 ≤ r → r < 51200 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound49 a h0 h1 rec
  have hc := checked49
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-32645551) (-12004057) 1024 50176 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 50176
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound51 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 52224 = 12577792 ∧ a 52225 = (-19646463)) ∧ ∀ r, 0 ≤ r → r < 52224 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound50 a h0 h1 rec
  have hc := checked50
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 12577792 (-19646463) 1024 51200 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 51200
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound52 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 53248 = 19868036 ∧ a 53249 = 34720846) ∧ ∀ r, 0 ≤ r → r < 53248 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound51 a h0 h1 rec
  have hc := checked51
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 19868036 34720846 1024 52224 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 52224
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound53 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 54272 = (-34116015) ∧ a 54273 = (-13715161)) ∧ ∀ r, 0 ≤ r → r < 54272 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound52 a h0 h1 rec
  have hc := checked52
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-34116015) (-13715161) 1024 53248 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 53248
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound54 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 55296 = 12875776 ∧ a 55297 = (-20076543)) ∧ ∀ r, 0 ≤ r → r < 55296 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound53 a h0 h1 rec
  have hc := checked53
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 12875776 (-20076543) 1024 54272 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 54272
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound55 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 56320 = 21072260 ∧ a 56321 = 32912462) ∧ ∀ r, 0 ≤ r → r < 56320 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound54 a h0 h1 rec
  have hc := checked54
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 21072260 32912462 1024 55296 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 55296
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound56 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 57344 = (-34576815) ∧ a 57345 = (-10592985)) ∧ ∀ r, 0 ≤ r → r < 57344 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound55 a h0 h1 rec
  have hc := checked55
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-34576815) (-10592985) 1024 56320 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 56320
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound57 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 58368 = 10830848 ∧ a 58369 = (-23441407)) ∧ ∀ r, 0 ≤ r → r < 58368 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound56 a h0 h1 rec
  have hc := checked56
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 10830848 (-23441407) 1024 57344 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 57344
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound58 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 59392 = 23466372 ∧ a 59393 = 36652110) ∧ ∀ r, 0 ≤ r → r < 59392 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound57 a h0 h1 rec
  have hc := checked57
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 23466372 36652110 1024 58368 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 58368
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound59 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 60416 = (-37222831) ∧ a 60417 = (-14098137)) ∧ ∀ r, 0 ≤ r → r < 60416 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound58 a h0 h1 rec
  have hc := checked58
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-37222831) (-14098137) 1024 59392 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 59392
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound60 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 61440 = 14446592 ∧ a 61441 = (-22749183)) ∧ ∀ r, 0 ≤ r → r < 61440 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound59 a h0 h1 rec
  have hc := checked59
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 14446592 (-22749183) 1024 60416 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 60416
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound61 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 62464 = 22700420 ∧ a 62465 = 37575758) ∧ ∀ r, 0 ≤ r → r < 62464 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound60 a h0 h1 rec
  have hc := checked60
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 22700420 37575758 1024 61440 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 61440
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound62 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 63488 = (-37462447) ∧ a 63489 = (-15432409)) ∧ ∀ r, 0 ≤ r → r < 63488 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound61 a h0 h1 rec
  have hc := checked61
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-37462447) (-15432409) 1024 62464 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 62464
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound63 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 64512 = 14769152 ∧ a 64513 = (-22013951)) ∧ ∀ r, 0 ≤ r → r < 64512 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound62 a h0 h1 rec
  have hc := checked62
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 14769152 (-22013951) 1024 63488 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 63488
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound64 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 65536 = 21916036 ∧ a 65537 = 36719694) ∧ ∀ r, 0 ≤ r → r < 65536 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound63 a h0 h1 rec
  have hc := checked63
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 21916036 36719694 1024 64512 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 64512
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound65 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 66560 = (-34132399) ∧ a 66561 = (-56932057)) ∧ ∀ r, 0 ≤ r → r < 66560 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound64 a h0 h1 rec
  have hc := checked64
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-34132399) (-56932057) 1024 65536 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 65536
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound66 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 67584 = 57223168 ∧ a 67585 = 34367489) ∧ ∀ r, 0 ≤ r → r < 67584 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound65 a h0 h1 rec
  have hc := checked65
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 57223168 34367489 1024 66560 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 66560
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound67 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 68608 = (-43447932) ∧ a 68609 = 24859726) ∧ ∀ r, 0 ≤ r → r < 68608 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound66 a h0 h1 rec
  have hc := checked66
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-43447932) 24859726 1024 67584 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 67584
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound68 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 69632 = 34385 ∧ a 69633 = (-54162137)) ∧ ∀ r, 0 ≤ r → r < 69632 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound67 a h0 h1 rec
  have hc := checked67
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 34385 (-54162137) 1024 68608 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 68608
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound69 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 70656 = 53515264 ∧ a 70657 = 53735425) ∧ ∀ r, 0 ≤ r → r < 70656 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound68 a h0 h1 rec
  have hc := checked68
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 53515264 53735425 1024 69632 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 69632
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound70 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 71680 = (-49475196) ∧ a 71681 = 12993614) ∧ ∀ r, 0 ≤ r → r < 71680 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound69 a h0 h1 rec
  have hc := checked69
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-49475196) 12993614 1024 70656 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 70656
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound71 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 72704 = (-3561903) ∧ a 72705 = (-69283545)) ∧ ∀ r, 0 ≤ r → r < 72704 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound70 a h0 h1 rec
  have hc := checked70
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-3561903) (-69283545) 1024 71680 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 71680
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound72 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 73728 = 69001216 ∧ a 73729 = 49930241) ∧ ∀ r, 0 ≤ r → r < 73728 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound71 a h0 h1 rec
  have hc := checked71
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 69001216 49930241 1024 72704 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 72704
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound73 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 74752 = (-49815164) ∧ a 74753 = 30907470) ∧ ∀ r, 0 ≤ r → r < 74752 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound72 a h0 h1 rec
  have hc := checked72
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-49815164) 30907470 1024 73728 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 73728
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound74 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 75776 = (-28246447) ∧ a 75777 = (-76188377)) ∧ ∀ r, 0 ≤ r → r < 75776 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound73 a h0 h1 rec
  have hc := checked73
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-28246447) (-76188377) 1024 74752 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 74752
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound75 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 76800 = 68766720 ∧ a 76801 = 44488705) ∧ ∀ r, 0 ≤ r → r < 76800 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound74 a h0 h1 rec
  have hc := checked74
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 68766720 44488705 1024 75776 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 75776
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound76 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 77824 = (-37484156) ∧ a 77825 = 31861838) ∧ ∀ r, 0 ≤ r → r < 77824 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound75 a h0 h1 rec
  have hc := checked75
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-37484156) 31861838 1024 76800 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 76800
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound77 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 78848 = (-37515695) ∧ a 78849 = (-68642521)) ∧ ∀ r, 0 ≤ r → r < 78848 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound76 a h0 h1 rec
  have hc := checked76
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-37515695) (-68642521) 1024 77824 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 77824
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound78 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 79872 = 65492992 ∧ a 79873 = 25364481) ∧ ∀ r, 0 ≤ r → r < 79872 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound77 a h0 h1 rec
  have hc := checked77
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 65492992 25364481 1024 78848 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 78848
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound79 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 80896 = (-24254076) ∧ a 80897 = 27726926) ∧ ∀ r, 0 ≤ r → r < 80896 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound78 a h0 h1 rec
  have hc := checked78
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-24254076) 27726926 1024 79872 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 79872
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound80 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 81920 = (-3897775) ∧ a 81921 = (-37995225)) ∧ ∀ r, 0 ≤ r → r < 81920 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound79 a h0 h1 rec
  have hc := checked79
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-3897775) (-37995225) 1024 80896 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 80896
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound81 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 82944 = 29189120 ∧ a 82945 = 28782593) ∧ ∀ r, 0 ≤ r → r < 82944 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound80 a h0 h1 rec
  have hc := checked80
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 29189120 28782593 1024 81920 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 81920
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound82 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 83968 = (-29986428) ∧ a 83969 = 746574) ∧ ∀ r, 0 ≤ r → r < 83968 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound81 a h0 h1 rec
  have hc := checked81
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-29986428) 746574 1024 82944 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 82944
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound83 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 84992 = (-9410991) ∧ a 84993 = (-31260377)) ∧ ∀ r, 0 ≤ r → r < 84992 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound82 a h0 h1 rec
  have hc := checked82
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-9410991) (-31260377) 1024 83968 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 83968
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound84 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 86016 = 30248960 ∧ a 86017 = 25673729) ∧ ∀ r, 0 ≤ r → r < 86016 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound83 a h0 h1 rec
  have hc := checked83
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 30248960 25673729 1024 84992 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 84992
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound85 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 87040 = (-29261436) ∧ a 87041 = 3619918) ∧ ∀ r, 0 ≤ r → r < 87040 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound84 a h0 h1 rec
  have hc := checked84
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-29261436) 3619918 1024 86016 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 86016
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound86 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 88064 = (-2048431) ∧ a 88065 = (-33495769)) ∧ ∀ r, 0 ≤ r → r < 88064 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound85 a h0 h1 rec
  have hc := checked85
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-2048431) (-33495769) 1024 87040 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 87040
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound87 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 89088 = 35011584 ∧ a 89089 = 33077249) ∧ ∀ r, 0 ≤ r → r < 89088 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound86 a h0 h1 rec
  have hc := checked86
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 35011584 33077249 1024 88064 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 88064
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound88 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 90112 = (-40449660) ∧ a 90113 = (-7721906)) ∧ ∀ r, 0 ≤ r → r < 90112 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound87 a h0 h1 rec
  have hc := checked87
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-40449660) (-7721906) 1024 89088 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 89088
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound89 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 91136 = 17092177 ∧ a 91137 = (-32773849)) ∧ ∀ r, 0 ≤ r → r < 91136 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound88 a h0 h1 rec
  have hc := checked88
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 17092177 (-32773849) 1024 90112 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 90112
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound90 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 92160 = 32671744 ∧ a 92161 = 47499265) ∧ ∀ r, 0 ≤ r → r < 92160 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound89 a h0 h1 rec
  have hc := checked89
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 32671744 47499265 1024 91136 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 91136
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound91 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 93184 = (-50468476) ∧ a 93185 = (-13929394)) ∧ ∀ r, 0 ≤ r → r < 93184 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound90 a h0 h1 rec
  have hc := checked90
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-50468476) (-13929394) 1024 92160 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 92160
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound92 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 94208 = 13166161 ∧ a 94209 = (-36754137)) ∧ ∀ r, 0 ≤ r → r < 94208 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound91 a h0 h1 rec
  have hc := checked91
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 13166161 (-36754137) 1024 93184 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 93184
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound93 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 95232 = 30962688 ∧ a 95233 = 54382593) ∧ ∀ r, 0 ≤ r → r < 95232 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound92 a h0 h1 rec
  have hc := checked92
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 30962688 54382593 1024 94208 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 94208
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound94 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 96256 = (-55463548) ∧ a 96257 = (-25107378)) ∧ ∀ r, 0 ≤ r → r < 96256 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound93 a h0 h1 rec
  have hc := checked93
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-55463548) (-25107378) 1024 95232 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 95232
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound95 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 97280 = 23430737 ∧ a 97281 = (-33525465)) ∧ ∀ r, 0 ≤ r → r < 97280 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound94 a h0 h1 rec
  have hc := checked94
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 23430737 (-33525465) 1024 96256 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 96256
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound96 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 98304 = 51085312 ∧ a 98305 = 55115777) ∧ ∀ r, 0 ≤ r → r < 98304 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound95 a h0 h1 rec
  have hc := checked95
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 51085312 55115777 1024 97280 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 97280
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound97 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 99328 = (-52346492) ∧ a 99329 = (-2769842)) ∧ ∀ r, 0 ≤ r → r < 99328 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound96 a h0 h1 rec
  have hc := checked96
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-52346492) (-2769842) 1024 98304 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 98304
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound98 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 100352 = (-12034479) ∧ a 100353 = (-57862873)) ∧ ∀ r, 0 ≤ r → r < 100352 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound97 a h0 h1 rec
  have hc := checked97
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-12034479) (-57862873) 1024 99328 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 99328
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound99 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 101376 = 60763136 ∧ a 101377 = 52377601) ∧ ∀ r, 0 ≤ r → r < 101376 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound98 a h0 h1 rec
  have hc := checked98
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 60763136 52377601 1024 100352 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 100352
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound100 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 102400 = (-51598972) ∧ a 102401 = 9227342) ∧ ∀ r, 0 ≤ r → r < 102400 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound99 a h0 h1 rec
  have hc := checked99
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-51598972) 9227342 1024 101376 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 101376
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound101 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 103424 = (-7016879) ∧ a 103425 = (-56854233)) ∧ ∀ r, 0 ≤ r → r < 103424 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound100 a h0 h1 rec
  have hc := checked100
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-7016879) (-56854233) 1024 102400 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 102400
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound102 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 104448 = 53819392 ∧ a 104449 = 48244737) ∧ ∀ r, 0 ≤ r → r < 104448 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound101 a h0 h1 rec
  have hc := checked101
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 53819392 48244737 1024 103424 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 103424
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound103 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 105472 = (-46954108) ∧ a 105473 = 5616718) ∧ ∀ r, 0 ≤ r → r < 105472 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound102 a h0 h1 rec
  have hc := checked102
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-46954108) 5616718 1024 104448 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 104448
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound104 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 106496 = (-8100271) ∧ a 106497 = (-54289113)) ∧ ∀ r, 0 ≤ r → r < 106496 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound103 a h0 h1 rec
  have hc := checked103
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-8100271) (-54289113) 1024 105472 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 105472
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound105 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 107520 = 58754048 ∧ a 107521 = 50122753) ∧ ∀ r, 0 ≤ r → r < 107520 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound104 a h0 h1 rec
  have hc := checked104
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 58754048 50122753 1024 106496 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 106496
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound106 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 108544 = (-48819836) ∧ a 108545 = 9651278) ∧ ∀ r, 0 ≤ r → r < 108544 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound105 a h0 h1 rec
  have hc := checked105
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-48819836) 9651278 1024 107520 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 107520
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound107 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 109568 = (-12810671) ∧ a 109569 = (-61562585)) ∧ ∀ r, 0 ≤ r → r < 109568 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound106 a h0 h1 rec
  have hc := checked106
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-12810671) (-61562585) 1024 108544 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 108544
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound108 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 110592 = 62042112 ∧ a 110593 = 48914433) ∧ ∀ r, 0 ≤ r → r < 110592 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound107 a h0 h1 rec
  have hc := checked107
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 62042112 48914433 1024 109568 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 109568
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound109 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 111616 = (-48209532) ∧ a 111617 = 10607694) ∧ ∀ r, 0 ≤ r → r < 111616 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound108 a h0 h1 rec
  have hc := checked108
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-48209532) 10607694 1024 110592 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 110592
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound110 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 112640 = (-8298927) ∧ a 112641 = (-59587289)) ∧ ∀ r, 0 ≤ r → r < 112640 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound109 a h0 h1 rec
  have hc := checked109
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-8298927) (-59587289) 1024 111616 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 111616
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound111 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 113664 = 62528512 ∧ a 113665 = 55154689) ∧ ∀ r, 0 ≤ r → r < 113664 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound110 a h0 h1 rec
  have hc := checked110
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 62528512 55154689 1024 112640 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 112640
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound112 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 114688 = (-51254908) ∧ a 114689 = 7818318) ∧ ∀ r, 0 ≤ r → r < 114688 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound111 a h0 h1 rec
  have hc := checked111
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-51254908) 7818318 1024 113664 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 113664
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound113 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 115712 = 12889681 ∧ a 115713 = (-50362073)) ∧ ∀ r, 0 ≤ r → r < 115712 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound112 a h0 h1 rec
  have hc := checked112
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 12889681 (-50362073) 1024 114688 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 114688
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound114 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 116736 = 59074560 ∧ a 116737 = 65136641) ∧ ∀ r, 0 ≤ r → r < 116736 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound113 a h0 h1 rec
  have hc := checked113
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 59074560 65136641 1024 115712 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 115712
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound115 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 117760 = (-64878204) ∧ a 117761 = (-2599858)) ∧ ∀ r, 0 ≤ r → r < 117760 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound114 a h0 h1 rec
  have hc := checked114
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-64878204) (-2599858) 1024 116736 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 116736
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound116 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 118784 = 4916817 ∧ a 118785 = (-58962649)) ∧ ∀ r, 0 ≤ r → r < 118784 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound115 a h0 h1 rec
  have hc := checked115
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 4916817 (-58962649) 1024 117760 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 117760
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound117 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 119808 = 61461504 ∧ a 119809 = 67301377) ∧ ∀ r, 0 ≤ r → r < 119808 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound116 a h0 h1 rec
  have hc := checked116
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 61461504 67301377 1024 118784 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 118784
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound118 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 120832 = (-65891964) ∧ a 120833 = (-4242354)) ∧ ∀ r, 0 ≤ r → r < 120832 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound117 a h0 h1 rec
  have hc := checked117
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-65891964) (-4242354) 1024 119808 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 119808
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound119 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 121856 = 4171345 ∧ a 121857 = (-62746329)) ∧ ∀ r, 0 ≤ r → r < 121856 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound118 a h0 h1 rec
  have hc := checked118
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 4171345 (-62746329) 1024 120832 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 120832
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound120 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 122880 = 61579264 ∧ a 122881 = 64249857) ∧ ∀ r, 0 ≤ r → r < 122880 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound119 a h0 h1 rec
  have hc := checked119
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 61579264 64249857 1024 121856 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 121856
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound121 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 123904 = (-69312124) ∧ a 123905 = (-1467314)) ∧ ∀ r, 0 ≤ r → r < 123904 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound120 a h0 h1 rec
  have hc := checked120
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-69312124) (-1467314) 1024 122880 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 122880
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound122 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 124928 = 1670737 ∧ a 124929 = (-66702041)) ∧ ∀ r, 0 ≤ r → r < 124928 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound121 a h0 h1 rec
  have hc := checked121
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1670737 (-66702041) 1024 123904 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 123904
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound123 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 125952 = 65932288 ∧ a 125953 = 68868097) ∧ ∀ r, 0 ≤ r → r < 125952 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound122 a h0 h1 rec
  have hc := checked122
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 65932288 68868097 1024 124928 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 124928
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound124 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 126976 = (-67794556) ∧ a 126977 = (-1594290)) ∧ ∀ r, 0 ≤ r → r < 126976 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound123 a h0 h1 rec
  have hc := checked123
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-67794556) (-1594290) 1024 125952 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 125952
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound125 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 128000 = 1674833 ∧ a 128001 = (-65742553)) ∧ ∀ r, 0 ≤ r → r < 128000 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound124 a h0 h1 rec
  have hc := checked124
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1674833 (-65742553) 1024 126976 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 126976
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound126 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 129024 = 65935360 ∧ a 129025 = 66848769) ∧ ∀ r, 0 ≤ r → r < 129024 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound125 a h0 h1 rec
  have hc := checked125
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 65935360 66848769 1024 128000 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 128000
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound127 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 130048 = (-67606140) ∧ a 130049 = (-1764274)) ∧ ∀ r, 0 ≤ r → r < 130048 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound126 a h0 h1 rec
  have hc := checked126
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-67606140) (-1764274) 1024 129024 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 129024
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound128 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 131072 = 1967697 ∧ a 131073 = (-65831641)) ∧ ∀ r, 0 ≤ r → r < 131072 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound127 a h0 h1 rec
  have hc := checked127
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1967697 (-65831641) 1024 130048 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 130048
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound129 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 132096 = 46670848 ∧ a 132097 = 138162177) ∧ ∀ r, 0 ≤ r → r < 132096 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound128 a h0 h1 rec
  have hc := checked128
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 46670848 138162177 1024 131072 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 131072
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound130 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 133120 = (-144182908) ∧ a 133121 = (-114138034)) ∧ ∀ r, 0 ≤ r → r < 133120 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound129 a h0 h1 rec
  have hc := checked129
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-144182908) (-114138034) 1024 132096 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 132096
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound131 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 134144 = 85157457 ∧ a 134145 = (-57491161)) ∧ ∀ r, 0 ≤ r → r < 134144 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound130 a h0 h1 rec
  have hc := checked130
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 85157457 (-57491161) 1024 133120 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 133120
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound132 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 135168 = 103010304 ∧ a 135169 = 205111297) ∧ ∀ r, 0 ≤ r → r < 135168 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound131 a h0 h1 rec
  have hc := checked131
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 103010304 205111297 1024 134144 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 134144
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound133 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 136192 = (-210239100) ∧ a 136193 = (-100778930)) ∧ ∀ r, 0 ≤ r → r < 136192 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound132 a h0 h1 rec
  have hc := checked132
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-210239100) (-100778930) 1024 135168 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 135168
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound134 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 137216 = 132300369 ∧ a 137217 = (-103930585)) ∧ ∀ r, 0 ≤ r → r < 137216 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound133 a h0 h1 rec
  have hc := checked133
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 132300369 (-103930585) 1024 136192 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 136192
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound135 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 138240 = 123436032 ∧ a 138241 = 223295489) ∧ ∀ r, 0 ≤ r → r < 138240 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound134 a h0 h1 rec
  have hc := checked134
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 123436032 223295489 1024 137216 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 137216
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound136 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 139264 = (-206157436) ∧ a 139265 = (-108876722)) ∧ ∀ r, 0 ≤ r → r < 139264 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound135 a h0 h1 rec
  have hc := checked135
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-206157436) (-108876722) 1024 138240 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 138240
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound137 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 140288 = 104844881 ∧ a 140289 = (-89315033)) ∧ ∀ r, 0 ≤ r → r < 140288 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound136 a h0 h1 rec
  have hc := checked136
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 104844881 (-89315033) 1024 139264 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 139264
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound138 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 141312 = 86689792 ∧ a 141313 = 187582465) ∧ ∀ r, 0 ≤ r → r < 141312 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound137 a h0 h1 rec
  have hc := checked137
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 86689792 187582465 1024 140288 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 140288
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound139 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 142336 = (-193959548) ∧ a 142337 = (-106073010)) ∧ ∀ r, 0 ≤ r → r < 142336 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound138 a h0 h1 rec
  have hc := checked138
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-193959548) (-106073010) 1024 141312 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 141312
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound140 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 143360 = 91645521 ∧ a 143361 = (-98243289)) ∧ ∀ r, 0 ≤ r → r < 143360 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound139 a h0 h1 rec
  have hc := checked139
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 91645521 (-98243289) 1024 142336 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 142336
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound141 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 144384 = 101364736 ∧ a 144385 = 178802689) ∧ ∀ r, 0 ≤ r → r < 144384 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound140 a h0 h1 rec
  have hc := checked140
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 101364736 178802689 1024 143360 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 143360
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound142 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 145408 = (-167399036) ∧ a 145409 = (-66591666)) ∧ ∀ r, 0 ≤ r → r < 145408 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound141 a h0 h1 rec
  have hc := checked141
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-167399036) (-66591666) 1024 144384 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 144384
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound143 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 146432 = 58000977 ∧ a 146433 = (-70340313)) ∧ ∀ r, 0 ≤ r → r < 146432 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound142 a h0 h1 rec
  have hc := checked142
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 58000977 (-70340313) 1024 145408 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 145408
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound144 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 147456 = 41074688 ∧ a 147457 = 74219521) ∧ ∀ r, 0 ≤ r → r < 147456 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound143 a h0 h1 rec
  have hc := checked143
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 41074688 74219521 1024 146432 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 146432
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound145 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 148480 = (-76496508) ∧ a 148481 = (-31671218)) ∧ ∀ r, 0 ≤ r → r < 148480 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound144 a h0 h1 rec
  have hc := checked144
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-76496508) (-31671218) 1024 147456 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 147456
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound146 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 149504 = 41082449 ∧ a 149505 = (-34187993)) ∧ ∀ r, 0 ≤ r → r < 149504 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound145 a h0 h1 rec
  have hc := checked145
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 41082449 (-34187993) 1024 148480 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 148480
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound147 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 150528 = 47213568 ∧ a 150529 = 85604353) ∧ ∀ r, 0 ≤ r → r < 150528 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound146 a h0 h1 rec
  have hc := checked146
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 47213568 85604353 1024 149504 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 149504
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound148 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 151552 = (-85251708) ∧ a 151553 = (-32453554)) ∧ ∀ r, 0 ≤ r → r < 151552 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound147 a h0 h1 rec
  have hc := checked147
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-85251708) (-32453554) 1024 150528 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 150528
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound149 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 152576 = 36138577 ∧ a 152577 = (-59557593)) ∧ ∀ r, 0 ≤ r → r < 152576 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound148 a h0 h1 rec
  have hc := checked148
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 36138577 (-59557593) 1024 151552 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 151552
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound150 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 153600 = 47904768 ∧ a 153601 = 94349313) ∧ ∀ r, 0 ≤ r → r < 153600 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound149 a h0 h1 rec
  have hc := checked149
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 47904768 94349313 1024 152576 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 152576
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound151 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 154624 = (-100562556) ∧ a 154625 = (-44878770)) ∧ ∀ r, 0 ≤ r → r < 154624 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound150 a h0 h1 rec
  have hc := checked150
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-100562556) (-44878770) 1024 153600 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 153600
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound152 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 155648 = 45835857 ∧ a 155649 = (-75899609)) ∧ ∀ r, 0 ≤ r → r < 155648 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound151 a h0 h1 rec
  have hc := checked151
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 45835857 (-75899609) 1024 154624 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 154624
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound153 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 156672 = 84263936 ∧ a 156673 = 109989889) ∧ ∀ r, 0 ≤ r → r < 156672 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound152 a h0 h1 rec
  have hc := checked152
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 84263936 109989889 1024 155648 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 155648
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound154 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 157696 = (-107933308) ∧ a 157697 = (-18135986)) ∧ ∀ r, 0 ≤ r → r < 157696 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound153 a h0 h1 rec
  have hc := checked153
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-107933308) (-18135986) 1024 156672 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 156672
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound155 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 158720 = 1050193 ∧ a 158721 = (-95985369)) ∧ ∀ r, 0 ≤ r → r < 158720 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound154 a h0 h1 rec
  have hc := checked154
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 1050193 (-95985369) 1024 157696 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 157696
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound156 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 159744 = 97447936 ∧ a 159745 = 93446145) ∧ ∀ r, 0 ≤ r → r < 159744 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound155 a h0 h1 rec
  have hc := checked155
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 97447936 93446145 1024 158720 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 158720
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound157 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 160768 = (-55090812) ∧ a 160769 = 10247246) ∧ ∀ r, 0 ≤ r → r < 160768 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound156 a h0 h1 rec
  have hc := checked156
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-55090812) 10247246 1024 159744 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 159744
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound158 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 161792 = (-13345199) ∧ a 161793 = (-42990297)) ∧ ∀ r, 0 ≤ r → r < 161792 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound157 a h0 h1 rec
  have hc := checked157
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-13345199) (-42990297) 1024 160768 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 160768
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound159 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 162816 = 43047936 ∧ a 162817 = 49158145) ∧ ∀ r, 0 ≤ r → r < 162816 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound158 a h0 h1 rec
  have hc := checked158
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 43047936 49158145 1024 161792 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 161792
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound160 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 163840 = (-128358012) ∧ a 163841 = (-47428530)) ∧ ∀ r, 0 ≤ r → r < 163840 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound159 a h0 h1 rec
  have hc := checked159
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-128358012) (-47428530) 1024 162816 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 162816
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound161 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 164864 = 49032785 ∧ a 164865 = (-113260249)) ∧ ∀ r, 0 ≤ r → r < 164864 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound160 a h0 h1 rec
  have hc := checked160
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 49032785 (-113260249) 1024 163840 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 163840
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound162 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 165888 = 106866688 ∧ a 165889 = 147417089) ∧ ∀ r, 0 ≤ r → r < 165888 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound161 a h0 h1 rec
  have hc := checked161
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 106866688 147417089 1024 164864 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 164864
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound163 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 166912 = (-136377980) ∧ a 166913 = (-19835826)) ∧ ∀ r, 0 ≤ r → r < 166912 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound162 a h0 h1 rec
  have hc := checked162
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-136377980) (-19835826) 1024 165888 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 165888
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound164 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 167936 = 18843217 ∧ a 167937 = (-121762521)) ∧ ∀ r, 0 ≤ r → r < 167936 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound163 a h0 h1 rec
  have hc := checked163
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 18843217 (-121762521) 1024 166912 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 166912
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound165 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 168960 = 127013888 ∧ a 168961 = 144240641) ∧ ∀ r, 0 ≤ r → r < 168960 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound164 a h0 h1 rec
  have hc := checked164
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 127013888 144240641 1024 167936 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 167936
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound166 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 169984 = (-141028988) ∧ a 169985 = (-17939378)) ∧ ∀ r, 0 ≤ r → r < 169984 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound165 a h0 h1 rec
  have hc := checked165
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-141028988) (-17939378) 1024 168960 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 168960
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound167 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 171008 = 24290897 ∧ a 171009 = (-121614041)) ∧ ∀ r, 0 ≤ r → r < 171008 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound166 a h0 h1 rec
  have hc := checked166
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 24290897 (-121614041) 1024 169984 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 169984
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound168 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 172032 = 119562240 ∧ a 172033 = 159178753) ∧ ∀ r, 0 ≤ r → r < 172032 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound167 a h0 h1 rec
  have hc := checked167
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 119562240 159178753 1024 171008 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 171008
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound169 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 173056 = (-163520124) ∧ a 173057 = (-48456626)) ∧ ∀ r, 0 ≤ r → r < 173056 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound168 a h0 h1 rec
  have hc := checked168
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-163520124) (-48456626) 1024 172032 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 172032
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound170 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 174080 = 51314257 ∧ a 174081 = (-111545049)) ∧ ∀ r, 0 ≤ r → r < 174080 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound169 a h0 h1 rec
  have hc := checked169
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 51314257 (-111545049) 1024 173056 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 173056
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound171 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 175104 = 120441856 ∧ a 175105 = 167041025) ∧ ∀ r, 0 ≤ r → r < 175104 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound170 a h0 h1 rec
  have hc := checked170
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 120441856 167041025 1024 174080 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 174080
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound172 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 176128 = (-160822908) ∧ a 176129 = (-42193842)) ∧ ∀ r, 0 ≤ r → r < 176128 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound171 a h0 h1 rec
  have hc := checked171
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-160822908) (-42193842) 1024 175104 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 175104
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound173 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 177152 = 50761297 ∧ a 177153 = (-112256729)) ∧ ∀ r, 0 ≤ r → r < 177152 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound172 a h0 h1 rec
  have hc := checked172
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 50761297 (-112256729) 1024 176128 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 176128
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound174 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 178176 = 108779520 ∧ a 178177 = 164890625) ∧ ∀ r, 0 ≤ r → r < 178176 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound173 a h0 h1 rec
  have hc := checked173
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 108779520 164890625 1024 177152 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 177152
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound175 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 179200 = (-167188092) ∧ a 179201 = (-61467570)) ∧ ∀ r, 0 ≤ r → r < 179200 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound174 a h0 h1 rec
  have hc := checked174
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-167188092) (-61467570) 1024 178176 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 178176
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound176 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 180224 = 71075409 ∧ a 180225 = (-101401305)) ∧ ∀ r, 0 ≤ r → r < 180224 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound175 a h0 h1 rec
  have hc := checked175
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 71075409 (-101401305) 1024 179200 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 179200
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound177 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 181248 = 85844992 ∧ a 181249 = 151728129) ∧ ∀ r, 0 ≤ r → r < 181248 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound176 a h0 h1 rec
  have hc := checked176
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 85844992 151728129 1024 180224 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 180224
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound178 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 182272 = (-150572668) ∧ a 182273 = (-76127154)) ∧ ∀ r, 0 ≤ r → r < 182272 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound177 a h0 h1 rec
  have hc := checked177
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-150572668) (-76127154) 1024 181248 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 181248
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound179 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 183296 = 81618513 ∧ a 183297 = (-64126681)) ∧ ∀ r, 0 ≤ r → r < 183296 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound178 a h0 h1 rec
  have hc := checked178
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 81618513 (-64126681) 1024 182272 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 182272
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound180 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 184320 = 70324224 ∧ a 184321 = 154058753) ∧ ∀ r, 0 ≤ r → r < 184320 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound179 a h0 h1 rec
  have hc := checked179
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 70324224 154058753 1024 183296 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 183296
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound181 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 185344 = (-165379708) ∧ a 185345 = (-83018674)) ∧ ∀ r, 0 ≤ r → r < 185344 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound180 a h0 h1 rec
  have hc := checked180
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-165379708) (-83018674) 1024 184320 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 184320
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound182 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 186368 = 74694225 ∧ a 186369 = (-87136985)) ∧ ∀ r, 0 ≤ r → r < 186368 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound181 a h0 h1 rec
  have hc := checked181
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 74694225 (-87136985) 1024 185344 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 185344
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound183 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 187392 = 113163264 ∧ a 187393 = 178698241) ∧ ∀ r, 0 ≤ r → r < 187392 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound182 a h0 h1 rec
  have hc := checked182
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 113163264 178698241 1024 186368 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 186368
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound184 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 188416 = (-170800764) ∧ a 188417 = (-60674994)) ∧ ∀ r, 0 ≤ r → r < 188416 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound183 a h0 h1 rec
  have hc := checked183
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-170800764) (-60674994) 1024 187392 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 187392
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound185 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 189440 = 39767633 ∧ a 189441 = (-110466777)) ∧ ∀ r, 0 ≤ r → r < 189440 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound184 a h0 h1 rec
  have hc := checked184
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 39767633 (-110466777) 1024 188416 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 188416
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound186 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 190464 = 127207424 ∧ a 190465 = 155109377) ∧ ∀ r, 0 ≤ r → r < 190464 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound185 a h0 h1 rec
  have hc := checked185
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 127207424 155109377 1024 189440 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 189440
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound187 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 191488 = (-140711548) ∧ a 191489 = (-23956402)) ∧ ∀ r, 0 ≤ r → r < 191488 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound186 a h0 h1 rec
  have hc := checked186
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-140711548) (-23956402) 1024 190464 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 190464
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound188 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 192512 = 24372817 ∧ a 192513 = (-115626713)) ∧ ∀ r, 0 ≤ r → r < 192512 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound187 a h0 h1 rec
  have hc := checked187
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 24372817 (-115626713) 1024 191488 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 191488
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound189 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 193536 = 105051136 ∧ a 193537 = 146591745) ∧ ∀ r, 0 ≤ r → r < 193536 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound188 a h0 h1 rec
  have hc := checked188
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 105051136 146591745 1024 192512 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 192512
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound190 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 194560 = (-127618684) ∧ a 194561 = (-22748082)) ∧ ∀ r, 0 ≤ r → r < 194560 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound189 a h0 h1 rec
  have hc := checked189
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses (-127618684) (-22748082) 1024 193536 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 193536
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound191 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 195584 = 17270353 ∧ a 195585 = (-129240793)) ∧ ∀ r, 0 ≤ r → r < 195584 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound190 a h0 h1 rec
  have hc := checked190
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 17270353 (-129240793) 1024 194560 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 194560
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

private theorem bound192 (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n) :
    (a 196608 = 125698048 ∧ a 196609 = 165150721) ∧ ∀ r, 0 ≤ r → r < 196608 → a r % 65536 = 0 → r ∈ zeroClasses := by

  obtain ⟨⟨hu,hv⟩,hold⟩ := bound191 a h0 h1 rec
  have hc := checked191
  rw [← hu, ← hv] at hc
  obtain ⟨hx,hy,hnew⟩ := block_sound a rec 65536 zeroClasses 125698048 165150721 1024 195584 hc
  refine ⟨⟨hx,hy⟩,?_⟩
  intro r lo up hz
  by_cases h : r < 195584
  · exact hold r lo h hz
  · exact hnew r (by omega) up hz

theorem zero_class (a : ℕ → ℤ) (h0 : a 0 = 0) (h1 : a 1 = 1)
    (rec : ∀ n : ℕ, a (n+2) = Int.xor (a (n+1)) ((n:ℤ)+2) - a n)
    (n : ℕ) (hz : a n = 0) : n % 196608 ∈ zeroClasses := by
  let r := n % 196608
  have hr : r < 196608 := Nat.mod_lt _ (by decide)
  have lift (j : ℕ) : (65536:ℤ) ∣ a (r+196608*j)-a r := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨x,hx⟩ := period a rec 16 (r+196608*j)
      obtain ⟨y,hy⟩ := ih
      refine ⟨x+y, ?_⟩
      change a (r+196608*j+196608)-a (r+196608*j) = 65536*x at hx
      rw [show r+196608*(j+1)=r+196608*j+196608 by omega]
      omega
  obtain ⟨w,hw⟩ := lift (n/196608)
  have hn : r+196608*(n/196608)=n := Nat.mod_add_div n 196608
  rw [hn,hz] at hw
  exact (bound192 a h0 h1 rec).2 r (by omega) hr (by omega)

end A182510


theorem OMA.solution : OMA.R_OeisA182510_conjecture1_R3.H1 := by
  intro n hz
  exact A182510.zero_class OeisA182510.a rfl rfl (fun _ => rfl) n hz
