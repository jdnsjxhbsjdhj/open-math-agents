import OMAStatements.S_oeis_a273432

/-
Sun's two assertions in A273432.

Both constructions use integral ternary vectors after fixing the cube.
Small values are checked by certified bit operations. For larger values, a
geometric obstruction to reconstruction would be inherited by an orbit of
oriented vectors under rational isometries with denominators 3 and 5.
For the hardest parity, rank descent on pairs of length-three paths leaves
1,604 states. Two further path extensions force any surviving vector to
lie on a certified rational axis. Divisibility of the cross product by
every power of 3 proves collinearity, and primitivity gives the contradiction.

All finite searches enter as data. Their verification uses Lean's kernel.
-/

/- Finite check for the second assertion by packing subsets of the naturals into integers. -/
namespace Sun.Bits
def bit (i : Nat) : Nat := Nat.shiftLeft 1 i
def low (k : Nat) := bit k - 1
def periodic (a s d : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (low a)
    (fun j v => Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft s j))) d
def cap (k L : Nat) := if 20≤k then 17 else if 10≤k then 18 else L
def compression (v k L d : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) v
    (fun j u =>
      let a := bit j
      let m := periodic a (2*k*a) (cap k L-j-1)
      Nat.lor (Nat.land u m) (Nat.shiftLeft (Nat.land (Nat.shiftRight u (k*a)) m) a)) d
def extract (v k L : Nat) : Nat := compression v k L L
def rows (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i v => v ||| f i) n
def shiftTable (f : Nat → Nat) (n : Nat) := rows (fun i => bit (f i)) n
def gTerm (a u : Nat) : Nat :=
  if Nat.ble u a then
    let q := a-u
    ((shiftTable (fun b => b*b) (a+1)) <<< (q*q)) |||
    ((shiftTable (fun b => b*(b+1)) (a+2)) <<< (2*(a+1)+q*(q+1)))
  else 0
def squares (n k : Nat) : Nat :=
  rows (fun a => rows (fun m => gTerm a (((2*m+1)^3)/2)) k <<< (2*a*(a+1))) n
def hits (g d t : Nat) : Nat :=
  rows (fun r =>
    let j := r+1
    let inc := if t == 1 then 2*j else j
    let off := if t == 1 then 2*j*j else j*(j-1)/2
    extract ((g >>> d) <<< off) inc 19) (if t == 1 then 12 else 21)

def start (t u : ℕ) : ℕ := if t=1 then u else 2*u+1

def number (d t u : ℕ) : ℕ := (start t u)^2+t^2*(2*d+1)

abbrev Extra := ℕ × ℤ × ℤ × ℤ × ℤ × ℕ

def present (d t : ℕ) (e : Extra) : Prop :=
  let (u,x,y,z,w,m) := e
  0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ (number d t u:ℤ) = x^2+y^2+z^2+w^2 ∧
    x-y+z=(t:ℤ)*(m:ℤ)^3

instance (d t : ℕ) (e : Extra) : Decidable (present d t e) := by
  unfold present
  rcases e with ⟨u,x,y,z,w,m⟩
  dsimp
  infer_instance

def extras (d t : ℕ) (es : List Extra) : ℕ :=
  es.foldr (fun e v ↦ if present d t e then v ||| bit e.1 else v) 0

def discard (d : ℕ) : ℕ :=
  rows (fun r ↦
    let n := number d 1 r
    if (n%8==5 || n%32==20) then 0 else periodic 1 32 14 <<< r) 32

def limit (t : ℕ) := if t = 1 then 132201 else 264400

def test (d t : ℕ) (es : List Extra) : Bool :=
  let g := hits (squares 800 6) d t
  let h := if t=1 then discard d else 0
  let v := g ||| h ||| extras d t es
  Nat.beq (v &&& low (limit t)) (low (limit t))

end Sun.Bits


namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row6 : test 125 1 [(5,5,5,1,15,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row7 : test 125 2 [(0,6,2,-2,31,1),(1,6,4,0,31,1),(2,14,10,-2,27,1),(3,12,8,-2,29,1),(211453,1986,334,1010,422901,11),(253928,1838,4,828,507853,11),(254148,966,454,946,508295,9)] = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row8 : test 128 1 [(2,2,1,0,16,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row9 : test 128 2 [(0,14,10,-2,27,1),(2,12,8,-2,29,1),(3,18,8,-8,25,1),(250645,1038,950,162,501289,5)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row10 : test 130 1 [(0,2,1,0,16,1),(20,7,6,0,24,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row11 : test 130 2 [(0,8,4,-2,31,1),(1,12,8,-2,29,1),(13,16,12,-2,37,1),(233547,2344,16,334,467089,11),(253893,2416,214,460,507781,11),(257483,3062,358,1690,514955,13)] = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row12 : test 133 1 [(3,5,5,1,15,1),(19,1,1,1,25,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row13 : test 133 2 [(0,14,12,0,27,1),(1,18,8,-8,25,1),(8,10,4,-4,35,1),(232107,976,802,512,464213,7),(239955,1618,60,1104,479907,11),(242664,1402,1368,216,485325,5),(246770,1564,122,1220,493537,11),(252962,1832,2,832,505921,11),(254703,2346,2116,456,509397,7),(255023,3174,706,1926,510033,13),(255720,1630,156,1188,511437,11),(256626,1516,186,1332,513249,11),(263055,1860,62,864,526107,11)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row14 : test 134 1 [(0,3,2,0,16,1),(8,2,2,1,18,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row15 : test 134 2 [(0,18,8,-8,25,1),(1,12,10,0,29,1),(9,12,8,-2,35,1),(229072,2670,2358,374,458131,7),(232822,970,936,216,465643,5),(250690,2630,0,1764,501371,13),(256405,2132,592,1122,512805,11)] = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row16 : test 137 1 [(1,5,5,1,15,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row17 : test 137 2 [(0,2,2,2,33,1),(1,4,2,0,33,1),(236170,3258,820,224,472329,11),(251416,1070,822,438,502831,7),(259723,2282,2196,600,519437,7),(261559,1074,960,136,523117,5)] = true := by decide +kernel
end Sun.Bits


namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row24 : test 148 1 [(2,10,10,1,10,1),(6,2,2,1,18,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row25 : test 148 2 [(0,8,6,0,33,1),(1,16,8,-6,29,1),(2,16,10,-4,29,1),(3,2,2,2,35,1),(6,10,4,-4,35,1),(220995,2290,752,1124,441983,11),(229809,1510,30,1182,459615,11),(244577,1502,122,1282,489151,11),(250725,1406,94,146,501449,9),(255281,1906,1080,1836,510555,11),(257477,1906,1092,1848,514947,11)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row26 : test 149 1 [(3,3,3,1,17,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row27 : test 149 2 [(0,16,8,-6,29,1),(1,12,10,0,31,1),(250624,1038,950,162,501247,5),(251614,2736,1854,1780,503215,11)] = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row30 : test 157 1 [] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row31 : test 157 2 [(0,4,4,2,35,1),(1,6,2,-2,35,1),(216429,3452,2270,-496,432839,7),(257700,1330,314,442,515399,9),(258723,1076,842,452,517445,7),(263240,1810,1660,536,526475,7)] = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row32 : test 158 1 [(0,6,5,0,16,1),(4,2,2,1,18,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row33 : test 158 2 [(0,6,2,-2,35,1),(1,6,4,0,35,1),(6,12,8,-2,35,1),(16,24,14,-8,39,1),(221620,2568,450,544,443233,11),(254380,2308,996,1350,508753,11),(256096,2946,2736,476,512177,7),(257296,1542,186,1306,514589,11),(259804,1758,122,1026,519605,11)] = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row36 : test 164 1 [(2,2,2,1,18,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row37 : test 164 2 [(0,16,8,-6,31,1),(2,20,14,-4,27,1),(4,24,16,-6,23,1),(5,12,8,-2,35,1),(207265,2720,348,2022,414517,13),(243835,2402,28,288,487665,11),(251055,2072,588,1178,502105,11),(252265,1654,126,1134,504527,11)] = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row42 : test 173 1 [(5,3,1,-1,19,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row43 : test 173 2 [(0,4,2,0,37,1),(1,24,16,-6,23,1),(2,6,2,-2,37,1),(3,12,8,-2,35,1),(10,18,10,-6,37,1)] = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row44 : test 178 1 [(0,5,2,-2,18,1),(12,8,6,-1,20,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row45 : test 178 2 [(0,10,10,2,35,1),(1,12,8,-2,35,1),(2,8,4,-2,37,1),(211047,2868,672,2198,422079,13),(227294,3322,1456,-1180,454573,7),(232317,1930,524,1256,464629,11),(234977,1676,590,1576,469949,11),(242324,2028,1842,500,484641,7),(243252,986,832,532,486503,7),(245960,990,968,228,491919,5),(248771,3362,794,94,497531,11),(256103,2592,824,894,512199,11),(263057,2002,692,1352,526109,11),(264263,1936,1128,1854,528519,11)] = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row50 : test 185 1 [(1,3,1,-1,19,1)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def row51 : test 185 2 [(0,14,14,2,33,1),(2,10,6,-2,37,1),(4,6,2,-2,39,1),(8,16,12,-2,37,1),(221608,2072,358,948,443211,11),(245182,2444,1590,1808,490353,11)] = true := by decide +kernel
end Sun.Bits










namespace Sun.Bits

def evenBits (q : ℕ) : ℕ :=
  rows (fun a ↦ (shiftTable (fun u ↦ 3*u*(u+q)) (a+1)) <<< (2*a*(a+1)+q)) 768

def offset (s t : ℕ) : ℕ :=
  if s==1 then 3*t*t+4*t+2 else 3*t*t+s*t+(s/2)*(s/2)

def paircost (s b : ℕ) : ℕ :=
  if s==1 then 2*b*(b+1) else 2*b*b

def plainBits (s B : ℕ) : ℕ :=
  rows (fun b ↦ (shiftTable (offset s) (b+1)) <<< (paircost s b)) (B+1)

def move (x a b : ℕ) : ℕ := (x >>> (a-b)) <<< (b-a)

def sweep (x : ℕ) (f : ℕ → ℕ) (a l n : ℕ) : ℕ :=
  rows (fun i ↦ move x a (f (l+i))) n

def win (m a l n : ℕ) : ℕ :=
  if m==0 then
    sweep (evenBits 0) (fun v ↦ v*v) a l n |||
    sweep (evenBits 1) (fun v ↦ v*(v+1)) a l n
  else
    let s := m-1
    let B := if s==1 || s==2 then 512 else 768
    sweep (plainBits s B) (fun w ↦ w*w) a l n

def except (m a : ℕ) : ℕ :=
  if m==0 then (periodic 1 4 18 <<< 2) ||| ((bit 80) >>> a)
  else if m==1 then periodic 1 2 19 |||
    ((bit 7 ||| bit 13 ||| bit 23 ||| bit 65 ||| bit 127 ||| bit 157 ||| bit 407) >>> a)
  else rows (fun r ↦ if r==10 then 0 else periodic 1 16 16 <<< r) 16

def winTest (m j l n w : ℕ) : Bool :=
  let a := j*1048576
  Nat.beq ((win m a l n ||| except m a) &&& low w) (low w)

end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r0 : winTest 0 0 0 1024 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r1 : winTest 0 1 0 1449 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r2 : winTest 0 2 0 1774 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r3 : winTest 0 3 439 1609 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r4 : winTest 0 4 1112 1178 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r5 : winTest 0 5 1511 998 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r6 : winTest 0 6 1825 885 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r7 : winTest 0 7 2092 805 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r8 : winTest 0 8 2329 743 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r9 : winTest 0 9 2544 695 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r10 : winTest 0 10 2742 655 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r11 : winTest 0 11 2927 621 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r12 : winTest 0 12 3101 592 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r13 : winTest 0 13 3266 566 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r14 : winTest 0 14 3422 544 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r15 : winTest 0 15 3572 524 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r16 : winTest 0 16 3716 507 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r17 : winTest 0 17 3854 491 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r18 : winTest 0 18 3988 476 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r19 : winTest 0 19 4117 463 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r20 : winTest 0 20 4243 450 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r21 : winTest 0 21 4364 439 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r22 : winTest 0 22 4483 428 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r23 : winTest 0 23 4598 419 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r24 : winTest 0 24 4711 409 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r25 : winTest 0 25 4821 401 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r26 : winTest 0 26 4928 393 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r27 : winTest 0 27 5033 386 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r28 : winTest 0 28 5136 379 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r29 : winTest 0 29 5237 372 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r30 : winTest 0 30 5337 365 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r31 : winTest 0 31 5434 359 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r32 : winTest 0 32 5530 353 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r33 : winTest 0 33 5624 347 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r34 : winTest 0 34 5716 343 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r35 : winTest 0 35 5807 337 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r36 : winTest 0 36 5896 333 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r37 : winTest 0 37 5985 328 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r38 : winTest 0 38 6072 323 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r39 : winTest 0 39 6157 320 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r40 : winTest 0 40 6242 315 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r41 : winTest 0 41 6325 312 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r42 : winTest 0 42 6408 307 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r43 : winTest 0 43 6489 304 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r44 : winTest 0 44 6569 301 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r45 : winTest 0 45 6648 298 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r46 : winTest 0 46 6727 294 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r47 : winTest 0 47 6804 291 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r48 : winTest 0 48 6881 287 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r49 : winTest 0 49 6957 284 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r50 : winTest 0 50 7032 281 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r51 : winTest 0 51 7106 279 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r52 : winTest 0 52 7179 276 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r53 : winTest 0 53 7252 273 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r54 : winTest 0 54 7324 271 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r55 : winTest 0 55 7395 268 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r56 : winTest 0 56 7465 267 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r57 : winTest 0 57 7535 264 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r58 : winTest 0 58 7604 262 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r59 : winTest 0 59 7673 259 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r60 : winTest 0 60 7741 257 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r61 : winTest 0 61 7809 254 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r62 : winTest 0 62 7875 253 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r63 : winTest 0 63 7942 250 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r64 : winTest 0 64 8007 249 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r65 : winTest 0 65 8073 247 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r66 : winTest 0 66 8137 245 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r67 : winTest 0 67 8201 244 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r68 : winTest 0 68 8265 241 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band0r69 : winTest 0 69 8328 197 314923 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r0 : winTest 1 0 0 1024 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r1 : winTest 1 1 0 1449 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r2 : winTest 1 2 0 1774 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r3 : winTest 1 3 414 1634 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r4 : winTest 1 4 1103 1187 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r5 : winTest 1 5 1504 1005 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r6 : winTest 1 6 1819 891 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r7 : winTest 1 7 2087 810 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r8 : winTest 1 8 2325 747 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r9 : winTest 1 9 2540 699 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r10 : winTest 1 10 2739 658 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r11 : winTest 1 11 2924 624 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r12 : winTest 1 12 3098 595 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r13 : winTest 1 13 3262 570 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r14 : winTest 1 14 3419 547 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r15 : winTest 1 15 3569 527 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r16 : winTest 1 16 3713 510 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band1r17 : winTest 1 17 3852 396 215876 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band2r0 : winTest 2 0 0 1024 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band2r1 : winTest 2 1 0 1449 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band2r2 : winTest 2 2 876 586 40140 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band3r0 : winTest 3 0 0 1024 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band3r1 : winTest 3 1 0 1449 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band3r2 : winTest 3 2 876 898 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band3r3 : winTest 3 3 1346 702 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band3r4 : winTest 3 4 1691 599 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band3r5 : winTest 3 5 1977 532 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band3r6 : winTest 3 6 2226 484 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band3r7 : winTest 3 7 2450 447 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band3r8 : winTest 3 8 2655 269 160554 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r0 : winTest 5 0 0 1024 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r1 : winTest 5 1 0 1449 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r2 : winTest 5 2 0 1774 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r3 : winTest 5 3 414 1634 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r4 : winTest 5 4 1103 1187 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r5 : winTest 5 5 1504 1005 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r6 : winTest 5 6 1819 891 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r7 : winTest 5 7 2087 810 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r8 : winTest 5 8 2325 747 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r9 : winTest 5 9 2540 699 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r10 : winTest 5 10 2739 658 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r11 : winTest 5 11 2924 624 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r12 : winTest 5 12 3098 595 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r13 : winTest 5 13 3262 570 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r14 : winTest 5 14 3419 547 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r15 : winTest 5 15 3569 527 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r16 : winTest 5 16 3713 510 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r17 : winTest 5 17 3852 493 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r18 : winTest 5 18 3985 479 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r19 : winTest 5 19 4115 465 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r20 : winTest 5 20 4240 453 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r21 : winTest 5 21 4362 441 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r22 : winTest 5 22 4480 431 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r23 : winTest 5 23 4596 421 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r24 : winTest 5 24 4709 411 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r25 : winTest 5 25 4819 403 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r26 : winTest 5 26 4926 395 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r27 : winTest 5 27 5031 388 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r28 : winTest 5 28 5134 381 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r29 : winTest 5 29 5235 374 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r30 : winTest 5 30 5335 367 1048576 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r31 : winTest 5 31 5432 361 1048576 = true := by decide +kernel
end Sun.Bits

namespace Sun.Bits
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
def band5r32 : winTest 5 32 5528 320 642212 = true := by decide +kernel
end Sun.Bits

/- Sufficient inequalities and exact transformations for the even case. -/

namespace Sun.Geo

structure V where
  a : ℤ
  b : ℤ
  c : ℤ

def F (v : V) : V := ⟨-v.a,v.b,v.c⟩
def U (v : V) : V := ⟨v.b,v.c,v.a⟩
def T (v : V) : V :=
  let m := 2*(v.a+v.b+v.c)
  ⟨m-3*v.a,3*v.b-m,3*v.c-m⟩

def H (l : ℕ) (v : V) : V :=
  match l with
  | 0 => ⟨-4*v.a-3*v.b,3*v.a-4*v.b,5*v.c⟩
  | 1 => ⟨-4*v.a+3*v.b,-3*v.a-4*v.b,5*v.c⟩
  | 2 => ⟨-4*v.a-3*v.c,5*v.b,3*v.a-4*v.c⟩
  | 3 => ⟨-4*v.a+3*v.c,5*v.b,-3*v.a-4*v.c⟩
  | 4 => ⟨5*v.a,-4*v.b-3*v.c,3*v.b-4*v.c⟩
  | _ => ⟨5*v.a,-4*v.b+3*v.c,-3*v.b-4*v.c⟩

def legal (l : ℕ) (w : V) : Bool :=
  let v := H l w
  v.a%5==0 && v.b%5==0 && v.c%5==0

def sureA (v : V) (s r : ℤ) : Bool :=
  let d := v.b-v.c
  let m := v.a+v.b+v.c
  decide (s+2*r ≤ d) && (decide (d+4*r ≤ m) || decide (d+4*r ≤ -m))

def sureB (v : V) (s r : ℤ) : Bool :=
  sureA v s r || sureA (U v) s r || sureA (U (U v)) s r

def sure (v : V) (s r : ℤ) : Bool := sureB v s r || sureB (F v) s r

def row (w v : V) (s r : ℤ) : Bool :=
  sure v s r || [0,1,2,3,4,5].any (fun l ↦ legal l w && sure (H l v) (5*s) (5*r))

def next (f : V → V → ℤ → ℤ → Bool) (w v : V) (s r : ℤ) : Bool :=
  f (T w) (T v) (3*s) (3*r) &&
  f (T (U w)) (T (U v)) (3*s) (3*r) &&
  f (T (U (U w))) (T (U (U v))) (3*s) (3*r)

def row1 (w v : V) (s r : ℤ) : Bool := row w v s r || next row w v s r
def row2 (w v : V) (s r : ℤ) : Bool :=
  row w v s r || next row1 w v s r || next row1 (F w) (F v) s r

def axis (w v : V) : Bool :=
  legal 1 w && legal 2 w && decide (1 < v.a) &&
  decide (7 < 4*v.a-3*v.b) && decide (7 < 4*v.a+3*v.c)

def split (a : ℕ) (v : V) (x y : ℤ) : V :=
  if a=0 then ⟨2*v.a,2*v.b+x,2*v.c+y⟩
  else if a=1 then ⟨2*v.a+x,2*v.b,2*v.c+y⟩
  else ⟨2*v.a+x,2*v.b+y,2*v.c⟩

def box (w : V) (a : ℕ) (d : ℕ) : V → ℤ → Bool :=
  Nat.rec (motive := fun _ ↦ V → ℤ → Bool) (fun _ _ ↦ false)
   (fun _ f v n ↦ decide (v.a < 0) || axis w v ||
     row2 w ⟨6*v.a,6*v.b,6*v.c⟩ n 6 ||
    (f (split a v (-1) (-1)) (2*n) && f (split a v (-1) 1) (2*n) &&
      f (split a v 1 (-1)) (2*n) && f (split a v 1 1) (2*n))) d

def chart (w : V) : Bool :=
  box w 0 6 ⟨1,0,0⟩ 1 &&
  box w 1 6 ⟨0,1,0⟩ 1 && box w 1 6 ⟨0,-1,0⟩ 1 &&
  box w 2 6 ⟨0,0,1⟩ 1 && box w 2 6 ⟨0,0,-1⟩ 1

end Sun.Geo

namespace Sun.Geo
def tags : List V := [⟨0,0,4⟩, ⟨0,4,0⟩, ⟨4,0,0⟩, ⟨4,4,3⟩, ⟨4,4,2⟩, ⟨4,3,4⟩, ⟨4,3,3⟩, ⟨4,3,2⟩, ⟨4,3,1⟩, ⟨4,2,4⟩, ⟨4,2,3⟩, ⟨4,2,2⟩, ⟨4,2,1⟩, ⟨4,1,3⟩, ⟨4,1,2⟩]
def cop (u w : V) (k : ℤ) : Bool :=
  (u.a-k*w.a)%5 == 0 && (u.b-k*w.b)%5 == 0 && (u.c-k*w.c)%5 == 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem cover : ∀ a b c : Fin 5,
    let v : V := ⟨a.val,b.val,c.val⟩
    let p := (v.a^2+v.b^2+v.c^2)%5
    (p=1 ∨ p=4) → tags.any (fun w ↦ [1,2,3,4].any (cop v w))=true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z0 : chart ⟨0,0,4⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z1 : chart ⟨0,4,0⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z2 : chart ⟨4,0,0⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z3 : chart ⟨4,4,3⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z4 : chart ⟨4,4,2⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z5 : chart ⟨4,3,4⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z6 : chart ⟨4,3,3⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z7 : chart ⟨4,3,2⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z8 : chart ⟨4,3,1⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z9 : chart ⟨4,2,4⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z10 : chart ⟨4,2,3⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z11 : chart ⟨4,2,2⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z12 : chart ⟨4,2,1⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z13 : chart ⟨4,1,3⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
def z14 : chart ⟨4,1,2⟩ = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem all_charts : tags.all chart = true := by
  simp only [tags,List.all_cons,List.all_nil,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,Bool.and_true]
end Sun.Geo

/- The odd case. The table stores 10-bit ranks and a rule for commuting the two transformations. -/
namespace Sun.OG
def actTable : Nat := 0xb48b40a83900b1541359b02d59048a0c1289550aa593
def ranks : Nat := 0x10051d48d8e0ed236383b1770947c5dc251f71804195c6118aa669481a0164fcbe7199a05dc601065718462a99a520687199a05c164fcbe6aceb52db10cc33429c439ced384ddc2536371ab3ad4b6c4330cced384dd429c439f094d8dcc245d47ca16401166dc52fd2d4b4256b9ae52a135f8317b81539d075d901011b52421351cfd841774655b51d213d11228f0937c771a1d3281ad3681f841c70260f71d1b48cc748c50718506b709193097484b323096d221c2450c24c7357091751f66dc52fca1640116b9ae5292d4b425841774655b51d213d11228c6874ca0c24df1de135f8317b81539d075d90184d473f4046d4906b709193097484b88709140c8c25b4c24c7355ad3681f841c70252331d2383dc746c5071850639230ed1e478133e8fa09590284117159b2fd27039123d5472a9636b1154a5af3452a1cca4c2577239d70a941118b4839d7165216fa251b2121e1008399a141cf6d0c74687c3951a5c0afc243348a0e7481d3bc4b141b569809425091e18e48c3b3e8fa0951e478137159b2fd9028411c2577239d70a941118b4839be8946c75c5948527039123d5472a9636b1154a873291296bcd1c243348a0e7481d6d5a6024ef12c50425091e2121e1008399a1411a1f0e573db431d1a5c0af0cdb10cd9a8385074a0e075c78400974b0912da71284a2a30962c2d0b42d24dfac250340c6d2f0256348a7920e2861604580830d839cf949c227e0b202c0b02db87bc800e0382f45715cf36949324d0340d005355f06b098584a6cdb3400eb6ad4b1e21240033c2522369ad07f096b4644d5287ad753898b6786d7f5675cb093c0193fde82291dc243e49dd03d92dc24114b5573f92d56d5b019f8088b25d8b20887c56c806493e271a6699a524da524d19671a557da81dc91555a54db0937170468af425091e1c61405031f09355051b5eb6cdb343848121eb0655f7e5f924c076d8115295b82a0e2821351d8dc2555c25f77e93e6489c15c573cf090352c15c5752c842108455491695b36cd004ad6824cc2650772d0b4c25c4428e76d1cf31da66d40971e0f46f0988450c252c069721c105c26147c4e2c24e27fa1330861184614c42560d780f8d8474012295bc27092c976089ef6e0807ddf70e0577192c037094b1a857c7785b091286d1b4773f8fe01d9430877384ed3747c468e512cef140c748d23c24c86d02d4513724d1439db4068a859c6d8384a129ae5dc3e3614a044112f0272f0f9184f95540183d5b1f0800e0382f5c615d2c1f07c5e05715d4b671196955f5341a601800b46d1b4775a12b24c336c43374a0e0759a8385074b0912dc7840092f0256348a7920e28616044e73e5276020c361a71284a2a30962c2d0b42d40d031b4937eb096949324d0340d00c26161294d57c1a6cdb3400227e0b202c0b02c380e0bd6e1ef2005715cf33adab52c33c25221e212403096b464369ad07de82291dc243e49dd03d92d55cfe4b7090452d4d5287ad753898b6786d7f4f0064ff59d72c25a6699a524da524d5f6a0774659c69491555a556d5b019f8088b21f15b201762c8226493e27136c24dc425091e170468af31f09355c6140506d8115295b82a0e2821351f097ddfa63709555051b5eb6cdb343848121eb7e49301c1957df955491695b36cd00309941dd2b5a0932d0b4c253e6489c15c573cc5715d4bc240d4b08421084384ed3744b3bc501f11a39709321b431d2348d770f8d852811044bc09cbc5540183cf9184f90b5144dc93450e76d01a2a04a129ae59c6d8399c465a557d4d0686d1b477601800b5684ac9356c7c200380e0bd1f07c5e1c615d2c15c5752dc4428e7699b5025b473cc7c2621141c783d1b1846118531095835e03e3615bc27094740122b094b01a5c87041709851f17fa13308e2c24e26a15f1de16c244a3f8fe01c6d1b477650c21dcb25d8227bdb8200577192c7ddf70e00dc252c119c62a9473d4aa0a9d7504157b8e751d5b484336e52d2689a4c0af7ea017b8ec89450c2709619d07db09c27092c8b27b0573cc57201b7444e25d58bc24a862c705c9054509339db36cd0e0fb0949de422a0e0454a044254c5838295b83804718650392744977c248e5fa130c577841194791e075b90cd2d4d9366a1553ad8531da66a181605db741867d8cb341ec7cd867e854769fc4a1357ac4a69c4a4b309069140b5371b5057ac8a7a11d094bc6343e5dcd818461184116d94a4fc162f9af4a4d1895be1b1b50109074c68280eb555853b1ee894ec651f93b0ec73cec6b9fa768547f1b7201115a99f7c9db160f367d9fc257259f097e893c2709388e21b5678395f065f93f9574b4f939d270055583f0956f097df097e99a718171cd2a2905975d2151e133f4dfc2477698c76a309143097ad285c9ae3b1fa1e078425867cdfa3cc5715d3e6d9f20e0387e85876cf3064f03fd0340c6d84dfe3084a129ae24df901c11c252d83180360613e4f90051d22b09635555219a1a1ac58d152d0468397641d01448f428d364d9a87e8af805f07c0ef650ec7e5287ad72340cb7b0b22c9ec6d9b67c9b64f9f267d6a7c86d679fd0b42d0b614c25f1069b42a048121eb3d9d04b6162841109cbc2f03e5e0d884ca051c46718aa0a9d7505473d4aa51d5b484157b8e7619d07db09c27092c8b27b0806dd1115cf315c336e52d2689a4c0af7ea0114309c25ee3b2250fb0949de422a0e0953160c11528118295b838e25d58bc24a862d1424ce71c172415b36cd0e011c619577c248e0392744977841195fa130c581605db741867d8cb341ec151da7f1f3619fa4791e075b90cd2d4d9366a0c7699a8554eb6148a7a11d094bc63461184610f977360116d94a4a1357ac4a69c4a4502d4dd2cc241a1b5057ad9a71817165d7484734a8a437f091dd4784cfd619f37e8f315c574f9b67c85876cf30e0387e9a631da8c2450c25eb4a1721e078425ae3b1fa047094b60c600d80051d228613e4f9c258d554193c0ff40d031b44a129ae84dfe308937e4074fc162fa256f86c6bd29345d31a0a06d404241da151fc6dc804456a67df267d9fc25db160f33ad55614ec7ba253b1947e4ec6b9fa3b0ec73cfe55d2d3e4e749f0956f090055583df7c25fa5c967c25fa24f091b56783b09388e257c197e548668682d046839ac58d15448f428d7641d01340cb7b0b22c9ec6d9b67c99f5a9f26d93e7c9364d9a87e8af805f07c0ef4a1eb5c9943b1f93d9d04b616284110f978360272f0bc84ca051c6d679fd0b42d0b41a6d0a8853097c448121eb5d1d22397f1f47d1570915435838354780b46086219422d9c92d8397b542519a603c5b3d85b6ac488355f66d5f0b42d7b893538906019b1b5054ccd289985349b95981d7b5bd348c5040d266428488e1554d9287094894259c3a48600240b2c25754b4802012d4e0ef32cb17a89a0289a219af2c0235a0b6c25713412327c9f175b4629d1121fc853092a1760acc27514e7b5f71a86a4254c351ed4adf5c25667e84c133096b0c5314f06342810d55684a37ed5383def6be127fc030857451c8b1f50d22cef3bc8b7a43722c0a638862191108f0983c396ddf482d4581c5b588f685dd15215f280a86902b3212601d1240d031ab094cc7243958c25f8c2623398e67dcc5551cf6a18d50c43554dfc24a354e06c2556849d300c215d1744358161855604ef6e1a769c9c02d367311785023c27090e5ff63def5199a16dda565c17b0e27e5f1801ab1e5a46d4054990340d031c90541497618082b5ed890eb54a18314c57f1a82f829c24dbc25ec4a5537b1297e6124a5b45a1d73f99c435fb7c9db3cdea76ccb4d80b02c866be0d5f5d08497374182c2709c246969cf66dd9c7c5b76dca867079691911d96a6d46a638754ccf0685a0c24ad4c613769a0881ac64dfc2f9992f8df554df61df47e5877d0f9485f42407d779f10dde579421795f139c9a38cef155d560d838899264f097bd177e5dc64cd003c9f27ce2c24e2568a3064c2254c8499fb499d27b9037ec4c811f7425097fb09c24c5461cf7e94b59a0c125ac69d55701ed0a19b231d28681554c4f3d1274003583daa7c174085fb7f5aa3ccf13ccb660dadc24586b5a8559ad6b4d00e4fe03cfe744e2389f82d15f4fc95321f23e9b67d4fa40d271314e7cd09539f94ad4e7f11853a0e52d4e10cdf37d4018d855ac284c47f3e8907bcfa13c1e59d0d6e0cb7a8b2401ecc2709c243115606c257d84204c270983512744d00e4d027c9f3f8e24fdd1488a82a1a4254c84993f760d94fda7130e6811ef1d6087e8ec4ae181c5cf4a01b821b55fd7f550f93e58d2f16223309648a3c244f0c70918309755915d20d7b709871e0320551542308d8356e0e58086709ad3619cc249f27c0f300483895f56c193082b3092624d26c252d1b5ee13a04c2709835f625def6cc2f7bdf252c1dc24416399f3f58181cbe66404012240495313cf41f47d3249e4e0af085a54c40b27055154552d823c25da16e0038c407d5d90e60c3f89f03dba53448064a857c87254886e94d49b09259a78644e695b83507242cd43ef0939e0ec24adc25ed254db694983f5990a59b2289884064260153bd82674af8957402a104d9f0843095d9a94ddf46e9f1225ef45df35189f6d05b3d8b469583871903895f0655c0ac2b7640501f09c270980c9a2dc9ac251e625cf314301c83c6a1f6478e628c1554f09c242784c8a5fa0c36cdb199673f5fa3cc555d174085eb02c9c38f091f5ab76835341bac24862188603dfd639b416c5b08cb62da211211f85824065ac0b51f24005242115f91f61008c24ad2a45e4b82f461050f0b06204e4dc12048120a0280a2130112c6704136c633f4f93bcef155f75d1f8271f7c250d7e50d0d4cb32e0c360d8638dc225f327d466d05b16cb45759a854486db0966ca86b05164805345ae3443a40d8425d305801b7455b314c51c83c83610c24eb055a551d992f8be84da569606511a5280662a5ee154556e82159c9a0280a7b0806f2250d4cb341a5671172188651a0e518f63d9a508def2d9ac489ee6b1550642b0ada469d5569c6a1a9da6109774d1f06d66600c50c0720f20d50189c2541055530a0bc0a1a5401ff695230b0f948f09154ef674b2848b24d9f521d8488184683094dc392dc39219f52189f7c3096d15c174b45f4b65c981c24192a3094b02b6918617d2b40d031a9842ddd94dc1b7459d7e82f7ac3c771fb399dc170a1171eb634be241b47b8df4c58f7ad677b9200313702d362edd31f47d7b0f34e5ef5d13216dd216c0f27c9f08c2308c867e9170e5fb34309389682a0982a0fa2482d7e005499031a903290b90bc4e2e4fb1d4b93641b2e4fb0209725c6359c637bc905419a10c43048a12859965d5063c0c2e00bc25851f47d1f59482977087090845d3d85d03c0f4b17d5d53a7b97545c690b0fe820487be06699f13082b309f801df17b06a59db60c04d810ff399ec2e875c24ec2b4971940818c63894046148a331a17bc1554d532f17c4cd67030354d900269b91f442c250039d672bc2116c5b16c0f03c0f294b608ca5218fa0e4b80e5f44ec48814a3569a40ac2b6509349a0540c6a643096444c0c5b71cb091c9934e592020082441c4c95400c8a610df4c97b05532c24bc4c98d32c0c0d40b4da241f4f23d053689d5084212bc5b3d90a27d2351983558237b91753c39660d88304838b090655f0ac92691ef5320d1b5bf1b4c529c303804e55ce01c8d938131c24084c184070633f49046090104416201254d530a0295443703137269a74da071f4f41903c75421085f016c5b16cbd38c0fc24e359df138d170e439342120c4e28401957da4249d924c937ec6a1a903639380c2043ad5b774ba3657e4e8ad749304c0666f9ee8855161f096860c05533285990a42902a0f3fb09c24ef32e127a8af841f2435ef4340f27d0e74f097bc5b3db0908d837d089325487d9dd63df6774bf3085f0addb499f0645a87b41b061662ddb36404e790eb2dd226d8721c905235d15d5a654ca33f5d159d486b4b37b1a72cdeb83cb0432117c709c25eac2709c25b77bf09703097cf096a1a86ec817ad8360d83218865b4e2120e243a1bc25a417c2b769fe7f1f184f092b4ff890c573da93990a7b530021f5759ed6ac0383cee6998054c6359deb7b1e8429eb670df7adfe43855840ef32e107a974840af1f60952d4651946361a85d4f6741767ac23501a571917830485d4192a0197b45f288d13c19a815fa2fc1d2b5660c3090c1b77adf0c25f0641ef7b4722291d47553284fa16463c25995f9e6638414b89a7b80b75dee639d77b9d85d1ee8910d7b90d03de56d4390e4d0174f62a4b608c94218864b5fb795c3439e5669a40acc224d2b7edeb6a20f06c1b868c75a030c244c75309787091d5ed8348ac243167980284f47c9f1c258d6360c69d3126a0f7adec84deb7c21cc25f2849eb751ef76522519467d582341d016def60ddc5a886719178320cc250e83b094dc5f041ab839c5c26116e4bf3fd66611b36a84e792107e8977f1ef5dd271f8043ed4160153835f966db82f97536cdb4c5747488e157091557f1f47d4780b460358383521886508397b5422d9c92d85b3d85b519a603dab1220d57d9b57c2d0b5ee6019b1b4935389066428488e1554d9509670e8a1c252248600241054ccd289985349ed6f4d26e566074c5040d20857451c8b3bcef22c7d4348b0298e22de90dc86219110e5b77d023c260f16d623da0b5160785dd15215f280a86902b3210340c6a49807449a86354310d5537e06c2556c24a354e1274c03c25331c90e56309398e67ddf8c26233155473cb2c25754b5383bd2d200802680a268cb2c5ea219af2c3095c4d008d682d85d6d18a48c9f27dd1121fc853092a1760acc27dc6a1a9d4539ed3c18d0a043555a183def6bca37ed53849ff00d09530d47b52b7d44c13309c25667e9ac314c55a1d73f9f276cf36710d7ed3602c0b7a9db32c866be0d5cdd06097d742121a5a73db09c27096dd9c7c5b76dca867079691b51a98e644765a8be664be37d5537d877d0f961df47e5217d0901d5333c1a168309769a0880ad4c6136b1937f0215d174155813bd0d605862700b4d9b869da773117850397fd8f08f09c245b769597bd46669c17b0e27e5f1801ab1e5a440d0340db5015266a0be0a70936f097b1297e5ec4a553849296d0724150525d86020eb54a182b5ed890c5315fc3bd826740a841362be255d1766a5377c210c25f46e9f17cd4627c897bd172d1a560db416cf6871903895f0655c0ac2b76709c260301407c24a305553c270909e0c36cdb84c8a5f86659cfd268b726b09479891c83c6a1cf314307d91e399fa3cc557ac0b271745d0216adda0d4e3c247d341bac240f7f58e21886218232d8b66d05b16e211211f85824065ac0b51f8457e47c900149004812048280a0286704136e130112c18cfd3e584023092b4a9179050f0b04b82f46188139373bcef1549c7df097dd747e03532ccb435f94360c360d87cc9f5198e370892d15d669b416c5b854486db0966ca86b051648d10e903014d16b81569547664be2fa06511a584da5694a0198a9610974c16006dd11c83c8355b314c5843093ac553bd9d4d9f521cb2848b2683094dd84881840e4b70e49f7c309219f5218b45f4b66d15c1757260709064a8c252c0ada440d031a98617d2b170a1171eb634be37d3163c906d1ee7ad677b9842ddd94dc1b745eb0f1dc675fa0bdfb399dc7b8551549a0280a6e82159e250d4cb7b0806f0d06959c51a0e519172188608def2d8f63d9a56b1227b9ac554190ac2b6906a1a9da69d5569d41055530a0bc0a1a548c2c695007fcf948f096109774d1f06d661c83c835803143050189c247d779f1085e57c437795e53bc55754e7268e360d83889ef45df964993c240f27c9f77193340e2c24e2568a3064c2254c8749ee40d267ed26830496b1a7555c0231d2869ed0a19b0555313dfb132047dd09424c5461cf7fb09c25fa52d663d127401f05d0210d60f6a8f33c4f37edfd6a8b660dad6a1566b709161ad3f80f3f9ad34039744e2389f82d15f4fc95321f53e9037c8fa6d84337cdf500636147f3e8905ac284c5ef3e84f49c4c539f34254e7f118539f94ad4e8394b5381e59d0d2c9007b1b832dea0c45581b09c2709c257d8420d449d181309c249f27cfe34039340e24fdd1488a82a1a4254c83653f69d264fdd86d57f5fd543e4f9233096498d2f16228f0913c4c39a047bc75822181c5cf7e8ec4ad2806e083d07d1f4af085a53249e4e055154554c40b270b608f0938c407d5da16e003f89f03dd90e60c6e94d120192a15f21c9522309259a76e94d499ed254db694983f48a262106642966c64260158644e695b835072c24e78390b350fbc24adc2431c24605d20d7b709755913205515709871e008c2360c86709ad56e0e5809f27c0f3619cc24c0120e257d5b064c20acc2c252d1b52624d26c24416399f3f58101004892072f9990495313dee13a04c2709835b30bdef7d8977bdf252c1d02a0f3f8cb849eac27093bd0d7bd0d2be107c80f27d0e16cf6c25d3c25ef224c95202360df47d9dd63df6774bf3085f0ad916a1ed76d267c08d745756995328d486b4b33f5d159dec69cb306c18598b76cd902dd226d84e790eb1c872415eb83cb0c27097a90c845f16ddefc2709c2709703097cdbb205ebc25a86a0862196d60d8360ce2120e243a1bc25a417c2b7c613c25da7f9fc00e0f3b9a6601537b1e84286359deb7ad9c37cad3fe24315cf6a530021f53990a7b5d67b5ab269ee02dd77b9d875dee6390d7b90d5d1ee8900f795b5174f62a4390e4d0218864b4b608c947ede570d0e7959a6902b309eb6a20f24d2b7ec8ac243167980287096358d3d1f27c60c69d3106c1b868c75a030c25e1c2709131d41d5ed835eb7f90e32e107a855840ef1f60952d74840af51946518f674176361a85d5a5719177ac235020c12175064a8065ed17ca2815fa2fcd13c19a2291d47553284fa6657e7985918f09638414b81d2b5660c3090c3097c1906ddeb7c1ef7b47226a0f7adf0873097b2137add47bdd97ca127ad22519467405b7bdf5608d0219c645d837716a8320cc250e83b094dc5f04309845b96ae0e7147e010fb5058054db82f975835f966cdb36d312fcff599846cdaa7e8977f04e792107bd7749d200313774c7d1f40b4d8bb7bd744c9ec3cd3916dd216c2308c2303c9f27c397ecd0219fa45f09389682a0982a0fa2482d40c6a40df80152618d6718def24150048a12859a10c4366597540a42e42f138b93ec1b2e4fb1d4b93640825c9763c0c2e07d1f47d02f0961421c24216520a5dc5d3d85d5f5754e80f03d2c1a42c3f9ee5d517820487be06699f13082b309ec1a9677e0077c46318e25011852281554d53331a17bcbc5f1336d830136043fce6c24ec2b5ec2e87525c65020cb030351f4f23d00b4da24084212bc53689d516cf6429835582327d2351839660d87b91753e0c120e2c241957c2b249a41b5bf1b5ef5320d070633f490460900495354c41105880a029544c529c303804e55ce04c70938072364084c18459c0c0d5b91f4424d900269672bc21c250039c5b16c5b294b608c0f03c0f0e4b80e4a5218fa7d13b1220528d5a6902b0ae0540c6a650934981c4c95400c8a610154cb0937d325ecbc4c98d643096444c0c5b764d3964872c247202008244370313781c7d3d09a69d36084217c0640f1d516c5b16f0938d672f4e303c390e4d07c4e345e120c4e28401957da4249d91a86a40c9324dfb199be7ba215458705533287096860c664290a58e4e030810eb56d7e4e8ad774ba365d24c130c25a81a15a6a8a32202a26d2cc254c6d13f5317d84c23639f40fdd121051341ff14584c240d5d95f06996880dec260d4690a3981e6ccc50bc7b1ed070d4de2f4c8489ab0289a6d70935cc971c4136cbcc24bc52812049a03e46147577251f4484907dcbe2cce21189b1a86a1a9f1568b36b8d00e5117d0844f90b035b96b8582d9f93d0c23142f01dfa4adf853c1a5c50f079f4c244c5580a0285014c507147b1ec1f07c1f0d4355e7091854c0f83e5313f2f02721591004115289469da637d216a52d28c17258c2691a449da65014627c0dc25d20e4f342c5e5f61708911844ff2820501ce6c244c85dd01c02f6cc1e7c1fe1d8bf5fc535c14c6999b0d5a61ed0d435360289a6d0bcc252f52b0955403474d86d03e6d1802515a46da75d446290fd1a09b4b171c259d2fa0f3da0d65146519226a02208993c25f56120cc2709c24e66d60d06a24849195c60f01f09879f0559132bc7b1ed096d40a838351b9b63a05152df86d1f86a1b43e4db36dd47bdb40458d56c27c24be4b1e43f4fd6ac9b26d2c28c19c244812181855cb5f4b6704d042c385180d83542854245e4701c0c5c254c5e44a1d15f6301a5e497c24c9189075e0094d97007e0e2fc537587b18a0e6430983d4788401185f91860882027c258f0f90d1ec7b0842107cfb31c357f4e814ded0280a11846119260140505ca305d643f4682802a0a8ac16058089072c9b749c384a1270348449c843e59a1842709c277119a4f11d00c0364411045b61b9a57f52b01daa62070579310b51b4404a6b02014c0a0280a8391c46e110d435491241eddb3a02a40c6a1f1fc3a4057b846118173a417649182940d27c0d5f49929484c24843cc58295310f87c04812049ad09c272885e1853a004018880701d051c0706a84c33b090681a325b30bdac07c1fc245314e221ec7b8380a268c76d0cd24189014c20ada47f046119b64cc171a4fd3f5180349c161566d0844450a340da2cc225582228709284611845e2299a4b1383012c6bcdb4b1fc69c4c7ed560bdaa1a41b1c1a61c1573f85a64c9a2695e32ca464c5314d93c247b64c1f07db63f46856819065992f82a2e1262cca0120484451121038340383ccd3160732ac23135160353100c03104410f98f18c634e01204b0930027351136cd192a01a464080211938ce646555169ac0d4354345f1ecc60280a5c01f07cef14c53714a305dc55b13b714fd1a1996642a014050157d08822210bf193090340d71cab160380e06448827634024740204812c25241058f17861c25053fd056c047129aa5b8c525f094acec2b41a640d050209210845d80d275e32a822640f616309c2709769f5069b3501b325da625d9bc25b61e51a36d4a5294a7f18d5351d4748a5c5717bd48164f40a86471cdf119ed014057597f05d5a7d8533bd882b9ea5c4ae5d1d01edd04a49a029904b9abc254627f0908ccc860380e1e144486828f7020d13dcd163ce64fd223dd41414f71c06147c6164dfa2f1de36d4b7e600285ef4755749898241491219b5d4683f4190655a570be2fa131ee0184c536a93732deac252f269a707d707e12e6af090e2005d4581620d2117f7842308d220bca01c0701c1f7021eb56c4a1295f2b5dd74012529ad3e5931e50a1e7097eda67b1716342a0a961c2405c254805e1412048758f41a309c2709c26107eb09437097f1fdc25fe3bc533bd762fd9c5d8b2671760e4395d858125762754d51c6557d80131ec1705c3dd570bdb321c077651d078033603e0f9b81854d6e02709d562458605c984a0fd191c7c2405c242a0a9a437f0983d2d1a6011ec691ef091a70907c69c259a0d4355e12e559f87fcf36b0a5211760340d78540535f0639a576d8e01dfb539f03f870680c2639a05fd844188a74118c270952992897095c4db36dae1194750064531990a82a40c6a61db724069c25b569e117e8af6700a4d9f43bc5069cc343709611535f84150461185ac8091d6a58d2f14d7c192c25cf2c03514cf7849ec2bd704347b7b8be6382a015265d95a4fca31a20f5714e6770974ca06d17e0bdb274c4ac2497281d67641a84709526156dd113f9866685880d017e038c27097b21069d4a28541694272f1fc105a95f91d00cef67053029363dc1f5a1701ed0d7c835799ea10a1924048c25ecc261378b096652028ca35a42f275a64c8084ecad068a820c4a698f41c12483709c270963a02675415f484445f1194fe6d20f09cbc7814c505a53300138c8152a0c5314d7f97084dbc7b0535d90dc25eac25ea705f4839f36984656b097b3097d02a485842414e6a20e6d8976d30939b09c24d3849d0321d07642f841692d8b685ced809a7211d0770d04dc653b6075a09d6188a2291d7b8a1421ed3d0b03e4f9185ea0d5da3ddd3745764f6198357614caf5d1da809543f709288be809547c55a5515c01521890ad068ad1c070414c825e117b02f6a9c712851640d064db45f57d5509f51858c24f3194844451d229a7750272f0db0f9b57e4f9185da28411745f33dcafc252732ccb3b1d37c12714dfa42c17568171a93949d214cd21c2520118b84fd27130fc6a166531a8c242f6a0703fda8364076a1a5211ba4b0586b9a5411880353e75c222c97d131fec252b4ac975989b1bdb3308c2415051bdb53e461045ee7c92451cbc7d5182283e7c1bb6d4af3650d7cd0d6d5f6c24ef594c66d5f36dc9c8380d51c5819d114cc84089142d947409a68355a05d9b4859b3f4fd66e0d5782a119561192bc24076b57e275f5130407e4701c1f56a09d6aa263e94736f0949061185ef09d8d639d06d1a17519e2bf096798456d844d89a3216b7cd9e894386f53e0340d748221a5ae16128668812057112171640d2c24177e18e7d99a6d542499212b4fe06ce61304a8487214a143dd2b0bcc20bf09c257e185a93e4034748a36cdb36e0d5291e615b5261ea31dea3bdb514d5c2bcc84d9b57b458489d966c22089a60e30921084211463fa121a06a1a0df37c46669a4692146698e508175690e0bcc55d4702a52b023095c4aa601872a834c24c336cc3475a9490a1285a518d37520bc09dec7680a14dfb76dfc7ec3d73d180ccd17b41f5e08fc24380e0676158a8440d44cf05f57d84a0f0158e66d8e589ecc260e4fd5a6d42a0a82a3dd05416170681a8489b332205fce680497479b500d1dc258d7f92451c417c41254f09c270961582c25364db09418af4892f4647b14c533bdaa551d92106419d48489466ac3842858161ef0a9606399b5681770d2668709669b5508681a3096a0682202a26d5a6a8a36d13f5312cc254c5f61308dd121051639f40fd84c240d341ff1447b1ed070d4de2f4c8489abc24d73240a269b55d95f06996880dec260d469b33142f428e6079c7104db2f3092f1a03e461528120491d5dc9469da637ca305c96485a94b52769940309a46914627c0d3cd0b17b0974839446113fd7d85c222fd7f14d70531a666c35699360289a1ed0d434a08140739b0913217740707c1fe1d82f6cc1e6d0bcc252f52b09361b40f95500d1d6d180251f4484903884626df72f8b37c55a2cc6a1a86a6b8d00e53e42c0d445f4210b67e4f46e5ae161560280a14053141c51ec7b0d4355e41f07c1f308c50bc077e92b7e14f069f4c244c5c50f07b091854c0f83e53085644014fcbc09c1152894c24be4b1ab26c9b790fd3f709120484b0a306581855cb3410b0e17d2d9c150a15091460360d3246241d78025365c01f8387b18a0e2fc53759791c0703170953179128745e497c255f6301a6430983d47884018220809c617e461c258f0f95a46da73f46826d75118a4674be83d2c5c7093da0d651a80882251946489848330964f097d55644caf1ec7b425b502a0e3a05152c351b9b6c2709399b58341a8921246709879f05c60f01df86d1f86a1b43e5ef6d01136cdb7518d56c27640d0501760349d82484211903d85878caa08b09c27096cd406cdda7d41a66f096d89769897520593d02a191c737c467b57f05d5a0140575879468db5294a529fc6354d5c5717bd1d4748a7d8533bd882b9ea7407b741712b9744a49a029904b9abc2423333095189f7851121a180e038828f70218f3993f344f7345053dc70488f750526260905244866d751a0fd570be2f8190655a1851f185937e8bc778db52def475577e600286131ee0184c536ab094bc9a4dccb7a9a707d707e12e6ad7516058c2438801e108c23834845fd220bca07dc087ac701c07057cad7755b1284a0a82a587090170952017850f41a30912048759d00494a6b4f964c79428797b171637097eda6c2709c26107eb097f7097f90dc25fc3bc533bd784b9566b0a5211f87fcf378540535760340d7c18e695fb539f076d8e01cc2639a03f870681ae1194750064531990a82a6dc901a5031a9875fd844188a74118c27095297136cdb64a25c27096d5a7845fa2bdf43bc506700a4d9a730d0d5d8bf671760e4395d8b2671762754d5d858125471955f1705c3dd80131ec21c07765570bdb305c984a0fd191c7c2405c24dfc260f0a82a6911d078033603e0f9b81854d55891619b809c274b4698047b1a47b07c69c27091a709668350d50d1ec7b3ecc70d4210841f7b40a029fd3a053118461181728c1749805014a00a82a590fd1a0f96686109c2709dc46693c644110451d00c032b0581602241cb26dd270e08449c844a127035b61b9a57f52b01d5e4c42d6a9881c11b4404a6b02014e0e4711b0280a029244907b844350d5db3a02a7f0e9015031a87c05ce905dee118464c43e1f012048126b42709d3a004012885e18592460a50349f0357d264a53cc5829484c24848880701d051c070c241a069aa130ce325b30bdac07c1f8887b1ef0914c5331db43360e0289a24189015fc118463082b690693f4fd6d93305ca1c24a1184611788a6692c6bcdb4b1383012c4600d27058559b4211114282255822340da2cdfc69c4c7ed560bc70698706a86906d573f85a6b0350d4c60280a4345f1ecef14c535c01f07dc528c17714fd1a1c55b13b01405015996642a48827634024740204812c245e187094904163d7d08822210bf193090340d0e038191c72ac58414ff415b011c4a25f094adaa5b8c53b0ad069932689a64c5314d5e32ca464c1f07d93c247b6d8fd1a1992f82a56819064a0120482e1262cd3100c03104410f98f18c63c24c009d38048124451121038340383ccd31604d4580d1ccab08cd444db3464a80691938ce646408021195545a131fec256626c6f4ad2b25d054146f6ccc2309b53e461491472f0117b9f20f9f06edf54608a2720e03547160674453321147409a6089142d9b52bcd9435f3435b57db096d5f36dcef594c68355a05d9b4859b8355e0a8fd3f59b119561192bc24077d44c101ad5f89d7d5a8275f91c0706aa263e9241846151cdbc258e741b47bc27636250e1bd4f80d035d20886966881205ae16128685d4678afc259e6115b6116b7cd9e4d89a3217112171640d2c25f6669b505df863942499214382f3152b023095d4702a5872a8345c4aa6030930cdb490a1284c3475a9520bc09da518d375e08fc24380e0676158a8457d5f612035133c1ec7680a14dfb76dfc7ec3d345ed07dcf4603383c056399b639624fd5a6d5ecc260e0a82a0a8ad3f81b84872148e61304a0bcc20be143dd2bc27095f8034748a185a93e60d5291e36cdb36c58489d966c22089a60e309518fe8488421084615b5261ea31dea3bdb514d366d5ed570af320681a86837cdf11a146698e669a46914205d5a3dd054161226ccc85c1a06a0125d1e8817f399b500d1d4914710709635fec2709c25f1049536a95476484190675212251858161ef6ac384298560b094d936c25062bd2214c533bd2f4647b0a9606399b56817c259a6d5c3499a1508681a30961153184616b17e10541634bc53602475a97c192c24533de1273cb00d50d1edee7b0af5c1d3281b45f82f6c9d312b097641a84497281d62f98e0a805499765693f28d4e677091a20f57309526156dd113fa03405f86199a16038c27097b21069da509cbc528a15057e474037f0416a4ef6705307d685c00a4d8f70d5e67a87b435f20bc9d699320213b2b41a2a0f41c12420c4a6984286490123097b30984de228ca35a7096652083709c270963a02211117c59d5057d194fe6d168275867b8a14208a2291d3e4f9185ed3d0b07a835769764f6193ddd3744af5d1da8357614cad068ad1c070414c825e1171c4a145ec0bdaa809543f709288be809547c405486245695457190341936d17d5f458c24f35509f518652111183c272f1a5330017814c5060c5314d38c81529fe5c2135d90dc25bc7b053705f4839eac25ea6d8976d30939b09c24d3849d90be10740c8741f36984656b097b3097d02a539a883921610905a4b62da173b602770d04dda7211d0194ed81d1d229a736c3e6d5d409cbc768a1045f93e461745f33dccb32cec2bf0949c537e90b74df049c4c3f1a85994c6a3090bda8364076a0703fda805d5a05c6a4e52748533484b84fd27c2520119a5211ba4b0586b80d4f9d769504620222c97d84d7d08dff34051c2584035f46383f211d1145a8c2468c252c5313f6d14c6a95a28c2a2209bc24bc2f04171cdb5dd1d25012528123e5a018620658de57d76068e64281e315b30be0dc251a378352f47b1ed072680a6d4d7c24c9488c86ae0d3d994c25937d60c6130951946488226a02246d5a69d714b3092f99d83c465d4a41a0fd26db46a0f96d1f87e15b6342736cdb751b47bc11835b506b09c24e683d7101e1ec25f084a244647b1ed0944d562bc6e0d5b6144e852c0a6d60e8558172c0d51a0d85542090b65f5c142cd00e0bec252c28d2c06448c24483f5e43f49b6ac9b88547007096420f63f090f9f9184618220809f093154c1c1791c18c57c1a25d79c244a5e474025784d8623250714cbf758621ee0e07d70838d06b8396b9b9161f92d8f47d1112110b4f80d485f42406a1a86a569f12ccbe7dcb3118e226c3e0f94c187095314a044942f13f09d91214017e8074acc53082f43d7107b097d04c53df80685314050029560281f07c1f0d4355e47b7147b27d46036175f422845113fdd2c243942cf3179a669cdf690c2691a649d406a5214b41728c965292fc24bc6d309601b4250035551d6d0d80fb093984c814a001db30bc1e7f9f01d9d085c70531706997f2fc534347b4340a4d89a0d59b6999c3bc534347b7c9e60d5ea4d80a3dd6807d70841ec69c417f1a94757e00ca15294109da52f18ec2602c260dc24fe195b45059d5f511211f1c24487b2191089066709480a328d6984f09788084c93b2742f6984a20da61c0f44901a2b4a8649f0c24af7b1701ed0d7b8b073c353dc5384984c2553476026a4bc6354d1057e50461185ac445b73f949c2615c2438c259a61858406037e12601576638be0aa0f1a15c6754ec253f568a30bd7e6c8a074db4280977581a76611129d3c25f3744f77c1d349dfa14d0bc24af49ccb32cec2291d69cf97e461285da04427750bc0f8db6d4584b1ae211a56e8b20897d411a56213e035d74e46a49d5a05c17483091193f2e1274cd214854c599a83f04c6a0ff1c1a801cd96a02fc25a85c1fe84f097a9ea7d1c1839ec6f05343576c242783cbc204e35294c8314d531e0504cc694013b617808b65a4b63b46581c8469dd0341dc4df09569ec699f311984484906a14e839f4c242a39b09c24976d9b4321d07402f7661034f09848357a9da5da0d14d742bdda74cf77453d5da1927568618f47b4b03e4f91848a2291d285ee4217d6d17d3419064c841951127d5451b09160f328b092f954808fd5515a5712101624552027c4701c105068ad2b42f7b1aa129c71449732211899aa3e8277bd8d7418e6d0db51f0918524187094ac071c1f91c1a87d49d5f9ad2744c7d44034990c24485c57149942485f805d8e669f66d7092bd9e751a16789a4d8c87cd6b6795b611840353e03438895bd161ae4a08166881089d21a4f96d461461f5229f00f9bb7b8117c947490bc7f84cc24c26ccc2415051bd2b4ac9726d661bd2166d9b56a0d05d56118463f4fd66d5e8342a7cd0d434af6d4d9594ef319f36d5b77d9b5c245851c678389c03514088b640947699334448400db5474127c553c2709c258dc25fe51d24105053dd055fe20398978051e06a170689b848cc5699b05d600a98e1a1421a12670da166b096d5364db0960985c25194bc7b14c533bcaf419221908419d546a9d90e1ab42858161ef4894851b09c257e36cdb36d4a8351e6a4613e51d00c8a3f8ad06cf78512b3082f0bc4c3984a1ca12148df37c461a8681a0175095a6919a6919a8518e31dea7a9b5614982bd5c321b54d9ed6d4ef14c2266c224885876484210843f9468483869b0930f0936c63695372f14809d1d30da9285242842f438c52a971600aa61c341c1752a4084af096399b5880583d8e0a82a0ab097b20e5693f6d5fb14ddb769ec0291873c337b4d107dfb7f03d0e03819c8f5e30944c0d3c17d5f61262985844e876c2a119ee118e905c171a9031f0e97f005081ac14c3584435491241ec0a0280a4720e46c704147001e2201db33242f131aa3381ac241a27c0d03518648a5c2484210583cca52657d29412048120f9311f05e288610053a004276b42711846118fd590680a8a00a8054980528c1705c7b4347b3a1fd14c0a7b40a0842107cc73ec354adfd01c6e6d9a54411b129886a8704c55e0b507088b2160ac161274a00d49c84211276dc3809c2709d9a3e46100d1d00c1164411669c44f0fd6d868498b82cc48280480655a064be6642a2699326b0964c7b07d9307ccb578a414d9314ca84641a44cd46cd554645a02119020e3464e6340380e111444842ac7308d161340d34cf3160411043e00d3100c124e0123030909c6363c6328dc505d996642a014050156c7153b3f5c51a0356b03507d7007c533bc5317d0d1ec0a3180a11db0128ff415052b4ec0696e6a8c5c24974acbf210640897d088ab71c580e0381900dc240d47402008274898d1052463c6117b0904812c2589240054cdb605cfd1a4fd0acc2690467f04607dac07c0a8389a6d0c733453c24531ee221ed567ec2f69dfc130fe55c5a1a5aa06da61c070558586d00d4609c368d02cd560882244484428611845ec24a1284c04e12c36daf4b19a2292c3de0a020f7489413dd051c0f7344d13998f4fd2e641ab0e2180e1117848651b0927c23c24cc14e136a87b84e0107da75c0cb4ddea4bf09269fa64cbc47c61186007e4a1475ef55cdb7794b1214966c984989006419568be570be1a1753f709c27096989725f0966db67d5da069406cdb334190500aa78c223d990160848248403576274ae621ea14df63bc9a4a40a2b9715d07b741d05294a5291a1e4db4751d229715c5ef635fc534640a9c7165483d005015d605d7f5684637ded1954757c2f55db301c877644c601ec1705c3dcbf5d99c161761249d5d94d2c976670395d8391a47b1ec694b6010d59a0d469c27091a41fc243e3603e0791d00c276e02724556618616e14d190fd71c9805d280a82a6930937e0f01709c258e7c1a51c0fe6818e309a0639db01d4e7edf04b9785580d5d80d501e1535ff7e0f3295ac211fa844af6d70969cc369d0d0299c4d8ef7d0507408a461845fd0689592c24db5c4dbc2709528645014c119ae51c6a40d87241b71a42a6642a0bd222804a56c4a2b55f774701c070021f77ad2e7e1ab2120d5fc23784230e309800585d4587ea10c2709c270914cef3bf09435fcc25fd7f8f96b593049d0529fbc25a65c5ec6350a1e47901709c242a0a96112048758683d30905d48852135f423c2584035ff34051211d1145f46383f6a3091a13f6d14cc252c5302a2209b6a95a28f092f0bc105c736d77474943e5a01841252812378352f47b1ed0735f093249a029b5488c86ae20658de57d76068c56cc2f3990a07a0dc251a8558172e1550824035468350b340382d97d704bec252c12309120a34b01926dab26cfd790fd88547007096420f63f090fa08820277e461184095e136188c941c621ee0e14cbf7581f5c20ec24c5530705e47025d79c258c57c1a129791d20d3d99483184c270964df5089a8089465192246d5a69cbe6760f5c52cc24683f49b11975291b46a0f96d1f87e15b634276d1ef044db36dd41ec7b42513558af144e852c6e0d5b6029b583a0d6d41ac270939a1ec25f083d7101e128911927d4603611444ff85d7d0890b3cc5e74b090e5a669cdf69927501a4309a405ca3259a94852d5292fc24bc6d309601b4251b43603e00d554754c5c1a65fcbf14c0a4d89a4347b4343566da6c24e613205280077f9f01d9b30bc1e742171c0d06b8397e4b63d1ae6e45842d3e035f444484485f42415a7c4b31a86a1a8463889b2f9f72cc3e0f94c187095314a0449464485004bc4fc2714c501400a5580a0d4355e41f07c1f1edc51edfa01d2b314c20bf097d04c43d710794f7e01a899aa3e9d0639b409def634614906136d47c27094ac076a1f5274707e470131f51017e6b49d34990c24485c571499424859a7d9b57e0176380d4f80d0e2256f48166881161ae4a02274869c24af679d46859e7cd6b6789a4d8c856d84610f96d4617c03e6ed187d48a51d242f1ee045f27f84cc25054146f309b33089b5986f4ad2b25d2166d9b56a0d05d561184657a0d0a8fd3f59b1614719e0e2700d4094769914088b64cd11211f34350d2bdb5365f36d5b7594ef319f66d70900db547709c2709049f154d4749041637097f9053dd0525e014797f880e626e123301a85c1a5699b05d600a98e1a1421a19ac25b5499c36846421067551aa76458161ef0e1ab42922521464d936c25826170914c533bd194bc7b2bd06488c3c24db2f14809c6369537285242851d30da90bd0e314aa61c342a971600084af091c1752a58e66d620160f6382a0a82a5693f6d7097b20e0e03819c8f5e3095f57d84913034f062985845fb14ddb769ec029ed3441f461cf0cdfb7f03dc27095f94a8351e36cdb36d1d00c8a6a4613e4fe2b41b3082f0bcf78512b1ca121484c3984a37cdf1186a1a06805d425699a8518e6919a6902266c2248858764fe51a12210842103869b0931dea7a9b5614986d5367b4af570c86d4ef14d9c3bc53798357a90d1edf25a01f5c136028f7841ec69d1d5f803105fc6a427694bc2854a5058ec2602c260dc24fe195b4444847c5416757d021324ec9d0bda61c0f44904a20da6068ad2a309121ec86442240a328d696670948213c25e2649f0c247b435ee2bdec5c0f714e122c1cf0d584c25532f18d5351d809a9184616b0415f941445b73f949c2615c2438c250180df8669861602f5f9b2281d36d01a76611280977584a74f09498055d98e2f82a6754ec260f1a15c4fd5a28df3744f77e85342df074d2732ccb3b3092bd272291d69ca1768113e5f91843e36db509dd42f0584b1ae211a56e8b20897d4f80d75d0469588531666a0fc131a801cd96a0ff1c1a80bf096a1391a9275681705d3f2e1274830911933485210d5ea769742bdda5da0d14d3d5da1974cf77449d5a1863e4f9184f47b4b0285ee4208a2291d5f5b45f4d0641932106544709160f327d54518701c105068ad2b44a71c510bdec6a8973221128b092f954808fd48405891545695c552027c5707fa137d1c183b097a9ea43576c25ec6f05309e0f2f14c8314d204e3528cc69401531e0504ed85e022d9692d8ed19607341dc4dc8469dd039b09c24976d9b40bdd9840c8741d034f0984b09569ec699f3119a853a0e61121241f4c242a3de0a020f7414703dd22504e663d3f3dcd13452e641ab445e1218388603808f0933146c249f14e136a87b84e0107da75c12fc249a32d377a8485259b26126240be570be06419568685d4fd7e9932f11f18461475ef55e007e4a136dde52f09c2709c259b6d9a625c97501b36cdf57681a34190500f6640582a9e30880d5d89d21209210ae621ea14df63bc9a4a40a1edd0740ae5c5741902a71c59520f405d7f56805015d6118df7b54a5294a4687936d715c5ef4751d2298d7f14d639f06958e309a01c0fe6814e7edf0639db01d2e5e156501e15340d5d80d295ac211ff7e0f37ea112bdb5c25a730da7434ef7d0500299c4d8645014c119ae51c906dc691a90361c2a6642a7408a461845fd0636d7136e2564b09c27095286551d5f01c877642f55db31705c3dc4c601ec2fd766709d5d94d16176124395d8392c976670691ec7b1a52d80435668351a41fc2469c2709190fd71c9805d28c24df83c2a0a9a401709c243e3603e0791d00c915598609db809c616e14d0bd22280ad57ddd1295b128087ddeb1c0701c12e7e1ab08de108c848357f1617516038c26007ea10c2709c270914cef3bf097f5fec250d7f005c27090a82a584683d3091204875817522143e5ad64c127414a5c5ec635fbc25a6428791e4e876c2a3a41705c467b8463a5fc0146a40c7c081ac14d244907b0d6110d51c8391b0280a028704147001e2201db33242f06b090684c6a8ce048120483e4c47c0053a0045e2886109dad09c9f0340d46192294583cca5c2484210995f4a5118461182a2802a3f5641a0a305c17015260147b4347b029ed028e87f45331cfb0d4210841f4adfd01c6e6d9a54411b129315782d621aa1c02709c27668f9184116441100d1d00d9a7113c41c222c8582b05849c84211274a00d49db70e0a37141701405015996642a3f5c51a16c7153b0d5ac0d4533bc5307d7007c0a3180a17d0d1ec476c04a3fd05414ad3b01ac24974ad6e6a8c547402008274898d1845ec24414918f04812c24bf210640897d088380e0642adc71600dc240d3f5b61a04828048498b82ccbe6642a0655a0649a64c9a07d9307f0964c7b14d9314ccb578a42a11906913351b355519168e3464e602119020411043e00d3100cc0c2427049380486363c63340380e111444844584d034ab1cc2334cf316189240053f4693f5336d817119fc1182b309a407dac07db431ccd02a0e2687b8887b14f0914d567ec2f69dfc130fe55c5a698701c0696a81b1846117b09284a136daf4b0c04e12c6688a4b156161b4035182715608822368d02cd112110a21886509a65180f3d85b16dc92d8b67b439509d25d08e838350d40b479181f57f1f709154556162634933414d2040c5349666e41d6f5ed34955384d90a19948a0048490c24a1489675083a66d5f57c486ae0d538932419b6006d0b42d7b91773214519ef669da16d59c2423c25ff0e58f5d0215d1a76e1a702c9c4d98143586604553bd8625c0841472414c5315fc7b4ad891523ae1836f09c24be6a0294a6126d1297b1534a5ec7e5f17e6007b1c1388056d52640d0340c796ada46bc8683709c270969c693d9d05f61274173609d75a0fe76dea32c0b4d80b4359c7eddb7c8f3681a1c25331d4f064dac7f1312b613681da8815537cdf664be2f9f4484907d1877e5f461cf96ddb72a19c6ddf11d9915a86a6d58e1e59c691af218b027d2327db41758a5a0232d971c24d0c24b25d4b132dea0289a268804b4804e12d3bd2b7b5f553109350c56b0c559b097e84c13309554436858d3c0287fe1200dfb28d537be0f6bf09850a8121d17f14e751ed1a9f71a82b5d8c2218864454582e075885b3db0908e0f6dc397d174085477a48b0dc0a22d8e1f48b434ef22cef5610ec2533c2472550c573f097e223398e67dd5510cdf635a850dd38480328f0954f09819562815f2a1d185d4801d264490340c6a0ada4320f61745d5d5ee45c2c1a4fe03c0f4b1755f53a0318f2e20a65177c24210870902d851f47d1f4ff810e60c1b61346525c082e9ec1d4ecc24ad614042286318e255f0bc4cda1331ef54c1554da6819f1122087bc077e1f11a9ec59c2b308c27485b16dfa219177ec393409f03c9f08c2308c0c481373cdec4e5747bd324d80b2ec7d74c7d2e44e3ecb92902f25c0825cb91d4d92e41b3ec907bd5059c6318d976655010d9a10ca1048a1260a82a0e2c2568015f84986a40d03248fa0b45b16c5b38df145c390e4d038cbd03ce3c2567030374dc3c191d5084217c1a7269361f6073d0eb8115b4e18e0c130749302e9dd3653a5f8ad5462161dbe199ee0a5990a5a1c260c4cc15284198415f0c6123889324dfb1a86a40c92691d916c5b16c86294fa2e0390e40f03c0f2d8a508c0c59c354030939caf59c21401362687d6e4420c44c6df096419102008247091c8724e5936488a00d844c81c551322f18d4c8df5ed320570928e055693b7d04824d94499038146a0ada40acf616d0a45dee53d980e4d848c9f5195660c23030cb0d5a214dd5084212bd3602e243c87d3d04e3815729cc50c130021841c8e036531383094609024063070fd0a428544411058854c1254c19c255f1220c3894c7be0d6fc6d1b4920ada4c25c07cd8360d83218865b5a8c25a8205bb7ae0f7acb0c2709c25ef6df098450c7c709c25ea73cc56a4ff2b6247b5d66ad0a399ed021307d5806995383c033b99c7acdf59c637ade87b10a86d0ec2448388e27f9da7f2137c70917da40ac9f03d0e60c237d0c922548c25d37bcf616f0983c0a3fa102bdf27bd0d43709c24ef848cb7a9b32dd900601b598721c9057904e3ad222ddb654da628dd12357569dec2cdd13f5676b5482cddd7d8bf775f663d2676df06a1917b45f3082b51922519dc60d6a7188645d827d4d016dd07be0f269eb849f27adef751d984dec7ae1c7c3096cd846a8ff2fd665ddef49de413a1025dfa7f180505530107e3ecdb36d317e60d66cbe6e1758390ec260c83309839ab71611c25b917d37041465194608deb501c6695176a0d85d5d03d9767f9eb43a105d0af8247d52e10154ef840cb7ab090c0302b41d599ed7bc727adb77c1f0c2590285533e91d2291d1058e4b863167095f999798a8064191220c5d4f03459a7ea052fc5f7b4a27940f6d4232d894218864b4390e4d03d85d2a5ee2680b7b974891ee4350d7b9d7639ee75dd85a0c70c01b06e1a7b4758344cc25d478709c2580678a1c248a0c5a7831317c8f47c58dc258d7950e669e57edc34ac937eda87ae0f0ada4309832d9ad341ad0e40f3f8fe163096b5566a1ad49cf4401fd7edaa3c4f33ce0f0d5aa5d1f0085097cd4e131275394b8394e4adf9539187f14e18d40614df10cdf3e9ef13c285ad313e87f240b47e15f389d1388fa7c9b63e9f540c954fcc860d8388993770d027c0f27d9364b0945def7e5de1f5f1268e738c553bdd579437795e5085f1425f74244c7ee0452dfa59b097fb09460c573d5569dc01260c6b1530544f0a1ed66dd22321a28d5a06709388e27ed26499ee74903254c23202308d83670d8c249f27c0f8395b581c2219adc24311821cc25e0154c8155d5c2591835747b709c260d139ee8114b7c81d25df67bc2f6cdef3f59f60441c258e54c1213cbe81d99010048915b57c19120c038893499264b7091b42b308c208cb6c24397660c27cfe03c5b76a00100e37d47d3d07d02d312705515455278c94e0212bda5351b81c84e865a52b709c24d442cfb39f0983898694fd255ed36c98190150a59966c9822a102a01957d4d6e848535ba49896c25a7254872217dc26100e4d03409f27cfec2604c2512835d159c1e43709c270915431818cb6e1ea400b27b0757be083984c8101b4a2083b1fa4ac71861cf3e5543e57f6d57fc24a313cbc63562c248c648a8488a84fce27453f499d84fcd969c95690c86e8d0c245b6d05b2d8232d886218867f40f638f37e855c24e31f5da6ac355d1740840b7ac9c2a4ad1780861309139884dc2f4b9180f1052c0280a02804812048fd18cf9012134b041670db09216064488851f014902417e8451f0b5ac47dba7d1f116db43d9a52d1837bc8945d467cc9f608ef676107c3096a5764de252bd748400a4d91ec25892dc9a2691e7d8e6315cf0c03c1c9a8c270909c1528d5359c663f48a84d7e36e0c36c1957d5c6421c3880701709c270980c2b0add9694d0670f63d9a57bc232d88645c8683946518557b855201ec6f035894cb085ba59c0a2680a06d1f59897611d362540c24c5600300f072834bc0a0280554154d233e709401a57fd236942c555ac065226b1ee555a769c6a1a9da0ac2b690b70e439571b41757d2d0b67d486219f027f093bc556762061184c25a04de122c8b27d53621c1b4ddd12dd84764e67eddc7e99d0bc3c7addc635eb2f8a11705c59deb7b9b4241ee4c4df63ca80670960572c245f6192b40d031a82b4b1a43620c3605b6d05b574b4668dc6388927df3518ef3bc557e50d434cb0d4cb5d1f77e1f72730906d607449761130c26103acc556cc50f072834be664be6941551c66280a96961369544819a566f092a048855b6344056b83a34503145ac64886219423d85b16da65180f7b439509c92d8b6749742380b47918838350d709154551f57f1f555384d90a19948a004849059d420eb09285226162634933414d2040c5349bd7b4d2599b90759b57d5f121ab8359b6006d538932402d0b5ee6bc86835a71a4f6c2709c25d05cd827417d849d75a0fe02d3602ddb7a8cb76df23cd0d671fb554df37d992f8be7d121241f461cf97d1877e5a0687094cc753c1936b1fc681da881312b6136ddb72a19c6ddf11a9b5638766456a1e59c69117732147685b565467bd9a7fc3963f0908f095d0215d00b2713669db869d81154ef6050d618dbc27092f9a80a529849b44a5ec7e5297b15361897021051c905314c57f1523ae187b4ad891f17e6007b1c13890340d03015b5498796ada4218864456216cf65160b81db70e5f4c242383d74085470288b639e922c373bc8b3bc7d22d0d5544337d8d6a14374e1200f098195628f0954d5843b094cf091c954315cf398e67df097e2232815f2a1d185d4840d031a807499120ada4321af218b06d05d6289f48c9f5c7093416808cb6c24b25d40a2689a2c4cb7a9384b4ef2012d2015510da1634f00a1ff848037be0f6bdfb28d534aded7d54c424d4315ac3144c1330959b097eb09850a8121d17f06a7dc6a539d47b42b5d8c2c25c07cc862196d60d8360c816edeb6a3096a20f7acb07bdb7c2709c2709c27097aa11431f1601a654e0f00cee671eb37de87b10a59c637adcf315a93fcad891ed759ab021307d50a399ed86d0ec2448388e284df1c25fe769fc17da40ac9f03d0e324895218308df43d85bc270974def83c0a3f9ef4350d840af7ca1232deac27093bd53698a37448d5d5a77b0b36b5482cdd13f5676ccb76401806d661c872415222ddb67904e3addd7d8bf775f663da8645ed499db7c05f3082b51922519c621917771835a85b741ef609f53420f269eb7bdd4766127c9eb871f0c26137b1eb6014154c041f8fb36cdb4c4be6e1757e60d66db3611aa3fcbf599777bd2725dfa7f1e413a108390ec260c83309847096e60e6adc517d37041e503db5218864b4232d8943d85d2a4390e4d07b89a02dee4350d7b974891ee75dd87b9d763980678a1c248a0c5a78313163709635f23d1f15a0c70c01b06e1a7b475835e1c270913309751e54399a795fb70da87ae0f4ac937ec2b690c251946519c66951708deb501d03d9766a0d85d5fe7ad0e8247d52e105d0af840cb7aa10154ef285533e91d2291d1058e4b97e665e618c59c27090c0302b41d599ed7bc727c309641eb6ddf02a01906448831757ea052fcf03459a17ded288f61745d0b0693f9757b9175d57d4e80f03d2c0318f2e30908421829945dc7d1f47dc240b615850108a18c638957c2f13354c1554da1331ef3fe04398306d84d19497020ecc24ad2e9ec1d5a6819f1122087bc6a7b16701df87c42b308c27485b16dfb0e4d07e88645c2308c2327c0f27c0c481375d1ef4c8f37b1391f5d31f53602cbb241ef5416718c6365d99540a1048a110d9a10cb9138fb2e4a40bc97020972e41b3ecb91d4d9260a82a0e2c25681a90340c057e126248fa0b45b16c5b0e439340e37c51738f0959ce32f40f030374dc21085f00f0647547d81cf469c9a4d951885876f8667b829664294cc15285a1c260c3ae0456d38638304c1d24c13a5f8ad2e9dd364198415f0c6123886a1a90324c937ec92691d93d85b429980e4d845dee53d5660c2348c9f5180c32c35084212bda214dd53c87d3d13602e244609024063070fd0a4285455304953104416204e3815729cc50c130021844c4e0c2472380d90670957c48830e26fc6d1b54c7be0d2482b6905b16c5b2e0390e486294fa2d8a508c0f03c0f031670d4af59c214030939c7d6e442401362688a00d844c81c551322f18d4c815c253237d7b0c44c6df0964191020082453964d92c24721c8a38155a4edf4121038146a24d944982b6902b6e8d0c24b608cb616db416dfd03d8e21886218f37e855769ab0d70938c7d02deb271745d0210a0280a012048123f4633e441670db012134b0a92b45e02184c244e621370f1052c02f4b91809216064488851f5fa1147c05240900b5ac47dba7d1f1694b460c5b6d0f6519f327def22517608ef675a95d937841f0c261002936894af5d309c2427054a354d67198fd36e0c36c8a84d7e47b09624b72689a479f63983c1c9a8315cf0c01957d5c6421c38b09c260301c05c242b0add92dc390e57d2d0b6571b4175f027f097d486218ef1559dc25a04de20611847d53621e122c8b2635eb2f8a11705c59deb7b93137d8f6d0907b81b4ddd12dd84764e67eddc0f1eb771fa6742f2a019c25815cb0940d031a85f6192b0ad2c691a53419c7bc232d8f63d9a5839465188645c86155ee15435894cb201ec6f00a2680a085ba59cbc0a0280554154d233e70948da50b100695ff06d1f59897611d362540c243c1ca0d315800c1556b019489ac7b86a1a9da555a769c2b0ada43620c3615d2d19a16db416c9f7cd463718e224ef3bc5532c3532df94350d7dc9cc25747ddf82f9992f9a505547198a02a544819a5696136941b581d125d844c309840eb0f072834c556cc566f092a048855b60e8d140cd1015ae145ac649832d9ad03cfe3f8d06b439559a86b458c25ad49cf4400f13ccf37f5fb6a9747c02183c356a8635018537c4337cfa7bc4f3e87f240285ad31425f35384c49d4e52e0e539187f14e4adf9538b47e15f389d1388fa7d5033e9f26d8954fcc860d838889f03c9f64ddc341177bdf964d92c25de1f5f1154ef7549a39ce3794217c5e50dde5555a770049831ac54c1513dd22321a0a1ed66d097dd09131fb8114b7e966460c573f097fb0928d5a06709388e27b9d240dfb49926254c2320232db0927cfe03c397660c100e37d45b76a001f4f41f4551545502d31270212bda5278c94e098694fd255ed36c98190152608a840296659b351b81c84e865a52b709c24e7c260e3510b3eca80655f535ba12096c25a7535ba4989521c8808c2360c9f27c0f670d8c25c2219ad8395b583090c460154c81561cc25e0835747b5d5c25913f59f60441c258e54c1213c04012242fa0766709c260d139ee8114b7c81d0bdb37bc977d9ef56d5f06448300e24b7091b493499260acc23097dc261027c9f3f839340d044a0d747098130959c1e434550c606c2709c25002c9ec32db87a8f9550f95fdb55ff0928c4fc248c648bc635621d5ef820e61320406d2882071861cf3b1fa4aca8488a84fce27453f365a74fd2676095690c8839eb6a98360dd27ac3e860f94f2186edeb7cc573ce138070963d5b5f58f1c5fe55e01555ea7b41f6a5b51e078024094d8330cdaa3ac501404a6716863cd14152725d2b63d7e6cc19465f65f54d5f54232d6859c9c74dec160575a0c9445eb0fa187405d3db09646227c0f68558d095fac259cc24bf3cd8f2008063c3832d574f93e7d050141ab5c01f2bc330cc854244b6a9d80240901f09c255f57db90b5a4c25b61c12d808e67e4f315cf36a88069b09559868051e4f97d088b260d837488ac251d7405d3d8f0360d8045375280d4f93e5815b32d604c58f0893a08960201f91e0785f8c7251a5140504e809024092bc1d0741a6a709699864944a479a84ad86c246d7b5f3444807cdd97f00b6048b6a1d96142234038341bb7adf3045375298d095fa71c3e833098360d2011120177868b2c259a63c0b7f957c26147dc82025ec19c506d0161793a2bc1f074c30ccc7191406ce0e399eb1b5055230984b0901df97c1fb535dc5f5f15f5ed83dd37f4376a968618573e53c860f0360d87c0f6855f043b0971c3e8317869f097c9a563d312713e15da755d740857473c3331db51dda507c1f07ceb244507607b164641b6065a11e24c1a2141a5a1c0389286cc2d7dccb7de0d535ef838225d9b4201117840d4f8573ce130353e4fb09673095e1a7c248044480c2709c25f17d43e634985845d319a87fe1f7f89324d5d128e246870c24700695f2442d0b5900a94b67c43745ee188fd1a01781e09015b601136429dd5c15607c781e0780cc337e9d54785056d7d63d604c58f2008063d312713ec259a63d8d26161529ed2600100561318e74a94a8416156c4a3895b2a1550b42d0b46d5046d25c7124d9ac25216d1b4568296659919a20521b47b06b83d0a7f5937b7096e4c70cc9a4691e78d705c201c258f5815b32cbf3cd8f7c9a563d77868b27c5f50fb0983b09529ed260f95819b86309439b30b577c2407c2555064fe6684a39903190c61a06867c90747097b406604df813097ddb60a5cf0cd9b5f985140af074af1e07866d876a155805557a960201f94f93e7d17408574c26147ddff87dfe863094394a841616d20c46f09c27095c46d1b571448c21284a128076987357c1a1cd5a5695a7d5b50a5fb37dd3c2709485b67df091e07b1e309c25ae6e4eb3ad705c30965033618717f9570893a0883832d5715da755c0b7f957174c66a0f95819b318e74a88a885a86d20c46c1a069b4165564680724c930b5086a84a3444a37d7867d2c1a1a5011816d52cc270905c173e0cf3b96f0cd4061ccf2691933d7f3bccf6a4787b41f6a4781e17e140506adcf0ccc7208097b09324d5d6cc2d5dd5b128e20681a6d1711b46d00401004ff094511485d14411044514e42514446118df244290a40e0550a6a4681a0042410a1cc7c75cc815cf32700d270c80d9d7088225f5b51e07831c946957007caf6d47769467141b4128e246b0901f0956ca8554595591a5c512308ff094510070947411044110f99b0f8ff04d5405c6c05c04011971a0681a1a955599119a511837349602c8d152058288f34f84b02d9034880024094d8501413a0cc332141f07c1f0585e4e870c2470554193f82d0b42d01c9324c4a1284a1485d1441104411004010043e0f83e094420942a0a816054fe054045b58e118465e46666991c2458c24371794b3f85e6e0ec1157d4f85e4f8eb140502bc1d075d8024097607b164c30ccc70b42d64103190c625c7124c4a3444a57c1a1cd39094513fc1355025108256405d19f0900709010ea010b33f4682cd7e37ca328d9f0a4be67d062617d5f89c02c38c24fa5fb092015d3e8f30cc336a809024094244b6a8eb244502bc1f0741a57c916684a3986d5046d0b5086a80769873044111443e66c3e0f83e0f80166c016405d19c6443c4b37c4310c29624294858a484174c8174f89c035a0200592c8222c95539c570e17f0e17d5357d444807ccf315cf37dccb7ddfb535dc4d90a775cf0cd9b83d0a7f4cf3b96f1e07b1e0731f1d70dcd258309163094f89c035062617d46df5c25cf31dfe3aded3ae115c7097e7097fd1d7cf097edf3565e64c8f95d5244c6130f83e508cb5a1d97f00b6a88069a0d535ef5f5f15f5705581f5f985141937b7090cd4061f09c25ae320573ccb2345480dc5e52da0200595f89c02d224c1957d5675c1864dc338459d319f33ac507edf3565edc251d5dc3e3617528411788272f1ec160577658508a014793e6d080445fd0ddaa0cc337e8781e19b2691a478cf5fcef5c170c24c80d9d74f84b02cec1157d554e715d7ec248042478425f5025725c0af581f9141eb73cc373d75491315d4a104575490bc5d40122975174f659c9c74d8122da8c255661a0e089767b60f74c781e0782bc1d2bdb931c3333c9a465b93aceb2700d27058288f33f85e6e0b2088b20e3093e9220cd753ac503c1091e10907df25c1317cb09799323e5770f8d85dc016b175490bc63c115296832511340383417d088b27840d4f968618577551e141876a15578d705c0cf6a47865033618220897d640d22013e1793e0e17f0e15d3e8f3488506a5f51e1a94d8094db090cda95c01d6a6130f83e788272f18f0454a5d45d3db092288a1299c5a01a6a70901f09c24641b606191406cc2a52d9f1a06867d9ac252137d7867d5a5695a1184637c171b0170a82a0586443c4b010ea0118cc25a13d85d740257d58d55e1464cd87e9a146df5c25224c195488335d5091e109488506a58f34505699864955f57db95a11e24e0e399eb10dd17b890747096d1b45692c1a1a57d5b50a4910a4290100465c153f81537c4310cb33f4683d85d74001005a984147649f48318f83b0960dcf31dfe7d5675c0eb140f07d4095c9f51e1a963d7e6cd2b61b096d8704b568700e2c2612c241781e0937e04c2466881484b309c2709c25216a4681a1a955599118465e5216292128ca367d57851937d20c63dc20ed9283616c260e739fb84571c2611674c607df25c1f9141ebc24336a52725d2b1291e6a02d69309068850686d41548188fd1a1ed019810a59966404605b57ecdf74c0e0550a1a0681a0045b58e0a5890a4b35f8df095f56361051d927b709c25c20ed923e5f56d8eb7b4eb619370cd091e1095c0af5813602536065197d86d7b5f3808e67e5286cc2d01df97c0056d8047ddb60a5b47b06b05c173e1b67df090109042846694461999a644174c8170a4be67cd87e9a183b0960cf97d5b6839ce7ee0e7c5fb7e7097fdf33ac504c5f2c25cf30dcf5c01d6a544415051c9611c875638591c99a69d05668721d87642808551a74c1304c3092ff090212b4ad667b01b7ccad3d4adc241d749664fdfa66a0e7d5f87e5d4138e013b09c25675c9eb7e96756db573db40bdec83c2f7fcc5699cf844ff314c5550e6399482b84c3ad8e138c9699401304c130bfc27091d5094b072416201d4754c4ad6fda85d930021a64c20d021304c1a622ded4c1454adb30bdb373c30381b30c2137adb37adfe0c0c77416643d71599ec5996659b0906d8c2b50a2b530419806b56225d304c3092d57e8349725cfb4ac084ad66551a706c1b06dbf2b5a82b4ad06e105dc308903022cc573c3076f090bc302f430668727cc2c1d4e0424b38192c2fdeb638757cc4ec25f0130e67b04c7bdf01384e1383a1304c314300c0c54a08e0c18e0c176c248d5d9b30bd54021a7398e6071545fc1c424754b154599a779d091c98e63b095d9e71d5902ed8e415766e70906df95981b2b70959a05599f87adee6ba0e4c09a7d12b4ae0d0212b7d097699f33fc083815506c1b06cfa06cfe5301d891bf19dd406c1b4c1304c17f5501c619860c1051ca2006c1b06f09550166044e058e63ac165d8e6059855501683408021a5020e058097c25694adeb4c1a08358e1799a61d68669051c8724247242472658e010c4310ca25e441104414799c10c4369d7952d05511050c0c50c01b5541b39954399064c18054ca305553048d6285bb2860d54c150570928dd53007618c6343971300a9198661986318d0e24121241ae66c037d9c64860f718044400300c436704318cf918c6217c5e1986605029288296687269f095d88d6fe2419da6325405f8b583599664296358d5fa112cc2883599111990a0e44a4900100300d13228032a4046b40400c8a348a3428a3c25b4048a163c1283dd162ca0054155e5a752f09c242809c27478a20a4294e93a0999a414726cd760bc1b7501b1304c1309725cfb841d91c40371c51484b000c0474c0448404011d537c4310441104db6a841699a8400437ac438810b351aec24637db09147097446318c6318d792884154d530486217c033e46318f09c2428584721c9283148e3e81b06cae5204c589ad25cfd1986618db63e7093e709834fd111b51989d754291ac280a0286342809cec0a028615041acdf67843c2709105d036c4183d9e1a51010441104414785f188030080200c5f1885e09c274798e1d459638300c14c3f81d638eb139304c30910f09373094fcdb105b7370df37c4410d4c37190054150491404990048a90553705415284bfc25926658d634272f1c30a1990a0280a0e00a19b6b803c27091058d634276d30904b096b8637b02f83d2b4ae0d5a187669665c5ec3984c7b12669407620902412b24c93c25260152647d26c261149991014c3c25c349a02643096389386df601db57b9ee01526659d27e5fa80d8468005484902419e37c4364b096650a28ca342e20351cf6d5b4269307d05e6399a599d043f09139f04dd846d1d21a8f51b46d7b1846686a40d697e98ec27091a86a6a7098360d7f2127c30940d031b46d6d4077d9b5c25ef7e06a7adeb3dda019c034400310510104e00a028054a00546318c63314ff314083fce0658723810a2b4ad1303a1302b5b82b59d2c2d02d4602d309490ad8f6202b681566a18e0fda4649560ada0560c26818b691a03dc6768184015476902b4b5a40ada06802b719f6484db7404170cbc0a18f28412c25f6145ff0bcc54ac087d0724147259966599ef131f02a15f47cf72a0c057ca8615192a0192a1ee57d5a5d48b644a80655a7cd5a8019057f092a3097bf097e196499d27e1f8067096e4e2691470adc683c0467a0f1a428664287460f62dd1c246373da6845a625df31c9094241bc258c1384e13b097d1bf791b43d58e38985318e246572c26116420c83191120e2c260c831fc855cd6dd9083deb1a9eb7e9f980db9c24e2364d9835a44b42b04953359b618cf94ff0936d8d6357e71c03144ad7ccf56398ec244e604164c1a6834308908bc24d03416759cc85a0390c4390e4390ed67615fa83d3d610d37b19bc250d7a9a97a9bc7d1fa1a9d23d490620902a0f7301b4790f54b1672d0a354c15198fd19b0910cdc665990a5d9840717b16606d0979c7255309059305d8085de100c1f67d8cc34309341ba5d4817b9b703d467f1467f60f1540b34c0bc26161f70985deec2709085844ddb46952601d5f2a11f7d3096fd6e0ac2b54e0d054fd8344437cdf111998344474c04011667493f2ed90638e65d81622da67b70976c2f6ddee03c390e43916c5b16c5d1744f45c861cdf183c552709c02f09881917b2170dd8e5d309669841a926c24052a119064e231919524c20af09054a3199b52754c10cdc0a1993900448404669fa83976415b955185059454c12b2f4300c1fc5194659c3b615ba219f0219171cd785e1f071a0d6b40a43d3663a10435ba7a9eac260d8356940dfa47d26499ee2a15fc25728458863c2b6eca1284f9c27096dc41370b3844282c12100f092b41d79d761d4eb398164c0084c1cf314305d5ba204395a03108c230785b16c5b219ba7c0ef3b0554d10f7b19d1f47d675d30d5745ce0d1b46d7b0934ac932a15f614e2639854602d0b46318d0e0a0280a1140481200c0344c4110441139d43801b598ad021a53803073ce01d42c380d302c0b34d847b10f4d1ec2709c02d0f029361f5a5674802002e4047d6947d4ddac1f47d6a86a1a9a90159130ca864419121913883f639a4301d51d8297546b05590054904a40437dd510df87d5f906f097e408834080bdb36cc72669f383dfd1560f7e93d3b0ef1560f7c455835c66b5695a4cb6947d675ea6e1ea7a9276d1ea7a9f9c258ec2611c25265d55a22e0c6420c559a06a066198660a0ec0a137054156b404011a8699005c9677adf8599eb4ad697adb37adeb2fd2c7ae17c25ee6a5ea7a9d36743585dec0ddea6e9ea49dea6d1371f5ac805fa809ef7bd04655ed7e2127f1f064202c25908015f855fc73558680c218c63439046146b284152fc8a00cd27ac4310d677e95b6b9ee839a04c20d0c1fe31c75639f3c2709085f46f1fa5cd748357463b0983709835ea7a9f91f47d6a9d2c26167b5957e1b46d1d040f0940c9363a1b2a309c25906de0f62da0690c05c4a90a18d09c12640a900c8a2a5aa36c41c244ec2566c260525d60c24306ce132cd0981a16c247dc259b4347d6747d88309646106390d6e1ea7a87d405a5154554c5fa80602c25d285a0dc260d70f09499f35695a83309831566482b360e7c25062983b0ed4b614e10ecd84183b360b62da25094250970968583c25837591f684bcc24733da11375eec25be3c1fb51dee8385d7b00f7289f7e1f6c25ed7c1224670952a24489f57f117225fc45dab6799445dfb2259234864227092cd832b0a6094b6094b6304b32d9282d8b66851f2f00f47cf57411f03cd84293847d1fc25fd0ecd83ec3b361f60ec3b7ec3b59e0c0edec224c96791745dd0225f91588974d1722489225a8c25913d85d3d99e3da11c24bf7e85d3d5a13d85d17592298f6744e74c603176187705d76d83c25d60edb87d20c6a5780ec3bc250a3613883c736de0e3762045c717cc8945df783d17c270960d8360c257f4b639118095232da0fc25b6c240fc25fd52a0d27c7a1e9f7529df03d4a686242841164c110454603c0f80cfe301ed27cc06870960c916e034290a4539a98317847dd003e111cdeb2f0257ae1108debc254760e1d7bf097d19f175f6177097b5ec2745d3dc5d845b84dda80ed725e9ee5fd9e639ed831587b8bd0ec3b6488964517225170f08945c4d0c9b51cf0916425094253f8fe80db8244346e03b7d11f03cf503c73528a1047095190a27d4a2510ec253b768d867dc90ec3b7ac3b0ec3b363093603b361c960c2360c252f17a095317451e0948b09425094751d7091d5b434c751d5fb425097d94d699fb39cd8c248964991286240445d3d85d2cf0960df1c258f0f17f720eb3adb513986c27097e5fb075705c01d0760e074a02801d5c0af07566838307f1cf465f853d19c26120cdb873cd373d2e6994d7ec852691a6b5927ef097af094c1308503b418d8c24731649f7b4c0175dc76cb64a0b67b1b61e1091d5a578c781e0751d56b78d9b7c8c773c3331d5c3183031cc731d9f49cc373d653adf97d52c7e1fac25fd7f04e7d5fc34ceb2fd09425f62144e3aceb3adab1384ec25ebc27090ece136032135b53fa033005d80e182ccc12da240ccc7c254c31dcf0ccc731d4d0c22131da91a7097d4095859c024ae0255b21d9c02309840767c210521705c166c24ad7cb09848d37b01d1d4757ec1d07557318c67eceb3adab649ad7ed4b0ed852243c45c0f5180f39dd14c4252d8b67b9f0075ac5fd70688c107566610ad599ed2b5f7c2478c260f1d4756250972d4184c757de25269298414c7e172531fb4c14c7c53034f09c25b41d4d30741d4681d07557138853ac9a2151a299060ec8945d1704593044a6648f6298ac094a6025572980955c093d130024090240902557139c850c4e1384e138ebc2450721432d1c82dd091d5281e0784a075804f01d5ed4a054c25097e11953c781e1287e14c5c970521707e12c7e9177f1ab2f0255e9ee5e97f529fd8345d3d8f62700bc253e271ba4f89c4653e2713e74a0e6713e271ef1d80b621ab2709c02d848009c1b8dd4fd85788761d93e02d877880b4f9e22713e5ddfc0c1cf1d5094a12926a107c076841f93adf545dfc2242360d830eda85c80fc2709c25a8645113b1af200806e1113b080444802011a3b19a44511444764650d4443a2cf095f9717dc6e20155555a36153f788796a11122d4b741805f98073cd34bb0915109c24d3c25ec34c1d3acd32fc6434889094250943b2f43b5280f684f5175a14a4b33fc37c243763c370ddb922c376e4370dccb0dc370df0932dd80dc370dccb5fccb1b8cb5f9806013e271770dd800dc3752d8f0dc375ddb80cdcf7b4754a1f153130c25f2849f5139fc225fb648254788b5620c7b94a7dddf2ff097e9744c5e56acb256cb2084b22c8b25d0b208574085235d07608574084b22ccb2090214c86e3754b22dd04f80b7885715e2022c8bc254b0dd8fc251984a011d4f07ed4c4c309598ad7f7097f194679174c4257458e679ed1e89f1e8f667a115d4554b70915cf363ded15d9d7c4f35c8f34c9ec311f8154553cddd15cb315c5715d6815c576a0794458702de215455c245715e20600370dc1d0760e1384e13a0fc2475584096715c31cc67d9f8c243b0edeb175f6c242560dfd45d177415a7298283043610be0a547344666821262dc9894c2494c230b092dc2d0b5a40b4c263cc2691191d90d02c7662055154f3084765d3090dccb5c01d5c1c813943c25f71e3091a5f573cc70cdca03c9f67cd87259f7d05d60f0960cc92259e52c15c244310dd20a5183d0f71793f46804c24c330f0930a25495f624c0724c07494937d125445114449c4f9ef311ec7e123085740dccb0dd660760e720b42ddf71d625c2408841cf30d6548a247d4d80edc96e2114df0983db622489225537b953800436f3090a4be198666e2217d1217d093494c263da46d4dc121f36ec6dc2709c246e7dc801b89c374575a0571b9323746e32ccb5c01d2bdc814143505cb84c8756d9c67cc749f094654ac24d8360f71745d48c252d9d32251728d5328c43101a52f829665ee199a87b9217bc0724d250b5a4309031b46d1b46dc25bb7cc6d5fb095c58402e0015c5715c242c82132c375fca0074a03ac4ec25891d5092b809024c70c0c77c1ed4883b0ec3b7b1ed274e42d9187e489159da0554180443611840a4291987419a01c252124df601c2d2dc2d2a0a80646d40c6d371b51203a444b3271ab27057774b32c8212cc37760375fc3c72009299575fdac5c14cc24c71d509694dd845ee044a1c24252f1eb3760e8803b3ecd8199b6198ca32b09199a219866694c338d381984310dd210e0c61043805841004369443801bc200806e09c4f9ba15f093ccb26ad5bc24370df097c58f024a655df07b81d0ce2431db67b0781cf093d87303d4a1ce117ac7383db70edfd360290a4be6d866199907ecbe5e4be6660d2c1760554bc25ca56982055da5055328ca37b95354cec445af02c9cc24555d52d4c574794b34a4ff7e7097ec09025577b5662b4c7885a966de37c85d839ec4ef09769ef8770945e0fc243b831ec2c20d5d93838c6664211641797c5c48360dc240446b0962e127270980521485ee7bdf4885213b11a66a0e7499c3cd724c8212c9740ddb90dd8613b090240902584598ad534c70c0751d56b51dfb7b8945290e51f0960d17225f70edfb59cbe5e5996946630d215e5f15e5797f1f15e5c4178f74fc66345a01d066198667b9a8198666e080444802713e4f9f1674f32c8b25d08b6e4373aceb6d4f402530305a20743373cc71e1e31e1bec24f04294627c23845eb1c5177cc3b7d83b7ed902f9a21986664190c2579485f184590641180a4f40a4be51c29610290a4be66429c24be3b1112009c4f9197b58f15c212c8b20dd8f0dcd839f090ed4b615062983b4183b360e10ecd82d8b68970968583094250951f684bcc25837580f7289f7e1f6c25ed7c122891227d519c254ac24733da11375eec25be3c20e175ec7ed477b9fc45c897f1176adfb225926799445cd2190893d85d175d139d31648a63d9dc175db80c5d86183c25d6831a95e03b6e1f4428d84e03b0ef09c258360d83095fd2d8e44620fc25b6095232da0f1cdb7838dd881171c5f383d17c248945df7c240fc25fd52a0d7dd4a77c9f1e87a03d4a687092cd832d8252d8ac298254a0b62d8c12ccb66851f2f1d047c0f03d1f3d51f47f093610a4e0893259e45d17740897e456224892248974d177f43b360fb0ecd87d83b0ee0c0edec7ec3b59da8c25913d85d3db092fdfa678f68445d3d5a1648896443c2251745c8945c73c2459134326d425094256e0910d0fe3fa0347c0f3d5b80edf43619f7243b0edeb0ec3b0ec3b361c9363093600f1cd4a28411c25464289fc253b7694a2510e60c2360c252f17a4782522c254c5d10942509624284115180f03d93044117b49f302033f8c06870960ca42914e245b80d11f7400f6a60c5e1f467c5d7d85dc25ed7b09d845b84dc5d3dc5d844737acbc095eb844237ae1d7bf09c254760da80ed725e9ee5fe0c561ee6798e7b4bd0ec3b1d475c24751d5fb1d5b434d4d699fb425097d8e7363092862404489649912cf0960c5d3d85d075705c01d0760e074a02801d59a0e075702bdf1c258f0f17f720eb3adb5c25f97ec4e61b090c1fc73d197e14f0cdb873d19c261234dcf4b909425f63aceb6ac85138eb7af09c244e13b090ece1360fe80cc00c84d6d4b3304b61760386069c25f502561670092b809023098415b21d9c8903331f09530c773c3331e2131da931d4d0c0767c210521705c1f2c261259b092b4d37b01d6994d7edad649fb2149a469304c214c25ebc243b418d827ded303091cc592d9282d85d771db31dcf0ccc7570c60c0c731cc373d6531d9f49dec6d87842475695e31e07878d9b7c8751d56b3adf97d52c7e1fa139f57f3097f5fc34ceb2fdb41d4d30741d55c1d0751a268854684e214eb299060ec1164c112251745ca62b025299923d84e721431384e1384e3af092d1c82dc50721432980955ca602557024f44c0090255702409025091d5281e0784a0757b5281d6013c054c25091d4757ecc6319fb0741d55d926b5fb3aceb6ad4b0ed8503d4603c890f117094b62d8e7745317df091e30983c751d589424757de2572d4184dee7c01d6b17f5c1a23041d599ed2b566610ad269298414c7e172531f14c14c7ed3034f09c25f84654f7e14c5c8781e1287e12c7e9705217045dfc6adee5e97f2f0255e85d3d8f6529fd8353e271ef1d80b621ab2709c2706e3740b612002700bc253e271ba4f89c465d28399c4f89c4f93f615e21d8764f80b4f9e202d877889c4f9777f03073d2926a101d5094a1f93adf57c076841177f0890eda85c82360d83c25a86440fc270944511444764650d4443a2cdf71b880c257e5c5113b1af200806e1113b080468ec66911200805555568d854fde222d4b740796a1116017e601cf34d2ec24d3c2709151093acd32fdec34c1d190d22243b2f43b09425094f5175a15280f684cb0dc370df0932dd80dc3732c6e32c3732d7f4a4b33fc37c243763c370ddb90dc376e48b0dd7e601804f89c5dc3752d8f0dd800dc370dd77c2519849fb53130804753c1fdc25fcc25662b594679176399e7b531095d13d99e8447a27c7a7b0c47e055154f3774572cd6815c5715c5715d751552dc24573cd8f7b4575c8f34c99d7c4f36a0794458702de215c578805515709600370ddb80cdcf7c54c4c1ed1d5287d44e7f3097ca12225fb64958831ee0951e22cbfc25fa529f777c2148d741d8215d0212c8b34c86e374b2090215d131795ab2c95b2c8212c8b2085742c8b25d14b22dd04f80b7888b22f0915c578814b0dd8f5fc3c7217f6b170024a655c75425a55330931cdd845ee094bc7ac11287090ecfb360dd83a2010c43748438318410e0161043801bc10043694666d866328cac24666886638d3819866694c3200806e09c4f9ba2c9ab56c57c24f3c24370df097c58f7c1ee07409299576d9ec1e033890c71cf093d873845eb1cc0f5283b7f4d81ce0f6dc1552f097295a60815769417b95354d5328ca30a4292f9b619866641fb2fa0d2c1765e4be664ec445af02c9cc25315d1e5155754b4b34a4ff6184ec2584598ad02409024751d56b534c70c1477edee51f0960c945290e0edfb59d17225f7178f74fc66345a01d06619866199b8199ee6a0be5e5996946630d215e5f17c579711795e5fc201112009c4f93e2c8b25d1f1674f322db90ddf9c25fb7b5662b4090255766de37c8c7885a91760e7b1ef877094ef097683b831ec45e0fc240446b0962e1272709805217d221485217b9ef2c20d5d93838c66642116420d837095e5f1710ec4699a839d2670212c9743cd724c8376e4373aceb6d4c16881d3d0094c07878c780cdcf31dbec24f008e117ad0a5189f0edf60ec7145df3460293d0292f9470a5840a429c24be0a4be665fb640be6886619990643098459064179485f13b1112009c4f919084b22c9ed63c570dd8f0dc1d0760e83f091d44e1384e570c7319610259c7d9f8c245d7db090ec3b7ad1745dd0095837f62530925308c2c24b70b42d63cc2691a40b4c2569ca60a0c10d842f82951e1262dc934466681191d90d02c76620211d974154553cf090dccb5c01d5c3097dc787204e50dcf31c33c24697d5ca03c9f67df41759f361c93248967983c258330cc3c24c2895257d89301c937d12524c074954b0570910c4374829460f446804c24f71793f445114449c4f9ef48c215d0c47b1f80dccb0dd70074af505cb84dc81414367cc749c8756d9cc2519528f71745dc24d8361d32251748c252d80724d250b5a4309031b46d6edf31b46d1b70928d5328c43101a52f829665ee485ef7b8666a17ec25716100b800242c82115c5715ccb0dd7f5981d839f71d625720b42ddcf30d65c240884122891f56e2114dcd80edc9224892270983db67d093494c263da46d4dc12309c27097cdbb1b5537b953800436f3090a4be885f448466199b81b9f72006e270dd1b932374575a0571b8cb32ca0074a062475424eb13b0931c3031cae024097c1ed489ec7b49d0ec3b0edf922456390b6460937d8070b4b70b4a82a019371b51206d40c6d768155060110d84610290a601c2521198741983a444b3271ab270b2084b315ddd2cc37760375110541475638591c9611c905668721c99a69c761d90a4c1304c008551a70212b4af092ff097d5f87e5d4138e013b09c25fa59d5b59d727ad667b01b7ccad3d4adc241d7e99a839d25993f6d5cf6d02f7b20f699cf8442f7fcc53fcc531530419804c130c25ad5889725c973ecb55fa0d4ac084ac1b06c1b5995469cad2b41b6fcad6a19a1c9f30b075381092ce06638757cd2c2fdeb841770c2240c08b315cf0c0302f43076f090bc4ec25f0130e67b04e1384e131ef7c03a1304c550e6398eb6384e520ae1304c1304c325a6500bfc27091c905880754252c2b5bf6a0751d5316cc2f6cdcf0c0e06cc3084dfe0c0c77adb37ad764c00869930834084c1304c1454ada622ded7416643d71599ecc241b63166599662b50a2b55506c1b3f94c0741b3e81b7501b06e246fc674c1304c186618305fd540701b06c1b414728820d02008694083816025f094c1a0835694adebc25540598113816398eb05985550165d8e60598e1799a61d68669091c909414721c872658e0314300c0306383031528239766cc2f5db0923554021a75517f070e63981c5516669d091d52cc241b7e56606cadc2566815ee6ba0e599f87ade7424726398ec257679c75415766e5902ed8e4c09a7d12b4ae0d25da67cc084adf43fc083804310c4310441478a25e44169d7952d9c10c43415444141b5541b0c0c50c1064c18039954399d53007618c6343971300a918c63438661986654ca305553048d6285bb28415c24a38355305490484906b99b00e0f718047d9c64851000c035e5a752c2709d1ec27090a13a4e826288290a59a4147206dd406db35d82f25c973ec4c1304c754df10c411044136daa104437ac43699a8402107647100dc7145212c003484040100474c048810b351aec2463c25d118df6c245118c6318c43670431885f178633e4630a4a20a466198146687269dbf89067c25762357e2d60d698c9501292400400c0344c8a00ca900c8a348046b404665990a58d6357e844b30a1990a0e483599110a3428a3c25b404a0f7458b2858f048a00541510441478020080317c6200c2709d1e17c621798e1d459530fe0758e0c0304c130c258e3ac4e640150541245012640122a415284bf0553705443c24dcc253f36c416dcdc10d4c370df37c44c25926658d63427664280a0bc70c280a0e00a179288411885f00d5354c12c27090a0f918c63584721c8fa06c1b4a0c5239626b4972b948131d50a46b0a0280a18d0a027615041acec0a0283f466198636d8f9c24f9c25b51989d834fd110df67843c27091060f67869740db105101044166dae00d8d63427c2709107096b8636d309049ec0be0f5a1876692b4ae0d3984c7b1665c5ecc261149991014c3c25c34998e24e1b80990c252669407620902412b24c934991f49b09498057d8076d5ee7b8057e5fa80d26659d2611a0015212409064b096659e37c4342e203510a28ca373db56d05e6399a269307d309139f0599d043d8ec27091a86a6a7098360dc250340dfc849f04dd846d1d21a8f51b46d7b1035a5fa6119a1a86d1b5b501df66d46a7adebc25ef7e0f76806700d1000ce00a028105101046318c63054a0054c53fcc565872380083fce01303a1310a2b4ad681566a18e0fda4649560ada062da4681583082b5b82b59d2c2d02d4602d63d880acc25242b680f719da0610054b5a40ad476902b681a00adc683c040a1990a19e83c697470918dd183d8b73da68447242509698977cc4e1384e06f09631908320c6444838b098320c6dd9083dfc855cdc25f46fde46d0f5638e261572c2611318e2465eb1a9eb7e9f980cd93660d6e709389a44b42b719f6485c32f02836dd0107097d85163ca1049ff0bcc51c9051c92b021f47bc4c7c166599665697522d912a019569f356b092a3098019057ca857d1f3dca83015f2a1852a1ee57d192a0197bf097e196499d2c25b9389f87e019691470ac6318d0e45012048280a028104411040300d13139d438008694e006d662b4750b0e00c1cf3807d6959d200800b9011f5a51f47d6a87d4ddac34c0b02cd3611ec43d347b10f029362709c02c6a1a9a90159130c48644e22a1910643f639a4301d51d815640150a5d51acdf7544324129011f87d5f90220d0201bc25f91c99a7cc2f6cdb35a56932da51f59d7a9b87a9ea7a9f97a9276d20f7f45583dfa4f4ec3bc55835c66b60f7c455c258ec2611c252683190831755688b559a06a06318d0e284152fd046146b7ac4310c8a00cd259dfa56da04c20d6b9ee83875639f30c1fe31dea7a9f91f47d6a9d2c26166d1b4741ed655f8c2709085f46f1fa5cd748360dc260d5d18ec2503c250324d8e86d906de0f2a309c258b681a41986619937054150a0ec0a1a8699006b4040117259deb4ad697adf8599eb2fd2c7adb37adeb49dea6d1371f5ac805fa809957b5f87bdef41217c25ee6a5ea7a9d3674357a9ba7aa177b037849fc7c19080b09855fc735908015f561a0308c05c4a9049902a428634276a8db10403228a9c244ec24975830959b09814b3426060c1b384db87a9ea1f5016945515531c25d2859fa8060285b091f70966d0d1f59d1f6106390d883096460dc260d70f0949a0cc260c7cd5a569566482b049533593fc24db6d8633e5c700c516358d5f8ad7ccf5139810598e63b090c22422d3069a0d7ea0f4f58434dec66f09435bc7d1fa7a9a97ab09340d059d67321680e4310ed67614390e4391a9d23d490620906d1e43d4a83dcc04b1672d0a354c15c2443370663f466766101c599664297b16606d54c2416425e71c977840304c176021fd83c5502cd302f098587dc27090870985dee7d9f6330d0c24d06e975205467f1467b9b703d844ddb46952601df4c25bf57ca847d6e0ac2bc241528d4c10cdc199b527404484040a1993919a7ea0e5518505976415b92f4300c1454c12b71a0d6b40a43d3663a10437098360d6e9ea7a9fc5194659c3b615ba219f05e1787c08645c735a5037e91f49926c2572845ee2a15f6218f0ad538341537cdf110fd8344474c040119983444599d24fce65d8162ed9063b0976c2f22da67b5f183c552709c02f098819163974c25ec85c376ddee03c390e43916c5b16d17218731745d13d9a6106a49b09014e2319192a119065493082b6eca1285b7104dc3e709c24b0484032ce110a3092b41d3ace6059e75d87573cc50c130021303bcec1553443dec6747d1f5745ce0d675d30d5756e8810e5680c42308c1e219ba7c05b16c5b1b46d7b0934ac933898e614a857d854602d0b709c27093185d6a21f7fdfe7d5f10f898635613cc5784da75e309444802013e0353e67309c25d110dee52c2a67db6014043f4621a20705e095597007d0a4d9dd479d5140781e0780cc337e8e21291a24c935755f068910b42d643091c07087dff7fa0c6d11bc2709c27098610e8414a58555805ea085745d214c25f7201607e53e4f9f46d5f50a55a5695a7ddb6c24df7edd3c270948709c25ae1ec781e033651863adb93ad705c309449713086d5c46d698071cc1a57c731284a128c6175a88848a6a20c6d11b580f966ce73192a7f87155da715d577f80b55d3a0882232c3855c684b1a55e0df67c1705cf8604046d7094b3095003361cee33d6f6a4cf1e09a33d195fccf3bd561651a0681a6d1080b5aa3444a1289301c932618d584e73192a8414a585ed52898004015857d56d8f271314f99ac258f4c56063c802018f6d1b456b09669217b1b41ad990a59988066521ed64f0942a0f7f57078d7031db90cd1a2691e2a15b5544a56ce25046d1b47125c930b42d0b5f57c43e580f966f098610e83b09c25ed52898c260163da57c98f869772c95b580cb3ccbf63dd1243091a06867db67dc29019ed6060437f096157e1403373d9b6a1875541d2bcaf1e07866c07c27090b5b35dc4a668e61910331819554fe3cc5784dfe1c557556017ab098058f5f55b63deb839aa4f0f9861eb6edf360d837483e7ae183458f4159c12968464197d89749d2b5f98f6cccb509685357d5f4c95a1112716774c587b0571e1b51e01f7b5a90cc336a8503ac50024094d911200807f80b55e14c25f7869772c99ac258f7adbb7cc3e71e0c83709835370454a0958d7e8e6839eb500646cdf901df04146d52212c27097c57d5f54d7eddc6196815e0f7b5d30ddfd6a85019db4024827b01f2bc1d0ccc331c5e0593a69d78c25a715d57085745d1a57c98f271314f93c3e618439f0c243e71e0c360f0360f67c2154796824c6d192066cd280b4850681a701683894d835ef32df77dc0d7853e08a0e5d8806d1111ddb56943373cc7244eb1407b7605907c1f07d9cc270932c3855d3e4f9f43ccbf63c802018f0f9eb860f67c2150958d7e85d740f6647098895f57db9c2407c24e6809f96902dc24706d92d201aa698573ccf30897d2c956c258647a014f81f5c0af140506ac4b425aa025d8024330cc854f80d4f93a08822201607e55b580cb4c56063d8360dd2360f0361370454ac248a4745d740f6619a6495a906b097b46d7cd1e129a86192bc25fc7640b201117cc38340d022d816a18576422250c7694781e17e024090241d2bc1d140504e9565c01f5003361f09c25ae6157e141ed64f0932d425a14d835ef7c57d5f5fc7640b201aa699677d5704c122654eb7cc504dd860cd9d844c6c25ed475f37ed5909de22f03e5dcd828575044d12c94815cc83cc80680592717e02c5e0dd4b42936774ee33d6f1ec781e03373d9b42a0f7f54d5f57d32df77dd4d7eddc201117cc573ccf331dcf7f9f546f09c25f97fded3aceb5c611c25f37ed597cd1dc243e84c3e4c9e63e5245d531348375807c1cdd72713e034984197d16309c251e754506a4cf1e033651866a1875557078d70325684440d7853e6196815c38340d00897d2c8787d5a9141226a41d5c1a9025364d833c25a909de22f03e84c3e22b092281163d4a175753d8d264080088225f57f0e0383e95d3cc5e4f93e0cc337e97f33cef5c170c24781e19b4689a478587b057201b4444377f5aa615d90891e8053e025f55c8784250930dcf73caf5c160141f97aca15d411491754c45d5d4f6491752f0015d48a12d3e02c36321d739d5515f095f880114ec5f4781e078268cf464eb6e4eb074af2bcc76e4332716774c228397683ded74c8b605a855b09618503acf00cd225d5f24c7091e109425f207d700f97736132798f90458f528015ddac491752f0a2160f30349c270222c8b2c24383e85e3f9b8744437b8684b1a56d5f50a5d1243096d1b4568d163d054796824ce6839eb619a64955f57db9004016a45d3d9d0c260e60d4784192831f463d677d57031dcf7f8787d5a9140eb3c0097d5720100465c292442910cdf10cfd2cc683f8150554b0a99f5e0df67d5a5695a1a06867f09669216704a5a06d19206500646cda906b09c2407c245d3d9d0c258c685fa361a17d4256361455d934c122655f546f09141226a433489751e1094246c05c171184637d0f1904b3a8040102a0a8166d8050101705cf87ddb6c25b67dc297b1b41ad19065f66cd280b5f901df07b46d7cce6809f9c260e60dfa361a17c60e7edf53e5b673a0e7eceb7cc50c25f97fc1d5c1a97c931c24c373dcf69446118900110a4c81705cbe0a59f668666460705e09c252cc2709c2521810dfc2620199485f98f6cdc05a0e284b09c25864af091c1b64b60c7d18f8515764dce839fb0edc264a16837096761131971847090cf096a5f207d70141f97ad556a5991a1a91a18a4852128ca367c46119793f4621a181011b537dfb74c067b581664296649749d2b2141a069051b5484784a6a1a40b70951e10649f50958d7d4f96db097b7090edc264937618337b4eb3ac094d9361e109424af5c1601a0681a0150390a624290a57e2ccdf5b404638e21291a55859469125c4c201f09c24a856d551e1b51e0776d5a5140676d09431da507d702bc04011971b01705da5118461a0681a1556a599344b2520d20dd6034990200a2160f312d3e02f090051d094ff1459b0f83e04cff550110441124c935741a069b41b5711b42d6cd771295b3881f7b5a90cdcf31c09209ec1e0785f850141ab0a4910a446118df24004428150390a1a1a91a057320f31f07375c220897d0349c27036321d7094ff144010040104411144254e451174521442d0b5903444a1281a57c73191033187125c93140eb1407b760590ccc331c1d2bc1d025d8024fd2cc683a804010be0a59f5f8b337ca328d9f2717e02c984197d3e95d3cf090e0fac257e200133fd54095391445d6406700709c24420942557c1a245080b5aa698071cc4a668e65046d1b4330cdaa244eb1401f2bc1d024090244b425aa10cdf10d0f1904b4c81705d890a4296292148480680592713e0357f0e038088b22c8e75545766c3e0f8110445166c010045d640670f83e0fb091c07024c0724c4a1284a065553f82d0b42d024094d81f07c1f178164e8501413a0cc33214fe054150a82a0599a199915b40463846119791783752c58c27091793e4f85e3f9b8114ec5f41104411174521443e0f83e108250940100401
end Sun.OG

/- An oriented state has a parity index and two non-reversing paths of length three. -/
namespace Sun.OG

structure Word where
  a : Nat
  b : Nat
  c : Nat

structure State where
  i : Nat
  l : Word
  r : Word

def inv (a : Nat) := Nat.xor a 1
def digit (a b : Nat) := if inv a < b then b-1 else b
def suffix (w : Word) := 5*digit w.a w.b + digit w.b w.c
def pair (i : Nat) (a b : Word) : Nat :=
  i+3*(suffix a+25*(suffix b+25*(a.a+b.a*(b.a-1)/2)))
def encode (v : State) :=
  if v.l.a < v.r.a then pair v.i v.l v.r else pair v.i v.r v.l

def rank (v : State) := Nat.land (Nat.shiftRight ranks (10*encode v)) 1023
def action (k e a : Nat) : Nat :=
  Nat.land (Nat.shiftRight actTable (5*(k*18+e*6+a))) 31
def crossW (k e : Nat) (w : Word) : Word :=
  let a := action k e w.a
  let b := action k (a/8) w.b
  let c := action k (b/8) w.c
  ⟨a%8,b%8,c%8⟩
def cross (s : State) (k e : Nat) : State :=
  ⟨(s.i+3-e)%3,crossW k e s.l,crossW k e s.r⟩

def par (i l : Nat) :=
  if l<2 then (if i==2 then 2 else 1-i)
  else if l<4 then 2-i else (if i==0 then 0 else 3-i)

structure P where
  x : Nat
  y : Nat
  z : Nat
  q : Nat
  r : Nat
  s : Nat
  u : Nat

def flip (p : P) : P := ⟨2*p.q-p.x,p.y,p.z,p.q,p.r,p.s,p.u⟩
def turn (p : P) : P := ⟨p.y,p.z,p.x,p.q,p.r,p.s,p.u⟩
def rot (p : P) (k e : Nat) : P :=
  let a := if k==0 then p else flip p
  if e==0 then a else if e==1 then turn a else turn (turn a)
def refl (p : P) : P :=
  ⟨2*(p.y+p.z)-p.x,6*p.q+p.y-2*(p.x+p.z),6*p.q+p.z-2*(p.x+p.y),
   3*p.q,3*p.r,3*p.s,p.u⟩
def mapH (p : P) (l : Nat) : P :=
  let a := 6*p.q
  let b := 12*p.q
  let mk := fun x y z ↦ P.mk x y z (5*p.q) (5*p.r) (5*p.s) p.u
  match l with
  | 0 => mk (b-(4*p.x+3*p.y)) (a+3*p.x-4*p.y) (5*p.z)
  | 1 => mk (a+3*p.y-4*p.x) (b-(3*p.x+4*p.y)) (5*p.z)
  | 2 => mk (b-(4*p.x+3*p.z)) (5*p.y) (a+3*p.x-4*p.z)
  | 3 => mk (a+3*p.z-4*p.x) (5*p.y) (b-(3*p.x+4*p.z))
  | 4 => mk (5*p.x) (b-(4*p.y+3*p.z)) (a+3*p.y-4*p.z)
  | _ => mk (5*p.x) (a+3*p.z-4*p.y) (b-(3*p.y+4*p.z))

def definite (x y z q r s u : Nat) : Nat :=
  (u+y-(z+s+2*r)) &&& ((u+x+2*z-(3*q+38*(r/12))) ||| (u+3*q-(x+2*y+38*(r/12))))
def dots (p : P) (i : Nat) : Nat :=
  let t := fun x y z ↦ definite x y z p.q p.r p.s p.u
  let a := 2*p.q-p.x
  if i==0 then t p.x p.y p.z ||| t a p.y p.z
  else if i==1 then t p.y p.z p.x ||| t p.y p.z a
  else t p.z p.x p.y ||| t p.z a p.y
def dropM (a b : Nat) := Nat.xor a (Nat.land a b)
def one (p : P) (i m : Nat) := dropM m (dots p i)
def step (f : P → Nat → Nat → Nat) (p : P) (i m l : Nat) :=
  if m==0 then 0
  else
    let a := mapH p l
    let b := par i l
    f a b (one a b m)
def path (p : P) (i m : Nat) (w : Word) :=
  step (fun a b c ↦ step (fun x y z ↦ step (fun _ _ t ↦ t) x y z w.c) a b c w.b) p i m w.a
def scan (p : P) (s : State) (m : Nat) :=
  let t := path p s.i (one p s.i m) s.l
  path p s.i t s.r

def mask (n : Nat) := Nat.shiftLeft 1 n - 1
def trim (p : P) (lo b : Nat) : P :=
  let f := fun x ↦ Nat.land (Nat.shiftRight x lo) b
  ⟨f p.x,f p.y,f p.z,f p.q,f p.r,f p.s,f p.u⟩

abbrev Probe := P → State → Nat → Nat

def child (h : Nat) (f : Probe) (p : P) (s : State) (m k e : Nat) :=
  if m==0 then 0 else
   let v := cross s k e
   if rank v < h then 0 else f (refl (rot p k e)) v m

def branch (h : Nat) (f : Probe) (p : P) (s : State) (m k : Nat) : Nat :=
  let a := child h f p s m k 0
  let b := child h f p s (dropM m a) k 1
  let c := child h f p s (dropM (dropM m a) b) k 2
  a ||| b ||| c

def slot (m : Nat) : Nat :=
  Nat.rec (motive := fun _ ↦ Nat → Nat) (fun l ↦ l)
    (fun j f l ↦
      let t := l+ Nat.shiftLeft 16384 j
      if Nat.ble m (mask t) then f l else f t) 6 0

def descend (h : Nat) (f : Probe) (both : Bool) (p : P) (s : State) (m : Nat) : Nat :=
  if m==0 then 0 else
    let lo := slot (Nat.xor m (Nat.land m (m-1)))
    let hi := slot m + 16384
    let a := trim p lo (mask (hi-lo))
    let y := branch h f a s (Nat.shiftRight m lo) 0
    let z := if both then branch h f a s y 1 else y
    Nat.shiftLeft z lo

def run (h : Nat) (d : Nat) : Probe :=
  Nat.rec (motive := fun _ ↦ Probe) scan
    (fun _ f p s m ↦ descend h f false p s (scan p s m)) d

def ramp : Nat :=
  Nat.rec (motive := fun _ ↦ Nat) 0
    (fun i m ↦ Nat.lor m (Nat.shiftLeft (780+24*i) (32*i))) 64
def dup (x : Nat) := Nat.lor x (Nat.shiftLeft x (32*4096))
def grid : P :=
  let line := mask (32*64) / mask 32
  let rep := mask (32*4096) / mask (32*64)
  let face := line*rep
  let f := dup (ramp*rep)
  let g := dup (line * (Nat.rec (motive := fun _ ↦ Nat) 0
    (fun i m ↦ Nat.lor m (Nat.shiftLeft (780+24*i) (32*64*i))) 64))
  let p := Nat.lor (768*face) (Nat.shiftLeft (2304*face) (32*4096))
  let join := fun a b c ↦ Nat.lor a (Nat.lor (Nat.shiftLeft b (32*8192))
    (Nat.shiftLeft c (32*16384)))
  let w := dup face
  let u := join w w w
  ⟨join p f g,join g p f,join f g p,u*1536,u*12,u*64,Nat.shiftLeft u 31⟩

def accept (s : State) (q : Nat) :=
  let h := rank s
  let p := trim grid (32*(q*8192)) (mask (32*8192))
  Nat.beq (descend h (run h 5) true p s (scan p s p.u)) 0

end Sun.OG

/- The geometric certificate uses 3,157 starting states grouped into batches of 4. -/
namespace Sun.OG
def unfoldDigit (a i : Nat) := if i < inv a then i else i+1
def unpack (a n : Nat) : Word :=
  let b := unfoldDigit a (n/5)
  ⟨a,b,unfoldDigit b (n%5)⟩
def top (t : Nat) := if t<1 then 1 else if t<3 then 2 else if t<6 then 3 else if t<10 then 4 else 5
def decode (n : Nat) : State :=
  let j := n/3
  let a := j/625
  let b := top a
  ⟨n%3,unpack (a-b*(b-1)/2) (j%25),unpack b (j/25%25)⟩
def jobs : Nat := 0x7ad42fa190167577beb06a58cb039c645c3c1d910be8562dc425dfc782471310f8618b63f5bcf96ec3f4c090290800118c00fbb2a13ecc2897fb309b2050ff47379bee12712f7a1dba319f82764639f7abc8a119ac0bc143003b663ecaedfdd8302286c3db4626c1992961018d7df33231f90b8c0a363bc258bcbea1df389e30bb504f06d83a9f6410f3ca0f4407f5f5c0019eb6bdc2fffef5cddb00f5677182ed18023f367b41004584e015b63c42c75804bdb662aa3f29eed009b12c0f7258423e42cf06cc660c10dac5dc20ff73feafa411fec1cd7a186642024f9c7345b2d92386f2e1d7db1357e5e4305dbb3b35117abfc57bbe9ce5ce2c965ed4811c24b6281053d40362554fcdc9822f5f1f0ab6849c32da0582ebdd1d9708b1021104d05fab3296366eeea0c83f247f0da6f5e9ebaa3fffef7f9dc10f9e75fe28ad7f83c1a7840fa79e36e73d618e262d7ebbc285ffc3b1df35eaad1178f3f57e8bdfb835cc7b60a10a0358dc0de7391aee92684eb7594841572000f93a09530e92276f11d8d0310a79863f55db0b182113abd5095267f45a52c20dea200d21f2a1e104aebbf220def15490e2ee01e18b5a09818d6928cab9add6d078100ff03845af300161d0eed20c232067e610735e79b13800acfde5df9b2e5757426a97ecb30576d2f965e1140a65fd221c57e6aed95f1a2b0df12bc590226f33d6efbceb8158c76a082876058080cd5f942e0c2176eb298e4b08a1b50f7ba03692601518f02585eae2d77823ced95fb0020facbd289363e527d38f019e3841cb1e561e003f32e4e1f6cede48c52ebd23aebc85710aeb52692b98dd6b866a007302504cf8f2261aaecee08dac917e4b0201e26b101002cfbd9df6b043756a1e6d75e2f8e76ccf915df0bf275cd820bd7e014645ec228d5e5ab33a0100ec71645b32a7f54bff6065802b257006adf87ad152036cbd18c0b064173ef4f9f8110cc1480f0217f41425777a3bb19052dd10f62bca8767bc5c7c5aeebdd70c04f17ca11243ccabfe1e4cece08282ea12396ba3d6f22e7323bab7d199b8459d4a502484368f0a617cec89fb22c757d2cfbdde22b07100f6fe89e820fc1753411896db2ec2768af795dc2bd8a5aa820597cf013f5e241d89e422f6300d0cb40906ad187e34bfe47e8ed3820ce0475f792c211b4ecb6186e10ba1738f099f50106012dcef4d6f490ab769624f585091420732bc986dab2677a98ed9dd68c02016ca0ff017190241d8ac6107ddad601fd0b9c967087bc2274b76d918836ecd18ff2c1848e40600eeb9892c3fbd7ca8f0618052f9a0358ff6ded3082a64e611356232d86660cec79db9bd0ccd3eeb7dfe7698c5dd80c99e282e9ad5d8be0889e104b7b3abc147d1c1be2014032dd5095915b68eeadd7a8ead135eebddea80ed4113eef1d6398ccb0fb2cb7b3c9bfff0208bc346aeb1d07776c589d4cbfa913a60f0009f0ee21860c1307b52c495c58c1f9906e7851dd2b73d8fd8061589cbc334c20ba76006c5e08a9bef87c12f0097cbae6a09ed0031eec2e7b62f60b456008e4a63caeb3d89cbcd87be6eb35f7f697a5d160af5d8aad5cce22b9308400f927a34b8187c441881ff4030997e13dc5adeec35d6400f410faeac588b8d1c101aee9492f89e00690c8173c42f1ed412bb783c931c7772ac15196d3e5c0eee08dc01b096516d8b8a077392f55bfebe218ea30630edab375eb0bd1d220abb7339a0a8959a8c038826be987846ef9569fad0d134f03cdf1f04ae629c0af89e88b1b618ac6b582532f87bdec875f7067c85b500a5199e9001821ab35882e0c8f7a2cb4bc7b7bff11fd8000596992f25f26f3f1e83bb2110f4cc1d7bf08780f54ca547a008a3048ac5f20768f41d410b77435daf397608c0d59103e5664c8eeb35278828162eb35c6888f655b34bdc586603830ebab175dbabc5d1f60b68a0d288fb2448c03075332d77802ef91693934514e50565f99ae5862640a0c9098855614ec5e57beb2567b7ac5f9ed6c1735958046599a0ba981884f648168c3975e0b46878e3e49019fa6519640fb85d88f231e3f2f6a0eb8c84177b87de0f52c8f466607e50294c3643af3cadcf88b6ac254ae1e64d6bcb1889bd2c62deee1b50d0255158eb2a040c89045e90c25d922095e0ea6b15dd6cbbf11ef8b16e09c83b722aeb8ec720b27f77a4ee00813934115af9ca5fd3c062620a053c2c6077f60c2c5a57b7ade57ab2bf99e42b28b27a0021993e0401808c4d0076c8a7e65d8b42c6d4bcda012b9a759178bfd5d50ef45da601570c44c20973c00bd0312c8e452201b2008ebb9419bbc5f817cb2140d2ac82638cb5d4584bd005ea4ed5750700ef14f0b18c24b08ba5f7ec3ddd61066505a44f8590d3b3e16a649adfee80f81eb0b7a855eb226765aed3c7e391c9173da6420012dc007659deb3ac40d65da2c4cd787100f7a60bca1dc21508605da83c0ffc02d802c44645fb0a016534b3945fa3bb900df04b990d890c604cf549ef4c0c309c8c0198983fd701a2c7ddf426a710074b7e00b731ab815eb1f40c5946662a23e8053b3b905dcceb5182b698d10d2b0f01e1087c653aeae5d93b18d005c44b98cbb0df1454445dfaf00ec1d66b6504382ed56656eba4773117d192c01160e5671206e9049f39b40995d90c4416c98dab777cbae0062e6c26037044c0fc3ef07fdc416c583885e64f44bf85122edbd40301357b807dd6402f765f09946d095abc098973d810078c591f1ac18b0016b5f802aad741d6ebaeb50c0a3961b03e34416bb5b5ac4c07981a32b710704bc004a081262aeeabdd900f8ecf6e43a58a3b0db8014fd000246ddb1766b60429a82986550cc4c755913d2217a94e07c4005037f034b351bd4e5be6c05d6630b6a76a4460403240bc5fb102940b0bb307eca3fac2c7037e642843bc27714fe8324fedd7eee77d7ac8fb55fcb674e0142bb3984fbc6380b6c541e913f77d432b25000209a016acb81604888c25e9c3d443dc32aa2312bfb57b3b183073c1e7a05984136616efb9de1bfc0837242657f22dfa1362440f655e774092aafcc1a801d564c6c7ac53e8ebf21c40cc3380adb5030effc1f7eaf655b66bb896608b151ea5042353131a25f89021c0a42ec07e123f580d4012260f241b81978abe824cfe317e4e69575daf9a1f94bd6e0018b5157d1b03c808ac0f9df5bf0b76339ad74db8145163eb7f602187695c74347c27a3243219cbf056a32fd4036a13a204702e565c6ebd1da4333283283ce97ddac871182408f57066ef089457a013781d3648cc09c2a08b0e202a0247369083501beef15f73af51599eb83485308ef13e503773e02c5224bc0a2f50bad7a7cea3f4802b8043609c40100aa099d80f4f8cd7a0c1537568f945f279143d3bab30d78caefc7f40ba118533b916582fefc7ed3ad6102eb765fe904f15af031300d832172146bef16852e0e02ba0fa203a0052095f026a075e7b582a23bf57bd141c0eec3ad752540b106640175845b27462cabf597a5c0a81e0601d411e2fb00062ee69ef62f25592cb6f080b081a11eb022f3b710bf21340a134c413437f72fb0c20c6a735f363ef408f87c880d0f85d765c0a07e4d02b605d3021cfea506d74c2e597c70b7397f13b8e653efdb0792b2518048b0f41b7e77258382fb80942de0200ebcc965f2d8f103a430076be6d0017900f5fb8e72781aa26cd73b8d1909ee32634c03deb038200f974bb1376186be2d72ebd545c0e103f38a88278382ed89e0e92ef5906b2f47750000109d004b3990cd120b4094f36b0ac47e3afaa41db69860ec8f5a17e367037cf4f7416f93ee47d490221fd784aace6a4e2d6ceac007b5eb3a1794bb365f8efa4c61baeac800eb0441153bdb269e1ed808bacf31be6b94d61fad040f8e3dc053ce6a1016d0075ef92ccd7e2024256cc0bb5021a2c4e0cabb8b14979f797222f646110bded700bd0329000e7c150906882d2cb51dca0fcc284eb27c1beeca30f86ff8a08481582054062a0b009f07e36f9c01d0e7560b20f50d6d8bf3a7caef7208cab2fe817fa87208b318e838a478d6c8925d795647516d2332d5972f2605882cdf7f1249d00a83b9679d2c8b5f9e2c3e1a26b5f0a7dac0904163c6850f4193002affdde7c91497c4e23207ca00e0020223ce0643b1b0fd39b5d6aaac0b60debd596d1b33c5cb61e2c1753bb78296c979d9b8f892728551c12a6a4b0f14fcf822ae7ca1ec6034208104997da0f35413ae70c0a7af201676bbcc7972f4ac884b0377f679ca207887c5825e4600787911678d8401969f31fd5900edc451a0f2e1020b67334f31d678cec77deac2c350f0ab2c887e090e040835784ff4122cf92fdb42e9e6947c1021d98fcc172005e21c9f7530eb03dd057568c91325ffebcad69232535f7a28a419740488290c7f991609e1246a3fbc0b567370ecefa7c1953d141ea6012604503827b721e8df8766ae0400ef58a14ae1c7888f2d887c2d9f006fb4ee0b81506819843dc6d990f562d03b3567731d91e86eca04ec8908100eb1420b2b09477d4c69de1f2c1e08120081fe6406a029a34744f4be1f834efc8c2493f8379421e0d893c0f0d44e20e5ec7ae8700fb02c165790625ed6bac568a314f619439241ab303a7e26c0f46693fe922ac2af0095c1d209daf7e818310b31e1c0105fbd0354776a06b9ef8c1620320ee3487a133b76b0ec5881c2c86001a08760bb0d2c7fd441985d610ac5f3034548cf30221ac0eac03db83050f42b10e01d2e897796c64de1a139f58719db5f65c015016e334c4cf3d8982bcfc841ff3ea378d610d57f1c0b6d37620a5ea52e6200f2fd316078a3b5de0b30099e2de361c4392c30cafdf7baac0504c63cc5215c24600464095dbb4f53415e07635e6f9c2de47e9c576de0069ef54107015c0539f3169d575c6ec4c79f1262cf0804a80893c7c7ed6414454310205e9a28f0765aea0162c020574641c0089c4ac1f61147176f8be118f0921b270702d1e2b3c4cda8a33184adb31e80d6f80016e0fc6786a0ed579b3eba7c801ee5ea3ae16ce3afb049a707715dd0b128915adbb7cfc3e4c56030e07b46bb684a8b29c17441f18028c081d57af32414903725e099b25d9fe7207684003ddf7c08f015600e1f20c0446644ea787908959cd82049c06b30367da8413c09e0a3859c0201468b8eda128000a966e3e1b08104395f558f2376dabd1176912111990fff5e0532fbcf7621603beb21277f2f4141480f42782a0dc5715bc667bfa14f9e29acbfcd381045dd9be26233eb0488bf2d0864fc3d9c5140bef7b26ba1846992b95a381283574bb23d4a002cc82fbf515d8b070dd5fc17f107bb2b9d62bf9b01fd0739eb8401b644ac8dc777891182f203a80212d4e7d6e3b1002c08ca217214e44b58bfa7969abb96150fa1056c3235f258daa7596b5956f611e9190afd05d7030bbcf001e7c279b08e773af2780b28b5776ac0d388a63b5e7b000c0ddf013547e14101ddd8bdf7231a51bc6002c6063d83c6031201ad79a4b2a844510e159f60eeb400330975dda95068d304258d2fe65950c0260fb9ab99905bd86010f02a5e44bd8360d8bfcc761090a81e801b00110abb7abe3af077de7951e6414dc3d70b2178599cac9568ad301ec2fddea98c8b65fab28c97890f31486fc119572f59ce841e4c121b07d76f0067b3a08a33762407cc89bbafd79e80a25dd492bb7d7207659352e9922f24e5c4c494b20190b33097e3ee87662541c3e01036297606f73bb31e3754b9a60618afb258c4fe559403ecf0a5daa8d889329200d30231d9cb29e60aabcd075c007c031825b20f0810f7a3230d4769406716320f301e4895a777006ed7a1311601b22b2de990b056336b0ac7c8906a11e8fab585c0b2dce7412ac0d9afce75fc001e0e3805e650407c47ebb248788203ddd4e11317a26075192face621f247643ac107001764cf892caed3638a4e381be025628dc000f36cb049648507945612e8e57ecf875894bdff03259a9d83baf627990ffedd7890ad15320ef1f9ae7bd02a219c20d400c37a022dac3e73ff614820de802d00c0776402f975f2fc8d39e29ddde80ad45eb0aff06440f4f0930f9741966aa0d4aa0ed36512e395a959cc0541be4864da0424696b0fd76e40319971111a77bc050589e883e1fbc44202520bec004a47707abaec1605a4d5413402415e31a62f3482ebb61ad07244fdadc7286af87185e3ba6020f06f171e2ea678dcffad9248fdd129208f9eae3c4b020c127c24de77c794a2d742983f4b61f0be73362007781a61d85dfeac95ced82099de009dd5e984f6851b0f4606ccf5c4176405cd3880ca754aadef22ed06d0444008e64c2034c523adc37656022993e8fe976fe0221871819f1ed8439c1b48a75cfba400c7542e4f601a269b3e6801c5dff9d960b593d35f2906604a6824c23d6ef7c9ccb204821706e96242e47776cfb198188b5f0fd00485db82fef00e00ecc196b17275d829ec1bb3e8c5f70bcf20b300087b8e1ad9dcb89da83d20ef5d6a88b75cf44b245128f37034cf4a016fbf3d7e880ae9fff2daa1ee61d5c7f13ba764a800a03d32d9575a601b59348f5b5d6c2d91fc0bd171ec841b414c885d81063f3c61a04e55dae2235723672e5ddd9ce204f8bf15dde219178b69db216cee4885eb1f27f8f017885e2d6d75def9d1808813b0f6403f1dae2c3604463ac4433b21e629a29b805ab24c131e063d785e77f7ab60bf593d88bf7eaa0a7197302cf599442f84f389ef02eaf288134bc517e22048df9facba1e9812747682fad76cb9ee014d0ec6666c01a99258bb25b642a15f26aef61e043c18133833802b4b905668eaae5da020d165dbb015ce906adf9a01255bf20d2972fe72a1f68ed907cd2f1f7f20fcac7c22d38664eb1034e93f9a5ed19f4dd7c12be0f1a3f404812f1c60feff1b3ae2ec711a0054d67c674b7a5e0a797be01397d9207ed95202b458a228e8442098d0214f2700bb2fe17a1c03fdf9c8edb1b680e6c757101d76a99b140b38cc725e9a9618598a31271e26d1f17ae4816a22cbc03f00f3019cb8089a430625d86202161cb2e75be10511f4c806559b20cd96f8c12b1e02ed8c775ae6d7f0efaec483ad01655e4e2b3c12e6f5eb59e199800ef10fc44860568ea635efef9e3399adf7116004e167840a701b85679edfea9d7ace05b590f8002584627b0430878fcd70efc0052926677d0031de3b0b12175e0a6c61b0c43760105d008b0b0c229da6e985187f325522455f01ae3f15a423e400700eb10c6c1c9798b32e5b8a0b6095ab1f55bbd03a2080c0d725500b656f6ade61630ccfc771ac5f7ebefab81142cd264d8488b35910175caf9ad993b8bf21a30b29c931befa5eeaf8fde7aada510dc0119642409000a04e49ebe3f8d78c804634e6e6dd229423e0418818ecd24ef5403b0f59614000a5dd409a912ae08d45fd83c8758f049406d89f9202901497ae020222a82131e8f8f87151c201062241bf0f04bd5579231ca5ace06348cc11cf5a8f004e03f3ddd232e0add6d6901c14decb7c765133d7d7eee8c1122c665f98477e0d984605b07063586f008516c4b28882cbc3f5ea0f0a5e63138c16ed9da09573dc100644781e5fb0e67648042e094c00f132421f83c301887f4244c20688c3d8315a74dd8f858511a4087054380a96621021403188771eeb00b9e70c1d922a21fb5e39858f132e20084f540ff0762bcd578eae4b5a7601807c30f3f5a54ffb600c3cb21fb006d16210c4813b0c5206650fc07bc4eb900ac885b5d72417a0a380da5a3b0561842c0df15c0554482aad4c5dc6efe9e06101f16099b7c81abd33cf9e358de5e2eaf668203d60683ea70fc81fb1ea7c0d47df643da03e8a3f81e59ee596b04eb768c45edda866e9639c466736c06b8199f002dd81c11d1d5e1e5c02fe69312be1fc83bc3ee20338b9b97148197257ba8a07790832583efcb1f8b3bd91efe04416208754121ac39451708c47baecd0006487a75cb43f4c77a678159f303ed8383d4512884bec79e8f685d7eead9e018ee513f9078c812bd23ce0429c1e1989d5610e020a0433e070b9e1d6de933f2a7c3443c200180b181b79c89946841265283da59a1c0a36318461601404941742fdb98ce3fd516ce1e300223c68082014fc1363e67146ec79d832beef21a1a5ec6fb87f628cefc61f78b2628292b0320703f4e119cc290167079c75e4cd11fe1030b5c683dc866766a2586902758003bc8115c48d058e08c95aa0ca6ddfb8ebb0bb7069877b3cfe7614f8a73b0e748610000f6006bdedfffef0b9d540952
def geoIndex (i : Nat) := Nat.land (Nat.shiftRight jobs (15*i)) 32767
def job (i q : Nat) := let n := geoIndex i; n==32767 || accept (decode n) q
def partBatch (j q : Nat) := job (4*j) q && job (4*j+1) q && job (4*j+2) q && job (4*j+3) q
def batch (j : Nat) := partBatch j 0 && partBatch j 1 && partBatch j 2
abbrev Z (j : Nat) := batch j=true
lemma certParts {j : Nat} (h0 : partBatch j 0=true) (h1 : partBatch j 1=true) (h2 : partBatch j 2=true) : Z j := by
  simp only [Z,batch,Bool.and_eq_true]
  exact ⟨⟨h0,h1⟩,h2⟩

end Sun.OG

/- The 24,576 angular cells and their packed arithmetic. -/
namespace Sun.OG
def fixed (i : ℕ) : ℕ := 768 + 1536*(i/4096%2)
def fast (i : ℕ) : ℕ := 780 + 24*(i%64)
def slow (i : ℕ) : ℕ := 780 + 24*(i/64%64)
def field (p i : ℕ) : ℕ := Nat.land (Nat.shiftRight p (32*i)) 4294967295
def gx (i : ℕ) : ℕ := if i<8192 then fixed i else if i<16384 then fast i else slow i
def gy (i : ℕ) : ℕ := if i<8192 then slow i else if i<16384 then fixed i else fast i
def gz (i : ℕ) : ℕ := if i<8192 then fast i else if i<16384 then slow i else fixed i
def gridField (i : ℕ) : Bool :=
  field grid.x i==gx i && field grid.y i==gy i && field grid.z i==gz i &&
  field grid.q i==1536 && field grid.r i==12 && field grid.s i==64 && field grid.u i==2147483648
def piece (a : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i t => t && gridField (a*768+i)) 768
theorem grid_top :
    (grid.x >>> (32*24576)) = 0 ∧ (grid.y >>> (32*24576)) = 0 ∧
    (grid.z >>> (32*24576)) = 0 ∧ (grid.q >>> (32*24576)) = 0 ∧
    (grid.r >>> (32*24576)) = 0 ∧ (grid.s >>> (32*24576)) = 0 ∧
    (grid.u >>> (32*24576)) = 0 := by decide +kernel
set_option maxRecDepth 12000 in
def piece0 : piece 0=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece1 : piece 1=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece2 : piece 2=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece3 : piece 3=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece4 : piece 4=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece5 : piece 5=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece6 : piece 6=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece7 : piece 7=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece8 : piece 8=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece9 : piece 9=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece10 : piece 10=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece11 : piece 11=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece12 : piece 12=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece13 : piece 13=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece14 : piece 14=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece15 : piece 15=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece16 : piece 16=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece17 : piece 17=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece18 : piece 18=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece19 : piece 19=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece20 : piece 20=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece21 : piece 21=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece22 : piece 22=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece23 : piece 23=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece24 : piece 24=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece25 : piece 25=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece26 : piece 26=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece27 : piece 27=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece28 : piece 28=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece29 : piece 29=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece30 : piece 30=true := by decide +kernel
set_option maxRecDepth 12000 in
def piece31 : piece 31=true := by decide +kernel
end Sun.OG

/- Indexing the remaining states. -/
namespace Sun.OG
def dirs : Nat := 0x3a69e920ae8026d58010017dc17001000014310000080ac05801000014a500030e024c68043900950082500000001007586000018006800000500000020c0041f000002288001a22c432ce000e474000500000087f80002203c0280300400c3700005c04c65800000000000093126a0001e50540040a000008a90000000380840035f000019dfbdc8001921e3f47da0002491b000000058000a600c00000000030018000340a80001401a0380007601a0906a80802c000289713301400400000001c1500c51c0000780103a055a700200a004578de00ed04000020040000107f01e0001581600001c0b01e012004000100060840100016c308028130121c80b017000000000001700a88412e0005700000200a6ec2e00044c8500005d514014010050780183580a000000018000260001200100c0000083801e0004a84100e0940404201a008088120001880280000203c0e01200002400198002000e28c0176020028000000000000000a00000000028000030000341240180002e0f01800000004c0003301000000000014010000000201b80604d02000880800032000201b40100001c8441c602c0180005601801000010008030000260080080200a000008400340001f00000000022800072048050070120041f80000000002002000000000000000003f8a20640f11b801002a9000008006004040050000000400502800c0000000000c0000205a184018000040380580100a00407000000160078000000000011127a564000000001242720802a1082a80002a0240001000c00002800004040010040240000002802c0180782000007c02800022000000000020001880e00000458800000008010050000480007000402c1c821000000080000400040000d0060080400400a00c008020000700000302c00400000000000000220080080180000212c2906c0002fc688f10000000182007c080ec000038010120080000040000601205400000006008000010040040000800002c0080b0160140f00709200c008000060000d00d01200415800004008000060000002316c0000644f00000e00000000004000000080000140181200a0000080000001c070020000080481702e04402802006000000000300400180a000098148000d2268000010000000086900000c0080100c0140000000000400001000000000070000040081101e0080000402e000000000160000000302a014000000000040100006e140030060100340d90000001023003002064020100020080780000e00800000002004038030000000080101a00c0c00000201802007006008020050120180581502804400041094000430000080000001800401c1180c000000020000000000000000000001000018004010000000000400c014000048100000100000101c0080000601c00003002000008030000b2004018b80181880e0100400000c80b00401004801002028000000020080000000600c06008000000038070080180b000010000040000000080200000005c000000000a804080000000030000000040200e00400400005002014000020000000080d004000000000000000500500a0040001a0060600280000001c0000000000c028000040000e00c00e0000300603800c000000020000080000001403801002000008000000000000100000c00008
def codes : Nat := 0x895a190a8b151617cec9641f50ea57894b90d9c29d7aac866f9b59076430d49d90babd1b209a23c63b5f47e4287d1a1881f45d117254e95eb520641725464a8830e061b4ae6e0792b886177058c78094ab8184ad6637c62ce4073e3e95992b2a5644ac7900720018d50c0cae5d5d02b953e26633cf7f380463bda8758ee18b40bf52ba8f849f0895cf2b9a572ea1395a030cd2a3cacd24e2c734937926e4a8217a42f4253756f0addf5025d98bb2f69758e02b71bb26307d2960c1dbb1f76398dcb1b8636ec6d98dab1b456c95b625470c110ba4627a55edd80ba6d43de218573b7c584948c4acab46f90624aeb3ab574a0093feeb1e3bc7c414326e92572b2487438c5fc8bf89546620a86063b0631eacb31d6987bc7575c3d8c4aafbae1848a5591d096243eabd490e986f0b134240c366372c6e38dc02c1b7b762eec5db1b5ca7ca17f42fa841ca78a176f7d05e7d0b8179adea61fe56f762cec5992663dde94d729a85e18bc217622ec0c238bae6f3f5ba42bd0baad3735b96b7256e36f2ede59bcabdca5608de488fc98387b8ade39bc6dcd4d353a6a125c05650ac9a6934cf182c623b732b1ae635b3cc9a65d256376b0a86478ab5be991c67e92945ccd0776ec4605cc0b18151726474ab55ca38c68d28d9ed13da1171741a556d4a3055b02df88e2ca2c945728aaafcd5a8ab03554b190d695879a14c5baaa4867b2c9211eca3750a0bb5a2cbfb0b683c765fccf1ca4793c6edd19ba2bd875575414187cd4d9877ac3d955a30f4d2b7a5692352469a8cba55b4aae95423350ec28180b54875b72f9eb649eeb976f5a45a68b4cd28f59eb17e8b482f9a45f05a29e0d230c5f2349d545cacdef57427c84f8a7c340527e1ce8c93b70e4d8659deb48869108bdae2e4164ec312803e92522c3401026f3d3a7a72f4e1e9b84d954e8135d53930b56168a9bd85904d16deca9ad5352a69937f38f64a7c8bb900f0db619b413d936e130e066978f229b26c88a5c9b0935e4521e66bc1377ccef2552abb186d549039b141dc33b852689b6ac9a06088db4981d9138603ebf2db66a4005f6cbe557569db8b8b076d9511a3e0b8625d961a41128c4ff0d14ed6e859b852c1d583a5c49092f25c8bad9da49f7d5773427627060d47678ece848c6d3a2b32ae9c96447965d30883cfaf0907898887dc91fd16ada4312c68b29f4c2aeb457e8ae3b0ea804ec2e24f3b062acb12610ea3aff0c5a18ac3142e58a258554c3103aee5c9cebac9032e488ecc22f045d53dc75b8b8a689c153fa26822b6898926f700ae00a9e37950f29de53239a9efc75764968a9092567567444cf773aac8e414d968849ee5a208ea8238a53582a08b7a843753a475254e84f67dba4d9567ab6dcf6ca4d9454e46d942162d9376c8a9c32dc6a7067a51d369e908d50e99b6439e6f3cd85270a643a5a2988b6c0a4991ef3cb8e93909e78f64271e3cbc7891de8cf517e22ca212b23a9e3890922d8c738ce8c908e2d84f1a9e349d1439867048b46676f85470a8add35ba5b7496e8e14f83f607ea59e14c6c8de2d7e41eb3b01d0007daa618b19cf0a9e133c201f3a97e52faa5f2dce5b9bb6fd3c00b56c286c3aa5aaadbc428285025a99e1ec8c291838731e1cbc38786ef0d882b83d0079ef0c94b1a962785e3fe47cca95e7856f0a84efa95a52b385684c2bc240746d77081fa952cdbd9d2704d6747cdb5097b04b5abdb6ad6aece5d9032c28f9fbb3f6e7ec912f5472d41da8290f40e6a448cecb8496d70276435be848f091ada0486f394b221aa85e7d8cfaf220a702ce04aa0b9f48e4d9018a94f20ea0db54a4a9f4d6a20c7cdfd9bf9063148ba91620160def3e09008391272204dcb597136f20984dac1a1a9cd5396a72421c38f6d634e3cc77938eed62610ac2148427084ad8fb583b63b083ad8daf3d84171daf39e5b165e70d5f9abeaefa6a176c42100af1438b59cc5a82a8a65de2a290b0ec1f883ef39f47ea5aff6ad68a74e1f35561f9d07b9780833e38716bd5aa79c4383ce3f14b04daef451c8a344be897c5062ed454178f5a9cc5076a7300fb512e657da0ea8fb112df39684b6bb43767b6b76d6e41cc1e920c7176e896412c657987d12207440d3929d9783129c8f391a722dacbb5953908aeece4005e6bb2a3f8b52c6a571fb8aeac17ea83cd49aa0e417ac16d5064ae6c7e42b960b89128e63d1eee8938ae2a24cc15582a47b8c7a712631e963ccc7a382b66ee20b19bfc376b1e48acee629447488e4dfac78c829f0538dd59baa69faa175a7d95902b1e247b6aa1be8daa4d3d1a79b4f2da9cd2e4ac2ed4b4445b52511002c9da8d69eed3d5a79b4f06f4ad3b54381e5ed2a4482da711206d34d73e8900a85e23faa16b4cd3786b9d973a8f20cdd9698f3755424a847508aa10e6e52aeaebe4476e6e12ae2b998ab7bac67564239a6e488e49b8f9a3a6e28f141e263c49a4c156211b40a5b68c08d7da2d9a0846a0f08da2423450ef6d0f43b9b4350ed0288050eb8f81429b912a9023141408ee85c6f36a66d415259b4cb949728c7592a411d5d726c755370022c813853df36fd045608a21bfa7b5044765f9b774ff022713fb08a4a7a51d0e9e8605cc0b74f3702ce058c0ae86b50d66054b41b814a07e6050434d68210d21b47049f80fca86d985d9423ae6cc147314fbf4dfb01b27dcb3f303a6cfbd9f681cd1c9eff3345c8df808e443ddfe15c1686269b6ae08a74b4e91a28a18342fb4e81d3e5335a66885e0435822736671b9cd989b306886d10a37114ec043f4e34d8eb42c6856d0a8a72eda310b5b5a8a70885710ace98442a1b1042bdb4ac7456cdd1d102134104e646040e08181029b041d0166e0100ec8367ffb0816ec409c429566c073fd9ae107607d80fa94bcd65a07ca36bb3f01066b72668e9afb1ce36680d7c3a43d5c8e90668ad352426e84d8a5481e003b484c80ec661ca6937f4f62c212c80f9341acbf5342d8a49da072aa76642471ae04066c4bcc16e879d0e9494292798193aeeabb5b3333b6355c06580c91aa2353a754d4ee9d4b51e6979358a9d38d61e8f828ffa05f2f0469cb2781fc59e640530348b600d551aa9a622cf1698794705aed4c3071039fe73fae7f2fcc946803357e580cc5f94806e38772e32d5bbf1e9ca83e865c1d8269c99392c670bf0fb0399ce466c28a6ce643e265bf73c34bda97ad2f428979ec6fbcec000f7e511b5fc8dff1bfd96c75e74017d7e796b5380a0c328777d780b6016b993669cf5e14c98beaf6422fb087a8b20b31fb382942c2857323a9689428a59f1913295e595cb2919019b907960f2b4b18d2fd2c41b9acdae634878e282ee6a6317b9a7a5709b6695b52b5412c503904a64b541258fd71eac6220274501af9926cb4114ff7b1c833525a1eff69fecbfd8c597ae9cd1eeba5cad2e63b2b3bfd027e6e62b10313f040ef868f0c2e160989f848af7fd8cda4f917cf5ce397a40d63679fdab32c27be81989eea6a51b2e1d483a8875059c84f596716545ca89950d02cacdebdabae16c51b9629852cc69028bf9f0e7c9a01fce4bdf7296b341ca4eb780e6c1cd75bab944a47efe45020e4fed6de67e4cfc19f7d6d762006b63f78a4af2f27279cbf68b9280c933813a6a457ad675ac32f365e4cbc46adbf680e14e4d1012b9321aaa806ccee3f60d6941c0438045b38b6516c75a245af593cb2746a3ac9bc21761b437f86febd6e4deaf5aa005bd3e66fcce22c8fbd5e670726f64dd0de37aa9965521f721602aaf52b908014f7a3963fc58e71eafd1dfa3458a0dc2b1e22c399a50134026436e86dc58e21b6836c9fe84c554815635e0e3bcfd7852c22135758cb76c4ccb06cc8add15b4fec583c65452ebd950261858b4b166e845ce0b0676fa0fe62610b64a9839306d81ca3c233dd947b28e973f7972f2d9336aeda4cd16221fbb4bff5d70fdc3f0c32e67ed4fda4b905877466a89e4b75969f1419c4a8cdd19b92e18fd42c3064aeb0bb56619604bce1a480250690584eb099612d1bbd584975cfc42c18aff15f6560a930c261778eaf1cde3896772cea2923edd8a44fb6e8d43ed9c8e791cb238d7c770fb5f8f236a5b63ee113f3234e468194664d4650cb243ed064c400c8018d53e7d8c64eb23c7d81aa68c9432380cb745ecc9232347cb4c8cb548c4e225b6fad95ef06507d66c8aabdfea887d5e7d62efa5df319077768c885dd8
end Sun.OG

namespace Sun.OG

def index (n : Nat) := (n + (dirs >>> (11*(n/32)) &&& 2047)) % 1604
def code (i : Nat) := (codes >>> (15*i)) &&& 32767

def mer (l : Nat) := if l<4 then inv l else l
def lat (l : Nat) := if l<4 then 3-l else inv l
def repl (w : Word) (f : Nat → Nat) : Word := ⟨f w.a,f w.b,f w.c⟩
def east (z : State) : State := ⟨z.i,repl z.l mer,repl z.r mer⟩
def west (z : State) : State := ⟨(3-z.i)%3,repl z.l lat,repl z.r lat⟩
def rev (z : State) : State := ⟨z.i,z.r,z.l⟩
def shift (z : State) (a : Nat) : State :=
  ⟨par z.i z.l.a,⟨z.l.b,z.l.c,a⟩,⟨inv z.l.a,z.r.a,z.r.b⟩⟩

def all3 (f : Nat → Bool) := f 0 && f 1 && f 2
def all6 (f : Nat → Bool) := all3 f && f 3 && f 4 && f 5

def weight (z : State) := rank z*28125+encode z
def geoSet : Nat := Sun.Bits.shiftTable geoIndex 3160
def has (x n : Nat) := Nat.beq (Nat.land (Nat.shiftRight x n) 1) 1
def lower3 (h : Nat) (z : State) (k : Nat) :=
  all3 (fun e ↦ Nat.blt (rank (cross z k e)) h)
def lower5 (h : Nat) (z : State) :=
  all6 (fun a ↦ a==inv z.l.c || Nat.blt (rank (shift z a)) h)
def basic (n : Nat) :=
  let z := decode n
  let h := rank z
  let g := h*28125+n
  if h==777 then code (index n)==n
  else Nat.blt h 777 && (Nat.blt (weight (east z)) g || Nat.blt (weight (west z)) g ||
       Nat.blt (weight (east (west z))) g || has geoSet n ||
       lower3 h z 0 || lower3 h z 1 || lower5 h z || lower5 h (rev z))

def many (f : Nat → Bool) (a n : Nat) : Bool :=
  Nat.rec (motive := fun _ ↦ Bool) true (fun j b ↦ b && f (a+j)) n

end Sun.OG

namespace Sun.OG
def GTests0 : many basic 0 375=true := by decide +kernel
def GTests375 : many basic 375 375=true := by decide +kernel
def GTests750 : many basic 750 375=true := by decide +kernel
def GTests1125 : many basic 1125 375=true := by decide +kernel
def GTests1500 : many basic 1500 375=true := by decide +kernel
def GTests1875 : many basic 1875 375=true := by decide +kernel
def GTests2250 : many basic 2250 375=true := by decide +kernel
def GTests2625 : many basic 2625 375=true := by decide +kernel
def GTests3000 : many basic 3000 375=true := by decide +kernel
def GTests3375 : many basic 3375 375=true := by decide +kernel
def GTests3750 : many basic 3750 375=true := by decide +kernel
def GTests4125 : many basic 4125 375=true := by decide +kernel
def GTests4500 : many basic 4500 375=true := by decide +kernel
def GTests4875 : many basic 4875 375=true := by decide +kernel
def GTests5250 : many basic 5250 375=true := by decide +kernel
def GTests5625 : many basic 5625 375=true := by decide +kernel
def GTests6000 : many basic 6000 375=true := by decide +kernel
def GTests6375 : many basic 6375 375=true := by decide +kernel
def GTests6750 : many basic 6750 375=true := by decide +kernel
def GTests7125 : many basic 7125 375=true := by decide +kernel
def GTests7500 : many basic 7500 375=true := by decide +kernel
def GTests7875 : many basic 7875 375=true := by decide +kernel
def GTests8250 : many basic 8250 375=true := by decide +kernel
def GTests8625 : many basic 8625 375=true := by decide +kernel
def GTests9000 : many basic 9000 375=true := by decide +kernel
def GTests9375 : many basic 9375 375=true := by decide +kernel
def GTests9750 : many basic 9750 375=true := by decide +kernel
def GTests10125 : many basic 10125 375=true := by decide +kernel
def GTests10500 : many basic 10500 375=true := by decide +kernel
def GTests10875 : many basic 10875 375=true := by decide +kernel
def GTests11250 : many basic 11250 375=true := by decide +kernel
def GTests11625 : many basic 11625 375=true := by decide +kernel
def GTests12000 : many basic 12000 375=true := by decide +kernel
def GTests12375 : many basic 12375 375=true := by decide +kernel
def GTests12750 : many basic 12750 375=true := by decide +kernel
def GTests13125 : many basic 13125 375=true := by decide +kernel
def GTests13500 : many basic 13500 375=true := by decide +kernel
def GTests13875 : many basic 13875 375=true := by decide +kernel
def GTests14250 : many basic 14250 375=true := by decide +kernel
def GTests14625 : many basic 14625 375=true := by decide +kernel
def GTests15000 : many basic 15000 375=true := by decide +kernel
def GTests15375 : many basic 15375 375=true := by decide +kernel
def GTests15750 : many basic 15750 375=true := by decide +kernel
def GTests16125 : many basic 16125 375=true := by decide +kernel
def GTests16500 : many basic 16500 375=true := by decide +kernel
def GTests16875 : many basic 16875 375=true := by decide +kernel
def GTests17250 : many basic 17250 375=true := by decide +kernel
def GTests17625 : many basic 17625 375=true := by decide +kernel
def GTests18000 : many basic 18000 375=true := by decide +kernel
def GTests18375 : many basic 18375 375=true := by decide +kernel
def GTests18750 : many basic 18750 375=true := by decide +kernel
def GTests19125 : many basic 19125 375=true := by decide +kernel
def GTests19500 : many basic 19500 375=true := by decide +kernel
def GTests19875 : many basic 19875 375=true := by decide +kernel
def GTests20250 : many basic 20250 375=true := by decide +kernel
def GTests20625 : many basic 20625 375=true := by decide +kernel
def GTests21000 : many basic 21000 375=true := by decide +kernel
def GTests21375 : many basic 21375 375=true := by decide +kernel
def GTests21750 : many basic 21750 375=true := by decide +kernel
def GTests22125 : many basic 22125 375=true := by decide +kernel
def GTests22500 : many basic 22500 375=true := by decide +kernel
def GTests22875 : many basic 22875 375=true := by decide +kernel
def GTests23250 : many basic 23250 375=true := by decide +kernel
def GTests23625 : many basic 23625 375=true := by decide +kernel
def GTests24000 : many basic 24000 375=true := by decide +kernel
def GTests24375 : many basic 24375 375=true := by decide +kernel
def GTests24750 : many basic 24750 375=true := by decide +kernel
def GTests25125 : many basic 25125 375=true := by decide +kernel
def GTests25500 : many basic 25500 375=true := by decide +kernel
def GTests25875 : many basic 25875 375=true := by decide +kernel
def GTests26250 : many basic 26250 375=true := by decide +kernel
def GTests26625 : many basic 26625 375=true := by decide +kernel
def GTests27000 : many basic 27000 375=true := by decide +kernel
def GTests27375 : many basic 27375 375=true := by decide +kernel
def GTests27750 : many basic 27750 375=true := by decide +kernel
end Sun.OG

/- Sparse lookup data for the final two extensions and their axes. -/
namespace Sun.OG
def depth : Nat := 0x400000000000000000010000000000000000080004000000000000010000000000000000000000400000000000000000400000000000000002000000000400000000000000000000000000010000000000000000000000000010000000000000000400000000000400000000000080000000000000000000002000000000000400000000000000000400000000000000000000004000000000080000000000010200000000000000022010100000000000000000010000000000000000000010000000000000000000400000000000000002000000000000000000008400000400000000000000000000100000010000000010000000000000000000004002000000000000000000000002000000000000022004100000000002000000000000000400000000000000000000002000000000000000000400000000000080000000000000000010000000000000000000010000000000000000880000000000000000000000000002020000000000000400000000400000000000000000000c0000000001080000000000008000000000000000000202000000000000000000000210000000000000000200000000000000000001000400000040000000000000002001000000001000000000000000000000000000000018000000000001000000000008000000000000000000000000000000000001200000000000000000000000000000040080000000000008000000000000000000000000008000000000000000001001000000000000000000000000000000000200000000000000000081000000000000200000000000040000000000000040000000000000000a002200000000000000000000000000080000000000080000000000000000000000004002000000010000000000000000000000400000000000000000000000000400000000000000000400000010000000000080080000000000000000000000000000400000000000000000440000000000000000400000000000000002000000000000050000000000000000000000000010000000000000080000000000000000000000400000000000000000080000000200000000002000000000000000080000000000000000010000000000000000080000000000010000000400000000002000000000004000020000000800400000010800000180000000002000000000000000000000000000000080000000080000000000000000000000002000000000000000080000000000000000000002000000002000000000000000000000400000000000080000000000000000010000000000000000000000000000000030000006000000000000000000c00000000000000000084000000000000000000000000000000084000000000000000010880000000000000000000000102000000000000000000000000002000000000000000000002000000010000000000000000000000002000000000400000000000000000000000000000400000080000000000000000000000000000000400000000000000080000000400000000000000000000080004000000000000000000000000010000000084000000000000000000000000000400000000010000000000000c0000000000480200000000000000000040000000000000000000000000000000000041000000000000000000000040000000000000000040000000400000000010000000000000040000008000000000000000000000001000000040000000000000000000000000000000000008040000000000000000000000000008000000000000000001000000000000000000000040000000000200000000000000000000000000008000000000000080200000000000008000000080000000480000000008600080000000000000000000000c40000000008000000000000000000040000000000000000000000000000000008002040000000000000000000000000001000001002000000000000000000480000018000000000008000000000000000008000000000000000000000000000000200400010200000402000000000000000000040c00000000202000000000200000000000000100000000040000000000000000000000040000001002000000002040000200000000000000000000011000000000000001000000000000000000000000000000000200000000000000000200000000000001000000001000000000000000000000040000000000200008000000000000000001000000000000000000000001000000000000000000000000008800000002200000206000000000000000001000000000000a000000000000000000080000000000000080000000000000080000000000000000000002000000000000080000000000000000000000400000000000000000000000000000010000000000000000400000080000000000000000010000000000000000000000000000000080000000000000020010000000000000030000000000000000002000000000020000000000400000000000900000084000000400000000000010000000000000000000000000002000000000000000000400000000000040000002000100000000000000000000400000080100000000000010000000000000000004080000000000000000810000000000000000006000000000000000000000000000000002000000000000000000080000000000000000084000000000000000002000080000000000000000000000000000000400000000000000002004000000000000000400800080000000000000080000000000000000000000080000000000000000000000000080000000000010000000000000000400000000000802100000000000000000000030000000000000000400000000000000000000000401000008080000000000000080002000000000000000000400000000000000000000000000000000002000000000000010000000000000000000002000000010000000100000000400000000000000000000000000000400001020000000010100000000080000000000000000000002000000000000000080000000000000000000000000810000000000000000400000000000000000080000000000000000000400000000000000000080000000000000000010000010020804000000004020000800000080000000880000000000000000000020010000000000080000000000000000000000000000002040104000004400000000000000000080000000000000000000000000400000000000000010000000000000000002000000000001080000020800000080000000800000000000000000002000000000000000002000000000000000000080000000000000000010000000400000000000000000000000000000000400000000080000000000000000000080000000000000002000000000000010000000000000000002000000000000000000000002000000000000000400000000000000000000000000000080000000080000000000000000204080800000000000002000000000000000000000002000100000000000000000080000000000000080000000000000002000000000000000000000001810000000000000000010000010800c00000000000000000000080300000000400000000000000080000000000000000000000400000000000810000000000000000000000010000000000000000000000800400000080000000000000000000000c00000000010800000000024000000c00000000000000c00000000000000000000000080000000420000000000080000000000000000000000000000000000400000080000000000000000010000000000000000400000000000000000010000000000000000000000000000400000000000000000002000000000000000000400000000000000000080000000000002000000000000080800000000000010000000000000000000000000000000080001080000000000000000000000440000000000000000000000000180000000002000000000050000000000000000002100000000000000900006000000000000010800400000000000000000000000000000400000400000000000000000000000000000002000020810100000000020800000000000000002000400000000000000000000020804400000000000000000100080000002000000000000000000000000002000000000010000000000020000000000100080000000000000000000000000400000000000010000000000000002000000000000400000000000000000080000000000000010000000000000000000000000002000000000000000000000000002002100000000000001c0008000000000000000000008000000000000000000040000000000000000000200000000000000000040000000000000000040000000000000200000000000000000000001000000000000008000000000000000008000000000000000000040000000000000008000000000000000000000000000000000040000000000000040000000000000000000040010000000000000008000000000000000001000000000000000401000000001000000040000000000000000000000040000000002001000000000000008000000000000000000000007000000000000001000000000000000000008000000008c000000000000000000000002000000000000000000000081008400000000000000000080000000000000010000000000002000000000000000000002000000000000000000000001084000004000000400000110000000000000000000000080000000000000000000000000400000000000002000000000000400000000000000000000000000000400000000400000000000000400000000000000000000000000002000000000000000400000000000000000000002100000000000010000000000000000000000080000000a00000000006000000000000000000002000000002000000000004400000000000000000000000000000010000000000000000400000000000080000000000000000000000000000000480000000000000000000000000000400000000000000000000002000000000000000000000400000002004100800000002000100000000000000120000006000000000000000000800400002100000000000000000002100000000000000000000000000180000000000000000000010000080000000000000000000400000000000000000000000000080000000000000010000000000000002000000000000000000000000002000080000000000000000000000000000000400000000000000000400000000000102000000000000100000000002000000002000000000000000000002000000000002000000000000000000180000000000000120000300000000000000400000000400000000000000000000000002102000000000000000000000100000000002000000000010000000000000000080000000000402000000000000000000000000000000400000000002000000000000000000400000000000000400000000000000000000000004010000100100080000000000000000000000000000400000010000000000000000000000000010000000000000000000002000000002000800000000000000000010000000000000000000420024000000000000080000000010000000000000000000000000400000000000010000000000020000000000000000000002010000000000000000000000000000010000000200800000000000400800000120000000000c00002000000000000000000000080000000000000080020000000100400010000000000000000000010000000000080000000000000000002000000000000002000020400000000000000000000000000400000000000000000000000002002000000000000000080000000000000000000000000010000000000000000000010000000000088000000000000000000000000000010000020004000000000081400000000000000000000000000000400000000000002000000000000000000000080100000000000000010000000000000000002000000000000000080000000010000000000000000000080000000000000000000000000000000102000000000804102000000000000000002000000010000000000000000000000000000002000000000000000010000000000000010000000000000000000000400000000000000000080000000000000000000000400002004000000000000000000000002000000000010000000000000000000000000000002000000000000080000000000000000002000000000000000000000002000000000000000400000000000000000000400010000000000000000000080000000000000000000080000000000000000000000000000400000000000000000080010000000000000000002000000000000000000000400000000000000002000200000000000000000000000400000000000400000000000000000000124000010900010000000000000000000000000000080000000004900000000030800000000000000000080000000000000000010000080000000000000000400000000000000000002000000000000000000000000004c0000000200000000000000000000000001000000010000000040000000400000c00000000008000000000000200000000008000000000000000000000000000001000000200000000000000000000000000000000001000000000000000000a00038000000000000000000000200000000000000000000000000008800000000008c00000000000000000000200000000000000000200010000008000000000000000000000000001000000000000008000000000000000000000020008000001000000000000000000000000000008000000040000000000000000000000000000001000000000000011000008000000000000000000008000000000000000000000001010000000001000000000000000000000000040080000000008000000000000000000000008000000000000008000400000000000000000000000000200001000000000000000000000000000000008001000000000000000000000000000000040000000010200000000000000000000000000008000000000000008480610000000000002040000000000000000008000000008000000000000000001002000000000000000200000000000000000000200000000000200000000000000000000000000000001000000000000002600000000000000000200000000000000000008000000001000000000000000c000000000000000000400002000000000000000000004000000000080000000080000000000000000000000004c0212000008000000000000000001000000000000000000c000000400000000000000000000002000000000000000000080000400000000000000400000000000800000000002000000000000000000404000000000000000000000000002000000010000000000000000002000000000000000000400000000000000000000004400000000000000010100000000000002000000000000000000000000000002000000000400000000000802000000000000000000000000000006100000000000000400000000002000000000000000000000000000400000000000000000210000000000080800000000000000000000000400000000000010000000000000000002020000000000000000400000000000000010000000000000000000000000000000400000000000004100880000000000000000010000000002000000000000000000400000000000000000000002000000000000110000000000000000000000080000000000000080000000000000000000010800000400000000001800000010000000000000000000002000000000000000000400000000000000000010000000000000004000000000000010002000000000000000000000000000404000000000030000000000000000000000000000c0000000000000000040880000400000000008000000000000000001080000000000000000001000000000000001000000000000000000240000000000000000000418001000000000000000040000000000000000000000000000021080000000000000200000000000000000000000230000000000001000000000000000000000000200000000000000000042000000000000200000000000000000001000000000000000000200000000000000000000202200000000000000000000000000018000000000000000000000040000000000000000001000000000000000200000000000000000000200000000000000000200000000000040000000000000000000008000000000000001000000000000008000000000000000000000000040002000000000000040000000000000000001000000000008000000000000000000000000200000000000200000000000000000000000000001000000008000000000000000000000000000200000000000000000040000000000000000008000000810202000000000000000000000200000000000000000408000000000000000081000000000008000000000000000000000000000000008000002200000000000000000000003000000000000001000000000000000000000200000000000000210012000000000000200000000000000000000000000000200000000000000000040000200000000000400000000000000000200000000000000080000008008000000000000000000000220000000000000000008000000000000000001000000000000000000000040000000000000000008000000000000000001000000000018000000000000000001000000000000000400000000008000000000000000000008000000000003000480000000040000000000000000000000000000000001000000000008400000000000000000008000000000000000000000200020080001002000000001000000000000000000000000002001000000000010200000000000200000000000000000000000000010000001000000000000000000210000000000200000000000000000000000001000000000000003000000000000000400200010000200000000000000000011008080000000000040000000000000000000000200000000000000000000000000001000000001000080000000000000008000000000001000000000000000000210000000000000000040000000000000000400000000000001000001000000000000000200000000000000000000000000040000000000000000200000000000000000001000000000000000001100000000000000000000600000000000000000202800000000000080040000000000000000008400000200080000000000000000000000000000000a080000000000000000000000000206000000002000000000000000000000000000000080000000000000000000022100000400000000000000004000000000000010000000000088000000000400000000000000002000000000000000000000000002000000000000000004080000000000000400000004000000000000000000000052000000000000000000010000000000000000000000000010000000100010000000000000000000000000000002000000002000000000000000000002004000000000000080000000000000000000000000000080000000000000010000000000000000006000000000000800400000000000000010000000000000002000000000000000000000000080000000000000000000080000000000000c0012008400000010000001000000000000202000000000000000001080000000000001000000000000000000000000080040000000040000000000080002000000000040000008000000000000000001000000000000000000000000000000000040000088000000000410000000001000000000000000001000000000000000000000200000000000000000040000000000000000000008000000008002000000010010000000001000000000000000000008000000000000200040000000000000000000000001000000000001000000000008000000100000000000000000042000000000000040000000000000000000000010040000000000000000000040000008000000000000000000000008000000000000000000000008000000000000000000003000010200000402000000000210000000000000140000000000000000000000000000008000200000000000000000000000001002081000000000001000000000000000040000000000000000000000001000000000008010000000000000000000040000000000000000000000000011000038000000000000000000000000001000000000000000000200010000040000000000000000000000000000001000000000000000040000000000040002000000000000008110000000000000003000000000000200000000000000000001000000000000000000000042000000000000000000000040400000000000083000000000000000000040002000000200000000000000000000040000000000000001080000000000000000200000000000000001000000000000000000000000400200000000040000000000000000001080000000000000000000003000000000000000000000103000000000000008000000000000000200000000000000000002210000000000000c00200000000008000000000000000000000000000008000000000000000001000000000000000000010408080000000008000000000000000000030040000000002200000000000000000000000200000000001000000000000000008000000000000000000200000000000000000000000000000200180200000000000000000000010000000000200000000000200000000000000000001000080000000000008000000000000000000000000040040000000000000000001000000000000000000000000000000008000000000000001000000204000000000410000000000080000008000000008000000000000000000000000000040000000000000000008000000000000000040000000000000082021000000000000000200000000000040000000000000000000040000000000000000000000000008000000000000000000008000000008000000000000000000000000000200000000000001000000000000200000000000000000000040000000040880000000000000000000040000000c000000000000000404000010000000000000000000000000010000000000400000000000000000000000000000020c00000000000000000010000000400000000000000000000001084000000000000000000000000080000880000000000000000000000400000000000000000000080000000000000000010001000000000030000000000000080100000000000000010020000000000000002100000000000000000000042000002040000000000000000010000010000000000000000000800000000010000002000000000000002000000000000000000002000000000000000000000000000000080000000010000000000000000080000000000000000000010000000000000000010000000000000000000000010000000000000c00000000000000000000000010000000000000000000002010000000000000000002000000000000000000000080000000000000000002000000000000000000000000100000010000000000000002000000000000000000002100002000000000004000000405000000000000000180000000000000000000000000000000400000000002000100020400000000000000000000080000000000000000000000000000002000000010000000000000000000400000000000000000400000000000010000000000000000000000000000000002000000820000000004400002000000000000000010000000000000000000080000000000000004000000000080000000000000000000000010000000000010000000000000000002000000000000000000400000000400000000000000000000000000000000080000010100000000000000000000000000000080405000000000000000000024100002104000000000000000000080800000000000000000010000000024106020000002000000000000000000000000206000000000000000000000004880000000000000010000000000000000000022100000000000000000400000880000000000000000000002000000000000000000804400800000000410000000000000000000010000000000000020400000000000000080000000000100000010000000000000000000000000000000080000000010000000000000000080000000000010000000000000000000000000000000004082000000000000000000000000000000080000080100000000000000000000002000000000000000020400002004000000000000002000000000400000000000000000000400000000000000000000000000010000000010000000000000000000000000010000000000000000000010000400020000000000000000400000000000000000010000800000000000010000000000000000000000000000002020000000000000080000000000000000000002004400000000000000000000000000000000010000000000000080000080000000000000000000000000000000010002000000000000000000000000000002000000080000000000000000000000010000000000002020000000000000000000000000180000000000000000030000000000000000000022000000000010800000000000000002100000000000000000c00000000000000000000000000002100000000000000000400000000000000420000000000000000400000000000000000000080000000010000000000000000400000000000000000000000000080000000000002000000000000000000000000900180000000002000000000000000000002000000000000004000000400000000000000000000080000000000000000180000000000400000000000000000400000000000000000084000000900000000010000000000000000180000000000000000000000000400000000000000400000000000002100000000000000000000000000000380000000000400000000000000000000010000000000460000000000000080000000000000010000000000000000000400000000000000000000002000000000000000020000000000400000000002000000000000000000000002000000000000000000010000088000000000000000000000000080000000000000000000000000010000000000000000280000000000002000000000000000000400000000000400000000000000000000000000000006002100120000004800000080000000000000000000000000000400000002000000000000000000400000000000000000000000002000000000000000000010000000000000002000000000000004004802000000000000002000000020000000000000000000010000080020000000000080000000000000000010000000000000000000000000000000400000000002000300000000000400000000000000000000004000000000080000000000000000400000000000000000002000000080000000000000000030000000000420000000000002000000000080000000000000000000120000010800000000000000010000000000000000400000000000000c00000024000000000000400000000000000000000000000010000000000000000084104000000000000404000000000000080000000000000080000000000000002000000000000000010000000000000000000080000000000000400000000000000000000080000000000000000000000400000000000000000000000002020000400000000000000000000000002000000110000000000000000000010000000000000000080000002000000000000000000000110000000000000000080000000000000000400000000000010000000000000000000000000000080002000000000000000000000000000000002002000000000000000000000010000000000000000000000000000000400000000000400000000080000000000000000000000010020000000000002000000020000000100000010000800000000000020404020000000000000000000080000000000000080000010000000000000000000000000000000010000000000000000000080000020020000000400102000000000000000000000000202080200000000100400000000000000000000004002000000002000000000004000000000000000080000000000000000000002080000000000000000000420000000000c00000080000000000000000000000000400020000000000000000000000401000400000000000000104080800000820000000000000000400000000000000080000000000000000000400000000010000000400000000000010000000000020000000820000022000000000000000000400000000010000000000000000000000000080000000080000000000000000000000400000000000000000000000002000000000000400000000000000000000000090000000080000000000000000000000004002000000000100000010000000000000000080000000000080000000000000000000080000000000000000010000000000000000000120084006000400000000000000010800000180000000000000000000000002000800000080000000000000000000400000000000000000002000000000000000010000800000000000400000000000000000080000000000000000000000c00000000000000000080000000000000000000000200400000000080000000000080000000000000000000000010000000000010000000000000000000080000000000000020000000000000080000000000000000000080400000000000000100000000210000010200004000000000000010000000000000002000100000000220000010800000000000000002000000000000000002000000000000000000400000000000000000000010000000080000000000000000080000000000000000000000000000080000000000000000010000010000800000000002000000000000000000000000000000820408000000000000400000000400000000000000000000210020800000000000010000000000000080000000000000000010000000000000000002000000000000000000000001c0000000000008000000000000000000000000000001000000000000000000046000000008000000000000000000000000000000200000000000000040000000000000000200000000200000000000000000000000000000040000000000000000008000000000000000000008000000000000000200000000002000000000040000000000008000000000000000040000000000000000008000000000000018008c000000000000080000000000010000000100040000002200000000000000000000000000002000000000000000000000010000000000000050000000000400000004000000000000000000000010000000000000800400000000000000000002000000000000000000400080000000000000000000000000000000002000080000000000000000000000042000002040000000000000400000000000400000000000000000010000000000000000000080800000000000080000000000000000010000000000000000000000010000000002000000000000000000400000000000000000000000000880000000000000000080000000000000000000000000010000000000002000100000010000000100000000002100000024000000002000000000000000000400000000000000000000408000000000000000000400000000000000100000000002000004400000000000000000000000080000000000000000000000002004000000000006000000000000000000000000400000810000000000000000000000000002000000400000000000000000000000000000000400010020000000000000000000010000000000000000000400000000000020100000810000000000000010000000000000002000000000000000002000000000004000000000000004002000000000000000000400000000000400000000000000000002000000000000000400000000000000000000000400000000800400000000000000000000000000080000000000002000100000000000010000000000000010000000000000000000000000080000000000000000000080020800000000404000002000000000000000000000000000002000000000000000000000010000000000000000002020000000000000000010000000000000000080004200000000000004400010000000100000004400000000000000000002000000000000000000000010000000000000010000000000000000002000000000000000002000000000000000000000000000000002080000000000000000000000000000010000000000000000000080000000000000800400000000400000000000000000000000010000000000002000000000000000010000000000000000000000000000000080000010000000400000000000000000080000000000000400000000000000080000000000000000000000000010000000400000000000000000000000000000080000000000000000000080000400000000000000000000000000000002000000400000000000000000004080000000000000000c0000000001080000000000000000000200002010000200400008000000000000000000000040000000000000000000040000000000000000000000011000000000001000000000000008000000000000000000000001000000000000000200000000000000000200000000000001000000000000000000000000000000000040000000000000000001000000000000000040000000000200000000000040000000000000000000000000200000000000000000008000000000008000000000000000000040000000400000040000000000000000000200000000000000000000008000000000000000000001000000000000000000000000000200000000000000040000000000000000000040000008000000000000000008000000000000000001000000000000000000200000000000000000000000000000001000000000000008000000000000000002001000a00220000000000000000200000000000000000000001000080000008000000000000000000000000000000000008002000400000040000000000000000220000000000000000000008000000000008000400000000028000000000000000000000000040000000000000001000080000040000000000000000001000000000000000000020000000400200000000000000008000000000000000000001000040400000000000000000000000000000200000000200000000000000000000008000400000000000000000000040000000001000000000000000088000000000000000000000000040000000000000000008000000000000000000008000000000040000000000000000000000000008000000000000008000000000001000000000000202000000000c400002000000000000000000000000000400000000000000000000002000000000000000080000000000000000000080000000000000002000000000000002000000000000000020010000000010000000000000000000000002000000000000080000000000000000010000000000000000002000000000000000000000000000000400000000000080000000000000400000000000000000000000000000000010000000000010000000000000000000000400002000000000000000000000000000080000000000000000000080000000000080000000000000400000000000000000000000010800000120000000002000000000002000000080000000000000000010000000000000002000000000000000000080000000000002000000000000000000002100000000000000000400000000000000010000000000000000000000000000180000000000000000000400000000010000000000000000000002000000000006000000000000000000000000400000000000000000400000000000000000002000000000000000000000000400000000010000000000000000000000000000400000000000000000080000002000000000004000400000000000000000000000000000000400000000000002000000000400000000000000002000000020000000000000000000800400000000000800000000010002000000000000000810020000000000000000030000000000000000000000000000400000000000000810000000000420000000000000000002000000000000000010000000000000000080000000000000000000400000000000000000000000000010000000000000004002000000000000000000000440000000000000010000002000000000000000000000000050000000000000000000000010000000002000000000000000000400000000000000000080000000000000000000080000000000000000000081000000000000002000000000000000000400000000000000000000000000010000000000000000000410000000000000000000000000000000000042000000000000000080000000010000000000000000000010000800000010000000000000000000000000000000002000000000000000010000080000000000000000000000000000080000000000000400000000000000000000000010000000100000000002000000000000000002000000000000000000020400000000010000800000000080000000000000000000000400000000000000000000080000010000000000000000000000080000000000000002000000000000000002000000000000000000000000000080100000000000400000000000400000000000000000000000000000024006000000000000000020080410000000000000000084000000000000000000000000000400000000000000000000000410000000000000000000000080000000000000000010000000000000000000000002000000010800000180000000000000000400000000000000400000000000800000000000000010000000000000000000400000000000100000000002000004020000000080100000000400000000000080000000000000000000000000000000400800000080000000000000004002000000000000000102020100000000000000000000400000000000000000400000000000000000400000000000000080000000000080000000000000000000000000000080000002000000000000000000000000000080000000000000002000000000000000000080000000000000000010000000000000800000000010000000000000000002000000000000000000000400000000800400000000000000000000000010000010000000000000000000002000000000000000000000000000400000400000000000000000000000000002000000000000000010000880000000000000000000000000080000000002000000000000000000000000000000000010000000000400000000000080000000000100000000000000000002000000002000000000000000000002000000000000010000000000000000000000002000000000000000000000000002000000000000000000400002000000000000000000400000000000000000080000000000000000010000000000020000002000000000000000000000400000000000000400000000000000000002000000000004000000002000000000000080000000000000000000000080000000000000000000000000080000000400000000000000000080000000000000000000000400000000000000000000400000000400000000001000000000000010000000000000000000000000002000010000000000020000000002000000000000000000002000000000000000000400000000000000000000010800900000000000400000000000080000000000000010000000000000000000000400000000000010100000000000000000000000000000000080000000000000080010000000000000000002000000000000000400000000006000000000000000000000000000400000000000000100080010000000200020000000000110020800000000000000000000000000404000000400000000000000010000000000000002000000000000000000002000000000004080000000000000000000400000000000000000000420000000000000000000000010000000002000000000000000000408000000000000104080000000000000000000000000000000000400000000042004100000000000000400000000000000000000000080000000000000c000000000004000000000000020000000000000000000000000000004000200000000000000800000000000000000000000800000000000800000000000000000000100000000000000020000000
def offsets : Nat := 0x1d08030ca376458020080485b0000e20040300d1b0030e680a0060061703d170010004e50020d400a9901e0e4bd37802cc4c00016000805c500b02c0900e81305c0540199403c054018240000000900b0029e40300024406c000c51880040681d34407c7c00c0300007d03f0044c40606301e0a4090280002680180000006c0481301002c029ac0320000380003a020000cb01e00c0580101c084df00111498c0b00105c0a40802f0007b8000790fc000650080024d007004070040010060e60180a1f6026004948002f60004b80503a00c060290000e00e04901e090018280122940a00215a07c0c80c0000100181100e02c7081300a0300f8002b6010010000080141e80001c0540300000607c00852068034078031b40540007900e0101c00a02807c6700e024030050040ec02c0100003a0540700200e00458803000020398000080ec0700400001803834000000440120420280b0000022dc01001024020040070000100000002802c0000d01c0380f80001802400000004018008020880003100f0660100207b0060480900600005c0000101002808800000018008020d600c038cd0040189182003a01403006002030078120320146000a0020bc000040000000700002c04400000000008098000000100511603200405018034000000750400000300900000400009222000060030400100381200a0340280200005402812016000018000500080180100000c4200000207400844002074008020081000680d0060401280809a0040201700206c02030002048000040060d4048030020380880600c000078050660200180101200400000008000010000020040100200200c03800022034000000001c0010090000744a800000004000020460040280300200c008030101180000400a048000000120080200300801c0280d0000140100600801c018aa0060e80380300a0040180900400c2181000001c000030940000000300e0340880300202001802024004020020000100700000000800829002008288010be004008010000100200101e0000680600004c008030040080a0030000240300002c014010310020080180100c0000000106000000000008020000000000001b00900407c0380a002000000000060000600202000400000000000008010100040000400800c0180800e004000000a8008010000020000381700800402000046004008000000000080200214401004000000018000180080180200600401815000004000010000e4030020000000080300e01c0000c0000000200504e02c04800006000028050060001700000400000009010000050020000140400000000000000006000010030000180100500200c000020000000000005a0040100100200400002002000018040000040200000600c0000201e0140400200203c000000020200280000400005800002000008010120000101000000c0080000000000800000000000010220040080f0040000000100600800001000000000120000300100000200400001000000030010020080080800c0000200200400800006000000018040080000000100200c070000000041800000000008801000000000030000000280000000c000000020040000000002c000020160000000002200002001000004008010000000080800000800000034000000000040080000000002802001000000000080020000a80000009400001000000010020020000300000000000000000000030000000100000000e000000000040880000000000002803008014008090000000180400000000003002004048000060000380002e00000001000004008000060000080001200400000000000000050020040000000c00800000
def guesses : Nat := 0x113ae5554ac55f29b562b35612b4552afd5eabe5c6ae95c2d168ea0971bb395446d5a2b8572af581abf580a156d296588a55afcc28d2b1960a8350eb655b2ae16320555ad65a8d28e5d35580ae15cc3a0f6b1573abe5c6ca52929b568aed5b2c6546b997829a58b0062b0f7574a8d56aba58eafd67abb5d8af55f295598abd5fad5570a3d4b1b65deaf55f2d14fc9fd1daab5a6b0952acd56cb3d54ace562aed552c3552ac1662af56c8b54d2893dc68688aab54cb45933275c6ad166ab35a4b3562ac9558ae56929d58b07de90af586a755b54268ae2d9f2e54e2ac5532d1562ac956ae159ab5091177902ae95f2b3568b1d462bd576afd58aaf560b4963aa75e0aed672e4576b695d2ac572af56528c72a8715e2c65a6ab400000000b55652cb556b1d612c9564af15eac456cbb563ac857aa514f2cf540b7555ae8572b79442b357493d95ac057cb8c00000000bcd592b316c86634ac3534a61602cd54295d8aa6e5d4b4d703626127d8d315915eaf5652ce5a4b3559b4196c3dd76ab2578a4da8aaa586bdd4aa9f5c4b7540ab552aa8969ae05bcab14dac6510b2d7b2315c6b6d5f2d40caf48f6ad55cab696aab85b4aa160ac254ab594c2d8594a556aaee566b6157ac5580abd462935acb215eaa656caf566a7758ca1559bd140217952aca5d8b25652b3598b9550abd56ab0940ae857eaf5592bc580a154f2ab5aca915eabe58aac55f2f5586ab150ae169ca55512b85eaadd592b05a4ac965ad8534b75422eb566ba954ad75c8b6565ab4522b5152ad356ca59622e3556abd522a5528b69632c755ab0160abc586aa5642c3570a2555a975a8b19abac5562b296baa551ca6158a7954ebc15daaa526a81612d259aa9d67ab556ca415f29b34ca769aac04e6b1543ad9584b615c2b951aab1612b45cab395bc1aa22ac56e29b550b055ca8d53aad95eac7554a8963ad755cb35552ba576a9e639a12b4b25652d75aab954f2ab510b096f2d35c68a978ab35aab5965acf540a5549aa659ca955dace5b6ad5612a55d0ad9602bb572bb54eaaa562af9582d557cb2d512d3530b2563ab05a4aed672cf588ae5332af67ab0175ad156eac96eabd59ab2161abb56cb0d6cac8526b59582ea55ea6de8a01a34b915da9e55cb0556aba576b454faf75430ea47c0f538b7168aae564ab5542c45d2aad532c254ab3561332642acd6daa0554af5622b3586b597627e4fecf576a9d59caad652c2574b9571acf5b2b395bab25729bd0b382562b29582bd504b5176aac57eab95daec550b8965acf534ae5662af584a4145add57aaf95cad5516ba474cb9524b3d57ace56eabd4f2b152eb095baca596ba95aace57ab29762de510b155a29d50cb3d5aab059ec0168a2754ca5540a975a8b256e2e0592ab15fa63534905572a05c6b7915a8f556aed642c0588a854b36f704a7d5f2b90000000029f55ead96aab2518d290083166a97950b355eec2940ae568ca595dac557aaf95fa8d516b456629a5baa654a2ef17f23d4928d582af16daa658aae95dab6490cf0f6ac6552af188a3a58ab0d4d2e05bcad5702936a2b39572b55c0b0d5aac2568a45522d55dcb15d9a2b08cb3d6b2b95329d8dd2ae558b755a2a652aab966aa15b0a5d62ac357cacd6f34b5deb3175ab65dab116128a53aab55baaf5b4b314d29b3dc68433af6576a91bba2e062ae942abc72469e88aba570afd512d3572b3d592bc63490d6bb11474acd7fb1249ac155c2b355caed462d2516ac1a22eb740a95742c2544b356a2ea552a855d2bb572a4166aa751aab15b2a55acae55eabe566af566ab05bcab16ec3a0f6acd58aa65deb19652cb56eb415fab758eb6952ac45a2af55aab6000000002d258eb45482a65c6ab951acb66a9796baea528ab5602a9590b3d5c2b05b6a2d672c3588a9d55a9a566a4d502b6076d14ef1a90d2779692a652aaad622c5562ae1552b4552ae55d2a95aea7d69ae05b6ad55b2934749c54fa8e5aea7d54aaa586b29702d5522a79482a6566f5dc551157ab055e2c357cb095d2c1596a95472e06ee69c2f2d25d0acd5bab8578ae95c2b957aa1574aab54cbbd692a957eb6172ab6574aed4aacc55eae67ebf3734ae95dab3562abd432e45acab54529d59707de94c94660d8f6adb558aa9a22eb3b0b6d772cb5c8a8d68ab1588bb1482d3584a7172ace5aab415c8ce38a46d1834840ab1951aec556a9962ab15b8a5552a314f4b0151a9e57ab71792cf57cb15b42ac3daaad532b6586aa5612c055ebb158a9d5f6ae96cab959ea3950ad55a0afd752b5554b01622d757ab1144aa2552afc00000000b2563a86538aed432b1594b21572c7560ad157ab657aa9950ad25cab39572cd5aeb1960af55dab115b287570a2546a343b0ac5562b0520bdd5cadb58e9f56328b578ac55f28349697977b2649ea6d632ca55ab555f2ad5dabad53aa5528a799332752aaad60a9e5c8a8d5fac6546a4964af756cb255c28c55cab15cabd576ac1c02a040a8a94ba9555cb115cb3e4ceb155babe578b0175abf598b956ba78552b45a6a9a5d2b794ea9b466ba1d02ed54cac1602c759c83d11232562b11462d259aad95eabe54ea7163ae3556aed582bd5b8ae540a43614b4966a89574ad562aed5d0b755eaa6554b314eaaa50eaa55b2f936caa955aca59caf55c2b9592b1d3baa2528b2d5d2bb584ab9622bf526b955529659aa615ea8e5bad2900d475aaa5153aae5a6bb170ac756cb915dada56eb415b2db5acbb14fa94596b3d69aaa56eb354f2bd59aa195eabe54ea415daa1000000002f3576ba54b291566b49742e3580af962acc558afd602be572ab95029556eb1d4f31a65aa255eae258aa7d78ab64674f4ef2ae5b2ae564ac7602ae963add55cb1d6ba2a5e2b1594a525baa956b2bf562aed552a8582afd79aa356cb554a2d1574b1d50af059aad95bab2542b0d5aab655cb35672bd546a7952ac454e2d91ec755bc8ad74a965b2b7567ac457eb49a8a9555cbdd5faa5552ac17faa954958d1eae67849fd5528a576af170abb5c0af5742a154abb95e2ae612ef9662cd572cee6147551ab59642d85acacd572b2596be4db2ce5e6ae14f2965caacd76ab2578a8951aad574aed5fa8d570afd5bac4578b557eaa45aaa155b2c057cafd722a354eb6d4ea9257ab4d672ff58ea9d6628b572a4d472c857aaf962abd58eb39512af572b31652bf574b954aac959aa195d2bb58ab0151ae9556aed3bac35b2ac161aa956c9ed51ad459ea814daab534b156f34b512b1960ac852cae162ade540b7552abb554ab95aab953ead5642c9552aa8911771eead14eab95a4b4d59a9c58ea5555ab8542b49622e37672aa2eabd54cb09752b55c6a894a2ad51aa816150f79ee6964aca58aa354d2d4568b3562ac95b2ad95d2b8566a354eac25aaaed6d2c6582ae56929d566af55dab9568b4174ac3576b0952aca5ccaf54ba985cea8d6d2d85d66d176aa35d2b2563af27668ae992ab558afd5d2bb57eae95aab656eb05612d25d0b1561aaf56c95d232b3580b4d5cad5564b995eaee578ab945add556a9953aa25a6a616f2d352aac563a74538a994aa8d5e8acd5eacd5e4b0d5dab6574b0556ae4576a795ea945b4ac566ab6520a99628000000015eacd602bc163aef5a4ba14aacf552aa943ab85de89d532e35daa155e2c951ca6d55ac4566a35502b65aaac9492ba570a554fad657ebb5532c857aaed5cac059aa495d2a9542b6154a9b78487e94a095c47d95a2b550cb554a2bf5b6a9959abd570afd5d2c75aeaad57ad4592a9953ad8594b8d43b4e58aadd60ab657aaf95cacc55eafd5baca596ad145ac255ca814daba558afc7493e2d2a4d472b0604b7cdd2a8546a196f2c15d269a899ed562af95cab7534ba54ca94512ae95dab358ca1562aba576a9d6c29a536a7d6b2b9556ae1732ed594b755a2d354ea896cabf5bcb3562ae45bebbd5eabb57eaad652aa568ae16baa553ab0800000000ae95aab3586b295fab1576b39722d35b4a7d472a1574b055e2b75a0afd58a795a2cf933ab35c8b6556ade56ab81602a351eb6d63afb4deb29df2815dc8d558ad6542a4d48ae356ebad5e2a554cacd61a9a530b3d5c2c8520bdd5fcc759520561ad65cceb51704358cb1d65bc238b42d49ad9560a8966ac5502a5d522d25b8a55782cd5850062b481544b95582de558a6d76ab55dea956ca9856ea6947a84522b45572b5530ae951acb526b8959aae582b2d5a2b85a331cd0c1e562af95fa935d0b3861237902b0d56292556abd792b157cb5d5bab2536a4169ab655caed552ea576a6d5eab5584a895aaec52cad56a2c056aad95a2af548bb575ad117f23d7329358ea0d61aac5ccb3d5f2b357aaf95b2815b2b5d67abe5aef44f3067580af959ab155ebc973ac4548ba972ac8556ae16baba576b756dbd2a6aae94ead457aaf96eadb588a1958abe590b0d622f20caf49c5ade5d6a915eaa9518b615c2bf67730881ad5576a795eadc50c57960867544b3559a78552a9d5d2a958aad154ac25b0b955b37745d51d73ac45a8b795aab95268e983aa8582ae5632c154283dc52aa6ee69e8d2c35b2aa949aa0584a954d2955b0b0556a3306ce2d512b55cca7157ae0580ad562ab7564b2164aac56c9d55dab9562a2144abd546b6952ae856caf5622c2568b055e2a553aad964ac4548aad742a7466ba0ec2cc5d6b096f2cd566a4d532e341e889a32a55b2b8152ab857eae95aac2562af96eabd52eb816c2eb584a0557ac2592ab1612d259ab4555ac756ca7d57ac24fcae162acf4f2b515d2af566aad532b35cebd153af357caf152ad65c0ba96caa16828deab2d2576b09692cd5309f95c2b351aae153ac05c4b1567b0054eb6d622f2580a8d6d2db5b2bd56aa8b51ed1d41295568ad568aed5d0a6d6c2eb788a4d48a9578487c27a9059aae564acd5a8b016b283526b8962aae546ab55babe578d64db529532a8165abd594bb0d329d086ba95aa955c8a8d5caab582b69662b5524ae95c2bf5b0a75672d8552b8d7829a566ab9502e3592a396ead2564ab555abb590b3d622b65bcb0547aab5acb1549adc5546a434b9a478cc1c5ab15cabd5512eb590945292e35aab2956abd57cafd6f2b5530ae963a9b580a815ca8d570b456daeb584b0d6b28c562ac965b5c3c6af17cafa67ab4957ad1544ae141ab15acb5d58aaf5908cd0835854ab4d6129c58ea6d4e2dc54eaf5442aa30a1ecef2d5528ae55eaca554aad57a865b07e102aab576bc96629a5ba8fd7eafe5b0b0565aed588b09632af57894529295598a694daea73ed19542d057eb7954ab9a1ef3cef2ba552acd40a434dca05742b9586b896a2ba522b8d55abb50ccd57ba6e4f693d8b2ba576b8d452f746aa595c2b378471436a994ecef9692a65c6b25622d4a84d14f6acc56aa85542c7578b0d45aef586ae162ac05c4acd61ab8584a954d2e3526ba1552cf588afd3db395fcaf55aab6000000002d55c4af15d2c1578b1960ab057aaf959a8a576af000000000b6d69ab6562a5d5b28d5e8b14af2c1a22b314eace69a714232e1540acd46ad6560d7d0fd4a5e6a2d5e2c957cb155a2a9572a4d502b6562a9944ac9594a8558a9d4fa95d232c5514a8d59a9f5eeb5d5bab257eae95c2b951a8d1d02c057cafd76ac7560b6d5f2c55b6a694da8d5406d1482a656676547232574b1d41a6655e8ed9f2e560e0eda2b9a55cb1d642c05e2a255d2bb58aa895aa9255cad55fae169cb8d9d815524bc163a896769fd3d3c25c4a256daac59cab957ac551aa69522ea5b2b5d632a6596b916b2cb6acda5192f0564b2d58aaf4eeb4954ab956eac941bd771419d6aa915b4b6160abc5a4aed6bac9594b1567aa657eb256e29859eb4d672935cab395d2c75eab4966aef6d0d15ac2ba5d0b755babe596a4d5f29557ab715fac3576b0967af156cb3d5aac85a4aed50aa25cab214faa959cb556b2ad5b6b115fa90576b5d572cd56cba94a2cb5ec8c54aade5d6b51542c451ea656fa8916c86487ac056abbd52aa959cca55f32b520a2d4db68558e2c00000000ad15dac2556b1159ad8552a554b2e558ab315f2b955caed760000000015a2d35a2b5568286562b35612b1570afd5a2a957eb0d7bae341ee29672b15b8b8d602fa566b256b2b9592ae1762bd54cb395bab25aea71532e3000000002b1516b21482a652aad15dac554aac956ae75caa5570acd548b31652dd57ab2946332642b1558aaf560a955c2b9568aed77ac9588b095a28b584a7172aaa4c6c85372d85acb1561a9a572b0154ab0586af95b2c059ab99782b255ae559e31c34c56664aae558a6d5728b536bb5622b6586abd612ed546a3d61a8e5c6af5742d7568b3559ac0576afd5d2be58aa58db28955cabd59ac353ab09602eb572ac557b01586a695faae55ea85602cd5aeac560ada56ea8156a2a52eb8d482cd5a2b015f2b955ca814abd13cd445572bb518b3163ab0598b355fac9624cf540ae5464a95592cb30a1edcd2ab58eb09602eb54eb4966ac256eb2956aea55eb7546ab8572b3d69ab057aa514f2ab510ad9d6a2ea6aeccdb50b556ab15caea5caac1482e5554a956528c5a4b4d62acf57ca856daeb56cadd5f2ad526a99552a5552aa9662b55ccb798ab37544b1d50a935b2b216dabe548b557ead4544b95582cf588b09512af57eb6154add57ab8959b475a69e9692dc5c692d2f28972acf12e2a55aca616c2ca52ab6172ac2526b59642c9552b3955aca5aea4169ab6556b89702c0570afd5ea8859ca4d562d74eaaed5fabd56ab09afa1f05ca7d4a2ad586ae159abd57cb1570af75a8b795aabf568aed59ad258ebbd602b5566b3d5f2b31848dc7bab15b8b75602b5584b0d54ab6526b116734d534a3d4b36f3ecb256b2bf55cb4d492f3564b155baa0596b1963aad592b056d2ff624cad5d2bb572af563ace59ead55b2a2528ab55a2ca572b6d622b9508bad62ab1582a795a2b554eb6d772ad59ea695fadb53ab9946aac584c6996aef586b89522cc594a6d5bad0572ad154ab6568b3562c3a91e5a55eac75547b9b4aaa568a2d5b2c954cb455ead3554af5412a458caed5e2d85beab5512d9572ae95c2c556eb41612b1558b2133279656b0d62286508a4553acc5d6b094faca57eadd60ac2514b4d5e2bd57cb0964ac7560a7157a98538b1d6ead25d0b1558ac7608ae95dad14f693d312cc558ae57ca3d5fcb19442ad586aed5b2935acac15eacd590af54a2da55cb0556a9054cb157faa95a8bb5562b9520d15d02d2576aa955abb602ad1532e3580b1d552d25caaa958acd590a7d69a98568abd6a2e158eb0949aac542a9560abc56f06833b5f98443d46aa0788ca57eb16502b295ca9659ab816c2ca5ba8ce9eb9a52cb4156ad25caa55602be52ab257bac2598b1d642b7582ad9ab36968caf5622ef57aaf968abd57cae558ab859cb315aad77666d836aab5d0afd76ab5512a4d6e2ce59eaed462ae59ab094fa9d5eaad171295586a69702bd576b21542c156cb255aac2592ab15cad83f0dcd70aa058b58d1ea92568b4147bd71630795bac7578add5dabc58cb1d658ce38b175e127f59caad652a1562ac956aba53aa9143aa9584a894ea8c5bcad54c2bd576afd6dad3584b916fa89562ac965a9c576afd58abb59cb31081ed550b415caa8546bc955ae85a2b616facb5e6ae16d2bd552bb15d2d957ea5948ac55f28f53d2cf56ab09c91a70cea4d51a9e5d4b4d4c2db57cacd4e2bb5e4b1951a8c514a8d62ab1510bbd64ab556caad532894de858fb28d516a9d693515c6b255f2b3586b295caa25a6b8158ad0578a8951acb568abd612c351ca553daa3548b916b2ad55cbdd5cac056aa25572c1596b9d5f295502ad571aa55d0b0955aca56caf5622c55b6a696eaba576a6d64aca566b256cac257ab35584fd27cb15482be5bab0d622d1544a8159ade558b7546aac56cb1969acb562b35582ab5c4a615eabe566a595aaa4562b9541acf5a6b2167aa6572b3d6b2bf5aaae174a935ee8c9632c15aeb3d3caa45a4ba159aba58eac155ac7560ab963aa16832da40b1a486a85483453b0aad63ac85a4b1d44acf540b8d73ae55c6ac5532a75c2bdd522c3570bbd52a315fcb614eaaa53ebc5612c958eb2161a8e59cae954ac55a4aed5b2c0588b45602fa58ad34e2d32574ae15caba58eae549af768caad532e056eb4d5e2c057cb4561ab856cb3157ab9574aed59a48678e2d5ea8551e9ed9ca7a544bad582d8594a6d64acd5e4ad15c2bf55c2c47baae5b2afd3327949ab555c29e5cea8d4f2b7540af1eb8b12b4b0169abf6b2864172c057ca9d692c452ab3d622b959ea396ba995bebbd61aac5aec9927add556b4d5b2965b2a6d632a655ac096fbbe47ebf53d0000000014fab5560aad63ab65b6b6541aa55acb81512e5590d051b8225a4b9571ac3552b09512a058aae927a4d592a815980000000155a97548b6d45aaa556ae1492095c4e0961a8b5128cd0822059eabd5529f594ae558ab8572b1960add586af962b3b4febf963357566b6175ab655ca816eaba5d0a6cf736959cb3d78ac2442ac959abd57ca6d482e559cb6d6b28c47878d8e2ba570b8d5bab25eaca57ea62550a8d5c8e927d03d64b12476add5f2bc5a4a2d6429358ebd564aac57ead163aec598841c5ab1594a8531b21614a7d5aace5aab41792b453aafd61a8e554a4d5329516c8f481aa8546afd5eabe57ea7d5aaaa556aed581a6a26e2d70abb530c155c2c5574a7559ab1582af15ea8e536a1da72b355cc24dd29059aafd51294596da1a2a20580b1d5fab1516ac1602d65eaac557ac85809cd59a5762ac29602c457ea4d51ada5b0abd59ab157ca855a2e25c6af5532d7592b1d642e451cb2d4e2bb572b9169a9e55cb4d462ed594a6d602a057eb3175ab668eb4d7f2de62a90573af45a2ae95c2bf580af95caba552acd61ad959ca0557ab659eb65552ea576b756aab25d8aad5329856eb2956acc516afdc02a06e6add66ada5ecaed6a23c6607b549abe5c6a65502ad544ad5462b4594afd5d2c7590b0178aef9fafccef2cc594ae56aa85584bcd51ac25b0a5d59a815dcd0d52aca524a7d72ab057aad55b2c35aca495a2bb512b0d652984c6a699baa8582afd55ad65668b54d2ef592b054f2c0588ae564ac456cab957ad75ceb8959ac6582a6d5d2c1578a7d72ac85b0b956135943352955ac458ab9d712c555cabd59aba53ab15692cd5c0b7954abf514bdda1ac0588a9d9d8155ccd64db04f580b1d5caf3576a3d602be57eb91472ad574abd62a275cab396c2ca5c731d650f7592b35522b456abc8eca8e68cae95dac554aaa564362612e095eb03572a056caa155cab15fa93588aa9542e255aad172aaa5bca756eacc57cafd4fabe57ea8954ab955cabd62acf56ab09632c157ea4169ac25c8b5965a965a0b2de12e25deae948a95568ae150aae5a6b9800000000ba9cfa3256eb055b221564b155a2b854eb3d5f2c5544b3552281594afda51cb086add682b91d32e5732b453abc95a28b56cb6d502ce57aaed5caff58eb4561abb584a95532c5592a8162aba576ae54b2bb566ae95c2a75f2be91dad255ea9d5129d5d8ae95dabf5b6f4821ab7582b0a7e93e566a8969abf53ea7541ac6516af194abe49a9bd651ba47878d2e000000001572bb59ca7d7129b00000000296546af1183486e6b795029b000000002bd5dcaf000000000ac566ab6
def interval : Nat := 1024
end Sun.OG

namespace Sun.OG
open Sun.Geo

structure P4 where
  z : State
  x : Nat
  y : Nat

structure P5 where
  p : P4
  x : Nat
  y : Nat

def back4 (p : P4) : P4 := ⟨rev p.z,p.y,p.x⟩
def back5 (w : P5) : P5 := ⟨back4 w.p,w.y,w.x⟩
def left4 (p : P4) (a : Nat) : P4 := ⟨shift p.z p.x,a,p.z.r.c⟩

def post (w : Word) (k e : Nat) :=
  let t := action k e w.a
  let u := action k (t/8) w.b
  action k (u/8) w.c /8
def act4 (w : Word) (k e x : Nat) := action k (post w k e) x
def tr4 (p : P4) (k e : Nat) : P4 :=
  ⟨cross p.z k e,act4 p.z.l k e p.x%8,act4 p.z.r k e p.y%8⟩
def act5 (w : Word) (k e x a : Nat) := action k (act4 w k e x/8) a%8
def tr5 (w : P5) (k e : Nat) : P5 :=
  ⟨tr4 w.p k e,act5 w.p.z.l k e w.p.x w.x,act5 w.p.z.r k e w.p.y w.y⟩

def stepKey (z : State) (j x y : Nat) := 25*j + (if z.l.a<z.r.a then 5*x+y else 5*y+x)
def key4 (p : P4) :=
  stepKey p.z (index (encode p.z)) (digit p.z.l.c p.x) (digit p.z.r.c p.y)
def key5 (w : P5) :=
  stepKey w.p.z (key4 w.p) (digit w.p.x w.x) (digit w.p.y w.y)
def d4 (p : P4) :=
  if rank p.z==777 then Nat.land (depth >>> (3*key4 p)) 7 else 0
def ptr (w : P5) :=
  let j := key5 w
  let t := (j + (offsets >>> (11*(j/interval)) &&& 2047)) % 1678
  (guesses >>> (33*t)) &&& 8589934591
def target (w : P5) : V :=
  let a := ptr w
  ⟨((a%2048:Nat):ℤ)-700,(((a/2048)%2048:Nat):ℤ)-700,((a/4194304:Nat):ℤ)-700⟩

def allowed (z : State) (a : Nat) := a != inv z.l.c && rank (shift z a)==777
def next4 (p : P4) (a : Nat) := a != inv p.x && d4 (left4 p a)==4
def initial5 (w : P5) := d4 w.p==4 && next4 w.p w.x && next4 (back4 w.p) w.y
def low4 (p : P4) (k : Nat) :=
  all3 (fun e ↦ Nat.blt (d4 (tr4 p k e)) (d4 p))
def prune4 (p : P4) :=
  Nat.blt 0 (d4 p) && Nat.blt (d4 p) 4 && (low4 p 0 || low4 p 1 ||
    all6 (fun a ↦ a==inv p.x || Nat.blt (d4 (left4 p a)) (d4 p)))

def mulG (u : V) (k e : Nat) :=
  let v := if k==0 then u else F u
  T (if e==0 then v else if e==1 then U v else U (U v))
def coherent (u v : V) := u.a==3*v.a && u.b==3*v.b && u.c==3*v.c
def admissible (u : V) :=
  u.a%3==0 && u.b%3==2 && u.c%3==1 &&
    decide (u.a*u.a+u.b*u.b+u.c*u.c ≤ 478934)
def low5 (w : P5) (k : Nat) := all3 (fun e ↦ !(initial5 (tr5 w k e)))
def compatible (w : P5) (k : Nat) :=
  all3 (fun e ↦ let z := tr5 w k e
    !(initial5 z) || ptr z==0 || coherent (mulG (target w) k e) (target z))
def ck5 (w : P5) :=
  if ptr w==0 then low5 w 0 || low5 w 1
  else admissible (target w) && compatible w 0 && compatible w 1
def ck4 (p : P4) :=
  if d4 p==4 then all6 (fun a ↦ !(next4 p a) ||
    all6 (fun b ↦ !(next4 (back4 p) b) || ck5 ⟨p,a,b⟩)) else prune4 p
def tailCheck (j : Nat) :=
  let z := decode (code j)
  all6 (fun a ↦ !(allowed z a) || all6 (fun b ↦ !(allowed (rev z) b) || ck4 ⟨z,a,b⟩))
end Sun.OG

namespace Sun.OG
def LTests0 : many tailCheck 0 50=true := by decide +kernel
def LTests50 : many tailCheck 50 50=true := by decide +kernel
def LTests100 : many tailCheck 100 50=true := by decide +kernel
def LTests150 : many tailCheck 150 50=true := by decide +kernel
def LTests200 : many tailCheck 200 50=true := by decide +kernel
def LTests250 : many tailCheck 250 50=true := by decide +kernel
def LTests300 : many tailCheck 300 50=true := by decide +kernel
def LTests350 : many tailCheck 350 50=true := by decide +kernel
def LTests400 : many tailCheck 400 50=true := by decide +kernel
def LTests450 : many tailCheck 450 50=true := by decide +kernel
def LTests500 : many tailCheck 500 50=true := by decide +kernel
def LTests550 : many tailCheck 550 50=true := by decide +kernel
def LTests600 : many tailCheck 600 50=true := by decide +kernel
def LTests650 : many tailCheck 650 50=true := by decide +kernel
def LTests700 : many tailCheck 700 50=true := by decide +kernel
def LTests750 : many tailCheck 750 50=true := by decide +kernel
def LTests800 : many tailCheck 800 50=true := by decide +kernel
def LTests850 : many tailCheck 850 50=true := by decide +kernel
def LTests900 : many tailCheck 900 50=true := by decide +kernel
def LTests950 : many tailCheck 950 50=true := by decide +kernel
def LTests1000 : many tailCheck 1000 50=true := by decide +kernel
def LTests1050 : many tailCheck 1050 50=true := by decide +kernel
def LTests1100 : many tailCheck 1100 50=true := by decide +kernel
def LTests1150 : many tailCheck 1150 50=true := by decide +kernel
def LTests1200 : many tailCheck 1200 50=true := by decide +kernel
def LTests1250 : many tailCheck 1250 50=true := by decide +kernel
def LTests1300 : many tailCheck 1300 50=true := by decide +kernel
def LTests1350 : many tailCheck 1350 50=true := by decide +kernel
def LTests1400 : many tailCheck 1400 50=true := by decide +kernel
def LTests1450 : many tailCheck 1450 50=true := by decide +kernel
def LTests1500 : many tailCheck 1500 50=true := by decide +kernel
def LTests1550 : many tailCheck 1550 50=true := by decide +kernel
def LTests1600 : many tailCheck 1600 4=true := by decide +kernel
end Sun.OG

/- Adapted from Google DeepMind formal-papers, Apache License 2.0, at
https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/NumberTheory/QuadraticForm/ThreeSquares
Files Defs.lean, Reduction.lean and GaussLegendre.lean. Imports consolidated
and module visibility replaced to support Lean 4.33.1 and a single-file proof. -/

section ExceptionalNumbers

namespace Int

theorem odd_sq_emod_eight {a : ℤ} (ha : Odd a) : a ^ 2 % 8 = 1 := by
  have := Int.eight_dvd_sq_sub_one_of_odd ha; omega

end Int

namespace Nat

def IsThreeSquareExceptional (n : ℕ) : Prop :=
  ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7)

theorem isThreeSquareExceptional_def (n : ℕ) :
    n.IsThreeSquareExceptional = (∃ k l : ℕ, n = 4 ^ k * (8 * l + 7)) := rfl

@[simp]
theorem isThreeSquareExceptional_iff (n : ℕ) :
    n.IsThreeSquareExceptional ↔ ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7) := Iff.rfl

theorem IsThreeSquareExceptional.pos {n : ℕ} (hn : n.IsThreeSquareExceptional) : 0 < n := by
  rcases hn with ⟨k, l, rfl⟩; positivity

theorem not_isThreeSquareExceptional_zero : ¬ IsThreeSquareExceptional 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

theorem isThreeSquareExceptional_of_mod_eight_eq_seven {n : ℕ} (hn : n % 8 = 7) :
    n.IsThreeSquareExceptional :=
  ⟨0, n / 8, by omega⟩

theorem isThreeSquareExceptional_iff_mod_eight_eq_seven {n : ℕ} (hn : ¬ 4 ∣ n) :
    n.IsThreeSquareExceptional ↔ n % 8 = 7 := by
  refine ⟨?_, isThreeSquareExceptional_of_mod_eight_eq_seven⟩
  rintro ⟨k, l, rfl⟩
  rcases k with _ | k
  · omega
  · exact (hn ⟨4 ^ k * (8 * l + 7), by rw [pow_succ']; ring⟩).elim

theorem four_mul_isThreeSquareExceptional_iff (n : ℕ) :
    (4 * n).IsThreeSquareExceptional ↔ n.IsThreeSquareExceptional := by
  refine ⟨?_, fun ⟨k, l, h⟩ ↦ ⟨k + 1, l, by rw [h, pow_succ']; ring⟩⟩
  rintro ⟨k, l, h⟩
  rcases k with _ | k
  · omega
  · refine ⟨k, l, ?_⟩
    have h4 : 4 * n = 4 * (4 ^ k * (8 * l + 7)) := by rw [pow_succ'] at h; linarith
    exact Nat.mul_left_cancel (by decide : 0 < 4) h4

private lemma not_isThreeSquareExceptional_of_mod_eight_ne {n : ℕ}
    (h0 : n % 8 ≠ 0) (h4 : n % 8 ≠ 4) (h7 : n % 8 ≠ 7) :
    ¬ n.IsThreeSquareExceptional := by
  rw [isThreeSquareExceptional_iff_mod_eight_eq_seven (by omega)]; exact h7

theorem not_isThreeSquareExceptional_of_mod_four_eq_one {n : ℕ} (hn : n % 4 = 1) :
    ¬ n.IsThreeSquareExceptional :=
  not_isThreeSquareExceptional_of_mod_eight_ne (by omega) (by omega) (by omega)

theorem not_isThreeSquareExceptional_of_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) :
    ¬ n.IsThreeSquareExceptional :=
  not_isThreeSquareExceptional_of_mod_eight_ne (by omega) (by omega) (by omega)

theorem not_isThreeSquareExceptional_of_mod_eight_eq_three {n : ℕ} (hn : n % 8 = 3) :
    ¬ n.IsThreeSquareExceptional :=
  not_isThreeSquareExceptional_of_mod_eight_ne (by omega) (by omega) (by omega)

theorem odd_sq_emod_eight {u : ℕ} (hu : Odd u) : u ^ 2 % 8 = 1 := by
  have hu_int : Odd (u : ℤ) := by rcases hu with ⟨m, rfl⟩; exact ⟨m, by push_cast; ring⟩
  exact_mod_cast Int.odd_sq_emod_eight hu_int

theorem odd_sq_mul_isThreeSquareExceptional_iff {u : ℕ} (hu : Odd u) (n : ℕ) :
    (u ^ 2 * n).IsThreeSquareExceptional ↔ n.IsThreeSquareExceptional := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [mul_zero]
    · by_cases hn4 : 4 ∣ n
      · rcases hn4 with ⟨n', rfl⟩
        have hlt : n' < 4 * n' := by omega
        have hmul : u ^ 2 * (4 * n') = 4 * (u ^ 2 * n') := by ring
        rw [hmul, four_mul_isThreeSquareExceptional_iff, four_mul_isThreeSquareExceptional_iff,
          ih n' hlt]
      · have hu8 : u ^ 2 % 8 = 1 := odd_sq_emod_eight hu
        have hmod : (u ^ 2 * n) % 8 = n % 8 := by rw [Nat.mul_mod, hu8, one_mul, Nat.mod_mod]
        rw [isThreeSquareExceptional_iff_mod_eight_eq_seven (by omega),
          isThreeSquareExceptional_iff_mod_eight_eq_seven hn4, hmod]

theorem sq_mul_isThreeSquareExceptional_iff {d : ℕ} (hd : d ≠ 0) (n : ℕ) :
    (d ^ 2 * n).IsThreeSquareExceptional ↔ n.IsThreeSquareExceptional := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases Nat.even_or_odd d with ⟨d', rfl⟩ | hodd
    · have hmul : (d' + d') ^ 2 * n = 4 * (d' ^ 2 * n) := by ring
      rw [hmul, four_mul_isThreeSquareExceptional_iff, ih d' (by omega) (by omega)]
    · exact odd_sq_mul_isThreeSquareExceptional_iff hodd n

theorem isThreeSquareExceptional_seven : IsThreeSquareExceptional 7 :=
  isThreeSquareExceptional_of_mod_eight_eq_seven rfl

theorem exists_isThreeSquareExceptional : ∃ n : ℕ, n.IsThreeSquareExceptional :=
  ⟨7, isThreeSquareExceptional_seven⟩

theorem exists_not_isThreeSquareExceptional : ∃ n : ℕ, ¬ n.IsThreeSquareExceptional :=
  ⟨3, not_isThreeSquareExceptional_of_mod_eight_eq_three rfl⟩

end Nat

end ExceptionalNumbers

section SumThreeSquares

namespace Nat

def IsSumThreeSquares (n : ℕ) : Prop :=
  ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n

theorem isSumThreeSquares_def (n : ℕ) :
    n.IsSumThreeSquares = (∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) := rfl

@[simp]
theorem isSumThreeSquares_iff (n : ℕ) :
    n.IsSumThreeSquares ↔ ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n := Iff.rfl

theorem isSumThreeSquares_iff_int (n : ℕ) :
    n.IsSumThreeSquares ↔ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := by
  refine ⟨fun ⟨a, b, c, h⟩ ↦ ⟨a, b, c, by exact_mod_cast h⟩, fun ⟨x, y, z, h⟩ ↦ ?_⟩
  refine ⟨x.natAbs, y.natAbs, z.natAbs, (Nat.cast_inj (R := ℤ)).mp ?_⟩
  simpa only [Nat.cast_add, Nat.cast_pow, Int.natCast_natAbs, sq_abs] using h

theorem isSumThreeSquares_iff_weightedSumSquares (n : ℕ) :
    n.IsSumThreeSquares ↔
      ∃ v : Fin 3 → ℤ, QuadraticMap.weightedSumSquares ℤ (1 : Fin 3 → ℤ) v = (n : ℤ) := by
  rw [isSumThreeSquares_iff_int]
  refine ⟨fun ⟨x, y, z, h⟩ ↦ ⟨![x, y, z], ?_⟩, fun ⟨v, h⟩ ↦ ⟨v 0, v 1, v 2, ?_⟩⟩
  · rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
    simp only [Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_smul, ← sq, h]
  · rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three] at h
    simpa only [Pi.one_apply, one_smul, ← sq] using h

theorem isSumThreeSquares_zero : IsSumThreeSquares 0 := ⟨0, 0, 0, rfl⟩

theorem isSumThreeSquares_one : IsSumThreeSquares 1 := ⟨1, 0, 0, rfl⟩

theorem isSumThreeSquares_two : IsSumThreeSquares 2 := ⟨1, 1, 0, rfl⟩

theorem isSumThreeSquares_three : IsSumThreeSquares 3 := ⟨1, 1, 1, rfl⟩

theorem IsSumThreeSquares.sq_mul {n : ℕ} (hn : n.IsSumThreeSquares) (d : ℕ) :
    (d ^ 2 * n).IsSumThreeSquares := by
  rcases hn with ⟨a, b, c, rfl⟩
  exact ⟨d * a, d * b, d * c, by ring⟩

theorem sq_emod_eight_mem (a : ℕ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have hr : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  have hsq : a ^ 2 = 8 * (2 * (a / 4) ^ 2 + (a / 4) * (a % 4)) + (a % 4) ^ 2 := by
    conv_lhs => rw [hr]
    ring
  have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
  interval_cases a % 4 <;> norm_num at hsq <;> omega

theorem sq_emod_four_eq_zero_or_one (a : ℕ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  have h8 := sq_emod_eight_mem a; omega

private lemma sq_mod_four (t : ℕ) : t ^ 2 % 4 = t % 2 := by
  have h : t ^ 2 = 4 * (t / 2 * (t / 2) + t / 2 * (t % 2)) + (t % 2) ^ 2 := by
    conv_lhs => rw [show t = 2 * (t / 2) + t % 2 by omega]
    ring
  have h2 : t % 2 < 2 := by omega
  interval_cases t % 2 <;> norm_num at h <;> omega

theorem four_mul_isSumThreeSquares_iff (n : ℕ) :
    (4 * n).IsSumThreeSquares ↔ n.IsSumThreeSquares := by
  refine ⟨?_, fun h ↦ by simpa using h.sq_mul 2⟩
  rintro ⟨a, b, c, h⟩
  have ha4 := sq_mod_four a
  have hb4 := sq_mod_four b
  have hc4 := sq_mod_four c
  rcases Nat.dvd_of_mod_eq_zero (by omega : a % 2 = 0) with ⟨a', rfl⟩
  rcases Nat.dvd_of_mod_eq_zero (by omega : b % 2 = 0) with ⟨b', rfl⟩
  rcases Nat.dvd_of_mod_eq_zero (by omega : c % 2 = 0) with ⟨c', rfl⟩
  refine ⟨a', b', c', Nat.mul_left_cancel (by decide : 0 < 4) ?_⟩
  linarith [h, show (2 * a') ^ 2 + (2 * b') ^ 2 + (2 * c') ^ 2 =
    4 * (a' ^ 2 + b' ^ 2 + c' ^ 2) by ring]

theorem IsThreeSquareExceptional.not_isSumThreeSquares {n : ℕ}
    (hn : n.IsThreeSquareExceptional) : ¬ n.IsSumThreeSquares := by
  rcases hn with ⟨k, l, rfl⟩
  induction k with
  | zero =>
    rintro ⟨a, b, c, h⟩
    have ha := sq_emod_eight_mem a
    have hb := sq_emod_eight_mem b
    have hc := sq_emod_eight_mem c
    omega
  | succ k ih => rwa [pow_succ', mul_assoc, four_mul_isSumThreeSquares_iff]

theorem exists_isSumThreeSquares : ∃ n : ℕ, n.IsSumThreeSquares := ⟨3, isSumThreeSquares_three⟩

theorem exists_not_isSumThreeSquares : ∃ n : ℕ, ¬ n.IsSumThreeSquares :=
  ⟨7, isThreeSquareExceptional_seven.not_isSumThreeSquares⟩

end Nat

namespace Int

theorem not_exists_sq_add_sq_add_sq_of_isThreeSquareExceptional {n : ℕ}
    (hn : n.IsThreeSquareExceptional) :
    ¬ ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) :=
  mt (Nat.isSumThreeSquares_iff_int n).mpr hn.not_isSumThreeSquares

end Int

end SumThreeSquares

section UnimodularTernaryReduction

namespace Int

theorem four_mul_sub_mul_ediv_sq_le (z : ℤ) {m : ℤ} (hm : 0 < m) :
    4 * (z - m * ((2 * z + m) / (2 * m))) ^ 2 ≤ m ^ 2 := by
  have hm2 : 0 < 2 * m := by omega
  have hdiv : (2 * z + m) % (2 * m) + 2 * m * ((2 * z + m) / (2 * m)) = 2 * z + m :=
    Int.emod_add_mul_ediv (2 * z + m) (2 * m)
  have h0 : 0 ≤ (2 * z + m) % (2 * m) := Int.emod_nonneg (2 * z + m) (by omega)
  have hlt : (2 * z + m) % (2 * m) < 2 * m := Int.emod_lt_of_pos (2 * z + m) hm2
  generalize (2 * z + m) % (2 * m) = r at hdiv h0 hlt
  generalize (2 * z + m) / (2 * m) = q at hdiv ⊢
  have hsq : 4 * (z - m * q) ^ 2 = (r - m) ^ 2 := by
    calc 4 * (z - m * q) ^ 2 = (2 * (z - m * q)) ^ 2 := by ring
      _ = (r - m) ^ 2 := by congr 1; linarith
  rw [hsq]; nlinarith

theorem eq_one_of_mul_sq_le {g : ℕ} {μ val : ℤ} (hμ : 0 < μ) (hle : μ ≤ val)
    (heq : μ = (g : ℤ) ^ 2 * val) : g = 1 := by
  by_contra hg1
  rcases eq_or_ne g 0 with rfl | hg0
  · norm_num at heq; omega
  · have hg2 : (2 : ℤ) ≤ (g : ℤ) := by omega
    have hg4 : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith only [hg2]
    have h4val : 4 * val ≤ (g : ℤ) ^ 2 * val := mul_le_mul_of_nonneg_right hg4 (by omega)
    linarith

theorem eq_one_of_sq_mul_eq_one {g : ℕ} {val : ℤ} (heq : 1 = (g : ℤ) ^ 2 * val) : g = 1 := by
  have hg1 : (g : ℤ) ^ 2 ≤ 1 := Int.le_of_dvd zero_lt_one ⟨val, heq⟩
  by_contra hne
  rcases eq_or_ne g 0 with rfl | hg0
  · norm_num at heq
  · have : (2 : ℤ) ≤ (g : ℤ) := by omega
    nlinarith

private lemma mul_gcdA_add_mul_gcdB_of_gcd_eq_one {x y : ℤ} (h : Int.gcd x y = 1) :
    x * x.gcdA y + y * x.gcdB y = 1 := by
  simpa [h] using (Int.gcd_eq_gcd_ab x y).symm

theorem exists_three_mul_sq_le_four_mul_sub_sq {a b c : ℤ}
    (hpos : ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 → 0 < a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧
      3 * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ^ 2 ≤ 4 * (a * c - b ^ 2) := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧
      a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = (n : ℤ) := by
    have ha : 0 < a := by simpa using hpos 1 0 (Or.inl one_ne_zero)
    exact ⟨a.toNat, by omega, 1, 0, Or.inl one_ne_zero, by simp; omega⟩
  obtain ⟨hμ_pos, x₀, y₀, hxy₀, hμ_eq⟩ := Nat.find_spec hex
  have hμ_min_raw : ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 →
      (Nat.find hex : ℤ) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
    intro x y hxy
    have hq_pos := hpos x y hxy
    have hle := Nat.find_min' (m := (a * x ^ 2 + 2 * b * x * y + c * y ^ 2).toNat) hex
      ⟨by omega, x, y, hxy, by omega⟩
    omega
  generalize Nat.find hex = μ at hμ_pos hμ_eq hμ_min_raw
  have hgcd : Int.gcd x₀ y₀ = 1 := by
    obtain ⟨x₁, hx₁⟩ := Int.gcd_dvd_left x₀ y₀
    obtain ⟨y₁, hy₁⟩ := Int.gcd_dvd_right x₀ y₀
    generalize Int.gcd x₀ y₀ = g at hx₁ hy₁
    have hxy₁ : x₁ ≠ 0 ∨ y₁ ≠ 0 :=
      hxy₀.imp (fun hx0 h ↦ hx0 (by rw [hx₁, h, mul_zero]))
        (fun hy0 h ↦ hy0 (by rw [hy₁, h, mul_zero]))
    have hscale : (μ : ℤ) = (g : ℤ) ^ 2 * (a * x₁ ^ 2 + 2 * b * x₁ * y₁ + c * y₁ ^ 2) := by
      rw [← hμ_eq, hx₁, hy₁]; ring
    exact eq_one_of_mul_sq_le (by exact_mod_cast hμ_pos) (hμ_min_raw x₁ y₁ hxy₁) hscale
  have hbez := mul_gcdA_add_mul_gcdB_of_gcd_eq_one hgcd
  generalize x₀.gcdA y₀ = u at hbez
  generalize x₀.gcdB y₀ = v at hbez
  let b' := -a * x₀ * v + b * (x₀ * u - y₀ * v) + c * y₀ * u
  let c' := a * v ^ 2 - 2 * b * u * v + c * u ^ 2
  let q := (2 * -b' + (μ : ℤ)) / (2 * (μ : ℤ))
  have hq : 4 * (-b' - (μ : ℤ) * q) ^ 2 ≤ (μ : ℤ) ^ 2 :=
    four_mul_sub_mul_ediv_sq_le (-b') (by exact_mod_cast hμ_pos)
  let x := x₀ * q - v
  let y := y₀ * q + u
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h0
    have h2 : x₀ * y - y₀ * x = x₀ * u + y₀ * v := by dsimp only [x, y]; ring
    rw [h0.1, h0.2, hbez] at h2; norm_num at h2
  have hmin := hμ_min_raw x y hxy
  have hquad : a * x ^ 2 + 2 * b * x * y + c * y ^ 2 = (μ : ℤ) * q ^ 2 + 2 * b' * q + c' := by
    rw [← hμ_eq]; dsimp only [x, y, b', c']; ring
  have hdet : (μ : ℤ) * c' - b' ^ 2 = a * c - b ^ 2 := by
    have hdet0 : (a * x₀ ^ 2 + 2 * b * x₀ * y₀ + c * y₀ ^ 2) * c' - b' ^ 2 =
        (a * c - b ^ 2) * (x₀ * u + y₀ * v) ^ 2 := by dsimp only [b', c']; ring
    rwa [hμ_eq, hbez, one_pow, mul_one] at hdet0
  have hcomp : (μ : ℤ) * ((μ : ℤ) * q ^ 2 + 2 * b' * q + c') =
      (-b' - (μ : ℤ) * q) ^ 2 + ((μ : ℤ) * c' - b' ^ 2) := by ring
  refine ⟨x₀, y₀, hxy₀, ?_⟩
  rw [hμ_eq]
  have hμ_int : (0 : ℤ) < (μ : ℤ) := by exact_mod_cast hμ_pos
  nlinarith [hmin, hquad, hdet, hcomp, hq]

end Int

namespace Matrix

theorem dotProduct_congr_transpose_mul_mul (A P : Matrix (Fin 3) (Fin 3) ℤ) (w : Fin 3 → ℤ) :
    dotProduct w ((Pᵀ * A * P).mulVec w) = dotProduct (P.mulVec w) (A.mulVec (P.mulVec w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

theorem isSymm_transpose_mul_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hA : A.IsSymm)
    (P : Matrix (Fin 3) (Fin 3) ℤ) : (Pᵀ * A * P).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

theorem mulVec_ne_zero_of_det_eq_one {P : Matrix (Fin 3) (Fin 3) ℤ} (hdet : P.det = 1)
    {w : Fin 3 → ℤ} (hw : w ≠ 0) : P.mulVec w ≠ 0 := by
  intro h0
  have hadj : P.adjugate.mulVec (P.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mulVec]
  rw [h0, Matrix.mulVec_zero] at hadj
  exact hw hadj.symm

theorem exists_smul_and_dotProduct_eq_gcd_sq_mul (A : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    ∃ w : Fin 3 → ℤ, v = (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) • w ∧
      dotProduct v (A.mulVec v) =
        (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) ^ 2 * dotProduct w (A.mulVec w) := by
  have hd0 : (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) ∣ v 0 :=
    dvd_trans (Int.gcd_dvd_left (Int.gcd (v 0) (v 1) : ℤ) (v 2)) (Int.gcd_dvd_left (v 0) (v 1))
  have hd1 : (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) ∣ v 1 :=
    dvd_trans (Int.gcd_dvd_left (Int.gcd (v 0) (v 1) : ℤ) (v 2)) (Int.gcd_dvd_right (v 0) (v 1))
  have hd2 : (Int.gcd (Int.gcd (v 0) (v 1)) (v 2) : ℤ) ∣ v 2 :=
    Int.gcd_dvd_right (Int.gcd (v 0) (v 1) : ℤ) (v 2)
  generalize Int.gcd (Int.gcd (v 0) (v 1)) (v 2) = g at hd0 hd1 hd2 ⊢
  obtain ⟨w₀, hw₀⟩ := hd0; obtain ⟨w₁, hw₁⟩ := hd1; obtain ⟨w₂, hw₂⟩ := hd2
  let w : Fin 3 → ℤ := ![w₀, w₁, w₂]
  have hv_eq : v = (g : ℤ) • w := by
    ext i; fin_cases i <;> simp [w, hw₀, hw₁, hw₂]
  refine ⟨w, hv_eq, ?_⟩
  rw [hv_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

theorem exists_det_eq_one_col_zero_eq {v : Fin 3 → ℤ}
    (hg : Int.gcd (Int.gcd (v 0) (v 1)) (v 2) = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧ ∀ i : Fin 3, P i 0 = v i := by
  rcases eq_or_ne (Int.gcd (v 0) (v 1)) 0 with hg0 | hg0
  · have hv01 : v 0 = 0 ∧ v 1 = 0 := Int.gcd_eq_zero_iff.mp hg0
    have hv2 : Int.natAbs (v 2) = 1 := by simpa [hg0] using hg
    let P : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![0, 1, 0], ![0, 0, v 2], ![v 2, 0, 0]]
    refine ⟨P, ?_, fun i ↦ by fin_cases i <;> simp [P, hv01.1, hv01.2]⟩
    rw [Matrix.det_fin_three]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : v 2 ^ 2 = 1 := by rw [← Int.natAbs_sq, hv2, Nat.cast_one, one_pow]
    linarith [show v 2 * v 2 = v 2 ^ 2 by ring]
  · have hd0 : (Int.gcd (v 0) (v 1) : ℤ) ∣ v 0 := Int.gcd_dvd_left (v 0) (v 1)
    have hd1 : (Int.gcd (v 0) (v 1) : ℤ) ∣ v 1 := Int.gcd_dvd_right (v 0) (v 1)
    have hg_eq : Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2) = 1 := hg
    have hmul_raw : ∀ x' y' : ℤ, Int.gcd ((Int.gcd (v 0) (v 1) : ℤ) * x')
        ((Int.gcd (v 0) (v 1) : ℤ) * y') = Int.gcd (v 0) (v 1) * Int.gcd x' y' := by
      intro x' y'
      simpa [Int.natAbs_natCast] using Int.gcd_mul_left (Int.gcd (v 0) (v 1) : ℤ) x' y'
    generalize hg_def : Int.gcd (v 0) (v 1) = g at hg0 hd0 hd1 hg_eq hmul_raw
    obtain ⟨x', hx'⟩ := hd0; obtain ⟨y', hy'⟩ := hd1
    have hgcd_xy : Int.gcd x' y' = 1 := by
      have hmul := hmul_raw x' y'
      rw [← hx', ← hy', hg_def] at hmul
      exact (Nat.mul_right_inj hg0).mp (by simpa using hmul.symm)
    have hbez1 := Int.mul_gcdA_add_mul_gcdB_of_gcd_eq_one hgcd_xy
    have hbez2 := Int.mul_gcdA_add_mul_gcdB_of_gcd_eq_one hg_eq
    generalize x'.gcdA y' = u at hbez1; generalize x'.gcdB y' = w at hbez1
    generalize (g : ℤ).gcdA (v 2) = s at hbez2; generalize (g : ℤ).gcdB (v 2) = t at hbez2
    let P : Matrix (Fin 3) (Fin 3) ℤ :=
      Matrix.of ![![v 0, -w, -x' * t], ![v 1, u, -y' * t], ![v 2, 0, s]]
    refine ⟨P, ?_, fun i ↦ by fin_cases i <;> simp [P]⟩
    rw [Matrix.det_fin_three]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hx', hy']
    calc (g : ℤ) * x' * u * s - (g : ℤ) * x' * (-y' * t) * 0 -
        -w * ((g : ℤ) * y') * s + -w * (-y' * t) * v 2 +
        -x' * t * ((g : ℤ) * y') * 0 - -x' * t * u * v 2
      _ = ((g : ℤ) * s + v 2 * t) * (x' * u + y' * w) := by ring
      _ = 1 := by rw [hbez2, hbez1, mul_one]

theorem exists_det_eq_one_entry_zero_zero {A : Matrix (Fin 3) (Fin 3) ℤ} {v : Fin 3 → ℤ} {m : ℤ}
    (hm : dotProduct v (A.mulVec v) = m)
    (hg : Int.gcd (Int.gcd (v 0) (v 1)) (v 2) = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
      P.det = 1 ∧ (∀ i : Fin 3, P i 0 = v i) ∧ (Pᵀ * A * P) 0 0 = m := by
  obtain ⟨P, hP_det, hP_col⟩ := exists_det_eq_one_col_zero_eq hg
  refine ⟨P, hP_det, hP_col, ?_⟩
  let e0 : Fin 3 → ℤ := ![1, 0, 0]
  have hPe0 : P.mulVec e0 = v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0, hP_col i]
  have hquad0 : dotProduct e0 ((Pᵀ * A * P).mulVec e0) = (Pᵀ * A * P) 0 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e0]
  rw [← hquad0, dotProduct_congr_transpose_mul_mul, hPe0, hm]

def firstRowShear (A : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, -A 0 1, -A 0 2], ![0, 1, 0], ![0, 0, 1]]

theorem firstRowShear_def (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear = Matrix.of ![![1, -A 0 1, -A 0 2], ![0, 1, 0], ![0, 0, 1]] := rfl

@[simp] theorem firstRowShear_diag (A : Matrix (Fin 3) (Fin 3) ℤ) (i : Fin 3) :
    A.firstRowShear i i = 1 := by fin_cases i <;> rfl

@[simp] theorem firstRowShear_zero_one (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 0 1 = -A 0 1 := rfl

@[simp] theorem firstRowShear_zero_two (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 0 2 = -A 0 2 := rfl

@[simp] theorem firstRowShear_one_zero (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 1 0 = 0 := rfl

@[simp] theorem firstRowShear_one_two (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 1 2 = 0 := rfl

@[simp] theorem firstRowShear_two_zero (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 2 0 = 0 := rfl

@[simp] theorem firstRowShear_two_one (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear 2 1 = 0 := rfl

@[simp] theorem det_firstRowShear (A : Matrix (Fin 3) (Fin 3) ℤ) :
    A.firstRowShear.det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [Fin.isValue, firstRowShear_diag, firstRowShear_one_zero,
    firstRowShear_two_zero, firstRowShear_two_one]
  ring

theorem transpose_firstRowShear_mul_self_zero_zero {A : Matrix (Fin 3) (Fin 3) ℤ}
    (h00 : A 0 0 = 1) :
    (A.firstRowShearᵀ * A * A.firstRowShear) 0 0 = 1 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue,
    firstRowShear_diag, firstRowShear_one_zero, firstRowShear_two_zero, h00]; ring

theorem transpose_firstRowShear_mul_self_zero_ne {A : Matrix (Fin 3) (Fin 3) ℤ}
    (h00 : A 0 0 = 1) {j : Fin 3} (hj : j ≠ 0) :
    (A.firstRowShearᵀ * A * A.firstRowShear) 0 j = 0 := by
  fin_cases j
  · exact (hj rfl).elim
  · simp only [Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Fin.isValue, firstRowShear_diag, firstRowShear_zero_one, firstRowShear_one_zero,
      firstRowShear_two_zero, firstRowShear_two_one, h00]; ring
  · simp only [Fin.reduceFinMk, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Fin.isValue, firstRowShear_diag, firstRowShear_zero_two, firstRowShear_one_zero,
      firstRowShear_one_two, firstRowShear_two_zero, h00]; ring

theorem transpose_firstRowShear_mul_self_ne_zero {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : A.IsSymm) (h00 : A 0 0 = 1) {i : Fin 3} (hi : i ≠ 0) :
    (A.firstRowShearᵀ * A * A.firstRowShear) i 0 = 0 := by
  rw [(isSymm_transpose_mul_mul hA A.firstRowShear).apply 0 i]
  exact transpose_firstRowShear_mul_self_zero_ne h00 hi

theorem exists_dotProduct_mulVec_eq_one_of_isSymm_det_eq_one {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : A.IsSymm) (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < dotProduct v (A.mulVec v))
    (hdet : A.det = 1) :
    ∃ v : Fin 3 → ℤ, dotProduct v (A.mulVec v) = 1 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ dotProduct v (A.mulVec v) = (n : ℤ) := by
    let e0 : Fin 3 → ℤ := ![1, 0, 0]
    have he0 : e0 ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
    have hq0 : 0 < dotProduct e0 (A.mulVec e0) := hpos e0 he0
    exact ⟨(dotProduct e0 (A.mulVec e0)).toNat, by omega, e0, he0, by omega⟩
  obtain ⟨hμ_pos, v₀, hv₀, hμ_eq⟩ := Nat.find_spec hex
  have hμ_min_raw : ∀ v : Fin 3 → ℤ, v ≠ 0 → (Nat.find hex : ℤ) ≤ dotProduct v (A.mulVec v) := by
    intro v hv
    have hq_pos := hpos v hv
    have hle := Nat.find_min' (m := (dotProduct v (A.mulVec v)).toNat) hex
      ⟨by omega, v, hv, by omega⟩
    omega
  generalize Nat.find hex = μ at hμ_pos hμ_eq hμ_min_raw
  have hgcd : Int.gcd (Int.gcd (v₀ 0) (v₀ 1)) (v₀ 2) = 1 := by
    obtain ⟨w, hv_eq, hscale⟩ := exists_smul_and_dotProduct_eq_gcd_sq_mul A v₀
    have hw_ne : w ≠ 0 := fun h ↦ hv₀ (by rw [hv_eq, h, smul_zero])
    rw [hμ_eq] at hscale
    exact Int.eq_one_of_mul_sq_le (by exact_mod_cast hμ_pos) (hμ_min_raw w hw_ne) hscale
  obtain ⟨P, hP_det, _, hB_00⟩ := exists_det_eq_one_entry_zero_zero hμ_eq hgcd
  set B := Pᵀ * A * P
  have hB_symm : B.IsSymm := isSymm_transpose_mul_mul hA P
  have hB_det : B.det = 1 := by simp [B, Matrix.det_mul, Matrix.det_transpose, hP_det, hdet]
  have hB10 : B 1 0 = B 0 1 := hB_symm.apply 0 1
  have hB20 : B 2 0 = B 0 2 := hB_symm.apply 0 2
  have hB21 : B 2 1 = B 1 2 := hB_symm.apply 1 2
  let α₂ := (μ : ℤ) * B 1 1 - B 0 1 ^ 2
  let β₂ := (μ : ℤ) * B 1 2 - B 0 1 * B 0 2
  let γ₂ := (μ : ℤ) * B 2 2 - B 0 2 ^ 2
  have hschur : ∀ w : Fin 3 → ℤ, (μ : ℤ) * dotProduct w (B.mulVec w) =
      ((μ : ℤ) * w 0 + B 0 1 * w 1 + B 0 2 * w 2) ^ 2 +
        (α₂ * w 1 ^ 2 + 2 * β₂ * w 1 * w 2 + γ₂ * w 2 ^ 2) := by
    intro w
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hB_00, hB10, hB20, hB21,
      α₂, β₂, γ₂]
    ring
  have hschur_det : α₂ * γ₂ - β₂ ^ 2 = (μ : ℤ) := by
    have hdet_exp := Matrix.det_fin_three B
    rw [hB_det, hB_00, hB10, hB20, hB21] at hdet_exp
    dsimp only [α₂, β₂, γ₂]
    linear_combination -(μ : ℤ) * hdet_exp
  have hschur_pos : ∀ y z : ℤ, y ≠ 0 ∨ z ≠ 0 → 0 < α₂ * y ^ 2 + 2 * β₂ * y * z + γ₂ * z ^ 2 := by
    intro y z hyz
    let w : Fin 3 → ℤ := ![-(B 0 1 * y + B 0 2 * z), (μ : ℤ) * y, (μ : ℤ) * z]
    have hw_ne : w ≠ 0 := by
      rcases hyz with hy | hz
      · exact fun h ↦ mul_ne_zero (by exact_mod_cast hμ_pos.ne') hy (congr_fun h 1)
      · exact fun h ↦ mul_ne_zero (by exact_mod_cast hμ_pos.ne') hz (congr_fun h 2)
    have hBw_pos : 0 < dotProduct w (B.mulVec w) := by
      rw [dotProduct_congr_transpose_mul_mul]
      exact hpos (P.mulVec w) (mulVec_ne_zero_of_det_eq_one hP_det hw_ne)
    have hsw : (μ : ℤ) * dotProduct w (B.mulVec w) =
        (μ : ℤ) ^ 2 * (α₂ * y ^ 2 + 2 * β₂ * y * z + γ₂ * z ^ 2) := by
      have h := hschur w
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
      linear_combination h
    have hμ_int : (0 : ℤ) < (μ : ℤ) := by exact_mod_cast hμ_pos
    nlinarith
  obtain ⟨y, z, hyz, h2d⟩ := Int.exists_three_mul_sq_le_four_mul_sub_sq hschur_pos
  let q := (2 * -(B 0 1 * y + B 0 2 * z) + (μ : ℤ)) / (2 * (μ : ℤ))
  have hq : 4 * (-(B 0 1 * y + B 0 2 * z) - (μ : ℤ) * q) ^ 2 ≤ (μ : ℤ) ^ 2 :=
    Int.four_mul_sub_mul_ediv_sq_le (-(B 0 1 * y + B 0 2 * z)) (by exact_mod_cast hμ_pos)
  let w : Fin 3 → ℤ := ![q, y, z]
  have hw_ne : w ≠ 0 := by
    rcases hyz with hy | hz
    · exact fun h ↦ hy (congr_fun h 1)
    · exact fun h ↦ hz (congr_fun h 2)
  have hBw_ge : (μ : ℤ) ≤ dotProduct w (B.mulVec w) := by
    rw [dotProduct_congr_transpose_mul_mul]
    exact hμ_min_raw (P.mulVec w) (mulVec_ne_zero_of_det_eq_one hP_det hw_ne)
  have hsw := hschur w
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsw
  have hq' : 4 * ((μ : ℤ) * q + B 0 1 * y + B 0 2 * z) ^ 2 ≤ (μ : ℤ) ^ 2 := by
    linarith [hq, show (-(B 0 1 * y + B 0 2 * z) - (μ : ℤ) * q) ^ 2 =
      ((μ : ℤ) * q + B 0 1 * y + B 0 2 * z) ^ 2 by ring]
  have hμ1 : μ = 1 := by
    have hμ_int : (1 : ℤ) ≤ (μ : ℤ) := by exact_mod_cast hμ_pos
    generalize α₂ * y ^ 2 + 2 * β₂ * y * z + γ₂ * z ^ 2 = s₂ at h2d hsw
    generalize (μ : ℤ) * q + B 0 1 * y + B 0 2 * z = r₀ at hsw hq'
    generalize dotProduct w (B.mulVec w) = bw at hBw_ge hsw
    rw [hschur_det] at h2d
    have h3μ2 : 3 * (μ : ℤ) ^ 2 ≤ 4 * s₂ := by nlinarith only [hμ_int, hBw_ge, hsw, hq']
    have h27 : 27 * (μ : ℤ) ^ 4 ≤ 64 * (μ : ℤ) := by nlinarith only [h3μ2, h2d]
    by_contra hne
    have h2 : (2 : ℤ) ≤ (μ : ℤ) := by omega
    have hsq4 : (4 : ℤ) ≤ (μ : ℤ) ^ 2 := by nlinarith only [h2]
    have hcube8 : (8 : ℤ) ≤ (μ : ℤ) ^ 3 := by
      have h3 : (μ : ℤ) ^ 3 = (μ : ℤ) * (μ : ℤ) ^ 2 := by ring
      nlinarith only [h2, hsq4, h3]
    have h4 : 27 * (μ : ℤ) ^ 4 = (μ : ℤ) * (27 * (μ : ℤ) ^ 3) := by ring
    nlinarith only [h2, h27, h4, hcube8]
  exact ⟨v₀, by simpa [hμ1] using hμ_eq⟩

theorem exists_transpose_mul_self_of_isSymm_det_eq_one {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : A.IsSymm) (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < dotProduct v (A.mulVec v))
    (hdet : A.det = 1) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℤ, R.det = 1 ∧ Rᵀ * R = A := by
  obtain ⟨v₀, hv₀_eq⟩ := exists_dotProduct_mulVec_eq_one_of_isSymm_det_eq_one hA hpos hdet
  have hgcd₀ : Int.gcd (Int.gcd (v₀ 0) (v₀ 1)) (v₀ 2) = 1 := by
    obtain ⟨w, _, hscale⟩ := exists_smul_and_dotProduct_eq_gcd_sq_mul A v₀
    rw [hv₀_eq] at hscale
    exact Int.eq_one_of_sq_mul_eq_one hscale
  obtain ⟨P₁, hP₁_det, _, hA₁_00⟩ := exists_det_eq_one_entry_zero_zero hv₀_eq hgcd₀
  set A₁ := P₁ᵀ * A * P₁
  have hA₁_symm : A₁.IsSymm := isSymm_transpose_mul_mul hA P₁
  let S₁ := A₁.firstRowShear
  have hS₁_det : S₁.det = 1 := A₁.det_firstRowShear
  have hA₂_00 : (S₁ᵀ * A₁ * S₁) 0 0 = 1 := transpose_firstRowShear_mul_self_zero_zero hA₁_00
  have hA₂_01 : (S₁ᵀ * A₁ * S₁) 0 1 = 0 :=
    transpose_firstRowShear_mul_self_zero_ne hA₁_00 (by decide)
  have hA₂_02 : (S₁ᵀ * A₁ * S₁) 0 2 = 0 :=
    transpose_firstRowShear_mul_self_zero_ne hA₁_00 (by decide)
  have hA₂_10 : (S₁ᵀ * A₁ * S₁) 1 0 = 0 :=
    transpose_firstRowShear_mul_self_ne_zero hA₁_symm hA₁_00 (by decide)
  have hA₂_20 : (S₁ᵀ * A₁ * S₁) 2 0 = 0 :=
    transpose_firstRowShear_mul_self_ne_zero hA₁_symm hA₁_00 (by decide)
  set A₂ := S₁ᵀ * A₁ * S₁
  have hA₂_symm : A₂.IsSymm := isSymm_transpose_mul_mul hA₁_symm S₁
  have hA₂_det : A₂.det = 1 := by
    simp [A₂, A₁, Matrix.det_mul, Matrix.det_transpose, hS₁_det, hP₁_det, hdet]
  have hA₂_21 : A₂ 2 1 = A₂ 1 2 := hA₂_symm.apply 1 2
  have hdet2 : A₂ 1 1 * A₂ 2 2 - A₂ 1 2 ^ 2 = 1 := by
    have h3 : A₂.det = A₂ 1 1 * A₂ 2 2 - A₂ 1 2 ^ 2 := by
      rw [Matrix.det_fin_three, hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20, hA₂_21]; ring
    linarith [h3, hA₂_det]
  have hpos2 : ∀ x y : ℤ, x ≠ 0 ∨ y ≠ 0 →
      0 < A₂ 1 1 * x ^ 2 + 2 * A₂ 1 2 * x * y + A₂ 2 2 * y ^ 2 := by
    intro x y hxy
    let w : Fin 3 → ℤ := ![0, x, y]
    have hw_ne : w ≠ 0 := by
      rcases hxy with hx | hy
      · exact fun h ↦ hx (congr_fun h 1)
      · exact fun h ↦ hy (congr_fun h 2)
    have hAw : 0 < dotProduct w (A₂.mulVec w) := by
      rw [dotProduct_congr_transpose_mul_mul, dotProduct_congr_transpose_mul_mul]
      exact hpos _
        (mulVec_ne_zero_of_det_eq_one hP₁_det (mulVec_ne_zero_of_det_eq_one hS₁_det hw_ne))
    have hexp : dotProduct w (A₂.mulVec w) =
        A₂ 1 1 * x ^ 2 + 2 * A₂ 1 2 * x * y + A₂ 2 2 * y ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20, hA₂_21]
      ring
    linarith
  obtain ⟨x, y, hxy, hsq2⟩ := Int.exists_three_mul_sq_le_four_mul_sub_sq hpos2
  have hpos_xy := hpos2 x y hxy
  have hval1 : A₂ 1 1 * x ^ 2 + 2 * A₂ 1 2 * x * y + A₂ 2 2 * y ^ 2 = 1 := by
    rw [hdet2] at hsq2; nlinarith
  have hgcd2 : Int.gcd x y = 1 := by
    obtain ⟨x', hx'⟩ := Int.gcd_dvd_left x y
    obtain ⟨y', hy'⟩ := Int.gcd_dvd_right x y
    generalize Int.gcd x y = g at hx' hy'
    have hscale : (1 : ℤ) =
        (g : ℤ) ^ 2 * (A₂ 1 1 * x' ^ 2 + 2 * A₂ 1 2 * x' * y' + A₂ 2 2 * y' ^ 2) := by
      rw [← hval1, hx', hy']; ring
    exact Int.eq_one_of_sq_mul_eq_one hscale
  have hbez := Int.mul_gcdA_add_mul_gcdB_of_gcd_eq_one hgcd2
  generalize x.gcdA y = u at hbez; generalize x.gcdB y = v at hbez
  let P₂ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, x, -v], ![0, y, u]]
  have hP₂_det : P₂.det = 1 := by
    rw [Matrix.det_fin_three]; simp only [P₂, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linarith [hbez]
  set A₃ := P₂ᵀ * A₂ * P₂
  have hA₃_symm : A₃.IsSymm := isSymm_transpose_mul_mul hA₂_symm P₂
  have hA₃_entries : A₃ 0 0 = 1 ∧ A₃ 0 1 = 0 ∧ A₃ 0 2 = 0 ∧ A₃ 1 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [A₃, P₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20]; ring
    · simp only [A₃, P₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20]; ring
    · simp only [A₃, P₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₂_00, hA₂_01, hA₂_02, hA₂_10, hA₂_20]; ring
    · simp only [A₃, P₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₂_01, hA₂_02, hA₂_10, hA₂_20, hA₂_21]; linarith [hval1]
  let S₂ : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 1, -A₃ 1 2], ![0, 0, 1]]
  have hS₂_det : S₂.det = 1 := by rw [Matrix.det_fin_three]; simp [S₂]
  set Q := P₁ * S₁ * P₂ * S₂
  have hQ_det : Q.det = 1 := by simp [Q, Matrix.det_mul, hP₁_det, hS₁_det, hP₂_det, hS₂_det]
  have hA₃_10 : A₃ 1 0 = 0 := (hA₃_symm.apply 0 1).trans hA₃_entries.2.1
  have hA₃_20 : A₃ 2 0 = 0 := (hA₃_symm.apply 0 2).trans hA₃_entries.2.2.1
  have hA₃_21 : A₃ 2 1 = A₃ 1 2 := hA₃_symm.apply 1 2
  set A₄ := S₂ᵀ * A₃ * S₂
  have hA₄_eq : Qᵀ * A * Q = A₄ := by
    simp only [Q, A₄, A₃, A₂, A₁, Matrix.transpose_mul, Matrix.mul_assoc]
  have hA₄_det : A₄.det = 1 := by
    rw [← hA₄_eq]; simp [Matrix.det_mul, Matrix.det_transpose, hQ_det, hdet]
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21⟩ :
      A₄ 0 0 = 1 ∧ A₄ 0 1 = 0 ∧ A₄ 0 2 = 0 ∧ A₄ 1 0 = 0 ∧ A₄ 1 1 = 1 ∧
      A₄ 1 2 = 0 ∧ A₄ 2 0 = 0 ∧ A₄ 2 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [A₄, S₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hA₃_entries.1, hA₃_entries.2.1, hA₃_entries.2.2.1, hA₃_entries.2.2.2,
        hA₃_10, hA₃_20, hA₃_21] <;> ring
  have h22 : A₄ 2 2 = 1 := by
    have hdet4 : A₄.det = A₄ 2 2 := by
      rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21]; ring
    linarith [hdet4, hA₄_det]
  have hA₄_one : A₄ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  set R := Q.adjugate
  have hQR : Q * R = 1 := by simp [R, Matrix.mul_adjugate, hQ_det]
  have hR_det : R.det = 1 := by simpa [Matrix.det_mul, hQ_det] using congr_arg Matrix.det hQR
  refine ⟨R, hR_det, ?_⟩
  have hQAQ : Qᵀ * A * Q = 1 := hA₄_eq.trans hA₄_one
  calc Rᵀ * R = Rᵀ * (Qᵀ * A * Q) * R := by rw [hQAQ, Matrix.mul_one]
    _ = (Q * R)ᵀ * A * (Q * R) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [hQR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

end Matrix

end UnimodularTernaryReduction

section GaussLegendreTheorem

namespace Matrix

def ternaryBordered (m a b c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![a, c, 0], ![c, b, 1], ![0, 1, m]]

theorem ternaryBordered_def (m a b c : ℤ) :
    ternaryBordered m a b c = Matrix.of ![![a, c, 0], ![c, b, 1], ![0, 1, m]] := rfl

@[simp] theorem ternaryBordered_zero_zero (m a b c : ℤ) :
    ternaryBordered m a b c 0 0 = a := rfl

@[simp] theorem ternaryBordered_zero_one (m a b c : ℤ) :
    ternaryBordered m a b c 0 1 = c := rfl

@[simp] theorem ternaryBordered_zero_two (m a b c : ℤ) :
    ternaryBordered m a b c 0 2 = 0 := rfl

@[simp] theorem ternaryBordered_one_zero (m a b c : ℤ) :
    ternaryBordered m a b c 1 0 = c := rfl

@[simp] theorem ternaryBordered_one_one (m a b c : ℤ) :
    ternaryBordered m a b c 1 1 = b := rfl

@[simp] theorem ternaryBordered_one_two (m a b c : ℤ) :
    ternaryBordered m a b c 1 2 = 1 := rfl

@[simp] theorem ternaryBordered_two_zero (m a b c : ℤ) :
    ternaryBordered m a b c 2 0 = 0 := rfl

@[simp] theorem ternaryBordered_two_one (m a b c : ℤ) :
    ternaryBordered m a b c 2 1 = 1 := rfl

@[simp] theorem ternaryBordered_two_two (m a b c : ℤ) :
    ternaryBordered m a b c 2 2 = m := rfl

theorem isSymm_ternaryBordered (m a b c : ℤ) : (ternaryBordered m a b c).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem det_ternaryBordered (m a b c : ℤ) :
    (ternaryBordered m a b c).det = m * (a * b - c ^ 2) - a := by
  rw [Matrix.det_fin_three]; simp only [Fin.isValue, ternaryBordered_zero_zero,
    ternaryBordered_zero_one, ternaryBordered_zero_two, ternaryBordered_one_zero,
    ternaryBordered_one_one, ternaryBordered_one_two, ternaryBordered_two_zero,
    ternaryBordered_two_one, ternaryBordered_two_two]; ring

theorem det_ternaryBordered_eq_one {m a b c : ℤ} (hdet : m * (a * b - c ^ 2) - a = 1) :
    (ternaryBordered m a b c).det = 1 := by rw [det_ternaryBordered, hdet]

theorem dotProduct_mulVec_ternaryBordered_pos {m a b c : ℤ} (ha : 0 < a)
    (hq : 0 < a * b - c ^ 2) (hdet : m * (a * b - c ^ 2) - a = 1) {v : Fin 3 → ℤ}
    (hv : v ≠ 0) :
    0 < dotProduct v ((ternaryBordered m a b c).mulVec v) := by
  set q := a * b - c ^ 2
  have hid : a * q * dotProduct v ((ternaryBordered m a b c).mulVec v) =
      q * (a * v 0 + c * v 1) ^ 2 + (q * v 1 + a * v 2) ^ 2 + a * v 2 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
      ternaryBordered_zero_zero, ternaryBordered_zero_one, ternaryBordered_zero_two,
      ternaryBordered_one_zero, ternaryBordered_one_one, ternaryBordered_one_two,
      ternaryBordered_two_zero, ternaryBordered_two_one, ternaryBordered_two_two]
    dsimp only [q]
    linear_combination a * v 2 ^ 2 * hdet
  by_contra! hle
  have hnonpos : a * q * dotProduct v ((ternaryBordered m a b c).mulVec v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hq).le hle
  rw [hid] at hnonpos
  have ht1 : 0 ≤ q * (a * v 0 + c * v 1) ^ 2 := mul_nonneg hq.le (sq_nonneg _)
  have ht2 : 0 ≤ (q * v 1 + a * v 2) ^ 2 := sq_nonneg _
  have ht3 : 0 ≤ a * v 2 ^ 2 := mul_nonneg ha.le (sq_nonneg _)
  have hz0 : v 2 = 0 :=
    sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith only [hnonpos, ht1, ht2, ht3] : a * v 2 ^ 2 = 0)).resolve_left
        ha.ne')
  have hy0 : v 1 = 0 := by
    have hqy : q * v 1 = 0 := by
      simpa [hz0] using
        sq_eq_zero_iff.mp (by linarith only [hnonpos, ht1, ht2, ht3] : (q * v 1 + a * v 2) ^ 2 = 0)
    exact (mul_eq_zero.mp hqy).resolve_left hq.ne'
  have hx0 : v 0 = 0 := by
    have hqx : (a * v 0 + c * v 1) ^ 2 = 0 :=
      (mul_eq_zero.mp
        (by linarith only [hnonpos, ht1, ht2, ht3] : q * (a * v 0 + c * v 1) ^ 2 = 0)).resolve_left
        hq.ne'
    have hax : a * v 0 = 0 := by simpa [hy0] using sq_eq_zero_iff.mp hqx
    exact (mul_eq_zero.mp hax).resolve_left ha.ne'
  exact hv (by ext i; fin_cases i <;> simp [hx0, hy0, hz0])

end Matrix

namespace Int

theorem exists_sq_add_sq_add_sq_of_mul_sub_eq_one {m a b c : ℤ} (ha : 0 < a)
    (hq : 0 < a * b - c ^ 2) (hdet : m * (a * b - c ^ 2) - a = 1) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  obtain ⟨R, _, hR⟩ := Matrix.exists_transpose_mul_self_of_isSymm_det_eq_one
    (Matrix.isSymm_ternaryBordered m a b c)
    (fun _ hv ↦ Matrix.dotProduct_mulVec_ternaryBordered_pos ha hq hdet hv)
    (Matrix.det_ternaryBordered_eq_one hdet)
  refine ⟨R 0 2, R 1 2, R 2 2, ?_⟩
  have h22 : (R.transpose * R) 2 2 = Matrix.ternaryBordered m a b c 2 2 :=
    congr_fun (congr_fun hR 2) 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.ternaryBordered_two_two] at h22
  linarith [h22, show R 0 2 * R 0 2 + R 1 2 * R 1 2 + R 2 2 * R 2 2 =
    R 0 2 ^ 2 + R 1 2 ^ 2 + R 2 2 ^ 2 by ring]

end Int

namespace Nat

theorem exists_prime_gt_and_emod_four_mul_eq {m r : ℕ} (hr_lt : r < 4 * m) (hr4 : r % 4 = 1)
    (hcop : r.Coprime m) :
    ∃ p : ℕ, m < p ∧ p.Prime ∧ p % (4 * m) = r ∧ p % 4 = 1 ∧ Odd p := by
  have ha2 : r.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have ha_cop : r.Coprime (4 * m) := (by simpa using ha2.pow_right 2 : r.Coprime 4).mul_right hcop
  obtain ⟨p, hpm, hp, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq m (by omega : 4 * m ≠ 0) ha_cop
  have hp_rem : p % (4 * m) = r := by
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr_lt] at hp_mod
  have hp4 : p % 4 = 1 := by rw [← Nat.mod_mul_right_mod p 4 m, hp_rem, hr4]
  exact ⟨p, hpm, hp, hp_rem, hp4, Nat.odd_iff.mpr (by omega)⟩

private lemma coprime_of_mul_add_one_eq_mul {r m a b : ℕ} (h : a * r + 1 = b * m) :
    r.Coprime m := by
  refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_)
  have hd1 : Nat.gcd r m ∣ a * r := dvd_mul_of_dvd_right (Nat.gcd_dvd_left r m) a
  have hd2 : Nat.gcd r m ∣ b * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_right r m) b
  rw [← h] at hd2
  exact (Nat.dvd_add_right hd1).mp hd2

private lemma exists_dvd_sq_add_of_jacobiSym_neg_eq_one {m p : ℕ} (q : ℤ) (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ (m : ℤ) * q - 1) (hJm : jacobiSym (-(m : ℤ)) p = 1) :
    ∃ c : ℤ, (p : ℤ) ∣ c ^ 2 + q := by
  obtain ⟨k, hk⟩ := hdvd
  have hmq_mod : ((m : ℤ) ^ 2 * (-q)) % (p : ℤ) = (-(m : ℤ)) % (p : ℤ) := by
    have hid : (m : ℤ) ^ 2 * (-q) = -(m : ℤ) + (p : ℤ) * (-(m : ℤ) * k) := by
      linear_combination -(m : ℤ) * hk
    rw [hid, Int.add_mul_emod_self_left]
  have hJprod : jacobiSym ((m : ℤ) ^ 2 * (-q)) p = 1 := by
    rw [jacobiSym.mod_left' hmq_mod, hJm]
  rw [jacobiSym.mul_left, jacobiSym.pow_left] at hJprod
  have hJq : jacobiSym (-q) p = 1 := by
    have hsq_nn : 0 ≤ jacobiSym (m : ℤ) p ^ 2 := sq_nonneg _
    have hJq_le : jacobiSym (-q) p ≤ 1 :=
      Int.le_of_dvd zero_lt_one ⟨jacobiSym (m : ℤ) p ^ 2, by rw [mul_comm, hJprod]⟩
    nlinarith only [hJprod, hsq_nn, hJq_le]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJq
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, sq, ← hr]; simp

private lemma isSumThreeSquares_of_prime_mul_eq_add_one {m p q_nat : ℕ} (hp : p.Prime)
    (hq_nat : p + 1 = m * q_nat) (hJm : jacobiSym (-(m : ℤ)) p = 1) :
    m.IsSumThreeSquares := by
  have hq_pos : 0 < (q_nat : ℤ) := by
    rcases eq_or_ne q_nat 0 with rfl | hq0
    · omega
    · exact_mod_cast Nat.pos_of_ne_zero hq0
  have hmk : (m : ℤ) * (q_nat : ℤ) = (p : ℤ) + 1 := by exact_mod_cast hq_nat.symm
  obtain ⟨c, b, hb⟩ :=
    exists_dvd_sq_add_of_jacobiSym_neg_eq_one (q_nat : ℤ) hp ⟨1, by linarith only [hmk]⟩ hJm
  have hqb : (p : ℤ) * b - c ^ 2 = (q_nat : ℤ) := by linarith only [hb]
  rw [isSumThreeSquares_iff_int]
  exact Int.exists_sq_add_sq_add_sq_of_mul_sub_eq_one (a := (p : ℤ)) (b := b) (c := c)
    (by exact_mod_cast hp.pos) (by linarith only [hqb, hq_pos]) (by rw [hqb]; linarith only [hmk])

theorem isSumThreeSquares_of_mod_four_eq_one {m : ℕ} (hm4 : m % 4 = 1) :
    m.IsSumThreeSquares := by
  rcases eq_or_ne m 1 with rfl | hm_ne
  · exact isSumThreeSquares_one
  · have hcop : (2 * m - 1).Coprime m :=
      coprime_of_mul_add_one_eq_mul (a := 1) (b := 2) (by omega)
    obtain ⟨p, _, hp, hp_rem, hp4, hp_odd⟩ :=
      exists_prime_gt_and_emod_four_mul_eq (by omega) (by omega) hcop
    have hp_dvd : m ∣ p + 1 := by
      refine Nat.dvd_of_mod_eq_zero ?_
      rw [Nat.add_mod, ← Nat.mod_mul_left_mod p 4 m, hp_rem, ← Nat.add_mod,
        show 2 * m - 1 + 1 = m * 2 by omega, Nat.mul_mod_right]
    obtain ⟨q_nat, hq_nat⟩ := hp_dvd
    have hmk : (m : ℤ) * (q_nat : ℤ) = (p : ℤ) + 1 := by exact_mod_cast hq_nat.symm
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    refine isSumThreeSquares_of_prime_mul_eq_add_one hp hq_nat ?_
    rw [jacobiSym.neg (m : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hp4]
    have hp_mod_m : (p : ℤ) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
      rw [show (p : ℤ) = -1 + (m : ℤ) * (q_nat : ℤ) by linarith only [hmk],
        Int.add_mul_emod_self_left]
    rw [jacobiSym.mod_left' hp_mod_m, jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_one_mod_four hm4]

theorem isSumThreeSquares_of_mod_four_eq_two {m : ℕ} (hm4 : m % 4 = 2) :
    m.IsSumThreeSquares := by
  have hcop : (m - 1).Coprime m := coprime_of_mul_add_one_eq_mul (a := 1) (b := 1) (by omega)
  obtain ⟨p, _, hp, hp_rem, hp4, hp_odd⟩ :=
    exists_prime_gt_and_emod_four_mul_eq (by omega) (by omega) hcop
  have hp_dvd : m ∣ p + 1 := by
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [Nat.add_mod, ← Nat.mod_mul_left_mod p 4 m, hp_rem, ← Nat.add_mod,
      show m - 1 + 1 = m by omega, Nat.mod_self]
  obtain ⟨q_nat, hq_nat⟩ := hp_dvd
  have hmk : (m : ℤ) * (q_nat : ℤ) = (p : ℤ) + 1 := by exact_mod_cast hq_nat.symm
  set m' := m / 2
  have hm_eq : m = 2 * m' := by omega
  have hm'_odd : Odd m' := Nat.odd_iff.mpr (by omega)
  have hp8_eq : p % 8 = (m - 1) % 8 := by
    rw [← Nat.mod_mod_of_dvd p ⟨m', show 4 * m = 8 * m' by omega⟩, hp_rem]
  refine isSumThreeSquares_of_prime_mul_eq_add_one hp hq_nat ?_
  rw [jacobiSym.neg (m : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul, hm_eq,
    Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.at_two hp_odd,
    ZMod.χ₈_nat_eq_if_mod_eight, jacobiSym.quadratic_reciprocity_one_mod_four' hm'_odd hp4]
  have hp_mod_m' : (p : ℤ) % (m' : ℤ) = (-1 : ℤ) % (m' : ℤ) := by
    have hm'_cast : (m : ℤ) = 2 * (m' : ℤ) := by exact_mod_cast hm_eq
    rw [show (p : ℤ) = -1 + (m' : ℤ) * (2 * (q_nat : ℤ)) by
        rw [hm'_cast] at hmk
        linarith [hmk, show 2 * (m' : ℤ) * (q_nat : ℤ) = (m' : ℤ) * (2 * (q_nat : ℤ)) by ring],
      Int.add_mul_emod_self_left]
  rw [jacobiSym.mod_left' hp_mod_m', jacobiSym.at_neg_one hm'_odd]
  have hp2 : p % 2 ≠ 0 := by omega
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm'_odd) with hm'1 | hm'3
  · rw [ZMod.χ₄_nat_one_mod_four hm'1]; simp [hp2, show p % 8 = 1 by omega]
  · rw [ZMod.χ₄_nat_three_mod_four hm'3]; simp [hp2, show p % 8 = 5 by omega]

theorem isSumThreeSquares_of_mod_eight_eq_three {m : ℕ} (hm8 : m % 8 = 3) :
    m.IsSumThreeSquares := by
  set r0 := (m - 1) / 2
  have hcop : r0.Coprime m := coprime_of_mul_add_one_eq_mul (a := 2) (b := 1) (by omega)
  obtain ⟨p, _, hp, hp_rem, hp4, hp_odd⟩ :=
    exists_prime_gt_and_emod_four_mul_eq (by omega) (by omega) hcop
  have hp_dvd : m ∣ 2 * p + 1 := by
    have hp_div : 4 * m * (p / (4 * m)) + r0 = p := by
      rw [← hp_rem]; exact Nat.div_add_mod p (4 * m)
    generalize p / (4 * m) = s at hp_div
    have h2r : 2 * r0 + 1 = m := by omega
    exact ⟨8 * s + 1, by linarith⟩
  obtain ⟨q_nat, hq_nat⟩ := hp_dvd
  have hq_odd : q_nat % 2 = 1 := by
    rcases Nat.even_or_odd q_nat with ⟨s, rfl⟩ | hq1
    · rw [show m * (s + s) = 2 * (m * s) by ring] at hq_nat; omega
    · exact Nat.odd_iff.mp hq1
  set q : ℤ := (q_nat : ℤ)
  have hq_pos : 0 < q := by dsimp only [q]; exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hmk : (m : ℤ) * q = 2 * (p : ℤ) + 1 := by dsimp only [q]; exact_mod_cast hq_nat.symm
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hm4 : m % 4 = 3 := by omega
  have hJm : jacobiSym (-(m : ℤ)) p = 1 := by
    rw [jacobiSym.neg (m : ℤ) hp_odd, ZMod.χ₄_nat_one_mod_four hp4, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hp4]
    have h2m : jacobiSym 2 m = -1 := by
      rw [jacobiSym.at_two hm_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      have hm2 : m % 2 ≠ 0 := by omega
      simp [hm2, hm8]
    have h2p_m : jacobiSym (2 * (p : ℤ)) m = -1 := by
      have hp_mod_m : (2 * (p : ℤ)) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
        rw [show 2 * (p : ℤ) = -1 + (m : ℤ) * q by linarith only [hmk],
          Int.add_mul_emod_self_left]
      rw [jacobiSym.mod_left' hp_mod_m, jacobiSym.at_neg_one hm_odd,
        ZMod.χ₄_nat_three_mod_four hm4]
    rw [jacobiSym.mul_left, h2m] at h2p_m
    linarith only [h2p_m]
  obtain ⟨c₀, hdvd_p0⟩ :=
    exists_dvd_sq_add_of_jacobiSym_neg_eq_one q hp ⟨2, by linarith only [hmk]⟩ hJm
  set c : ℤ := if c₀ % 2 = 1 then c₀ else c₀ + (p : ℤ)
  have hdvd_p : (p : ℤ) ∣ c ^ 2 + q := by
    by_cases hc0 : c₀ % 2 = 1
    · simpa [c, hc0] using hdvd_p0
    · obtain ⟨k₀, hk₀⟩ := hdvd_p0
      refine ⟨k₀ + 2 * c₀ + (p : ℤ), ?_⟩
      simp only [c, hc0, ↓reduceIte]
      linear_combination hk₀
  have hc_odd : c % 2 = 1 := by
    dsimp only [c]
    split_ifs with hc0
    · exact hc0
    · have hp2 : (p : ℤ) % 2 = 1 := by omega
      omega
  have hdvd_2 : (2 : ℤ) ∣ c ^ 2 + q := by
    have hq2 : q % 2 = 1 := by dsimp only [q]; omega
    have hc_div : c = 2 * (c / 2) + 1 := by omega
    have hq_div : q = 2 * (q / 2) + 1 := by omega
    refine ⟨2 * (c / 2) ^ 2 + 2 * (c / 2) + q / 2 + 1, ?_⟩
    conv_lhs => rw [hc_div, hq_div]
    ring
  have hcop_2p : IsCoprime (2 : ℤ) (p : ℤ) := ⟨((p : ℤ) + 1) / 2, -1, by omega⟩
  obtain ⟨b, hb⟩ := hcop_2p.mul_dvd hdvd_2 hdvd_p
  have hqb : 2 * (p : ℤ) * b - c ^ 2 = q := by linarith only [hb]
  rw [isSumThreeSquares_iff_int]
  exact Int.exists_sq_add_sq_add_sq_of_mul_sub_eq_one (a := 2 * (p : ℤ)) (b := b) (c := c)
    (by omega) (by linarith only [hqb, hq_pos]) (by rw [hqb]; linarith only [hmk])

theorem isSumThreeSquares_of_not_isThreeSquareExceptional {n : ℕ}
    (hn : ¬ n.IsThreeSquareExceptional) : n.IsSumThreeSquares := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact isSumThreeSquares_zero
    · have hlt4 : n % 4 < 4 := Nat.mod_lt n (by decide)
      interval_cases h4 : n % 4
      · have hn_eq : n = 4 * (n / 4) := by omega
        have hn_lt : n / 4 < n := by omega
        have hnot : ¬ (n / 4).IsThreeSquareExceptional := fun hex ↦
          hn (hn_eq ▸ (four_mul_isThreeSquareExceptional_iff (n / 4)).mpr hex)
        exact hn_eq ▸ (four_mul_isSumThreeSquares_iff (n / 4)).mpr (ih (n / 4) hn_lt hnot)
      · exact isSumThreeSquares_of_mod_four_eq_one h4
      · exact isSumThreeSquares_of_mod_four_eq_two h4
      · have hn7 : n % 8 ≠ 7 := fun h7 ↦ hn (isThreeSquareExceptional_of_mod_eight_eq_seven h7)
        exact isSumThreeSquares_of_mod_eight_eq_three (by omega)

theorem isSumThreeSquares_iff_not_isThreeSquareExceptional (n : ℕ) :
    n.IsSumThreeSquares ↔ ¬ n.IsThreeSquareExceptional :=
  ⟨fun h hex ↦ hex.not_isSumThreeSquares h, isSumThreeSquares_of_not_isThreeSquareExceptional⟩

theorem isSumThreeSquares_tfae (n : ℕ) :
    List.TFAE [n.IsSumThreeSquares, (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)),
      ¬ ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7)] := by
  rw [← isThreeSquareExceptional_iff, ← isSumThreeSquares_iff_int,
    isSumThreeSquares_iff_not_isThreeSquareExceptional]
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> exact Iff.rfl

theorem exists_sq_add_sq_add_sq_iff (n : ℕ) :
    (∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n) ↔ ¬ ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7) := by
  rw [← isSumThreeSquares_iff, ← isThreeSquareExceptional_iff,
    isSumThreeSquares_iff_not_isThreeSquareExceptional]

theorem exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three (n : ℕ) :
    ∃ x y z : ℤ, Odd x ∧ Odd y ∧ Odd z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 8 * (n : ℤ) + 3 := by
  have hnot : ¬ (8 * n + 3).IsThreeSquareExceptional :=
    not_isThreeSquareExceptional_of_mod_eight_eq_three (by omega)
  obtain ⟨a, b, c, habc⟩ := isSumThreeSquares_of_not_isThreeSquareExceptional hnot
  have ha8 := sq_emod_eight_mem a
  have hb8 := sq_emod_eight_mem b
  have hc8 := sq_emod_eight_mem c
  have ha4 := sq_mod_four a
  have hb4 := sq_mod_four b
  have hc4 := sq_mod_four c
  refine ⟨a, b, c, Int.odd_iff.mpr (by exact_mod_cast (by omega : a % 2 = 1)),
    Int.odd_iff.mpr (by exact_mod_cast (by omega : b % 2 = 1)),
    Int.odd_iff.mpr (by exact_mod_cast (by omega : c % 2 = 1)), ?_⟩
  exact_mod_cast habc

theorem exists_sq_add_sq_add_two_mul_sq_of_odd {n : ℕ} (hn : Odd n) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 2 * z ^ 2 = (n : ℤ) := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
  have hnot : ¬ (2 * n).IsThreeSquareExceptional :=
    not_isThreeSquareExceptional_of_mod_four_eq_two (by omega)
  obtain ⟨a, b, c, habc⟩ := isSumThreeSquares_of_not_isThreeSquareExceptional hnot
  have ha4 := sq_mod_four a
  have hb4 := sq_mod_four b
  have hc4 := sq_mod_four c
  suffices hpair : ∃ u v w : ℕ, u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 0 ∧
      u ^ 2 + v ^ 2 + w ^ 2 = 2 * n by
    obtain ⟨u, v, w, hu, hv, hw, huvw⟩ := hpair
    obtain ⟨z, rfl⟩ := Nat.dvd_of_mod_eq_zero hw
    set x : ℤ := ((u : ℤ) + (v : ℤ)) / 2
    set y : ℤ := ((u : ℤ) - (v : ℤ)) / 2
    have hux : 2 * x = (u : ℤ) + (v : ℤ) := by dsimp only [x]; omega
    have huy : 2 * y = (u : ℤ) - (v : ℤ) := by dsimp only [y]; omega
    have hcast : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (2 * (z : ℤ)) ^ 2 = 2 * (n : ℤ) := by
      exact_mod_cast huvw
    refine ⟨x, y, z, ?_⟩
    have hid : 4 * (x ^ 2 + y ^ 2 + 2 * (z : ℤ) ^ 2) =
        (2 * x) ^ 2 + (2 * y) ^ 2 + 2 * (2 * (z : ℤ)) ^ 2 := by ring
    have hid2 : ((u : ℤ) + (v : ℤ)) ^ 2 + ((u : ℤ) - (v : ℤ)) ^ 2 + 2 * (2 * (z : ℤ)) ^ 2 =
        2 * ((u : ℤ) ^ 2 + (v : ℤ) ^ 2 + (2 * (z : ℤ)) ^ 2) := by ring
    rw [hux, huy, hid2, hcast] at hid
    linarith only [hid]
  rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
  · exact ⟨b, c, a, by omega, by omega, ha0, by linarith only [habc]⟩
  · rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
    · exact ⟨a, c, b, ha1, by omega, hb0, by linarith only [habc]⟩
    · exact ⟨a, b, c, ha1, hb1, by omega, habc⟩

end Nat

namespace Int

theorem exists_sq_add_sq_add_sq_natCast_iff (n : ℕ) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ)) ↔
      ¬ ∃ k l : ℕ, n = 4 ^ k * (8 * l + 7) := by
  rw [← Nat.isSumThreeSquares_iff_int, ← Nat.isThreeSquareExceptional_iff,
    Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional]

theorem exists_fin_three_sum_sq_eq_iff_exists_sq_add_sq_add_sq (m : ℤ) :
    (∃ b : Fin 3 → ℤ, (∑ i, (b i) ^ 2) = m) ↔
      (∃ b₁ b₂ b₃ : ℤ, b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 = m) := by
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b 0, b 1, b 2, ?_⟩, fun ⟨b₁, b₂, b₃, hb⟩ ↦ ⟨![b₁, b₂, b₃], ?_⟩⟩
  · simpa only [Fin.sum_univ_three] using hb
  · simpa only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using hb

theorem exists_fin_three_sum_sq_eq_iff_isSumThreeSquares_toNat (m : ℤ) :
    (∃ b : Fin 3 → ℤ, (∑ i, (b i) ^ 2) = m) ↔ 0 ≤ m ∧ Nat.IsSumThreeSquares m.toNat := by
  rw [exists_fin_three_sum_sq_eq_iff_exists_sq_add_sq_add_sq, Nat.isSumThreeSquares_iff_int]
  refine ⟨fun ⟨b₁, b₂, b₃, hm⟩ ↦ ?_, fun ⟨hm, b₁, b₂, b₃, hb⟩ ↦ ⟨b₁, b₂, b₃, ?_⟩⟩
  · have hm0 : 0 ≤ m := hm ▸ by positivity
    exact ⟨hm0, b₁, b₂, b₃, by rw [Int.toNat_of_nonneg hm0, hm]⟩
  · rwa [Int.toNat_of_nonneg hm] at hb

theorem exists_fin_three_sum_sq_eq_iff_not_isThreeSquareExceptional_toNat (m : ℤ) :
    (∃ b : Fin 3 → ℤ, (∑ i, (b i) ^ 2) = m) ↔
      0 ≤ m ∧ ¬ Nat.IsThreeSquareExceptional m.toNat := by
  rw [exists_fin_three_sum_sq_eq_iff_isSumThreeSquares_toNat,
    Nat.isSumThreeSquares_iff_not_isThreeSquareExceptional]

theorem exists_fin_three_sum_sq_eq_iff_nonneg_and_forall_ne_four_pow_mul (m : ℤ) :
    (∃ b : Fin 3 → ℤ, (∑ i, (b i) ^ 2) = m) ↔
      0 ≤ m ∧ ∀ k l : ℕ, m ≠ 4 ^ k * (8 * (l : ℤ) + 7) := by
  rw [exists_fin_three_sum_sq_eq_iff_not_isThreeSquareExceptional_toNat,
    Nat.isThreeSquareExceptional_iff]
  exact and_congr_right fun hm ↦ by
    simp only [← Nat.cast_inj (R := ℤ), Int.toNat_of_nonneg hm, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_add, not_exists, ne_eq]

theorem exists_sq_add_sq_add_sq_iff (m : ℤ) :
    (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m) ↔
      0 ≤ m ∧ ∀ k l : ℕ, m ≠ 4 ^ k * (8 * (l : ℤ) + 7) := by
  rw [← exists_fin_three_sum_sq_eq_iff_exists_sq_add_sq_add_sq,
    exists_fin_three_sum_sq_eq_iff_nonneg_and_forall_ne_four_pow_mul]

theorem exists_fin_three_sum_sq_tfae (m : ℤ) :
    List.TFAE [(∃ b : Fin 3 → ℤ, (∑ i, (b i) ^ 2) = m),
      (∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = m),
      0 ≤ m ∧ m.toNat.IsSumThreeSquares,
      0 ≤ m ∧ ∀ k l : ℕ, m ≠ 4 ^ k * (8 * (l : ℤ) + 7)] := by
  rw [← exists_fin_three_sum_sq_eq_iff_exists_sq_add_sq_add_sq,
    ← exists_fin_three_sum_sq_eq_iff_isSumThreeSquares_toNat,
    ← exists_fin_three_sum_sq_eq_iff_nonneg_and_forall_ne_four_pow_mul]
  intro x hx y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> exact Iff.rfl

end Int

end GaussLegendreTheorem

/- Reconstruction from a ternary representation. -/
namespace Sun

def Rep (n s : ℤ) : Prop :=
  ∃ x y z w : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ y ≤ z ∧
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 2 * x + y - z = s

def First (n : ℤ) : Prop :=
  ∀ d : ℤ, d = 1 ∨ d = 2 ∨ d = 4 → ∃ k : ℕ, Rep n (d * (k : ℤ) ^ 3)

def Second (n t : ℤ) : Prop :=
  ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℕ, x - y + z = t * (m : ℤ) ^ 3

set_option maxHeartbeats 1000000 in
lemma rep_double {n s : ℤ} (h : Rep n s) : Rep (4*n) (2*s) := by
  obtain ⟨x,y,z,w,hx,hy,hz,hn,hs⟩ := h
  exact ⟨2*x,2*y,2*z,2*w,by omega,by omega,by omega,by rw [hn]; ring,by omega⟩

set_option maxHeartbeats 1000000 in
lemma first_quad {n : ℤ} (h : First n) : First (4*n) := by
  rintro d (rfl|rfl|rfl)
  · obtain ⟨k,hk⟩ := h 4 (by omega)
    exact ⟨2*k, by convert rep_double hk using 1; push_cast; ring⟩
  · obtain ⟨k,hk⟩ := h 1 (by omega)
    exact ⟨k, by convert rep_double hk using 1; ring⟩
  · obtain ⟨k,hk⟩ := h 2 (by omega)
    exact ⟨k, by convert rep_double hk using 1; ring⟩

set_option maxHeartbeats 1000000 in
theorem first_all (base : ∀ n : ℕ, n % 4 ≠ 0 → First n) (n : ℕ) : First n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      intro d hd
      exact ⟨0,0,0,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
    by_cases h : n % 4 = 0
    · have h' := first_quad (ih (n / 4) (by omega))
      rwa [show (4:ℤ)*(↑(n/4:ℕ) : ℤ)=n by omega] at h'
    exact base n h

set_option maxHeartbeats 1000000 in
theorem first_finish (f : ∀ n : ℕ, First n) :
    ∀ c ∈ ({1,2,4} : Finset ℤ), ∀ n : ℕ, ∃ x y z w : ℕ, y ≤ z ∧
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, c * (2 * (x : ℤ) + y - z) = (m : ℤ) ^ 3 := by
  intro c hc n
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  have h : ∃ k : ℕ, ∃ s : ℤ, Rep n s ∧ c*s=(k:ℤ)^3 := by
    rcases hc with rfl|rfl|rfl
    · obtain ⟨k,hk⟩ := f n 1 (by omega)
      exact ⟨k,_,hk,by ring⟩
    · obtain ⟨k,hk⟩ := f n 4 (by omega)
      exact ⟨2*k,_,hk,by push_cast; ring⟩
    · obtain ⟨k,hk⟩ := f n 2 (by omega)
      exact ⟨2*k,_,hk,by push_cast; ring⟩
  obtain ⟨k,s,⟨x,y,z,w,hx,hy,hz,hn,hs⟩,hc⟩ := h
  refine ⟨x.toNat,y.toNat,z.toNat,w.natAbs,by omega,?_,k,?_⟩
  · zify
    rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy,
      Int.toNat_of_nonneg (by omega : 0 ≤ z), sq_abs]
    exact hn
  · rw [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy,
      Int.toNat_of_nonneg (by omega : 0 ≤ z), hs, hc]

set_option maxHeartbeats 1000000 in
lemma reconstruct (n s X Y Z : ℤ)
    (hm : X^2+Y^2+Z^2=6*n-s^2) (hd : (Y-Z-s)%3=0)
    (hl : (X+Y+Z)%3=0) (hp : (Y-Z)%2=0) (hs : 0 ≤ s)
    (hD : s ≤ Y-Z) (hL : Y-Z-s ≤ |X+Y+Z|) : Rep n s := by
  let D := Y-Z
  let L := X+Y+Z
  let x := (D+2*s)/6
  let y := (|L|-D+s)/6
  let z := (|L|+D-s)/6
  let w := (Y+Z-2*X)/6
  have he (u : ℤ) : u^2%2=u%2 := by
    have e : u^2 = 4*(u/2)^2 + 4*(u/2)*(u%2)+(u%2)^2 := by
      conv_lhs => rw [show u = 2*(u/2)+u%2 by omega]
      ring
    have hu : u%2=0 ∨ u%2=1 := by omega
    rcases hu with hu|hu <;> rw [hu] at e <;> norm_num at e <;> omega
  have hpar : L%2=s%2 := by
    unfold L
    have := he X
    have := he Y
    have := he Z
    have := he s
    omega
  have hx : 6*x=D+2*s := by unfold x D; omega
  have hw : 6*w=Y+Z-2*X := by unfold w; omega
  have hAbs : |L| % 3 = 0 ∧ |L| % 2 = s % 2 := by
    change L % 3 = 0 at hl
    rcases le_total 0 L with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hz : 6*z=|L|+D-s := by unfold z D; omega
  have hy : 6*y=|L|-D+s := by unfold y D; omega
  change s ≤ D at hD
  change D-s ≤ |L| at hL
  refine ⟨x,y,z,w,by omega, by omega, by omega, ?_, by unfold D at *; omega⟩
  have h2 : (6*x)^2+(6*y)^2+(6*z)^2+(6*w)^2 =
      6*(X^2+Y^2+Z^2+s^2) := by
    rw [hx,hy,hz,hw]
    unfold D L
    linear_combination 2 * (sq_abs (X+Y+Z))
  linarith only [h2,hm]

end Sun

/- The second assertion for the unbounded range. -/

namespace Sun

def ZeroTriple (n : ℤ) : Prop :=
  ∃ i j w : ℤ, 0 ≤ j ∧ j ≤ i ∧ n = (i+j)^2 + i^2 + j^2 + w^2

set_option maxHeartbeats 1200000 in
lemma sortTriple (a b c : ℤ) (_ha : 0 ≤ a) (hb : b ≤ 0) (hc : c ≤ 0)
    (hs : a+b+c=0) (w : ℤ) : ZeroTriple (a^2+b^2+c^2+w^2) := by
  have h : a = -b + -c := by omega
  rcases le_total b c with hbc|hbc
  · exact ⟨-b,-c,w,by omega,by omega,by rw [h]; ring⟩
  · exact ⟨-c,-b,w,by omega,by omega,by rw [h]; ring⟩

set_option maxHeartbeats 1200000 in
lemma naturalTriple (a b c w : ℤ) (hs : a+b+c=0) : ZeroTriple (a^2+b^2+c^2+w^2) := by
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb
  · convert sortTriple (-c) (-b) (-a) (by omega) (by omega) (by omega) (by omega) w using 1
    ring
  · rcases le_total 0 c with hc|hc
    · convert sortTriple (-b) (-a) (-c) (by omega) (by omega) (by omega) (by omega) w using 1
      ring
    · exact sortTriple a b c ha hb hc hs w
  · rcases le_total 0 c with hc|hc
    · convert sortTriple (-a) (-b) (-c) (by omega) (by omega) (by omega) (by omega) w using 1
      ring
    · convert sortTriple b a c hb ha hc (by omega) w using 1
      ring
  · convert sortTriple c a b (by omega) ha hb (by omega) w using 1
    ring

set_option maxHeartbeats 1200000 in
lemma sameTriple (n X Y Z : ℤ) (h : X^2+Y^2+Z^2=3*n)
    (hxy : X%3=Y%3) (hyz : Y%3=Z%3) : ZeroTriple n := by
  let a := (Y-Z)/3
  let b := (Z-X)/3
  let c := (X-Y)/3
  let w := (X+Y+Z)/3
  have ha : 3*a=Y-Z := by unfold a; omega
  have hb : 3*b=Z-X := by unfold b; omega
  have hc : 3*c=X-Y := by unfold c; omega
  have hw : 3*w=X+Y+Z := by unfold w; omega
  have hsq : (3*a)^2+(3*b)^2+(3*c)^2+(3*w)^2=9*n := by
    rw [ha,hb,hc,hw]
    linear_combination 3*h
  convert naturalTriple a b c w (by omega) using 1
  linarith

set_option maxHeartbeats 1200000 in
lemma mod3sgn (x : ℤ) : ∃ y : ℤ, y^2=x^2 ∧
    ((y%3=0 ∧ y^2%3=0) ∨ (y%3=1 ∧ y^2%3=1)) := by
  have e (u : ℤ) : u^2%3=(u%3)^2%3 := by rw [pow_two, Int.mul_emod, pow_two]
  by_cases h : x%3=2
  · exact ⟨-x,by ring,Or.inr ⟨by omega,by rw [e,show (-x)%3=1 by omega]; norm_num⟩⟩
  refine ⟨x,rfl,?_⟩
  rcases show x%3=0 ∨ x%3=1 by omega with hx|hx <;> rw [e,hx] <;> norm_num

set_option maxHeartbeats 1200000 in
lemma zeroTriple (n : ℤ) (hn : 0 ≤ n)
    (h : ∀ k l : ℕ, n ≠ 4^k * (8*(l:ℤ)+5)) : ZeroTriple n := by
  have hg : ∀ k l : ℕ, 3*n ≠ 4^k*(8*(l:ℤ)+7) := by
    intro k l he
    have h4 : (4:ℤ)^k % 3 = 1 := by
      clear he
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
    have h3 := congrArg (fun x : ℤ ↦ x % 3) he
    rw [Int.mul_emod, Int.mul_emod (4^k) _ _, h4] at h3
    have hl : (l:ℤ) = 3 * ↑(l/3 : ℕ) + 1 := by omega
    apply h k (l/3)
    rw [hl] at he
    linarith only [he]
  obtain ⟨u,v,w,he⟩ := (Int.exists_sq_add_sq_add_sq_iff (3*n)).mpr ⟨by omega,hg⟩
  obtain ⟨x,hx,hx'⟩ := mod3sgn u
  obtain ⟨y,hy,hy'⟩ := mod3sgn v
  obtain ⟨z,hz,hz'⟩ := mod3sgn w
  rw [← hx,← hy,← hz] at he
  exact sameTriple n x y z he (by omega) (by omega)

set_option maxHeartbeats 1200000 in
lemma zeroGood {n t : ℤ} (h : ZeroTriple n) : Second n t := by
  obtain ⟨i,j,w,hj,hi,he⟩ := h
  exact ⟨i+j,i,-j,w,by omega,by omega,by rw [abs_le]; omega,
    by rw [he]; ring,0,by ring⟩

set_option maxHeartbeats 1200000 in
lemma square8 (u : ℤ) : u^2%8=0 ∨ u^2%8=1 ∨ u^2%8=4 := by
  have := Nat.sq_emod_eight_mem u.natAbs
  zify at this
  simpa [sq_abs] using this

set_option maxHeartbeats 1200000 in
lemma evenOffset (n r i j w : ℤ) (hn : n%8=5) (hr : r%2=0)
    (he : n = (r+i+j)^2 + (r-i)^2 + (r-j)^2 + w^2) : i%2=0 ∧ j%2=0 := by
  have ha := square8 (r+i+j)
  have hb := square8 (r-i)
  have hc := square8 (r-j)
  have hd := square8 w
  have p (u : ℤ) : u^2%2=u%2 := by
    rw [pow_two,Int.mul_emod]; have h := Int.emod_nonneg u (by decide : (2:ℤ) ≠ 0)
    have h' := Int.emod_lt_of_pos u (by decide : (0:ℤ)<2)
    interval_cases u%2 <;> decide
  have hp := p (r+i+j)
  have hq := p (r-i)
  have ht := p (r-j)
  omega

end Sun

namespace Sun

def smallShift (n t h : ℤ) : Prop :=
  n < 3*(t*h)^2 ∨ ∃ i j w : ℤ, 0 ≤ j ∧ j ≤ i ∧ i < h ∧ 0 ≤ w ∧
    n = w^2 + t^2*((h+i+j)^2+(h-i)^2+(h-j)^2)

def restricted (n t : ℤ) : Prop :=
  (t = 1 ∧ (n % 8 = 5 ∨ n % 32 = 20)) ∨ (t = 2 ∧ n % 8 = 5)

def verifyShifts : Prop :=
  ∀ n t : ℤ, 0 ≤ n → restricted n t → smallShift n t 9 → smallShift n t 243 → Second n t

set_option maxHeartbeats 1000000 in
lemma zeroTriple_easy (m : ℤ) (hn : 0 ≤ m) (hm : m%8=1 ∨ m%8=2) : ZeroTriple m := by
  apply zeroTriple m hn
  rintro (_|k) l h
  · norm_num at h
    omega
  · have : 4 ∣ m := by
      rw [h,pow_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_left 4 _) _
    omega

set_option maxHeartbeats 1000000 in
lemma shift (n t h : ℤ) (ht : restricted n t) (hh : h=9 ∨ h=243)
    (bad : ¬ Second n t) : smallShift n t h := by
  let r := t*h
  have ht' : t=1 ∨ t=2 := by unfold restricted at ht; omega
  have hp : 0 < r := by unfold r; rcases ht' with rfl|rfl <;> omega
  by_cases hn : n < 3*r^2
  · exact Or.inl hn
  have hm : (n-3*r^2)%8 = 1 ∨ (n-3*r^2)%8 = 2 := by
    unfold r
    rcases ht with ⟨rfl,hx⟩|⟨rfl,hx⟩ <;> rcases hh with rfl|rfl <;> norm_num <;> omega
  obtain ⟨i,j,w,hj,hi,he⟩ := zeroTriple_easy (n-3*r^2) (by omega) hm
  have hn' : n = (r+i+j)^2 + (r-i)^2 + (r-j)^2 + w^2 := by
    linarith only [he]
  by_cases hr : r ≤ i
  · exfalso
    apply bad
    refine ⟨r+i+j,i-r,r-j,w,by omega,by omega,by rw [abs_le]; omega,?_,?_⟩
    · rw [hn']; ring
    · unfold r
      rcases hh with h|h
      · exact ⟨3,by rw [h]; ring⟩
      · exact ⟨9,by rw [h]; ring⟩
  right
  rcases ht with ⟨ht,_⟩|⟨ht,h5⟩
  · subst t
    change ¬ 1*h ≤ i at hr
    refine ⟨i,j,|w|,hj,hi,by omega,abs_nonneg w,?_⟩
    rw [sq_abs,hn']
    unfold r
    ring
  · subst t
    obtain ⟨hi',hj'⟩ := evenOffset n r i j w h5 (by unfold r; omega) hn'
    obtain ⟨a,ha⟩ : 2 ∣ i := Int.dvd_of_emod_eq_zero hi'
    obtain ⟨b,hb⟩ : 2 ∣ j := Int.dvd_of_emod_eq_zero hj'
    change ¬ 2*h ≤ i at hr
    refine ⟨a,b,|w|,by omega,by omega,by omega,abs_nonneg w,?_⟩
    rw [sq_abs,hn',ha,hb]
    unfold r
    ring

set_option maxHeartbeats 1000000 in
lemma restricted_good (hv : verifyShifts) {n t : ℤ} (hn : 0 ≤ n)
    (h : restricted n t) : Second n t := by
  by_contra hno
  exact hno (hv n t hn h (shift n t 9 h (by omega) hno) (shift n t 243 h (by omega) hno))

set_option maxHeartbeats 1000000 in
lemma magnify {n t k : ℤ} (hk : 0 ≤ k) (z : ℕ) (hs : k*t=(z:ℤ)^3)
    (h : Second n t) : Second (k^2*n) 1 := by
  obtain ⟨x,y,a,w,hy,hx,ha,he,m,hm⟩ := h
  refine ⟨k*x,k*y,k*a,k*w,mul_nonneg hk hy,mul_le_mul_of_nonneg_left hx hk,?_,?_,z*m,?_⟩
  · rw [abs_mul,abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left ha hk
  · rw [he]; ring
  · push_cast
    rw [show k*x-k*y+k*a=k*(x-y+a) by ring,hm,← mul_assoc,hs]
    ring

set_option maxHeartbeats 1000000 in
lemma exceptional_good (hv : verifyShifts) (b a : ℕ) :
    Second ((4:ℤ)^a * (8*b+5)) 1 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a<3
    · interval_cases a
      · exact restricted_good hv (by positivity) (by left; exact ⟨rfl,Or.inl (by norm_num)⟩)
      · exact restricted_good hv (by positivity) (by left; exact ⟨rfl,Or.inr (by norm_num; omega)⟩)
      · exact magnify (k:=4) (t:=2) (by norm_num) 2 (by norm_num)
          (restricted_good hv (by positivity) (by right; exact ⟨rfl,by omega⟩))
    obtain ⟨c,rfl⟩ : ∃ c : ℕ, a=c+3 := ⟨a-3,by omega⟩
    have he := magnify (k:=8) (by norm_num) 2 (by norm_num) (ih c (by omega))
    convert he using 1
    ring

set_option maxHeartbeats 1000000 in
theorem second_all (hv : verifyShifts) (n : ℕ) :
    ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
      (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ ∃ m : ℕ, x - y + z = (m : ℤ) ^ 3 := by
  have h : Second n 1 := by
    by_cases he : ∃ a b : ℕ, (n:ℤ)=4^a*(8*b+5)
    · obtain ⟨a,b,ha⟩ := he
      rw [ha]
      exact exceptional_good hv b a
    exact zeroGood (zeroTriple n (by omega) (by simpa using he))
  simpa [Second] using h
end Sun

/- Soundness of the packed checks. -/
namespace Sun.Bits
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem bit_eq (i : ℕ) : bit i = 2^i := by
  simp [bit,Nat.shiftLeft_eq]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem low_mem (k i : ℕ) : (low k).testBit i = true ↔ i<k := by
  simp [low,bit_eq]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma periodic_mem (a s d i : ℕ) (has : a ≤ s)
    (h : (periodic a s d).testBit i = true) : i%s < a := by
  induction d generalizing i with
  | zero =>
    have hi := (low_mem a i).mp h
    rwa [Nat.mod_eq_of_lt (by omega : i<s)]
  | succ d ih =>
    change ((periodic a s d) ||| ((periodic a s d) <<< (s <<< d))).testBit i = true at h
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h|⟨hle,h⟩
    · exact ih _ h
    have hi := ih _ h
    rw [Nat.shiftLeft_eq] at hle hi
    conv_lhs => rw [← Nat.sub_add_cancel hle,Nat.add_mul_mod_self_left]
    exact hi

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma compression_mem (v k L d : ℕ) (hk : 0<k) (x q : ℕ) (hx : x<2^d)
    (h : (compression v k L d).testBit (x+k*2^d*q)=true) :
    v.testBit (k*(x+2^d*q))=true := by
  induction d generalizing x q with
  | zero =>
    have hx0 : x=0 := by simpa using hx
    change v.testBit (x+k*2^0*q)=true at h
    simpa [hx0] using h
  | succ d ih =>
    let a := 2^d
    let M := periodic a (2*k*a) (cap k L-d-1)
    let U := compression v k L d
    have ha : 0<a := by unfold a; positivity
    have hs : 2*a ≤ 2*k*a := by nlinarith
    have hex : 2^(d+1)=2*a := by unfold a; ring
    rw [hex] at hx h ⊢
    rw [show k*(2*a)=2*k*a by ring] at h
    have hb : bit d = a := bit_eq d
    change ((U &&& periodic (bit d) (2*k*bit d) (cap k L-d-1)) |||
      (((U >>> (k*bit d)) &&& periodic (bit d) (2*k*bit d) (cap k L-d-1)) <<< bit d)).testBit
      (x+2*k*a*q)=true at h
    rw [hb] at h
    simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,
      Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨hu,hm⟩|⟨hle,hu,hm⟩
    · have ht := periodic_mem _ _ _ _ (by omega) hm
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : x<2*k*a)] at ht
      have hj := ih x (2*q) ht (by
        change U.testBit (x+k*a*(2*q))=true
        convert hu using 2
        ring)
      convert hj using 2
      unfold a
      ring
    · have ht := periodic_mem _ _ _ _ (by omega) hm
      have hx' : a ≤ x := by
        by_contra hn
        have hq : 0 < q := by
          by_contra hu'
          have : q=0 := by omega
          subst q
          simp at hle
          omega
        have hq' : q=q-1+1 := by omega
        have hr : x+2*k*a*q-a = (x+2*k*a-a)+2*k*a*(q-1) := by
          conv_lhs => rw [hq',Nat.mul_add,Nat.mul_one]
          omega
        rw [hr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : x+2*k*a-a<2*k*a)] at ht
        omega
      have hj := ih (x-a) (2*q+1) (by change x-a<a; omega) (by
        change U.testBit (x-a+k*a*(2*q+1))=true
        convert hu using 2
        have h1 : x+2*k*a*q-a = x-a+2*k*a*q := by omega
        rw [h1]
        ring)
      convert hj using 2
      change k*(x+2*a*q) = k*(x-a+a*(2*q+1))
      congr 1
      nlinarith [Nat.sub_add_cancel hx']

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
theorem extract_mem (v k L x : ℕ) (hk : 0<k) (hx : x<2^L)
    (h : (extract v k L).testBit x=true) : v.testBit (k*x)=true := by
  simpa using compression_mem v k L L hk x 0 hx (by simpa [extract] using h)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma rows_mem (f : ℕ → ℕ) (n i : ℕ) (h : (rows f n).testBit i=true) :
    ∃ j < n, (f j).testBit i=true := by
  induction n with
  | zero => change Nat.testBit 0 i=true at h; simp at h
  | succ n ih =>
    change (rows f n ||| f n).testBit i = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨j,hj,hf⟩ := ih h
      exact ⟨j,by omega,hf⟩
    exact ⟨n,by omega,h⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma shiftTable_mem (f : ℕ → ℕ) (n i : ℕ)
    (h : (shiftTable f n).testBit i=true) : ∃ j < n, f j = i := by
  obtain ⟨j,hj,hf⟩ := rows_mem _ _ _ h
  exact ⟨j,hj,by simpa [bit_eq,Nat.testBit_two_pow] using hf⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma left_mem (x j i : ℕ) (h : (x <<< j).testBit i=true) :
    ∃ k : ℕ, i = j+k ∧ x.testBit k = true := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨i-j,by omega,h.2⟩

def Witness (p : ℕ) : Prop :=
  ∃ x y z : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ 2*(p:ℤ)+1=x^2+y^2+z^2 ∧
    ∃ m : ℕ, x-y+z=(m:ℤ)^3

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma squares_mem (n k i : ℕ) (h : (squares n k).testBit i = true) : Witness i := by
  obtain ⟨a,ha,h⟩ := rows_mem _ _ _ h
  obtain ⟨i',hi,h⟩ := left_mem _ _ _ h
  obtain ⟨m,hm,h⟩ := rows_mem _ _ _ h
  let u := ((2*m+1)^3)/2
  have hodd : 2*(u:ℤ)+1=(2*(m:ℤ)+1)^3 := by
    have h' : (2*m+1)^3%2=1 := by norm_num [Nat.pow_mod,Nat.add_mod,Nat.mul_mod]
    have he : 2*u+1=(2*m+1)^3 := by unfold u; omega
    exact_mod_cast he
  change (gTerm a u).testBit i'=true at h
  unfold gTerm at h
  by_cases hu : u ≤ a
  · simp only [Nat.ble_eq,hu,if_true,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨q,hq,h⟩ := left_mem _ _ _ h
      obtain ⟨b,hb,rfl⟩ := shiftTable_mem _ _ _ h
      refine ⟨2*a+1,(b:ℤ)+a-u,(b:ℤ)-a+u,by omega,by omega,by rw [abs_le]; omega,?_,2*m+1,?_⟩
      · rw [hi,hq]
        push_cast [Nat.cast_sub hu]
        ring
      · push_cast
        linarith only [hodd]
    · obtain ⟨q,hq,h⟩ := left_mem _ _ _ h
      obtain ⟨b,hb,rfl⟩ := shiftTable_mem _ _ _ h
      refine ⟨2*a+2,(b:ℤ)+a+1-u,(b:ℤ)-a+u,by omega,by omega,by rw [abs_le]; omega,?_,2*m+1,?_⟩
      · rw [hi,hq]
        push_cast [Nat.cast_sub hu]
        ring
      · push_cast
        linarith only [hodd]
  · simp [Nat.ble_eq,hu] at h

def usable (table : ℕ) : Prop := ∀ i, table.testBit i = true → Witness i

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma hits_good (g d t u : ℕ) (hg : usable g) (ht : t=1 ∨ t=2)
    (hu : u<2^19) (h : (hits g d t).testBit u=true) :
    Second (((if t=1 then (u:ℤ) else 2*u+1)^2)+(t:ℤ)^2*(2*(d:ℤ)+1)) t := by
  obtain ⟨r,hr,h⟩ := rows_mem _ _ _ h
  rcases ht with rfl|rfl
  · simp only [BEq.rfl,if_true] at h
    obtain ⟨i,hi,hg'⟩ := left_mem _ _ _ (extract_mem _ _ _ _ (by omega) hu h)
    rw [Nat.testBit_shiftRight] at hg'
    obtain ⟨x,y,z,hy,hx,hz,he,m,hm⟩ := hg _ hg'
    refine ⟨x,y,z,(u:ℤ)-2*(r+1),hy,hx,hz,?_,m,by simpa using hm⟩
    zify at hi
    push_cast at he ⊢
    linarith only [hi,he]
  · simp only [show ((2:ℕ)==1) = false by decide,Bool.false_eq_true,if_false] at h
    obtain ⟨i,hi,hg'⟩ := left_mem _ _ _ (extract_mem _ _ _ _ (by omega) hu h)
    rw [Nat.testBit_shiftRight] at hg'
    obtain ⟨x,y,z,hy,hx,hz,he,m,hm⟩ := hg _ hg'
    refine ⟨2*x,2*y,2*z,2*(u:ℤ)+1-2*(r+1),by omega,by omega,
      by rw [abs_mul]; norm_num;omega,?_,m,by push_cast; linarith only [hm]⟩
    have hr2 : (r+1)*r%2=0 := by
      rw [Nat.mul_mod]; have : r%2=0 ∨ r%2=1 := by omega
      rcases this with h|h <;> rw [Nat.add_mod,h]
    have hhi : 2*((r+1)*u)=(r+1)*r+2*i := by simp at hi; omega
    zify at hhi
    push_cast at he ⊢
    linarith only [hhi,he]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma extras_ok (d t : ℕ) (es : List Extra) (u : ℕ)
    (he : (extras d t es).testBit u=true) : Second (number d t u) t := by
  induction es with
  | nil => change Nat.testBit 0 u=true at he; simp at he
  | cons e es ih =>
    change (if present d t e then extras d t es ||| bit e.1 else extras d t es).testBit u=true at he
    split at he
    · rename_i hp
      rw [Nat.testBit_or,Bool.or_eq_true] at he
      rcases he with he|he
      · exact ih he
      rcases e with ⟨i,x,y,z,w,m⟩
      have hi : i=u := by simpa [bit_eq,Nat.testBit_two_pow] using he
      subst i
      exact ⟨x,y,z,w,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,m,hp.2.2.2.2⟩
    · exact ih he

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma discard_ok (d u : ℕ) (he : (discard d).testBit u=true) :
    ¬ restricted (number d 1 u) 1 := by
  obtain ⟨r,hr,h⟩ := rows_mem _ _ _ he
  dsimp only at h
  split at h
  · simp at h
  rename_i hm
  obtain ⟨j,hj,hp⟩ := left_mem _ _ _ h
  have hq : j%32=0 := by have := periodic_mem 1 32 14 j (by decide) hp; omega
  have hu : u%32=r%32 := by omega
  have heq : number d 1 u % 32 = number d 1 r % 32 := by
    simp only [number,start,if_true]
    rw [Nat.add_mod,Nat.pow_mod,hu,← Nat.pow_mod,← Nat.add_mod]
  simp only [Bool.or_eq_true,beq_iff_eq,not_or] at hm
  unfold restricted
  omega

def Done (d t : ℕ) : Prop :=
  ∀ u : ℕ, u < limit t → restricted (number d t u) t → Second (number d t u) t

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma test_ok (d t : ℕ) (es : List Extra) (ht : t=1 ∨ t=2) (he : test d t es=true) :
    Done d t := by
  intro u hu hr
  have hu' : u < 2^19 := by unfold limit at hu; split at hu <;> norm_num <;> omega
  have hb := (low_mem _ _).mpr hu
  unfold test at he
  dsimp only at he
  rw [Nat.beq_eq] at he
  conv_lhs at hb => rw [← he]
  simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at hb
  rcases hb.1 with (hg|hx)|hy
  · have hh := hits_good _ _ _ _ (squares_mem 800 6) ht hu' hg
    simpa [number,start,apply_ite] using hh
  · split at hx
    · rename_i h
      subst t
      exact (discard_ok _ _ hx hr).elim
    simp at hx
  · exact extras_ok _ _ _ _ hy

lemma directRow (d : ℕ) (x y z : ℤ) (m : ℕ)
    (h : 0≤y ∧ y≤x ∧ |z|≤x ∧ 2*(d:ℤ)+1=x^2+y^2+z^2 ∧ x-y+z=(m:ℤ)^3) :
    Done d 1 ∧ Done d 2 := by
  obtain ⟨hy,hx,hz,he,hm⟩ := h
  have hd (t : ℕ) : Done d t := by
    intro u _ _
    have ht : 0 ≤ (t:ℤ) := by exact_mod_cast Nat.zero_le t
    refine ⟨t*x,t*y,t*z,start t u,mul_nonneg ht hy,mul_le_mul_of_nonneg_left hx ht,?_,?_,m,?_⟩
    · rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left hz ht
    · unfold number
      push_cast
      rw [he]
      ring
    rw [←hm]
    ring
  exact ⟨hd 1,hd 2⟩

def values : List ℕ := [121,122,124,125,128,130,133,134,137,140,142,146,148,149,152,157,158,160,164,169,170,173,178,182,184,185,188,194,196,197,200,205,212,214,218,229,230,233,248,250,268,269,290,313]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma cases_checked (d : ℕ) (hd : d ∈ values) : Done d 1 ∧ Done d 2 := by
  simp only [values,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact directRow 121 13 7 (-5) 1 (by decide)
  · exact directRow 122 12 10 (-1) 1 (by decide)
  · exact directRow 124 13 8 (-4) 1 (by decide)
  · exact ⟨test_ok 125 1 _ (by decide) row6,test_ok 125 2 _ (by decide) row7⟩
  · exact ⟨test_ok 128 1 _ (by decide) row8,test_ok 128 2 _ (by decide) row9⟩
  · exact ⟨test_ok 130 1 _ (by decide) row10,test_ok 130 2 _ (by decide) row11⟩
  · exact ⟨test_ok 133 1 _ (by decide) row12,test_ok 133 2 _ (by decide) row13⟩
  · exact ⟨test_ok 134 1 _ (by decide) row14,test_ok 134 2 _ (by decide) row15⟩
  · exact ⟨test_ok 137 1 _ (by decide) row16,test_ok 137 2 _ (by decide) row17⟩
  · exact directRow 140 14 7 (-6) 1 (by decide)
  · exact directRow 142 14 8 (-5) 1 (by decide)
  · exact directRow 146 14 9 (-4) 1 (by decide)
  · exact ⟨test_ok 148 1 _ (by decide) row24,test_ok 148 2 _ (by decide) row25⟩
  · exact ⟨test_ok 149 1 _ (by decide) row26,test_ok 149 2 _ (by decide) row27⟩
  · exact directRow 152 14 10 (-3) 1 (by decide)
  · exact ⟨test_ok 157 1 _ (by decide) row30,test_ok 157 2 _ (by decide) row31⟩
  · exact ⟨test_ok 158 1 _ (by decide) row32,test_ok 158 2 _ (by decide) row33⟩
  · exact directRow 160 14 11 (-2) 1 (by decide)
  · exact ⟨test_ok 164 1 _ (by decide) row36,test_ok 164 2 _ (by decide) row37⟩
  · exact directRow 169 13 13 (1) 1 (by decide)
  · exact directRow 170 15 10 (-4) 1 (by decide)
  · exact ⟨test_ok 173 1 _ (by decide) row42,test_ok 173 2 _ (by decide) row43⟩
  · exact ⟨test_ok 178 1 _ (by decide) row44,test_ok 178 2 _ (by decide) row45⟩
  · exact directRow 182 14 0 (13) 3 (by decide)
  · exact directRow 184 15 0 (12) 3 (by decide)
  · exact ⟨test_ok 185 1 _ (by decide) row50,test_ok 185 2 _ (by decide) row51⟩
  · exact directRow 188 16 0 (11) 3 (by decide)
  · exact directRow 194 17 0 (10) 3 (by decide)
  · exact directRow 196 14 1 (14) 3 (by decide)
  · exact directRow 197 15 1 (13) 3 (by decide)
  · exact directRow 200 16 1 (12) 3 (by decide)
  · exact directRow 205 17 1 (11) 3 (by decide)
  · exact directRow 212 19 0 (8) 3 (by decide)
  · exact directRow 214 16 2 (13) 3 (by decide)
  · exact directRow 218 17 2 (12) 3 (by decide)
  · exact directRow 229 15 3 (15) 3 (by decide)
  · exact directRow 230 16 3 (14) 3 (by decide)
  · exact directRow 233 17 3 (13) 3 (by decide)
  · exact directRow 248 16 4 (15) 3 (by decide)
  · exact directRow 250 17 4 (14) 3 (by decide)
  · exact directRow 268 22 2 (7) 3 (by decide)
  · exact directRow 269 17 5 (15) 3 (by decide)
  · exact directRow 290 22 4 (9) 3 (by decide)
  · exact directRow 313 17 7 (17) 3 (by decide)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma keymem (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) (hil : i<9) (hjl : j<9) :
    ∃ d ∈ values, (9+i+j)^2+(9-i)^2+(9-j)^2=2*(d:ℤ)+1 := by
  have hf : ∀ a b : Fin 9, 121+a.val^2+b.val^2+a.val*b.val ∈ values := by decide +kernel
  let a : Fin 9 := ⟨i.toNat, by omega⟩
  let b : Fin 9 := ⟨j.toNat, by omega⟩
  refine ⟨_,hf a b,?_⟩
  dsimp [a,b]
  push_cast [Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
lemma certSmall (n t : ℤ) (x y z w : ℤ) (m : ℕ)
    (h : 0≤y ∧ y≤x ∧ |z|≤x ∧ n=x^2+y^2+z^2+w^2 ∧ x-y+z=t*(m:ℤ)^3) : Second n t :=
  ⟨x,y,z,w,h.1,h.2.1,h.2.2.1,h.2.2.2.1,m,h.2.2.2.2⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem firstSmall (n t : ℤ) (hn : 0≤n) (h : restricted n t)
    (hs : n < 3*(t*9)^2) : Second n t := by
  rcases h with ⟨rfl,h|h⟩|⟨rfl,h⟩
  · obtain ⟨b,hb,hb',rfl⟩ : ∃ b : ℤ, 0≤b ∧ b<30 ∧ n=8*b+5 := by
      norm_num at hs
      exact ⟨n/8,by omega,by omega,by omega⟩
    interval_cases b
    · exact certSmall _ _ 1 0 (0) 2 1 (by decide)
    · exact certSmall _ _ 2 2 (1) 2 1 (by decide)
    · exact certSmall _ _ 2 1 (0) 4 1 (by decide)
    · exact certSmall _ _ 3 2 (0) 4 1 (by decide)
    · exact certSmall _ _ 1 0 (0) 6 1 (by decide)
    · exact certSmall _ _ 2 2 (1) 6 1 (by decide)
    · exact certSmall _ _ 6 3 (-2) 2 1 (by decide)
    · exact certSmall _ _ 4 3 (0) 6 1 (by decide)
    · exact certSmall _ _ 2 1 (0) 8 1 (by decide)
    · exact certSmall _ _ 3 2 (0) 8 1 (by decide)
    · exact certSmall _ _ 4 2 (-1) 8 1 (by decide)
    · exact certSmall _ _ 8 4 (-3) 2 1 (by decide)
    · exact certSmall _ _ 1 0 (0) 10 1 (by decide)
    · exact certSmall _ _ 2 2 (1) 10 1 (by decide)
    · exact certSmall _ _ 6 4 (-1) 8 1 (by decide)
    · exact certSmall _ _ 4 3 (0) 10 1 (by decide)
    · exact certSmall _ _ 5 2 (-2) 10 1 (by decide)
    · exact certSmall _ _ 5 4 (0) 10 1 (by decide)
    · exact certSmall _ _ 2 1 (0) 12 1 (by decide)
    · exact certSmall _ _ 3 2 (0) 12 1 (by decide)
    · exact certSmall _ _ 4 2 (-1) 12 1 (by decide)
    · exact certSmall _ _ 6 6 (1) 10 1 (by decide)
    · exact certSmall _ _ 10 6 (-3) 6 1 (by decide)
    · exact certSmall _ _ 8 4 (-3) 10 1 (by decide)
    · exact certSmall _ _ 1 0 (0) 14 1 (by decide)
    · exact certSmall _ _ 2 2 (1) 14 1 (by decide)
    · exact certSmall _ _ 7 4 (-2) 12 1 (by decide)
    · exact certSmall _ _ 4 3 (0) 14 1 (by decide)
    · exact certSmall _ _ 5 2 (-2) 14 1 (by decide)
    · exact certSmall _ _ 5 4 (0) 14 1 (by decide)
  · obtain ⟨b,hb,hb',rfl⟩ : ∃ b : ℤ, 0≤b ∧ b<7 ∧ n=32*b+20 := by
      norm_num at hs
      exact ⟨n/32,by omega,by omega,by omega⟩
    interval_cases b
    · exact certSmall _ _ 3 1 (-1) 3 1 (by decide)
    · exact certSmall _ _ 1 1 (1) 7 1 (by decide)
    · exact certSmall _ _ 1 1 (1) 9 1 (by decide)
    · exact certSmall _ _ 5 3 (-1) 9 1 (by decide)
    · exact certSmall _ _ 7 3 (-3) 9 1 (by decide)
    · exact certSmall _ _ 3 1 (-1) 13 1 (by decide)
    · exact certSmall _ _ 9 7 (-1) 9 1 (by decide)
  · obtain ⟨b,hb,hb',rfl⟩ : ∃ b : ℤ, 0≤b ∧ b<121 ∧ n=8*b+5 := by
      norm_num at hs
      exact ⟨n/8,by omega,by omega,by omega⟩
    interval_cases b
    · exact certSmall _ _ 2 0 (0) 1 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 3 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 3 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 5 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 5 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 5 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 7 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 7 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 7 1 (by decide)
    · exact certSmall _ _ 6 4 (0) 5 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 9 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 9 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 9 1 (by decide)
    · exact certSmall _ _ 8 4 (-2) 5 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 9 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 11 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 11 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 11 1 (by decide)
    · exact certSmall _ _ 8 6 (0) 7 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 11 1 (by decide)
    · exact certSmall _ _ 6 2 (-2) 11 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 13 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 13 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 13 1 (by decide)
    · exact certSmall _ _ 6 6 (2) 11 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 13 1 (by decide)
    · exact certSmall _ _ 6 2 (-2) 13 1 (by decide)
    · exact certSmall _ _ 6 4 (0) 13 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 15 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 15 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 15 1 (by decide)
    · exact certSmall _ _ 8 4 (-2) 13 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 15 1 (by decide)
    · exact certSmall _ _ 6 2 (-2) 15 1 (by decide)
    · exact certSmall _ _ 6 4 (0) 15 1 (by decide)
    · exact certSmall _ _ 10 8 (0) 11 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 17 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 17 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 17 1 (by decide)
    · exact certSmall _ _ 12 6 (-4) 11 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 17 1 (by decide)
    · exact certSmall _ _ 6 2 (-2) 17 1 (by decide)
    · exact certSmall _ _ 6 4 (0) 17 1 (by decide)
    · exact certSmall _ _ 14 6 (-6) 9 1 (by decide)
    · exact certSmall _ _ 10 4 (-4) 15 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 19 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 19 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 19 1 (by decide)
    · exact certSmall _ _ 8 6 (0) 17 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 19 1 (by decide)
    · exact certSmall _ _ 6 2 (-2) 19 1 (by decide)
    · exact certSmall _ _ 6 4 (0) 19 1 (by decide)
    · exact certSmall _ _ 10 4 (-4) 17 1 (by decide)
    · exact certSmall _ _ 10 6 (-2) 17 1 (by decide)
    · exact certSmall _ _ 6 6 (2) 19 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 21 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 21 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 21 1 (by decide)
    · exact certSmall _ _ 12 10 (0) 15 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 21 1 (by decide)
    · exact certSmall _ _ 6 2 (-2) 21 1 (by decide)
    · exact certSmall _ _ 6 4 (0) 21 1 (by decide)
    · exact certSmall _ _ 10 6 (-2) 19 1 (by decide)
    · exact certSmall _ _ 14 12 (0) 13 1 (by decide)
    · exact certSmall _ _ 6 6 (2) 21 1 (by decide)
    · exact certSmall _ _ 8 4 (-2) 21 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 23 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 23 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 23 1 (by decide)
    · exact certSmall _ _ 12 6 (-4) 19 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 23 1 (by decide)
    · exact certSmall _ _ 6 2 (-2) 23 1 (by decide)
    · exact certSmall _ _ 6 4 (0) 23 1 (by decide)
    · exact certSmall _ _ 14 10 (-2) 17 1 (by decide)
    · exact certSmall _ _ 16 10 (-4) 15 1 (by decide)
    · exact certSmall _ _ 6 6 (2) 23 1 (by decide)
    · exact certSmall _ _ 8 4 (-2) 23 1 (by decide)
    · exact certSmall _ _ 14 14 (2) 15 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 25 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 25 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 25 1 (by decide)
    · exact certSmall _ _ 12 8 (-2) 21 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 25 1 (by decide)
    · exact certSmall _ _ 6 2 (-2) 25 1 (by decide)
    · exact certSmall _ _ 6 4 (0) 25 1 (by decide)
    · exact certSmall _ _ 12 10 (0) 21 1 (by decide)
    · exact certSmall _ _ 10 8 (0) 23 1 (by decide)
    · exact certSmall _ _ 6 6 (2) 25 1 (by decide)
    · exact certSmall _ _ 8 4 (-2) 25 1 (by decide)
    · exact certSmall _ _ 14 8 (-4) 21 1 (by decide)
    · exact certSmall _ _ 8 6 (0) 25 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 27 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 27 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 27 1 (by decide)
    · exact certSmall _ _ 10 4 (-4) 25 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 27 1 (by decide)
    · exact certSmall _ _ 6 2 (-2) 27 1 (by decide)
    · exact certSmall _ _ 6 4 (0) 27 1 (by decide)
    · exact certSmall _ _ 10 8 (0) 25 1 (by decide)
    · exact certSmall _ _ 14 6 (-6) 23 1 (by decide)
    · exact certSmall _ _ 6 6 (2) 27 1 (by decide)
    · exact certSmall _ _ 8 4 (-2) 27 1 (by decide)
    · exact certSmall _ _ 12 6 (-4) 25 1 (by decide)
    · exact certSmall _ _ 8 6 (0) 27 1 (by decide)
    · exact certSmall _ _ 12 8 (-2) 25 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 29 1 (by decide)
    · exact certSmall _ _ 2 2 (2) 29 1 (by decide)
    · exact certSmall _ _ 4 2 (0) 29 1 (by decide)
    · exact certSmall _ _ 10 6 (-2) 27 1 (by decide)
    · exact certSmall _ _ 4 4 (2) 29 1 (by decide)
    · exact certSmall _ _ 6 2 (-2) 29 1 (by decide)
    · exact certSmall _ _ 6 4 (0) 29 1 (by decide)
    · exact certSmall _ _ 14 8 (-4) 25 1 (by decide)
    · exact certSmall _ _ 22 10 (-10) 15 1 (by decide)
    · exact certSmall _ _ 6 6 (2) 29 1 (by decide)
    · exact certSmall _ _ 8 4 (-2) 29 1 (by decide)
    · exact certSmall _ _ 10 10 (2) 27 1 (by decide)
    · exact certSmall _ _ 8 6 (0) 29 1 (by decide)
    · exact certSmall _ _ 20 16 (-2) 17 1 (by decide)
    · exact certSmall _ _ 16 16 (2) 21 1 (by decide)
    · exact certSmall _ _ 2 0 (0) 31 1 (by decide)

end Sun.Bits

namespace Sun.Bits

set_option maxHeartbeats 1500000 in
lemma shift_bounds (h i j : ℤ) (hj : 0 ≤ j) (hi : j ≤ i) (hl : i<h) :
    3*h^2 ≤ (h+i+j)^2+(h-i)^2+(h-j)^2 ∧
    (h+i+j)^2+(h-i)^2+(h-j)^2 ≤ 3*h^2+6*(h-1)^2 ∧
    ((h+i+j)^2+(h-i)^2+(h-j)^2)%2= (h^2)%2 := by
  have h1 : i^2≤(h-1)^2 := by nlinarith
  have h2 : j^2≤(h-1)^2 := by nlinarith
  have h3 : i*j≤(h-1)^2 := by nlinarith
  have he : (h+i+j)^2+(h-i)^2+(h-j)^2=h^2+2*(h^2+i^2+j^2+i*j) := by ring
  refine ⟨by nlinarith,by nlinarith,?_⟩
  rw [he]
  omega

set_option maxHeartbeats 1500000 in
lemma sqp (x : ℤ) : x^2%2=x%2 := by
  rw [pow_two,Int.mul_emod]
  rcases show x%2=0 ∨ x%2=1 by omega with h|h <;> rw [h] <;> norm_num

set_option maxHeartbeats 1500000 in
lemma wbound (n t i j w : ℤ) (hw : 0≤w) (ht : t=1 ∨ t=2)
    (hi : 0 ≤ j) (hj : j ≤ i) (hil : i<9)
    (he : n=w^2+t^2*((9+i+j)^2+(9-i)^2+(9-j)^2))
    (h : smallShift n t 243) : w≤132200*t^2 := by
  obtain ⟨h1,h2,h3⟩ := shift_bounds 9 i j hi hj hil
  rcases h with hs | ⟨a,b,v,hb,ha,hal,hv,hv'⟩
  · rcases ht with rfl|rfl <;> norm_num at hs he ⊢ <;> nlinarith
  obtain ⟨g1,g2,g3⟩ := shift_bounds 243 a b hb ha hal
  let d := (9+i+j)^2+(9-i)^2+(9-j)^2
  let e := (243+a+b)^2+(243-a)^2+(243-b)^2
  have pd : d%2=1 := by exact h3
  have pe : e%2=1 := by exact g3
  have hd : d ≤ 627 := by exact h2
  have hdl : 243 ≤ d := by exact h1
  have hr : e ≤ 528531 := by exact g2
  have hl : 177147 ≤ e := by exact g1
  change n=w^2+t^2*d at he
  change n=v^2+t^2*e at hv'
  have hc : v^2 < w^2 := by rcases ht with rfl|rfl <;> nlinarith
  have hvw : v < w := by nlinarith
  have ho : v%2=w%2 := by
    have pa := sqp v
    have pb := sqp w
    rcases ht with rfl|rfl <;> norm_num at he hv' <;> omega
  have hvw2 : v ≤ w-2 := by omega
  have hp : 4*w-4 ≤ w^2-v^2 := by nlinarith
  rcases ht with rfl|rfl <;> nlinarith

set_option maxHeartbeats 1500000 in
theorem verify : verifyShifts := by
  intro n t hn ht hs hl
  rcases hs with hs|⟨i,j,w,hj,hi,hil,hw,he⟩
  · exact firstSmall n t hn ht hs
  have ht' : t=1 ∨ t=2 := by unfold restricted at ht; omega
  have hw' := wbound n t i j w hw ht' hj hi hil he hl
  obtain ⟨d,hd,hd'⟩ := keymem i j (by omega) hj hil (by omega)
  rw [hd'] at he
  rcases ht with ⟨rfl,h8⟩|⟨rfl,h8⟩
  · have hwe : n=(number d 1 w.toNat:ℤ) := by
      simp [number,start,Int.toNat_of_nonneg hw,he]
    rw [hwe]
    apply (cases_checked _ hd).1
    · unfold limit; norm_num at hw' ⊢;omega
    · exact ⟨rfl,by omega⟩ |> Or.inl
  · have hw2 : w%2=1 := by
      have := sqp w
      norm_num at he
      omega
    let u := w.toNat / 2
    have hew : w=2*(u:ℤ)+1 := by unfold u; omega
    have hwe : n=(number d 2 u:ℤ) := by
      simp [number,start,he,hew]
    rw [hwe]
    apply (cases_checked _ hd).2
    · unfold limit u; norm_num at hw' ⊢;omega
    · exact Or.inr ⟨rfl,by omega⟩

set_option maxHeartbeats 1500000 in
theorem clause_two : ∀ n : ℕ, ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
    (n:ℤ)=x^2+y^2+z^2+w^2 ∧ ∃ m : ℕ, x-y+z=(m:ℤ)^3 :=
  second_all verify

end Sun.Bits

/- The bounded range of the first assertion. -/
namespace Sun

lemma firstRep0 (n : ℤ) (h : Rep n 0) : First n := by
  intro d hd
  exact ⟨0,by simpa using h⟩

lemma witness1 (n d : ℤ) (k : ℕ) (x y z w : ℤ)
    (h : 0≤x ∧ 0≤y ∧ y≤z ∧ n=x^2+y^2+z^2+w^2 ∧ 2*x+y-z=d*(k:ℤ)^3) :
    ∃ k : ℕ, Rep n (d*(k:ℤ)^3) := ⟨k,x,y,z,w,h⟩

lemma first7 : First 7 := by
  rintro d (rfl|rfl|rfl)
  · exact witness1 _ _ 1 1 1 2 1 (by decide)
  · exact witness1 _ _ 1 1 1 1 2 (by decide)
  · exact witness1 _ _ 1 2 1 1 1 (by decide)

lemma first13 : First 13 := by
  rintro d (rfl|rfl|rfl)
  · exact witness1 _ _ 1 2 0 3 0 (by decide)
  · exact witness1 _ _ 1 1 2 2 2 (by decide)
  · exact witness1 _ _ 1 2 0 0 3 (by decide)

lemma first23 : First 23 := by
  rintro d (rfl|rfl|rfl)
  · exact witness1 _ _ 1 1 2 3 3 (by decide)
  · exact witness1 _ _ 1 1 3 3 2 (by decide)
  · exact witness1 _ _ 1 2 3 3 1 (by decide)

lemma first65 : First 65 := by
  rintro d (rfl|rfl|rfl)
  · exact witness1 _ _ 1 2 3 6 4 (by decide)
  · exact witness1 _ _ 1 1 0 0 8 (by decide)
  · exact witness1 _ _ 1 3 2 4 6 (by decide)

lemma first127 : First 127 := by
  rintro d (rfl|rfl|rfl)
  · exact witness1 _ _ 1 1 1 2 11 (by decide)
  · exact witness1 _ _ 1 2 5 7 7 (by decide)
  · exact witness1 _ _ 1 2 1 1 11 (by decide)

lemma first157 : First 157 := by
  rintro d (rfl|rfl|rfl)
  · exact witness1 _ _ 1 2 0 3 12 (by decide)
  · exact witness1 _ _ 1 4 4 10 5 (by decide)
  · exact witness1 _ _ 1 2 4 4 11 (by decide)

lemma first322 : First 322 := by
  rintro d (rfl|rfl|rfl)
  · exact witness1 _ _ 1 1 10 11 10 (by decide)
  · exact witness1 _ _ 1 1 4 4 17 (by decide)
  · exact witness1 _ _ 2 16 1 1 8 (by decide)

lemma first407 : First 407 := by
  rintro d (rfl|rfl|rfl)
  · exact witness1 _ _ 1 1 9 10 15 (by decide)
  · exact witness1 _ _ 1 2 13 15 3 (by decide)
  · exact witness1 _ _ 1 3 5 7 18 (by decide)

end Sun

namespace Sun.Bits

set_option maxHeartbeats 1500000 in
lemma move_mem {x a b i : ℕ} (h : (move x a b).testBit i=true) :
    ∃ j, a+i=b+j ∧ x.testBit j=true := by
  obtain ⟨j,hj,h⟩ := left_mem _ _ _ h
  rw [Nat.testBit_shiftRight] at h
  exact ⟨_,by omega,h⟩

set_option maxHeartbeats 1500000 in
lemma sweep_mem (x : ℕ) (f : ℕ → ℕ) (a l n i : ℕ)
    (h : (sweep x f a l n).testBit i=true) :
    ∃ v k, a+i=f v+k ∧ x.testBit k=true := by
  obtain ⟨r,hr,h⟩ := rows_mem _ _ _ h
  obtain ⟨k,hk,h⟩ := move_mem h
  exact ⟨l+r,k,hk,h⟩

set_option maxHeartbeats 1500000 in
lemma ev_mem (q k : ℕ) (h : (evenBits q).testBit k=true) :
    ∃ a u : ℕ, u ≤ a ∧ k=2*a*(a+1)+q+3*u*(u+q) := by
  obtain ⟨a,ha,h⟩ := rows_mem _ _ _ h
  obtain ⟨j,hj,h⟩ := left_mem _ _ _ h
  obtain ⟨u,hu,h⟩ := shiftTable_mem _ _ _ h
  exact ⟨a,u,by omega,by rw [hj,←h]⟩

set_option maxHeartbeats 1500000 in
lemma even_win (A l n i q : ℕ) (hq : q=0 ∨ q=1)
    (h : (sweep (evenBits q) (fun v ↦ v*(v+q)) A l n).testBit i=true) :
    First (4*((A+i:ℕ):ℤ)+2) := by
  obtain ⟨v,k,hv,hk⟩ := sweep_mem _ _ _ _ _ _ h
  obtain ⟨a,u,hu,he⟩ := ev_mem _ _ hk
  apply firstRep0
  refine ⟨2*u+q,2*(a:ℤ)+1-(2*u+q),2*(a:ℤ)+1+(2*u+q),2*v+q,
    by omega,by omega,by omega,?_,by ring⟩
  rw [hv,he]
  rcases hq with rfl|rfl <;> push_cast <;> ring

set_option maxHeartbeats 1500000 in
lemma plain_mem (s B k : ℕ) (h : (plainBits s B).testBit k=true) :
    ∃ b t : ℕ, t ≤ b ∧ k=paircost s b+offset s t := by
  obtain ⟨b,hb,h⟩ := rows_mem _ _ _ h
  obtain ⟨j,hj,h⟩ := left_mem _ _ _ h
  obtain ⟨t,ht,h⟩ := shiftTable_mem _ _ _ h
  exact ⟨b,t,by omega,by rw [hj,←h]⟩

set_option maxHeartbeats 1500000 in
lemma plain_win (s B a l n i : ℕ) (hs : s=0 ∨ s=1 ∨ s=2 ∨ s=4)
    (h : (sweep (plainBits s B) (fun w ↦ w*w) a l n).testBit i=true) :
    Rep ((a+i:ℕ):ℤ) s := by
  obtain ⟨w,k,hw,hk⟩ := sweep_mem _ _ _ _ _ _ h
  obtain ⟨b,t,ht,he⟩ := plain_mem _ _ _ hk
  rw [hw,he]
  refine ⟨(t:ℤ)+((s+1:ℕ)/2:ℕ),(b:ℤ)-t,(b:ℤ)+t+(s%2:ℕ),w,
    by omega,by omega,by omega,?_,by omega⟩
  rcases hs with rfl|rfl|rfl|rfl <;> norm_num [offset,paircost] <;> ring

def Wanted (m x : ℕ) : Prop :=
  if m=0 then x%4≠2 → First (4*(x:ℤ)+2)
  else if m=1 then x%2=1 → First x
  else x%16=10 → Rep x ((m-1:ℕ):ℤ)

set_option maxHeartbeats 1500000 in
lemma win_ok (m a l n i : ℕ) (hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=5)
    (h : (win m a l n).testBit i=true) : Wanted m (a+i) := by
  by_cases hz : m=0
  · subst m
    simp only [win,BEq.rfl,if_true,Nat.testBit_or,Bool.or_eq_true] at h
    simp only [Wanted,if_true]
    intro hq
    rcases h with h|h
    · apply even_win a l n i 0 (by decide)
      simpa using h
    exact even_win a l n i 1 (by decide) h
  simp only [win,beq_iff_eq,hz,if_false] at h
  have hr := plain_win _ _ _ _ _ _ (by omega : m-1=0 ∨ m-1=1 ∨ m-1=2 ∨ m-1=4) h
  rw [Wanted,if_neg hz]
  split
  · rename_i h1
    subst m
    intro _
    exact firstRep0 (a+i:ℕ) (by simpa using hr)
  exact fun _ ↦ hr

set_option maxHeartbeats 1500000 in
lemma ex_ok (m j i : ℕ) (h : (except m (j*1048576)).testBit i=true) :
    Wanted m (j*1048576+i) := by
  simp only [except,beq_iff_eq] at h
  unfold Wanted
  split at h
  · rename_i hm
    rw [if_pos hm]
    intro h0
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hp|hp
    · obtain ⟨k,hk,h⟩ := left_mem _ _ _ hp
      have := periodic_mem 1 4 18 k (by decide) h
      omega
    · simp only [Nat.testBit_shiftRight,bit_eq,Nat.testBit_two_pow,decide_eq_true_eq] at hp
      rw [show 4*↑(j*1048576+i:ℕ)+2=(322:ℤ) by omega]
      exact first322
  rename_i hm
  rw [if_neg hm]
  split at h
  · rename_i h1
    rw [if_pos h1]
    intro h0
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hp|hp
    · have := periodic_mem 1 2 19 i (by decide) hp
      omega
    · simp only [Nat.testBit_shiftRight,Nat.testBit_or,bit_eq,Nat.testBit_two_pow,
        Bool.or_eq_true,decide_eq_true_eq] at hp
      rcases hp with (((((h|h)|h)|h)|h)|h)|h <;> rw [← h] <;>
        first | exact first7 | exact first13 | exact first23 | exact first65 |
          exact first127 | exact first157 | exact first407
  rename_i h1
  rw [if_neg h1]
  intro h0
  obtain ⟨r,hr,h⟩ := rows_mem _ _ _ h
  split at h
  · simp at h
  rename_i ht
  obtain ⟨k,hk,h⟩ := left_mem _ _ _ h
  have := periodic_mem 1 16 16 k (by decide) h
  omega

def Band (m j w : ℕ) : Prop := ∀ i : ℕ, i < w → Wanted m (j*1048576+i)

set_option maxHeartbeats 1500000 in
lemma band_ok (m j l n w : ℕ) (hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=5)
    (h : winTest m j l n w=true) : Band m j w := by
  intro i hi
  have hp := (low_mem w i).mpr hi
  unfold winTest at h
  dsimp only at h
  rw [Nat.beq_eq] at h
  conv_lhs at hp => rw [← h]
  simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at hp
  exact hp.1.elim (win_ok _ _ _ _ _ hm) (ex_ok _ _ _)

end Sun.Bits

namespace Sun.Bits
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem ok0 (x : ℕ) (hx : x ≤ 72666666) : Wanted 0 x := by
  obtain ⟨j,i,hj,hi,hx'⟩ : ∃ j i : ℕ, j ≤ 69 ∧ i < 1048576 ∧ x=j*1048576+i := by
    exact ⟨x/1048576,x%1048576,by omega,by omega,by omega⟩
  rw [hx'] at hx ⊢
  interval_cases j
  · exact band_ok _ _ _ _ _ (by decide) band0r0 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r1 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r2 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r3 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r4 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r5 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r6 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r7 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r8 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r9 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r10 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r11 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r12 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r13 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r14 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r15 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r16 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r17 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r18 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r19 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r20 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r21 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r22 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r23 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r24 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r25 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r26 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r27 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r28 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r29 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r30 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r31 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r32 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r33 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r34 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r35 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r36 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r37 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r38 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r39 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r40 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r41 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r42 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r43 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r44 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r45 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r46 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r47 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r48 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r49 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r50 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r51 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r52 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r53 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r54 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r55 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r56 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r57 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r58 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r59 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r60 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r61 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r62 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r63 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r64 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r65 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r66 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r67 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r68 i hi
  · exact band_ok _ _ _ _ _ (by decide) band0r69 i (by omega)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem ok1 (x : ℕ) (hx : x ≤ 18041667) : Wanted 1 x := by
  obtain ⟨j,i,hj,hi,hx'⟩ : ∃ j i : ℕ, j ≤ 17 ∧ i < 1048576 ∧ x=j*1048576+i := by
    exact ⟨x/1048576,x%1048576,by omega,by omega,by omega⟩
  rw [hx'] at hx ⊢
  interval_cases j
  · exact band_ok _ _ _ _ _ (by decide) band1r0 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r1 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r2 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r3 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r4 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r5 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r6 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r7 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r8 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r9 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r10 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r11 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r12 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r13 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r14 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r15 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r16 i hi
  · exact band_ok _ _ _ _ _ (by decide) band1r17 i (by omega)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem ok2 (x : ℕ) (hx : x ≤ 2137291) : Wanted 2 x := by
  obtain ⟨j,i,hj,hi,hx'⟩ : ∃ j i : ℕ, j ≤ 2 ∧ i < 1048576 ∧ x=j*1048576+i := by
    exact ⟨x/1048576,x%1048576,by omega,by omega,by omega⟩
  rw [hx'] at hx ⊢
  interval_cases j
  · exact band_ok _ _ _ _ _ (by decide) band2r0 i hi
  · exact band_ok _ _ _ _ _ (by decide) band2r1 i hi
  · exact band_ok _ _ _ _ _ (by decide) band2r2 i (by omega)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem ok3 (x : ℕ) (hx : x ≤ 8549161) : Wanted 3 x := by
  obtain ⟨j,i,hj,hi,hx'⟩ : ∃ j i : ℕ, j ≤ 8 ∧ i < 1048576 ∧ x=j*1048576+i := by
    exact ⟨x/1048576,x%1048576,by omega,by omega,by omega⟩
  rw [hx'] at hx ⊢
  interval_cases j
  · exact band_ok _ _ _ _ _ (by decide) band3r0 i hi
  · exact band_ok _ _ _ _ _ (by decide) band3r1 i hi
  · exact band_ok _ _ _ _ _ (by decide) band3r2 i hi
  · exact band_ok _ _ _ _ _ (by decide) band3r3 i hi
  · exact band_ok _ _ _ _ _ (by decide) band3r4 i hi
  · exact band_ok _ _ _ _ _ (by decide) band3r5 i hi
  · exact band_ok _ _ _ _ _ (by decide) band3r6 i hi
  · exact band_ok _ _ _ _ _ (by decide) band3r7 i hi
  · exact band_ok _ _ _ _ _ (by decide) band3r8 i (by omega)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem ok5 (x : ℕ) (hx : x ≤ 34196643) : Wanted 5 x := by
  obtain ⟨j,i,hj,hi,hx'⟩ : ∃ j i : ℕ, j ≤ 32 ∧ i < 1048576 ∧ x=j*1048576+i := by
    exact ⟨x/1048576,x%1048576,by omega,by omega,by omega⟩
  rw [hx'] at hx ⊢
  interval_cases j
  · exact band_ok _ _ _ _ _ (by decide) band5r0 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r1 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r2 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r3 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r4 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r5 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r6 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r7 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r8 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r9 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r10 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r11 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r12 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r13 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r14 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r15 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r16 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r17 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r18 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r19 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r20 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r21 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r22 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r23 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r24 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r25 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r26 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r27 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r28 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r29 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r30 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r31 i hi
  · exact band_ok _ _ _ _ _ (by decide) band5r32 i (by omega)
end Sun.Bits

/- Removing common divisors from a three-square representation. -/
namespace Sun

def primitive (x y z : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ∣ x → (p:ℤ) ∣ y → (p:ℤ) ∣ z → False

set_option maxHeartbeats 2000000 in
lemma quat_prime (p : ℕ) (hp : p.Prime) (ho : p≠2) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2=p ∧ ¬ (p:ℤ) ∣ (a^2+b^2-c^2-d^2) := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have ns (u : ℕ) : u^2 ≠ p := by
    intro hu
    exact hp.not_isSquare ⟨u,by rw [←hu,pow_two]⟩
  have aux (a b c d : ℕ) (he : a^2+b^2+c^2+d^2=p) (hl : 0<a^2+b^2)
      (hr : 0<c^2+d^2) :
      ∃ a b c d : ℤ, a^2+b^2+c^2+d^2=p ∧ ¬ (p:ℤ) ∣ (a^2+b^2-c^2-d^2) := by
    refine ⟨a,b,c,d,by exact_mod_cast he,?_⟩
    intro hd
    have hf : (p:ℤ) ∣ 2*((a:ℤ)^2+(b:ℤ)^2) := by
      have h' : (a:ℤ)^2+b^2+c^2+d^2=p := by exact_mod_cast he
      rw [show 2*((a:ℤ)^2+(b:ℤ)^2) = (a^2+b^2-c^2-d^2)+(p:ℤ) by linarith only [h']]
      exact dvd_add hd (dvd_refl _)
    have hq : p ∣ 2*(a^2+b^2) := by exact_mod_cast hf
    rcases hp.dvd_mul.mp hq with h2|ha
    · have := Nat.le_of_dvd (by decide : 0<2) h2
      exact ho (by have := hp.two_le; omega)
    · have := Nat.le_of_dvd hl ha
      omega
  have ha := ns a
  have hb := ns b
  have hc := ns c
  have hd := ns d
  by_cases ht : 0<a^2+b^2 ∧ 0<c^2+d^2
  · exact aux a b c d h ht.1 ht.2
  exact aux a c b d (by omega) (by omega) (by omega)

set_option maxHeartbeats 2000000 in
lemma qlift (p : ℕ) (hp : p.Prime) (ho : p≠2) (x y z : ℤ)
    (hu : primitive x y z) (hx : ¬(p:ℤ) ∣ x) :
    ∃ X Y Z : ℤ, X^2+Y^2+Z^2=(p:ℤ)^2*(x^2+y^2+z^2) ∧ primitive X Y Z := by
  obtain ⟨a,b,c,d,he,hD⟩ := quat_prime p hp ho
  let A := a^2+b^2-c^2-d^2
  let B := 2*(b*c-a*d)
  let C := 2*(b*d+a*c)
  let D := 2*(b*c+a*d)
  let E := a^2-b^2+c^2-d^2
  let F := 2*(c*d-a*b)
  let G := 2*(b*d-a*c)
  let H := 2*(c*d+a*b)
  let I := a^2-b^2-c^2+d^2
  have ht : ¬(p:ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide : 0<2) h'
    exact ho (by have := hp.two_le; omega)
  obtain ⟨u,hs,hn⟩ : ∃ u : ℤ, (u=x ∨ u= -x) ∧ ¬ (p:ℤ) ∣ A*u+B*y+C*z := by
    by_cases h : (p:ℤ) ∣ A*x+B*y+C*z
    · refine ⟨-x,Or.inr rfl,?_⟩
      intro h'
      have h'' := dvd_sub h h'
      rw [show A*x+B*y+C*z-(A*(-x)+B*y+C*z) = 2*(A*x) by ring] at h''
      have pp := Nat.prime_iff_prime_int.mp hp
      exact (pp.dvd_or_dvd h'').elim ht (fun h0 ↦ (pp.dvd_or_dvd h0).elim hD hx)
    exact ⟨x,Or.inl rfl,h⟩
  let X := A*u+B*y+C*z
  let Y := D*u+E*y+F*z
  let Z := G*u+H*y+I*z
  refine ⟨X,Y,Z,?_,?_⟩
  · have hu2 : x^2 = u^2 := by rcases hs with rfl|rfl <;> ring
    rw [hu2,← he]
    unfold X Y Z A B C D E F G H I
    ring
  intro q hq hX hY hZ
  have hne : q≠p := fun h ↦ hn (h ▸ hX)
  have hqp : ¬ (q:ℤ) ∣ (p:ℤ)^2 := by
    intro h
    exact hne (Nat.prime_eq_prime_of_dvd_pow hq hp (by exact_mod_cast h : q ∣ p^2))
  have aux (f g j t : ℤ) (h : f*X+g*Y+j*Z=(p:ℤ)^2*t) : (q:ℤ) ∣ t := by
    have h0 := dvd_add (dvd_add (dvd_mul_of_dvd_right hX f) (dvd_mul_of_dvd_right hY g))
      (dvd_mul_of_dvd_right hZ j)
    rw [h] at h0
    exact ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd h0).resolve_left hqp
  apply hu q hq
  · have h0 := aux A D G u (by rw [← he]; unfold X Y Z A B C D E F G H I; ring)
    rcases hs with h|h <;> simpa [h] using h0
  · exact aux B E H y (by rw [← he]; unfold X Y Z A B C D E F G H I; ring)
  · exact aux C F I z (by rw [← he]; unfold X Y Z A B C D E F G H I; ring)

set_option maxHeartbeats 2000000 in
lemma primitive_three (n : ℕ) (hn : n%4 ≠ 0) (h0 : ∃ x y z : ℤ, x^2+y^2+z^2=n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ primitive x y z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨x,y,z,h⟩ := h0
    by_cases htr : primitive x y z
    · exact ⟨x,y,z,h,htr⟩
    unfold primitive at htr
    push Not at htr
    obtain ⟨p,hp,⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩,_⟩ := htr
    let m := (a^2+b^2+c^2).toNat
    have hm : a^2+b^2+c^2=m := (Int.toNat_of_nonneg (by positivity)).symm
    have hpe : (p:ℤ)^2*m=n := by rw [← hm]; convert h using 1; ring
    have he : p^2*m=n := by exact_mod_cast hpe
    have hm4 : m%4≠0 := by
      intro h4
      have hd : 4 ∣ n := he ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h4) _
      exact hn (Nat.mod_eq_zero_of_dvd hd)
    have ho : p≠2 := by intro h2; subst p; norm_num at he; omega
    have hlt : m<n := by
      have hp2 : 4 ≤ p^2 := by have := hp.two_le; nlinarith
      have hm0 : 0 < m := by omega
      nlinarith
    obtain ⟨u,v,w,h1,h2⟩ := ih m hlt hm4 ⟨a,b,c,hm⟩
    have take (u v w : ℤ) (hs : u^2+v^2+w^2=m)
        (ht : primitive u v w) (hu : ¬ (p:ℤ) ∣ u) :
        ∃ X Y Z : ℤ, X^2+Y^2+Z^2=n ∧ primitive X Y Z := by
      obtain ⟨X,Y,Z,hX,hY⟩ := qlift p hp ho u v w ht hu
      exact ⟨X,Y,Z,by rw [hX,hs,hpe],hY⟩
    by_cases hu : (p:ℤ) ∣ u
    · by_cases hv : (p:ℤ) ∣ v
      · exact take w u v (by linarith only [h1]) (fun q hh hw hu hv ↦ h2 q hh hu hv hw)
          (h2 p hp hu hv)
      exact take v u w (by linarith only [h1]) (fun q hh hv hu hw ↦ h2 q hh hu hv hw) hv
    exact take u v w h1 h2 hu

end Sun

/- Choice of the fixed cube, reduction by powers of four, and the remaining cone problem. -/
namespace Sun
def threshold (d : ℤ) (r : ℕ) : ℕ :=
  if r%2=1 then 18041667
  else if r%16=10 then (if d=1 then 2137291 else if d=2 then 8549161 else 34196643)
  else 290666667

def valid (d : ℤ) (r k : ℕ) : Prop :=
  let s := d*(k:ℤ)^3
  let v := 6*(r:ℤ)-s^2
  let b := 6*(threshold d r:ℤ)-s^2
  0<s ∧ s%3≠0 ∧ v%3=2 ∧ (v%5=1 ∨ v%5=4) ∧ 478934<b ∧
    ((r%2=1 ∧ 432*s^2≤b ∧ (v%4=1 ∨ v%4=2)) ∨
     (r%2=0 ∧ 108*s^2≤b ∧ (v%8=3 ∨ (v%4=0 ∧ (v/4)%4≠0 ∧ (v/4)%8≠7))))

instance (d : ℤ) (r k : ℕ) : Decidable (valid d r k) := by
  unfold valid
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tables : ∀ j : Fin 5, ∀ r : Fin 80,
    ((j.val:ℤ)=1 ∨ (j.val:ℤ)=2 ∨ (j.val:ℤ)=4) → r.val%4≠0 →
    valid j.val r.val 1 ∨ valid j.val r.val 2 ∨ valid j.val r.val 4 ∨
    valid j.val r.val 5 ∨ valid j.val r.val 7 ∨ valid j.val r.val 10 := by
  decide +kernel

end Sun

namespace Sun

def Cone (s M : ℤ) : Prop :=
  ∃ X Y Z : ℤ, X^2+Y^2+Z^2=M ∧ (Y-Z-s)%3=0 ∧ (X+Y+Z)%3=0 ∧
    (Y-Z)%2=0 ∧ s ≤ Y-Z ∧ Y-Z-s ≤ |X+Y+Z|

def NormPrim (M : ℤ) : Prop :=
  ∃ x y z : ℤ, x^2+y^2+z^2=M ∧ primitive x y z

def OddGrid : Prop :=
  ∀ s M : ℤ, 0<s → s%3≠0 → 478934 < M → 432*s^2 ≤ M →
    M%3=2 → (M%5=1 ∨ M%5=4) → (M%4=1 ∨ M%4=2) → NormPrim M → Cone s M

def EvenGrid : Prop :=
  ∀ s M : ℤ, 0<s → s%3≠0 → 44 < M → 108*s^2 ≤ M →
    M%3=2 → (M%5=1 ∨ M%5=4) →
    ((M%8=3 ∧ NormPrim M) ∨ (M%4=0 ∧ NormPrim (M/4))) → Cone s M

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma norm_prim (M : ℤ) (h : 0 ≤ M) (h4 : M%4≠0) (h8 : M%8≠7) :
    NormPrim M := by
  have hex : ∀ k l : ℕ, M ≠ 4^k*(8*(l:ℤ)+7) := by
    intro k l he
    cases k with
    | zero => norm_num at he; omega
    | succ k =>
      rw [pow_succ, mul_comm (_^k) (4:ℤ), mul_assoc] at he
      omega
  have hn := (Int.exists_sq_add_sq_add_sq_iff M).mpr ⟨h,hex⟩
  rw [← Int.toNat_of_nonneg h] at hn ⊢
  exact primitive_three M.toNat (by omega) hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
lemma choose_k (n : ℕ) (hn : n%4≠0) (d : ℤ) (hd : d=1 ∨ d=2 ∨ d=4) :
    ∃ k : ℕ, valid d (n%80) k := by
  have h := tables ⟨d.toNat,by omega⟩ ⟨n%80,by omega⟩
  simp only [Int.toNat_of_nonneg (by omega : 0≤d)] at h
  rcases h hd (by omega) with h|h|h|h|h|h <;> exact ⟨_,h⟩

end Sun

namespace Sun
set_option maxHeartbeats 1000000 in
lemma tail_cone (odd : OddGrid) (even : EvenGrid) (n k : ℕ) (d : ℤ)
    (hm : valid d (n%80) k) (hn : threshold d (n%80)<n) :
    Rep n (d*(k:ℤ)^3) := by
  let s := d*(k:ℤ)^3
  let M := 6*(n:ℤ)-s^2
  let v := 6*((n%80:ℕ):ℤ)-s^2
  let b := 6*(threshold d (n%80):ℤ)-s^2
  obtain ⟨hs,h3,hv,h5,hb,hr⟩ := hm
  change 0<s at hs
  change s%3≠0 at h3
  change v%3=2 at hv
  change v%5=1 ∨ v%5=4 at h5
  change 478934<b at hb
  have hmv : M=v+480*((n/80:ℕ):ℤ) := by unfold M v; omega
  have hmb : b<M := by unfold M b; omega
  have hC : Cone s M := by
    rcases hr with ⟨_,hu,hv4⟩|⟨_,hu,hv8⟩
    · change 432*s^2 ≤ b at hu
      change v%4=1 ∨ v%4=2 at hv4
      apply odd s M hs h3 (by omega) (by omega) (by omega) (by omega) (by omega)
      apply norm_prim M <;> omega
    · change 108*s^2 ≤ b at hu
      change v%8=3 ∨ (v%4=0 ∧ (v/4)%4≠0 ∧ (v/4)%8≠7) at hv8
      apply even s M hs h3 (by omega) (by omega) (by omega) (by omega)
      rcases hv8 with h|h
      · exact Or.inl ⟨by omega,norm_prim M (by omega) (by omega) (by omega)⟩
      exact Or.inr ⟨by omega,norm_prim (M/4) (by omega) (by omega) (by omega)⟩
  obtain ⟨X,Y,Z,hX,hY,hZ,hp,hD,hL⟩ := hC
  exact reconstruct n s X Y Z hX hY hZ hp (by omega) hD hL

set_option maxHeartbeats 1000000 in
lemma finite_case (n : ℕ) (hn : n%4≠0) (d : ℤ) (hd : d=1 ∨ d=2 ∨ d=4)
    (hu : n ≤ threshold d (n%80)) : ∃ k : ℕ, Rep n (d*(k:ℤ)^3) := by
  unfold threshold at hu
  split at hu
  · exact (show First n from Bits.ok1 n hu (by omega)) d hd
  split at hu
  · refine ⟨1,?_⟩
    rw [Nat.cast_one, one_pow,mul_one]
    rcases hd with rfl|rfl|rfl <;> norm_num at hu
    · exact Bits.ok2 n hu (by omega)
    · exact Bits.ok3 n hu (by omega)
    exact Bits.ok5 n hu (by omega)
  have h0 : First (4*((n/4:ℕ):ℤ)+2) := Bits.ok0 (n/4) (by omega) (by omega)
  rw [show 4*((n/4:ℕ):ℤ)+2=n by omega] at h0
  exact h0 d hd

set_option maxHeartbeats 1000000 in
lemma first_of_grids (odd : OddGrid) (even : EvenGrid) (n : ℕ) : First n := by
  apply first_all _ n
  intro m hm d hd
  by_cases h : m ≤ threshold d (m%80)
  · exact finite_case m hm d hd h
  obtain ⟨k,hk⟩ := choose_k m hm d hd
  exact ⟨k,tail_cone odd even m k d hk (by omega)⟩

end Sun

namespace Sun.Geo

def norm (u : V) : ℤ := u.a^2 + u.b^2 + u.c^2

def delta (q k : ℤ) (u v : V) : V :=
  ⟨q*u.a-k*v.a,q*u.b-k*v.b,q*u.c-k*v.c⟩

structure Near (s q k t r : ℤ) (u v : V) : Prop where
  hq : 0<q
  hk : 0<k
  ht : q*s≤k*t
  hr : 0≤r
  he : norm (delta q k u v) ≤ 2*(k*r)^2

structure Ready (s m : ℤ) (u : V) : Prop where
  hn : norm u=m
  hs : (u.b-u.c-s)%3=0
  hl : (u.a+u.b+u.c)%3=0
  hp : (u.b-u.c)%2=0

structure Fit (s m : ℤ) (u : V) : Prop where
  hn : norm u=m
  h0 : u.a%3=0
  h1 : (u.b+s)%3=0
  h2 : (u.c-s)%3=0
  hp : (u.a-u.b)%2=0
  hq : (u.b-u.c)%2=0

def Related (u w : V) : Prop :=
  ∃ j : ℤ, (u.a-j*w.a)%5=0 ∧ (u.b-j*w.b)%5=0 ∧ (u.c-j*w.c)%5=0

variable {s m q k t r : ℤ} {u v w : V}

set_option maxHeartbeats 2500000 in
lemma Fit.f (h : Fit s m u) : Fit s m (F u) := by
  have eq : norm (F u)=norm u := by unfold F norm; dsimp; ring
  rcases h with ⟨a,b,c,d,e,f⟩
  exact ⟨eq.trans a,by simp only [F];omega,c,d,by simp only [F];omega,f⟩

set_option maxHeartbeats 2500000 in
lemma Near.f (h : Near s q k t r u v) : Near s q k t r (F u) (F v) := by
  refine ⟨h.hq,h.hk,h.ht,h.hr,?_⟩
  convert h.he using 1
  unfold norm delta F
  dsimp
  ring

set_option maxHeartbeats 2500000 in
lemma Related.f (h : Related u w) : Related (F u) (F w) := by
  obtain ⟨j,a,b,c⟩ := h
  exact ⟨j,by simp only [F,mul_neg];omega,b,c⟩

set_option maxHeartbeats 2500000 in
lemma Near.turn (h : Near s q k t r u v) : Near s q k t r (U u) (U v) := by
  refine ⟨h.hq,h.hk,h.ht,h.hr,?_⟩
  convert h.he using 1
  unfold norm delta U
  dsimp
  ring

set_option maxHeartbeats 2500000 in
lemma Related.turn (h : Related u w) : Related (U u) (U w) := by
  obtain ⟨j,a,b,c⟩ := h
  exact ⟨j,b,c,a⟩

set_option maxHeartbeats 2500000 in
lemma normU : norm (U u)=norm u := by unfold norm U;dsimp;ring

set_option maxHeartbeats 2500000 in
lemma ready (h : Fit s m u) :
    Ready s m u ∧ Ready s m (U u) ∧ Ready s m (U (U u)) := by
  rcases h with ⟨a,b,c,d,e,f⟩
  refine ⟨⟨a,?_,?_,f⟩,⟨normU.trans a,?_,?_,?_⟩,⟨normU.trans (normU.trans a),?_,?_,?_⟩⟩ <;>
    (try simp only [U]) <;> omega

set_option maxHeartbeats 2500000 in
lemma diffs (x y z R : ℤ) (hr : 0≤R) (h : x^2+y^2+z^2 ≤ 2*R^2) :
    -2*R ≤ y-z ∧ -4*R ≤ x+2*z ∧ x+2*y ≤ 4*R := by
  have h1 : (y-z)^2 ≤ (2*R)^2 := by nlinarith [sq_nonneg x,sq_nonneg (y+z)]
  have h2 : (x+2*z)^2 ≤ (4*R)^2 := by
    nlinarith [sq_nonneg (2*x-z),sq_nonneg y,sq_nonneg R]
  have h3 : (x+2*y)^2 ≤ (4*R)^2 := by
    nlinarith [sq_nonneg (2*x-y),sq_nonneg z,sq_nonneg R]
  constructor
  · by_contra! hn; nlinarith
  constructor
  · by_contra! hn; nlinarith
  by_contra! hn; nlinarith

set_option maxHeartbeats 2500000 in
lemma sureA_ok (hs : 0 ≤ s) (h : Ready s m u) (a : Near s q k t r u v) (b : sureA v t r=true) :
    Cone s m := by
  simp only [sureA,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at b
  obtain ⟨bd,bl⟩ := b
  obtain ⟨hq,hk,ht,hr,he⟩ := a
  obtain ⟨d,y,z⟩ := diffs _ _ _ _ (mul_nonneg hk.le hr) he
  simp only [delta] at d y z
  refine ⟨u.a,u.b,u.c,h.hn,h.hs,h.hl,h.hp,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hq
    linarith only [d,ht,mul_le_mul_of_nonneg_left bd hk.le]
  rcases bl with b|b
  · apply le_trans _ (le_abs_self _)
    apply le_of_mul_le_mul_left _ hq
    linarith only [y, mul_nonneg hq.le hs,mul_le_mul_of_nonneg_left b hk.le]
  apply le_trans _ (neg_le_abs _)
  apply le_of_mul_le_mul_left _ hq
  linarith only [z,mul_nonneg hq.le hs,mul_le_mul_of_nonneg_left b hk.le]

set_option maxHeartbeats 2500000 in
lemma sureB_ok (hs : 0 ≤ s) (h : Fit s m u) (a : Near s q k t r u v)
    (b : sureB v t r=true) : Cone s m := by
  obtain ⟨hu,hv,hw⟩ := ready h
  simp only [sureB,Bool.or_eq_true] at b
  rcases b with (b|b)|b
  · exact sureA_ok hs hu a b
  · exact sureA_ok hs hv a.turn b
  exact sureA_ok hs hw a.turn.turn b

set_option maxHeartbeats 2500000 in
lemma sure_ok (hs : 0 ≤ s) (h : Fit s m u) (a : Near s q k t r u v)
    (b : sure v t r=true) : Cone s m := by
  rcases Bool.or_eq_true _ _ |>.mp b with b|b
  · exact sureB_ok hs h a b
  exact sureB_ok hs h.f a.f b

end Sun.Geo

namespace Sun.Geo

variable {s m q k t r d : ℤ} {u v w y : V} {f : V → V}

def scale (d : ℤ) (v : V) : V := ⟨d*v.a,d*v.b,d*v.c⟩
def divV (d : ℤ) (v : V) : V := ⟨v.a/d,v.b/d,v.c/d⟩
def Sim (d : ℤ) (f : V → V) : Prop :=
  ∀ x, norm (f x)=d^2*norm x

def Lin (f : V → V) : Prop :=
  ∀ q k u v, delta q k (f u) (f v)=f (delta q k u v)

set_option maxHeartbeats 3000000 in
lemma simT : Sim 3 T := by
  intro x; simp only [norm,T];ring

set_option maxHeartbeats 3000000 in
lemma linT : Lin T := by
  intro q k u v; simp only [T,delta,V.mk.injEq]; constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 3000000 in
lemma simH (l : ℕ) (hl : l ≤ 5) : Sim 5 (H l) := by
  intro x; interval_cases l <;> simp only [norm,H] <;> ring

set_option maxHeartbeats 3000000 in
lemma linH (l : ℕ) (hl : l ≤ 5) : Lin (H l) := by
  intro q k u v
  interval_cases l <;> simp only [H,delta,V.mk.injEq] <;> repeat' constructor
  all_goals ring

set_option maxHeartbeats 3000000 in
lemma conserve (hd : 0<d) (h : Sim d f) (hx : scale d y = f u) : norm y=norm u := by
  apply mul_left_cancel₀ (show d^2≠0 by positivity)
  rw [← h u,← hx]
  simp only [norm,scale];ring

set_option maxHeartbeats 3000000 in
lemma Near.map (a : Near s q k t r u v) (hd : 0<d) (h : Sim d f) (g : Lin f)
    (hx : scale d y = f u) :
    Near s (d*q) k (d*t) (d*r) y (f v) := by
  obtain ⟨hq,hk,ht,hr,he⟩ := a
  refine ⟨by positivity,hk,by linarith only [mul_le_mul_of_nonneg_left ht hd.le],
    by positivity,?_⟩
  have hy : delta (d*q) k y (f v)=f (delta q k u v) := by
    rw [← g,← hx]
    simp only [delta,scale,V.mk.injEq]
    constructor
    · ring
    constructor <;> ring
  rw [hy,h]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg d)]

set_option maxHeartbeats 3000000 in
lemma Related.map (a : Related u w) (g : Lin f) (h : Sim d f) :
    Related (f u) (f w) := by
  obtain ⟨j,a,b,c⟩ := a
  let z := delta 1 j u w
  have hz : z=scale 5 (divV 5 z) := by
    simp only [z,delta,scale,divV,V.mk.injEq,one_mul]
    omega
  have fz : f z = scale 5 (f (divV 5 z)) := by
    let o : V := ⟨0,0,0⟩
    have e : z=delta 5 0 (divV 5 z) o := by
      have hh : scale 5 (divV 5 z) = delta 5 0 (divV 5 z) o := by
        simp only [scale,delta,zero_mul,sub_zero]
      exact hz.trans hh
    exact (congrArg f e).trans (by rw [← g];simp only [delta,scale,zero_mul,sub_zero])
  have eq : delta 1 j (f u) (f w)=scale 5 (f (divV 5 z)) := (g 1 j u w).trans fz
  simp only [delta,scale,V.mk.injEq,one_mul] at eq
  exact ⟨j,by omega,by omega,by omega⟩

set_option maxHeartbeats 3000000 in
lemma Related.five (a : Related u w) (l : ℕ) (hl : l ≤ 5) (b : legal l w=true) :
    legal l u=true := by
  obtain ⟨j,e,g,i⟩ := a.map (linH l hl) (simH l hl)
  simp only [legal,Bool.and_eq_true,beq_iff_eq] at b ⊢
  have aux (x y : ℤ) (h : (x-j*y)%5=0) (hy : y%5=0) : x%5=0 := by
    have he : j*y=5*(j*(y/5)) := by
      rw [← mul_assoc,mul_comm (5:ℤ),mul_assoc,show 5*(y/5)=y by omega]
    omega
  exact ⟨⟨aux _ _ e b.1.1,aux _ _ g b.1.2⟩,aux _ _ i b.2⟩

set_option maxHeartbeats 3000000 in
lemma Related.three (a : Related u w) (hx : scale 3 y=T u) : Related y (T w) := by
  obtain ⟨j,e,g,i⟩ := a.map linT simT
  rw [←hx] at e g i
  simp only [scale] at e g i
  refine ⟨2*j,?_,?_,?_⟩ <;> rw [mul_assoc] <;> omega

set_option maxHeartbeats 3000000 in
lemma five_exact {l : ℕ} (h : legal l u=true) : scale 5 (divV 5 (H l u))=H l u := by
  simp only [legal,Bool.and_eq_true,beq_iff_eq] at h
  generalize H l u=z at *
  cases z
  simp only [scale,divV,V.mk.injEq] at *
  omega

set_option maxHeartbeats 3000000 in
lemma five_fit (a : Fit s m u) (l : ℕ) (hl : l ≤ 5) (hx : scale 5 y=H l u) :
    Fit s m y := by
  have eq := (conserve (by decide : (0:ℤ)<5) (simH l hl) hx).trans a.hn
  rcases a with ⟨_,a,b,c,d,e⟩
  refine ⟨eq,?_,?_,?_,?_,?_⟩ <;>
    interval_cases l <;> simp only [scale,H,V.mk.injEq] at hx <;> omega

end Sun.Geo

namespace Sun.Geo

variable {s k t x d : ℤ} {u v : V} {a : ℕ}

def Band (k t x d : ℤ) : Prop := -k ≤ t*x-k*d ∧ t*x-k*d ≤ k

set_option maxHeartbeats 2500000 in
lemma Band.child (h : Band k t x d) (ht : 0<t) :
    ∃ i : ℤ, (i= -1 ∨ i=1) ∧ Band k (2*t) x (2*d+i) ∧
      (0 ≤ x → 0 ≤ d → 0 ≤ 2*d+i) := by
  unfold Band at *
  by_cases hx : t*x < k*d
  · refine ⟨-1,Or.inl rfl,⟨by linarith,by linarith⟩,?_⟩
    intro hb hc
    have h0 := mul_nonneg ht.le hb
    have hd : d≠0 := by intro hd;rw [hd,mul_zero] at hx;omega
    omega
  exact ⟨1,Or.inr rfl,⟨by linarith,by linarith⟩,by omega⟩

inductive Face (k t : ℤ) (u v : V) : ℕ → Prop
  | x : t*u.a=k*v.a → Band k t u.b v.b → Band k t u.c v.c → Face k t u v 0
  | y : Band k t u.a v.a → t*u.b=k*v.b → Band k t u.c v.c → Face k t u v 1
  | z : Band k t u.a v.a → Band k t u.b v.b → t*u.c=k*v.c → Face k t u v 2

set_option maxHeartbeats 2500000 in
lemma Face.child (h : Face k t u v a) (ht : 0<t) (hu : 0≤u.a) (hv : 0≤v.a) :
    ∃ x y : ℤ, (x= -1 ∨ x=1) ∧ (y= -1 ∨ y=1) ∧
    0≤(split a v x y).a ∧ Face k (2*t) u (split a v x y) a := by
  cases h with
  | x ha hb hc =>
    obtain ⟨i,hi,hb,_⟩ := hb.child ht
    obtain ⟨j,hj,hc,_⟩ := hc.child ht
    exact ⟨i,j,hi,hj,by simp only [split,if_true];omega,
      Face.x (by simp only [split,if_true];linarith) hb hc⟩
  | y ha hb hc =>
    obtain ⟨i,hi,ha,hi'⟩ := ha.child ht
    obtain ⟨j,hj,hc,_⟩ := hc.child ht
    exact ⟨i,j,hi,hj,hi' hu hv,Face.y ha (by change 2*t*u.b=k*(2*v.b);linarith) hc⟩
  | z ha hb hc =>
    obtain ⟨i,hi,ha,hi'⟩ := ha.child ht
    obtain ⟨j,hj,hb,_⟩ := hb.child ht
    exact ⟨i,j,hi,hj,hi' hu hv,Face.z ha hb (by change 2*t*u.c=k*(2*v.c);linarith)⟩

set_option maxHeartbeats 2500000 in
lemma Band.sq (h : Band k t x d) : ((6*t)*x-k*(6*d))^2 ≤ (k*6)^2 := by
  unfold Band at h
  have eq : (6*t)*x-k*(6*d)=6*(t*x-k*d) := by ring
  rw [eq]
  nlinarith [mul_nonneg (show 0 ≤ k-(t*x-k*d) by omega) (show 0 ≤ k+(t*x-k*d) by omega)]

set_option maxHeartbeats 2500000 in
lemma Face.bands (h : Face k t u v a) (hk : 0<k) :
    Band k t u.a v.a ∧ Band k t u.b v.b ∧ Band k t u.c v.c := by
  cases h with
  | x ha hb hc => exact ⟨by unfold Band;omega,hb,hc⟩
  | y ha hb hc => exact ⟨ha,by unfold Band;omega,hc⟩
  | z ha hb hc => exact ⟨ha,hb,by unfold Band;omega⟩

set_option maxHeartbeats 2500000 in
lemma Face.near (h : Face k t u v a) (hk : 0<k) (ht : 0<t) (hs : 6*s ≤ k) :
    Near s (6*t) k t 6 u (scale 6 v) := by
  refine ⟨by omega,hk,by linarith only [mul_le_mul_of_nonneg_left hs ht.le],by decide,?_⟩
  simp only [norm,delta,scale]
  cases h with
  | x ha hb hc =>
    rw [show 6*t*u.a-k*(6*v.a)=0 by linarith only [ha]]
    linarith only [hb.sq,hc.sq]
  | y ha hb hc =>
    rw [show 6*t*u.b-k*(6*v.b)=0 by linarith only [hb]]
    linarith only [ha.sq,hc.sq]
  | z ha hb hc =>
    rw [show 6*t*u.c-k*(6*v.c)=0 by linarith only [hc]]
    linarith only [ha.sq,hb.sq]

end Sun.Geo

/- Transport of congruences and bounds for the finite subdivision. -/

namespace Sun.Geo

variable {s m q k t r : ℤ} {u v w : V}

def Leading (u : V) : Prop :=
  (u.a-2*(u.a+u.b+u.c)/3)%3=0

set_option maxHeartbeats 3000000 in
lemma some_lead (hs : s%3≠0) (h : Fit s m u) :
    Leading u ∨ Leading (U u) ∨ Leading (U (U u)) := by
  obtain ⟨_,a,b,c,_,_⟩ := h
  simp only [Leading,U]
  rw [show u.b+u.c+u.a=u.a+u.b+u.c by ring,show u.c+u.a+u.b=u.a+u.b+u.c by ring]
  generalize 2*(u.a+u.b+u.c)/3=z
  have hs' : s%3=1 ∨ s%3=2 := by omega
  have hz : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases hs' with hs'|hs' <;> rcases hz with hz|hz|hz <;> omega

set_option maxHeartbeats 3000000 in
lemma three_exact (h : Ready s m u) : scale 3 (divV 3 (T u))=T u := by
  have ht := h.hl
  simp only [scale,divV,T,V.mk.injEq]
  omega

set_option maxHeartbeats 3000000 in
lemma three_fit (h : Ready s m u) (hp : (u.a-u.b)%2=0) (a : Leading u) :
    Fit s m (divV 3 (T u)) := by
  have eq := (conserve (by decide : (0:ℤ)<3) simT (three_exact h)).trans h.hn
  obtain ⟨_,i,j,l⟩ := h
  unfold Leading at a
  refine ⟨eq,?_,?_,?_,?_,?_⟩ <;> simp only [divV,T] <;> omega

def Sound (s m : ℤ) (f : V → V → ℤ → ℤ → Bool) : Prop :=
  ∀ {u v w : V} {q k t r : ℤ}, Fit s m u → Near s q k t r u v → Related u w →
    f w v t r=true → Cone s m

set_option maxHeartbeats 3000000 in
lemma row_ok (hs : 0 ≤ s) : Sound s m row := by
  intro u v w q k t r h a g b
  simp only [row,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at b
  rcases b with b|⟨l,hl,h1,h2⟩
  · exact sure_ok hs h a b
  have hl' : l ≤ 5 := by simp at hl;omega
  have hx := five_exact (g.five l hl' h1)
  have hy := five_fit h l hl' hx
  exact sure_ok hs hy (a.map (by decide) (simH l hl') (linH l hl') hx) h2

set_option maxHeartbeats 3000000 in
lemma lead_ok {f : V → V → ℤ → ℤ → Bool} (hf : Sound s m f)
    (h : Ready s m u) (hp : (u.a-u.b)%2=0) (a : Near s q k t r u v) (g : Related u w)
    (l : Leading u) (b : f (T w) (T v) (3*t) (3*r)=true) : Cone s m := by
  have hx := three_exact h
  exact hf (three_fit h hp l) (a.map (by decide) simT linT hx) (g.three hx) b

set_option maxHeartbeats 3000000 in
lemma next_ok {f : V → V → ℤ → ℤ → Bool} (hs : s%3≠0) (hf : Sound s m f) :
    Sound s m (next f) := by
  intro u v w q k t r h a g b
  obtain ⟨hu,hv,hw⟩ := ready h
  simp only [next,Bool.and_eq_true] at b
  rcases some_lead hs h with l|l|l
  · exact lead_ok hf hu h.hp a g l b.1.1
  · exact lead_ok hf hv h.hq a.turn g.turn l b.1.2
  have hp : ((U (U u)).a-(U (U u)).b)%2=0 := by
    have he := h.hp
    have hf := h.hq
    simp only [U]
    omega
  exact lead_ok hf hw hp a.turn.turn g.turn.turn l b.2

set_option maxHeartbeats 3000000 in
lemma row1_ok (hs : 0 ≤ s) (h3 : s%3≠0) : Sound s m row1 := by
  intro u v w q k t r h a g b
  simp only [row1,Bool.or_eq_true] at b
  rcases b with b|b
  · exact row_ok hs h a g b
  exact next_ok h3 (row_ok hs) h a g b

set_option maxHeartbeats 3000000 in
lemma row2_ok (hs : 0 ≤ s) (h3 : s%3≠0) : Sound s m row2 := by
  intro u v w q k t r h a g b
  simp only [row2,Bool.or_eq_true] at b
  rcases b with (b|b)|b
  · exact row_ok hs h a g b
  · exact next_ok h3 (row1_ok hs h3) h a g b
  exact next_ok h3 (row1_ok hs h3) h.f a.f g.f b

end Sun.Geo

namespace Sun.Geo

variable {s m k t : ℤ} {u v w : V} {a : ℕ}

def Aligned (u : V) : Prop :=
  legal 1 u=true ∧ legal 2 u=true ∧ 0<u.a ∧ 0<4*u.a-3*u.b ∧ 0<4*u.a+3*u.c

set_option maxHeartbeats 3000000 in
lemma axis_ok (h : Face k t u v a) (ht : 0<t) (hk : 0<k)
    (g : Related u w) (b : axis w v=true) : Aligned u := by
  simp only [axis,Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨⟨⟨⟨h1,h2⟩,ha⟩,hb⟩,hc⟩ := b
  obtain ⟨i,j,l⟩ := h.bands hk
  unfold Band at i j l
  refine ⟨g.five _ (by decide) h1,g.five _ (by decide) h2,?_,?_,?_⟩
  · apply pos_of_mul_pos_right _ ht.le
    linarith only [i,mul_lt_mul_of_pos_left ha hk]
  · apply pos_of_mul_pos_right _ ht.le
    linarith only [i,j,mul_lt_mul_of_pos_left hb hk]
  apply pos_of_mul_pos_right _ ht.le
  linarith only [i,l,mul_lt_mul_of_pos_left hc hk]

set_option maxHeartbeats 3000000 in
lemma box_ok (hs : 0 ≤ s) (h3 : s%3≠0) (hk : 0<k) (hsk : 6*s ≤ k)
    (hu : Fit s m u) (ha : 0≤u.a) (g : Related u w) (d : ℕ) (ht : 0<t)
    (hv : 0≤v.a) (p : Face k t u v a) (h : box w a d v t=true) :
    Cone s m ∨ Aligned u := by
  induction d generalizing v t with
  | zero => change false=true at h;contradiction
  | succ d ih =>
    change (decide (v.a<0) || axis w v || row2 w (scale 6 v) t 6 ||
      (box w a d (split a v (-1) (-1)) (2*t) && box w a d (split a v (-1) 1) (2*t) &&
      box w a d (split a v 1 (-1)) (2*t) && box w a d (split a v 1 1) (2*t)))=true at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ((h|h)|h)|⟨⟨⟨h1,h2⟩,h3'⟩,h4⟩
    · omega
    · exact Or.inr (axis_ok p ht hk g h)
    · exact Or.inl (row2_ok hs h3 hu (p.near hk ht hsk) g h)
    obtain ⟨x,y,hx,hy,hv',p'⟩ := p.child ht ha hv
    apply ih (by omega : 0<2*t) hv' p'
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> assumption

set_option maxHeartbeats 3000000 in
lemma find_chart (hu : Fit s m u) (h5 : m%5=1 ∨ m%5=4) :
    ∃ w, Related u w ∧ chart w=true := by
  let i := fun x : ℤ ↦ (⟨(x%5).toNat,by omega⟩ : Fin 5)
  have e (x : ℤ) : ((i x).val:ℤ)=x%5 := by dsimp [i];omega
  have ee (x : ℤ) : (x%5) ≡ x [ZMOD 5] := by show (x%5)%5=x%5;omega
  have h : ((u.a%5)^2+(u.b%5)^2+(u.c%5)^2)%5=m%5 := by
    rw [← hu.hn]
    exact (((ee u.a).pow 2).add ((ee u.b).pow 2)).add ((ee u.c).pow 2)
  have ht := cover (i u.a) (i u.b) (i u.c)
  simp only [e,h] at ht
  obtain ⟨w,hw,g⟩ := List.any_eq_true.mp (ht h5)
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp g
  simp only [cop,Bool.and_eq_true,beq_iff_eq] at hj
  exact ⟨w,⟨j,by omega,by omega,by omega⟩,List.all_eq_true.mp all_charts w hw⟩

set_option maxHeartbeats 3000000 in
lemma extreme (hs : 0<s) (h3 : s%3≠0) (h5 : m%5=1 ∨ m%5=4)
    (hm : 108*s^2 ≤ m) (hu : Fit s m u) (ha : 0≤u.a) (hn : ¬Cone s m) :
    Aligned u := by
  obtain ⟨w,g,h⟩ := find_chart hu h5
  simp only [chart,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3'⟩,h4⟩,h5'⟩ := h
  let K := max u.a (max u.b (max (-u.b) (max u.c (-u.c))))
  have hb : -K ≤ u.b ∧ u.b ≤ K := by unfold K;omega
  have hc : -K ≤ u.c ∧ u.c ≤ K := by unfold K;omega
  have hA : -K ≤ u.a ∧ u.a ≤ K := by unfold K;omega
  have hk : 6*s ≤ K := by
    have aux (x : ℤ) (h : -K ≤ x ∧ x ≤ K) : x^2 ≤ K^2 :=
      by nlinarith [mul_nonneg (show 0 ≤ K+x by omega) (show 0 ≤ K-x by omega)]
    have he := hu.hn
    unfold norm at he
    by_contra! hl
    have h0 : 0≤K := by omega
    nlinarith [aux _ hA,aux _ hb,aux _ hc]
  have hK : 0<K := by omega
  have ka : Band K 1 u.a 0 := by simp [Band,hA]
  have kb : Band K 1 u.b 0 := by simp [Band,hb]
  have kc : Band K 1 u.c 0 := by simp [Band,hc]
  have useBox {v : V} {a : ℕ} (h : box w a 6 v 1=true) (h0 : 0≤v.a)
      (he : Face K 1 u v a) : Aligned u :=
    (box_ok hs.le h3 hK hk hu ha g 6 (by decide) h0 he h).resolve_left hn
  have eq : K=u.a ∨ K=u.b ∨ K= -u.b ∨ K=u.c ∨ K= -u.c := by unfold K;omega
  rcases eq with e|e|e|e|e
  · exact useBox h1 (by decide) (Face.x (by simpa using e.symm) kb kc)
  · exact useBox h2 (by decide) (Face.y ka (by simpa using e.symm) kc)
  · exact useBox h3' (by decide) (Face.y ka (by simp;omega) kc)
  · exact useBox h4 (by decide) (Face.z ka kb (by simpa using e.symm))
  exact useBox h5' (by decide) (Face.z ka kb (by simp;omega))

end Sun.Geo

namespace Sun.Geo

variable {s m : ℤ} {u : V}

def Trapped (s m : ℤ) : Prop :=
  ∀ u : V, Fit s m u → 0≤u.a → Aligned u

set_option maxHeartbeats 2000000 in
lemma trapped_dvd (h : Trapped s m) (j : ℕ) :
    ∀ u : V, Fit s m u → 0≤u.a →
    (5:ℤ)^j ∣ u.a+3*u.b ∧ (5:ℤ)^j ∣ u.a-3*u.c := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro u hu ha
    obtain ⟨h1,h2,_,hx,hy⟩ := h u hu ha
    have t1 := five_exact h1
    have t2 := five_exact h2
    let u1 := divV 5 (H 1 u)
    let u2 := divV 5 (H 2 u)
    have f1 : Fit s m u1 := five_fit hu 1 (by decide) t1
    have f2 : Fit s m u2 := five_fit hu 2 (by decide) t2
    change scale 5 u1=H 1 u at t1
    change scale 5 u2=H 2 u at t2
    simp only [scale,H,V.mk.injEq] at t1 t2
    have e1 := ih (F u1) f1.f (by simp only [F];omega)
    have e2 := ih (F u2) f2.f (by simp only [F];omega)
    have e0 := ih u hu ha
    simp only [F] at e1 e2
    rw [pow_succ']
    constructor
    · rw [show u.a+3*u.b=5*((u.a-3*u.c)-(-u1.a-3*u1.c)) by omega]
      exact mul_dvd_mul_left _ (dvd_sub e0.2 e1.2)
    rw [show u.a-3*u.c=5*((u.a+3*u.b)-(-u2.a+3*u2.b)) by omega]
    exact mul_dvd_mul_left _ (dvd_sub e0.1 e2.1)

set_option maxHeartbeats 2000000 in
lemma power_zero (x : ℤ) (h : ∀ j : ℕ, (5:ℤ)^j ∣ x) : x=0 := by
  by_contra hn
  have hp : ∀ j : ℕ, j<5^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ];omega
  have hd := Int.natAbs_dvd_natAbs.mpr (h x.natAbs)
  rw [Int.natAbs_pow] at hd
  have he : 5^x.natAbs ≤ x.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  exact (hp _).not_ge he

set_option maxHeartbeats 2000000 in
lemma trapped_line (h : Trapped s m) (hu : Fit s m u) (ha : 0≤u.a) :
    u.a+3*u.b=0 ∧ u.a-3*u.c=0 := by
  exact ⟨power_zero _ (fun j ↦ (trapped_dvd h j u hu ha).1),
    power_zero _ (fun j ↦ (trapped_dvd h j u hu ha).2)⟩

end Sun.Geo

namespace Sun.Geo

variable {s m d x y z : ℤ} {u : V}

set_option maxHeartbeats 2500000 in
lemma sq3 (x : ℤ) : (x%3=0 ∧ x^2%3=0) ∨ (x%3≠0 ∧ x^2%3=1) := by
  have h : x ≡ x%3 [ZMOD 3] := by show x%3=(x%3)%3;omega
  have e : x^2%3=(x%3)^2%3 := h.pow 2
  have r : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases r with r|r|r <;> rw [r] at e <;> norm_num at e <;> omega

set_option maxHeartbeats 2500000 in
lemma sq8 (x : ℤ) : (x%2=1 ∧ x^2%8=1) ∨ (x%2=0 ∧ (x^2%8=0 ∨ x^2%8=4)) := by
  have h : x ≡ x%8 [ZMOD 8] := by show x%8=(x%8)%8;omega
  have e : x^2%8=(x%8)^2%8 := h.pow 2
  have r : 0 ≤ x%8 := by omega
  have r' : x%8 < 8 := by omega
  have hr : x%8=0 ∨ x%8=1 ∨ x%8=2 ∨ x%8=3 ∨ x%8=4 ∨ x%8=5 ∨ x%8=6 ∨ x%8=7 := by omega
  rcases hr with a|a|a|a|a|a|a|a <;> rw [a] at e <;> norm_num at e <;> omega

set_option maxHeartbeats 2500000 in
lemma same (he : norm u=m) (hm : m%8=3 ∨ m%4=0) :
    (u.a-u.b)%2=0 ∧ (u.b-u.c)%2=0 := by
  unfold norm at he
  have f := sq8 u.a
  have g := sq8 u.b
  have h := sq8 u.c
  omega

structure Oriented (s m d : ℤ) (u : V) : Prop where
  hp : primitive u.a u.b u.c
  hn : norm (scale d u)=m
  ha : 0 ≤ d*u.a
  h0 : (d*u.a)%3=0
  h1 : (d*u.b+s)%3=0
  h2 : (d*u.c-s)%3=0

set_option maxHeartbeats 2500000 in
lemma either_sign (hx : x%3≠0) (hs : s%3≠0) :
    (x-s)%3=0 ∨ (-x-s)%3=0 := by
  have x0 : x%3=1 ∨ x%3=2 := by omega
  have s0 : s%3=1 ∨ s%3=2 := by omega
  rcases x0 with h|h <;> rcases s0 with g|g <;> omega

set_option maxHeartbeats 2500000 in
lemma orderSigns (hs : s%3≠0) (hp : primitive x y z)
    (he : (d*x)^2+(d*y)^2+(d*z)^2=m)
    (hx : (d*x)%3=0) (hy : (d*y)%3≠0) (hz : (d*z)%3≠0) :
    ∃ v, Oriented s m d v := by
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℤ, (a=x ∨ a= -x) ∧ 0 ≤ d*a := by
    rcases le_total 0 (d*x) with h|h
    · exact ⟨x,Or.inl rfl,h⟩
    exact ⟨-x,Or.inr rfl,by rw [mul_neg];omega⟩
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℤ, (b=y ∨ b= -y) ∧ (d*b+s)%3=0 := by
    rcases either_sign hy hs with h|h
    · exact ⟨-y,Or.inr rfl,by rw [mul_neg];omega⟩
    exact ⟨y,Or.inl rfl,by omega⟩
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℤ, (c=z ∨ c= -z) ∧ (d*c-s)%3=0 := by
    rcases either_sign hz hs with h|h
    · exact ⟨z,Or.inl rfl,h⟩
    exact ⟨-z,Or.inr rfl,by rwa [mul_neg]⟩
  refine ⟨⟨a,b,c⟩,?_,?_,ha',?_,hb',hc'⟩
  · intro p h hpx hpy hpz
    apply hp p h
    · rcases ha with rfl|rfl <;> simpa using hpx
    · rcases hb with rfl|rfl <;> simpa using hpy
    rcases hc with rfl|rfl <;> simpa using hpz
  · rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
      simpa only [norm,scale,mul_neg,neg_sq] using he
  rcases ha with rfl|rfl <;> simp only [mul_neg] <;> omega

set_option maxHeartbeats 2500000 in
lemma orient (hs : s%3≠0) (hm : m%3=2) (hp : primitive x y z)
    (he : (d*x)^2+(d*y)^2+(d*z)^2=m) : ∃ v, Oriented s m d v := by
  have f := sq3 (d*x)
  have g := sq3 (d*y)
  have h := sq3 (d*z)
  by_cases hx : (d*x)%3=0
  · exact orderSigns hs hp he hx (by omega) (by omega)
  by_cases hy : (d*y)%3=0
  · exact orderSigns hs (fun p h ha hb hc ↦ hp p h hb ha hc)
      (by linarith only [he]) hy hx (by omega)
  exact orderSigns hs (fun p h ha hb hc ↦ hp p h hc hb ha)
    (by linarith only [he]) (by omega) hy hx

end Sun.Geo

/- Conclusion for the even case. -/

namespace Sun.Geo

set_option maxHeartbeats 1500000 in
lemma small_axis {a b c : ℤ} (h : primitive a b c) (hx : a+3*b=0) (hy : a-3*c=0) :
    c^2=1 := by
  have h1 : c.natAbs=1 := by
    by_contra hn
    obtain ⟨p,hp,hpc⟩ := Nat.exists_prime_and_dvd hn
    have hd : (p:ℤ) ∣ c := by
      apply Int.natAbs_dvd_natAbs.mp
      simpa using hpc
    exact h p hp (by rw [show a=3*c by omega];exact dvd_mul_of_dvd_right hd _)
      (by rw [show b= -c by omega];exact dvd_neg.mpr hd) hd
  have hh : c=1 ∨ c= -1 := by omega
  rcases hh with h|h <;> rw [h] <;> norm_num

set_option maxHeartbeats 1500000 in
lemma even_grid : EvenGrid := by
  intro s m hs h3 hl hm hM h5 h
  have hp : m%8=3 ∨ m%4=0 := by tauto
  obtain ⟨d,hd,u,hu⟩ : ∃ d : ℤ, (d=1 ∨ d=2) ∧ ∃ u, Oriented s m d u := by
    rcases h with ⟨h,x,y,z,he,hp⟩|⟨h,x,y,z,he,hp⟩
    · exact ⟨1,Or.inl rfl,orient h3 hM hp (by simpa using he)⟩
    exact ⟨2,Or.inr rfl,orient h3 hM hp
      (by have eq : 4*(m/4)=m := (by omega);linarith only [eq,he])⟩
  obtain ⟨hp1,hp2⟩ := same hu.hn hp
  have hf : Fit s m (scale d u) := ⟨hu.hn,hu.h0,hu.h1,hu.h2,hp1,hp2⟩
  by_contra hn
  have ht : Trapped s m := fun v hv ha ↦ extreme hs h3 h5 hm hv ha hn
  obtain ⟨h1,h2⟩ := trapped_line ht hf hu.ha
  simp only [scale] at h1 h2
  have ha : u.a+3*u.b=0 := by rcases hd with rfl|rfl <;> omega
  have hb : u.a-3*u.c=0 := by rcases hd with rfl|rfl <;> omega
  have hc := small_axis hu.hp ha hb
  have he := hu.hn
  simp only [norm,scale, show u.a=3*u.c by omega,show u.b= -u.c by omega] at he
  rcases hd with rfl|rfl <;> nlinarith only [he,hc,hl]

end Sun.Geo

namespace Sun.OG
open Sun.Geo

def radix : ℤ := 4294967296
def mid : ℤ := 2147483648

def enc (f : V → ℤ) (xs : List V) : ℤ :=
  xs.foldr (fun x t ↦ f x + radix*t) 0

def InRange (f : V → ℤ) (xs : List V) : Prop :=
  ∀ x ∈ xs, 0 ≤ f x ∧ f x < radix

def At (p : ℕ) (i : ℕ) := p.testBit (32*i+31)

variable {xs : List V} {f g : V → ℤ} {p i : ℕ} {x : V}

set_option maxHeartbeats 1600000 in
lemma enc_nil : enc f [] = 0 := rfl
set_option maxHeartbeats 1600000 in
lemma enc_cons : enc f (x::xs) = f x + radix*enc f xs := rfl

set_option maxHeartbeats 1600000 in
lemma enc_linear (a b : ℤ) (u v : V → ℤ) (xs : List V) :
    enc (fun y ↦ a*u y+b*v y) xs=a*enc u xs+b*enc v xs := by
  induction xs with
  | nil => simp only [enc_nil];ring
  | cons y ys ih => simp only [enc_cons,ih];ring

set_option maxHeartbeats 1600000 in
lemma enc_nn (h : InRange f xs) : 0≤enc f xs := by
  induction xs with
  | nil => exact le_refl _
  | cons y ys ih =>
    rw [enc_cons]
    exact add_nonneg (h y (by simp)).1
      (mul_nonneg (by decide) (ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))))

set_option maxHeartbeats 1600000 in
lemma enc_drop (h : InRange f xs) (j : ℕ) :
    enc f xs / (2:ℤ)^(32*j) = enc f (xs.drop j) := by
  induction j generalizing xs with
  | zero => simp
  | succ j ih =>
    cases xs with
    | nil => simp [enc_nil]
    | cons y ys =>
      have hy := h y (by simp)
      have h1 : enc f (y::ys)/radix = enc f ys := by
        rw [enc_cons]
        unfold radix at *
        omega
      rw [show 32*(j+1)=32+32*j by omega,pow_add,←Int.ediv_ediv_of_nonneg (by norm_num : (0:ℤ) ≤ 2^32)]
      rw [show (2:ℤ)^32=radix by decide,h1,List.drop_succ_cons]
      exact ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))

set_option maxHeartbeats 1600000 in
lemma enc_decompose (xs : List V) (j : ℕ) :
    enc f xs = enc f (xs.take j) + (2:ℤ)^(32*j)*enc f (xs.drop j) := by
  induction j generalizing xs with
  | zero => simp [enc_nil]
  | succ j ih =>
    cases xs with
    | nil => simp [enc_nil]
    | cons y ys =>
      rw [List.take_succ_cons,List.drop_succ_cons,enc_cons,enc_cons,
        show 32*(j+1)=32+32*j by omega,pow_add,show (2:ℤ)^32=radix by decide]
      rw [ih ys]
      ring

set_option maxHeartbeats 1600000 in
lemma enc_take (h : InRange f xs) (j : ℕ) :
    enc f xs % (2:ℤ)^(32*j) = enc f (xs.take j) := by
  have h1 := Int.emod_add_mul_ediv (enc f xs) ((2:ℤ)^(32*j))
  rw [enc_drop h j] at h1
  have h2 := enc_decompose (f:=f) xs j
  omega

set_option maxHeartbeats 1600000 in
lemma mask_eq (n : ℕ) : mask n = 2^n-1 := by
  change ((1:ℕ) <<< n)-1=_
  rw [Nat.shiftLeft_eq,one_mul]

set_option maxHeartbeats 1600000 in
lemma enc_trim (hp : (p:ℤ)=enc f xs) (h : InRange f xs) (a b : ℕ) :
    ((Nat.land (Nat.shiftRight p (32*a)) (mask (32*b)):ℕ):ℤ) =
    enc f ((xs.drop a).take b) := by
  change (((p >>> (32*a)) &&& (mask (32*b)) : ℕ) : ℤ)=_
  rw [mask_eq,Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  push_cast
  rw [hp,enc_drop h a]
  exact enc_take (fun z hz ↦ h z (List.mem_of_mem_drop hz)) b

set_option maxHeartbeats 1600000 in
lemma enc_high (hp : (p:ℤ)=enc f xs) (h : InRange f xs) (hx : xs[i]?=some x) :
    At p i = true ↔ mid ≤ f x := by
  obtain ⟨ys,hy⟩ : ∃ ys, xs.drop i=x::ys := by
    have he : (xs.drop i).head?=some x := by simpa using hx
    cases e : xs.drop i with
    | nil => simp [e] at he
    | cons z zs => simp [e] at he;subst z;exact ⟨zs,rfl⟩
  have h0 := h x (List.mem_of_getElem? hx)
  rw [At,←Nat.testBit_shiftRight,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  rw [Nat.shiftRight_eq_div_pow]
  zify
  rw [hp,enc_drop h i,hy,enc_cons]
  norm_num [mid,radix] at h0 ⊢
  omega

end Sun.OG

namespace Sun.OG
open Sun.Geo

def unit (xs : List V) : ℤ := enc (fun _ ↦ 1) xs
def agg (xs : List V) : V := ⟨enc V.a xs,enc V.b xs,enc V.c xs⟩

def Small (g : ℤ) (xs : List V) : Prop :=
  ∀ x ∈ xs, norm x ≤ (1536*g)^2

structure Atlas (p : P) (g : ℤ) (xs : List V) : Prop where
  pos : 0<g
  small : Small g xs
  x : (p.x:ℤ)=1536*g*unit xs + (agg xs).a
  y : (p.y:ℤ)=1536*g*unit xs + (agg xs).b
  z : (p.z:ℤ)=1536*g*unit xs + (agg xs).c
  q : (p.q:ℤ)=1536*g*unit xs
  r : (p.r:ℤ)=12*g*unit xs
  s : (p.s:ℤ)=64*g*unit xs
  u : (p.u:ℤ)=mid*unit xs

variable {f : V → V} {d g : ℤ} {xs : List V} {p : P}

set_option maxHeartbeats 2000000 in
lemma unit_nil : unit []=0 := rfl
set_option maxHeartbeats 2000000 in
lemma unit_cons (x : V) (xs : List V) : unit (x::xs)=1+radix*unit xs := rfl

set_option maxHeartbeats 2000000 in
lemma unit_map (f : V → V) (xs : List V) : unit (xs.map f)=unit xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,unit_cons,unit_cons,ih]

set_option maxHeartbeats 2000000 in
lemma unit_nn (xs : List V) : 0 ≤ unit xs :=
  enc_nn (fun _ _ ↦ by decide)

set_option maxHeartbeats 2000000 in
lemma agg_cons (x : V) (xs : List V) :
    agg (x::xs)=delta 1 (-radix) x (agg xs) := by
  simp only [agg,delta,enc_cons,V.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

set_option maxHeartbeats 2000000 in
lemma agg_map (f : V → V) (hf : Lin f) (xs : List V) :
    agg (xs.map f)=f (agg xs) := by
  induction xs with
  | nil =>
    have he := hf 0 0 ⟨0,0,0⟩ ⟨0,0,0⟩
    simpa only [List.map_nil,agg,enc_nil,delta,zero_mul,sub_zero] using he
  | cons x xs ih => rw [List.map_cons,agg_cons,agg_cons,ih,hf]

set_option maxHeartbeats 2000000 in
lemma Small.map (h : Small g xs) (H : Sim d f) : Small (d*g) (xs.map f) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  rw [H]
  linarith only [mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg d)]

set_option maxHeartbeats 2000000 in
lemma norm_small (x : V) (h : norm x ≤ (1536*g)^2) (hg : 0<g) :
    (-1536*g ≤ x.a ∧ x.a ≤ 1536*g) ∧
    (-1536*g ≤ x.b ∧ x.b ≤ 1536*g) ∧
    (-1536*g ≤ x.c ∧ x.c ≤ 1536*g) := by
  unfold Geo.norm at h
  have bound (z : ℤ) (hz : z^2≤(1536*g)^2) :
      -1536*g≤z ∧ z≤1536*g := by constructor <;> by_contra! hb <;> nlinarith
  exact ⟨bound _ (by nlinarith [sq_nonneg x.b,sq_nonneg x.c]),
         bound _ (by nlinarith [sq_nonneg x.a,sq_nonneg x.c]),
         bound _ (by nlinarith [sq_nonneg x.a,sq_nonneg x.b])⟩

set_option maxHeartbeats 2000000 in
lemma agg_nn (xs : List V) (h : Small g xs) (hg : 0<g) :
    0 ≤ 1536*g*unit xs + (agg xs).a ∧
    0 ≤ 1536*g*unit xs + (agg xs).b ∧
    0 ≤ 1536*g*unit xs + (agg xs).c := by
  induction xs with
  | nil => simp [agg,enc_nil,unit_nil]
  | cons x xs ih =>
    obtain ⟨i,j,k⟩ := ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))
    obtain ⟨⟨a,_⟩,⟨b,_⟩,⟨c,_⟩⟩ := norm_small x (h x (by simp)) hg
    rw [agg_cons,unit_cons]
    simp only [delta,radix]
    exact ⟨by linarith only [i,a],by linarith only [j,b],by linarith only [k,c]⟩

set_option maxHeartbeats 2000000 in
lemma trim_sub {x y : ℕ} {z : ℤ} (h : 0≤z) (he : (x:ℤ)-y=z) :
    ((x-y:ℕ):ℤ)=z := by omega

set_option maxHeartbeats 2000000 in
lemma linF : Lin F := by
  intro q k u v
  simp only [F,delta,V.mk.injEq]
  exact ⟨by ring,trivial,trivial⟩

set_option maxHeartbeats 2000000 in
lemma linU : Lin U := fun _ _ _ _ ↦ rfl

set_option maxHeartbeats 2000000 in
lemma Atlas.turn (h : Atlas p g xs) : Atlas (turn p) g (xs.map U) := by
  refine ⟨h.pos,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [normU]
    exact h.small x hx
  all_goals simp only [Sun.OG.turn,unit_map,agg_map U linU,U,h.x,h.y,h.z,h.q,h.r,h.s,h.u]

set_option maxHeartbeats 2000000 in
lemma Atlas.flip (h : Atlas p g xs) : Atlas (flip p) g (xs.map F) := by
  have hy : Small g (xs.map F) := by
    intro y hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    simpa only [Geo.norm,F,neg_sq] using h.small x hx
  refine ⟨h.pos,hy,trim_sub (agg_nn _ hy h.pos).1 ?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Sun.OG.flip,unit_map,agg_map F linF,F,h.x,h.y,h.z,h.q,h.r,h.s,h.u,
    Nat.cast_mul,Nat.cast_ofNat]
  ring

set_option maxHeartbeats 2000000 in
lemma Atlas.refl (h : Atlas p g xs) : Atlas (refl p) (3*g) (xs.map T) := by
  have hy := h.small.map simT
  have hg : 0<3*g := by have := h.pos;omega
  obtain ⟨u,v,w⟩ := agg_nn _ hy hg
  refine ⟨hg,hy,trim_sub u ?_,trim_sub v ?_,trim_sub w ?_,?_,?_,?_,?_⟩
  all_goals simp only [Sun.OG.refl,unit_map,agg_map T linT,T,h.x,h.y,h.z,h.q,h.r,h.s,h.u,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring

end Sun.OG

namespace Sun.OG
open Sun.Geo
variable {g : ℤ} {xs : List V} {p : P}

set_option maxHeartbeats 4000000 in
lemma Atlas.five (h : Atlas p g xs) (l : ℕ) (hl : l≤5) :
    Atlas (mapH p l) (5*g) (xs.map (H l)) := by
  have hy := h.small.map (simH l hl)
  have hg : 0<5*g := by have := h.pos;omega
  obtain ⟨u,v,w⟩ := agg_nn _ hy hg
  have h1 := agg_map _ (linH l hl) xs
  interval_cases l
  · refine ⟨hg,hy,trim_sub u ?_,trim_sub v ?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [mapH,unit_map,h1,H,h.x,h.y,h.z,h.q,h.r,h.s,h.u,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat] <;> ring
  · refine ⟨hg,hy,trim_sub u ?_,trim_sub v ?_,?_,?_,?_,?_,?_⟩ <;>
      simp only [mapH,unit_map,h1,H,h.x,h.y,h.z,h.q,h.r,h.s,h.u,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat] <;> ring
  · refine ⟨hg,hy,trim_sub u ?_,?_,trim_sub w ?_,?_,?_,?_,?_⟩ <;>
      simp only [mapH,unit_map,h1,H,h.x,h.y,h.z,h.q,h.r,h.s,h.u,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat] <;> ring
  · refine ⟨hg,hy,trim_sub u ?_,?_,trim_sub w ?_,?_,?_,?_,?_⟩ <;>
      simp only [mapH,unit_map,h1,H,h.x,h.y,h.z,h.q,h.r,h.s,h.u,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat] <;> ring
  · refine ⟨hg,hy,?_,trim_sub v ?_,trim_sub w ?_,?_,?_,?_,?_⟩ <;>
      simp only [mapH,unit_map,h1,H,h.x,h.y,h.z,h.q,h.r,h.s,h.u,Nat.cast_add,
      Nat.cast_mul,Nat.cast_ofNat] <;> ring
  refine ⟨hg,hy,?_,trim_sub v ?_,trim_sub w ?_,?_,?_,?_,?_⟩ <;>
    simp only [mapH,unit_map,h1,H,h.x,h.y,h.z,h.q,h.r,h.s,h.u,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat] <;> ring

set_option maxHeartbeats 4000000 in
lemma enc_const (a : ℤ) (xs : List V) : enc (fun _ ↦ a) xs = a*unit xs := by
  induction xs with
  | nil => simp [unit_nil,enc_nil]
  | cons x xs h => rw [enc_cons,unit_cons,h];ring

set_option maxHeartbeats 4000000 in
lemma enc_add (f g : V → ℤ) (xs : List V) :
    enc (fun x ↦ f x + g x) xs=enc f xs+enc g xs := by
  simpa using enc_linear 1 1 f g xs

set_option maxHeartbeats 4000000 in
lemma enc_sub (f g : V → ℤ) (xs : List V) :
    enc (fun x ↦ f x - g x) xs=enc f xs-enc g xs := by
  simpa [sub_eq_add_neg] using enc_linear 1 (-1) f g xs

set_option maxHeartbeats 4000000 in
lemma enc_scale (a : ℤ) (f : V → ℤ) (xs : List V) :
    enc (fun x ↦ a*f x) xs=a*enc f xs := by
  simpa using enc_linear a 0 f f xs

set_option maxHeartbeats 4000000 in
lemma Atlas.slice (h : Atlas p g xs) (hg : g≤91125) (a b : ℕ) :
    Atlas (trim p (32*a) (mask (32*b))) g ((xs.drop a).take b) := by
  have hx (x : V) (hx : x∈xs) := norm_small x (h.small x hx) h.pos
  have h0 := h.pos
  refine ⟨h.pos,fun x hx ↦ h.small _ (List.mem_of_mem_drop (List.mem_of_mem_take hx)),?_,?_,?_,?_,?_,?_,?_⟩
  · have e : (p.x:ℤ)=enc (fun x ↦ 1536*g+x.a) xs := by rw [enc_add,enc_const];exact h.x
    have f := enc_trim e (by intro x h;have := hx x h;dsimp only [radix];omega) a b
    rw [enc_add,enc_const] at f
    exact f
  · have e : (p.y:ℤ)=enc (fun x ↦ 1536*g+x.b) xs := by rw [enc_add,enc_const];exact h.y
    have f := enc_trim e (by intro x h;have := hx x h;dsimp only [radix];omega) a b
    rw [enc_add,enc_const] at f
    exact f
  · have e : (p.z:ℤ)=enc (fun x ↦ 1536*g+x.c) xs := by rw [enc_add,enc_const];exact h.z
    have f := enc_trim e (by intro x h;have := hx x h;dsimp only [radix];omega) a b
    rw [enc_add,enc_const] at f
    exact f
  · rw [← enc_const]
    exact enc_trim (by rw [enc_const];exact h.q) (by intro x h;dsimp only [radix];omega) a b
  · rw [← enc_const]
    exact enc_trim (by rw [enc_const];exact h.r) (by intro x h;dsimp only [radix];omega) a b
  · rw [← enc_const]
    exact enc_trim (by rw [enc_const];exact h.s) (by intro x h;dsimp only [radix];omega) a b
  rw [← enc_const]
  exact enc_trim (by rw [enc_const];exact h.u) (by intro x h;dsimp only [radix,mid];omega) a b

end Sun.OG

namespace Sun.OG
open Sun.Geo
set_option maxHeartbeats 2500000 in
lemma gridField_all (i : ℕ) (hi : i < 24576) : gridField i=true := by
  have hd (j : ℕ) (hj : j < 32) : piece j=true := by
    interval_cases j
    · exact piece0
    · exact piece1
    · exact piece2
    · exact piece3
    · exact piece4
    · exact piece5
    · exact piece6
    · exact piece7
    · exact piece8
    · exact piece9
    · exact piece10
    · exact piece11
    · exact piece12
    · exact piece13
    · exact piece14
    · exact piece15
    · exact piece16
    · exact piece17
    · exact piece18
    · exact piece19
    · exact piece20
    · exact piece21
    · exact piece22
    · exact piece23
    · exact piece24
    · exact piece25
    · exact piece26
    · exact piece27
    · exact piece28
    · exact piece29
    · exact piece30
    · exact piece31
  let j := i/768
  have he := hd j (by unfold j;omega)
  let run := fun n ↦ Nat.rec (motive := fun _ ↦ Bool) true
    (fun i t ↦ t && gridField (j*768+i)) n
  have hh (n r : ℕ) (hr : r<n) (ha : run n=true) : gridField (j*768+r)=true := by
    induction n with
    | zero => omega
    | succ n ih =>
      change (run n && gridField (j*768+n))=true at ha
      rw [Bool.and_eq_true] at ha
      by_cases h : r=n
      · rw [h];exact ha.2
      exact ih (by omega) ha.1
  have a := hh 768 (i%768) (by omega) he
  rwa [show j*768+i%768=i by unfold j;omega] at a

set_option maxHeartbeats 2500000 in
lemma field_eq (p i : ℕ) : field p i = (p >>> (32*i)) % 4294967296 := by
  change (p >>> (32*i)) &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

set_option maxHeartbeats 2500000 in
lemma from_fields (xs : List V) (p : ℕ) (f : V → ℤ)
    (hp : p >>> (32*xs.length)=0)
    (he : ∀ i x, xs[i]?=some x → (field p i:ℤ)=f x) :
    (p:ℤ)=enc f xs := by
  induction xs generalizing p with
  | nil => simpa [enc_nil] using congrArg (fun q : ℕ ↦ (q:ℤ)) hp
  | cons x xs ih =>
    have h0 := he 0 x rfl
    rw [field_eq,Nat.mul_zero,Nat.shiftRight_zero] at h0
    have sh (i : ℕ) : (p >>> 32) >>> (32*i)=p >>> (32*(i+1)) := by
      rw [← Nat.shiftRight_add,show 32+32*i=32*(i+1) by omega]
    have h1 : ((p >>> 32 : ℕ):ℤ)=enc f xs := by
      apply ih _ (by rw [sh];simpa using hp)
      intro j y hy
      rw [field_eq,sh,←field_eq]
      exact he (j+1) y hy
    rw [enc_cons,←h0,←h1,Nat.shiftRight_eq_div_pow]
    norm_num [radix]
    omega

def point (i : ℕ) : V := ⟨(gx i:ℤ)-1536,(gy i:ℤ)-1536,(gz i:ℤ)-1536⟩
def cube := (List.range 24576).map point

set_option maxHeartbeats 2500000 in
lemma cube_len : cube.length=24576 := by simp [cube]
set_option maxHeartbeats 2500000 in
lemma cube_at (i : ℕ) (h : i<24576) : cube[i]?=some (point i) := by
  simp [cube,h]

set_option maxHeartbeats 2500000 in
lemma cube_small : Small 1 cube := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have h (z : ℤ) (a : 768≤z) (b : z≤2304) : (z-1536)^2 ≤ 768^2 := by
    nlinarith [mul_nonneg (show 0≤z-768 by omega) (show 0≤2304-z by omega)]
  have hx := h (gx i) (by unfold gx fixed fast slow;split_ifs <;> omega)
    (by unfold gx fixed fast slow;split_ifs <;> omega)
  have hy := h (gy i) (by unfold gy fixed fast slow;split_ifs <;> omega)
    (by unfold gy fixed fast slow;split_ifs <;> omega)
  have hz := h (gz i) (by unfold gz fixed fast slow;split_ifs <;> omega)
    (by unfold gz fixed fast slow;split_ifs <;> omega)
  simp only [Geo.norm,point]
  linarith

set_option maxHeartbeats 2500000 in
lemma initial : Atlas grid 1 cube := by
  obtain ⟨x,y,z,q,r,s,u⟩ := grid_top
  have build (p : ℕ) (f : V → ℤ) (hp : p >>> (32*24576)=0)
      (h : ∀ i, i<24576 → (field p i:ℤ)=f (point i)) : (p:ℤ)=enc f cube := by
    apply from_fields _ _ _ (by rw [cube_len];exact hp)
    intro i a hi
    have hl : i<24576 := by
      by_contra! hn
      rw [List.getElem?_eq_none (by rw [cube_len];omega)] at hi
      contradiction
    rw [cube_at i hl] at hi
    cases hi
    exact h i hl
  have H (i : ℕ) (hi : i<24576) :=
    (show field grid.x i=gx i ∧ field grid.y i=gy i ∧ field grid.z i=gz i ∧
        field grid.q i=1536 ∧ field grid.r i=12 ∧ field grid.s i=64 ∧
        field grid.u i=2147483648 from by
      have e := gridField_all i hi
      simp only [gridField,Bool.and_eq_true,beq_iff_eq] at e
      tauto)
  refine ⟨by decide,cube_small,?_,?_,?_,?_,?_,?_,?_⟩
  · have e := build _ (fun t ↦ 1536*1+t.a) x (by
      intro i hi;rw [(H i hi).1];simp only [point];omega)
    rw [enc_add,enc_const] at e
    simpa only [agg] using e
  · have e := build _ (fun t ↦ 1536*1+t.b) y (by
      intro i hi;rw [(H i hi).2.1];simp only [point];omega)
    rw [enc_add,enc_const] at e
    simpa only [agg] using e
  · have e := build _ (fun t ↦ 1536*1+t.c) z (by
      intro i hi;rw [(H i hi).2.2.1];simp only [point];omega)
    rw [enc_add,enc_const] at e
    simpa only [agg] using e
  · rw [← enc_const]
    exact build _ _ q (by intro i hi;rw [(H i hi).2.2.2.1];norm_num)
  · rw [← enc_const]
    exact build _ _ r (by intro i hi;rw [(H i hi).2.2.2.2.1];norm_num)
  · rw [← enc_const]
    exact build _ _ s (by intro i hi;rw [(H i hi).2.2.2.2.2.1];norm_num)
  rw [← enc_const]
  exact build _ _ u (by intro i hi;rw [(H i hi).2.2.2.2.2.2];norm_num [mid])

end Sun.OG

namespace Sun.OG

variable {i j a b m : ℕ}

set_option maxHeartbeats 2000000 in
lemma low_small (h : Nat.testBit m j=true) :
    Nat.xor m (Nat.land m (m-1)) < 2^(j+1) := by
  have he : m >>> (j+1)=(m-1) >>> (j+1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at h
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,pow_succ,
      ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
    have hq : (m-1)/2^j  ≤  m/2^j := Nat.div_le_div_right (by omega)
    have hh : m/2^j  ≤  (m-1)/2^j+1 := by
      have hp : 0 < (2:ℕ)^j := by positivity
      have ha := Nat.div_le_div_right (c:=2^j) (show m ≤ m-1+2^j by omega)
      rw [Nat.add_div_right _ hp] at ha
      exact ha
    omega
  have hz : (m ^^^ (m &&& (m-1))) >>> (j+1)=0 := by
    rw [Nat.shiftRight_xor_distrib,Nat.shiftRight_and_distrib,←he]
    simp
  rw [Nat.shiftRight_eq_div_pow] at hz
  exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hz

def bisect (m d : ℕ) :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun l ↦ l)
    (fun j f l ↦
      let t := l + Nat.shiftLeft 16384 j
      if Nat.ble m (mask t) then f l else f t) d

set_option maxHeartbeats 2000000 in
lemma bisect_succ (l d m : ℕ) :
    bisect m (d+1) l =
    if m < 2^(l+16384*2^d) then bisect m d l else bisect m d (l+16384*2^d) := by
  change (if Nat.ble m (mask (l+((16384:ℕ) <<< d))) then bisect m d l
    else bisect m d (l+((16384:ℕ) <<< d)))=_
  rw [Nat.shiftLeft_eq,mask_eq]
  have hp : 0 < (2:ℕ)^(l+16384*2^d) := by positivity
  simp only [Nat.ble_eq]
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma bisect_low (small : m < 2^(j+1)) (l d : ℕ) (hl : l ≤ j) :
    bisect m d l  ≤  j := by
  induction d generalizing l with
  | zero => exact hl
  | succ d ih =>
    rw [bisect_succ]
    split
    · exact ih l hl
    apply ih
    by_contra! hn
    have t := Nat.pow_le_pow_right (by decide : 0<2) (show j+1  ≤  l+16384*2^d by omega)
    omega

set_option maxHeartbeats 2000000 in
lemma bisect_high (big : 2^j ≤ m) (l d : ℕ) (hj : j < l+16384*2^d) :
    j < bisect m d l + 16384 := by
  induction d generalizing l with
  | zero => simpa [bisect] using hj
  | succ d ih =>
    rw [bisect_succ]
    rw [pow_succ] at hj
    split
    · apply ih
      by_contra! hn
      have t := Nat.pow_le_pow_right (by decide : 0<2) hn
      omega
    apply ih
    linarith

set_option maxHeartbeats 2000000 in
lemma bisect_mod (m d l : ℕ) (hl : l%32=0) : bisect m d l % 32=0 := by
  induction d generalizing l with
  | zero => exact hl
  | succ d ih =>
    rw [bisect_succ]
    split <;> apply ih <;> omega

set_option maxHeartbeats 2000000 in
lemma bounds_slot (hi : i < 32768) (h : At m i=true) :
    ∃ a b : ℕ, slot (Nat.xor m (Nat.land m (m-1)))=32*a ∧
      slot m+16384=32*(a+b) ∧ a ≤ i ∧ i<a+b := by
  let x := Nat.xor m (Nat.land m (m-1))
  have el : slot x%32=0 := bisect_mod x 6 0 rfl
  have eh : slot m%32=0 := bisect_mod m 6 0 rfl
  have hl : slot x  ≤  32*i+31 := bisect_low (low_small h) 0 6 (by omega)
  have hm : 2^(32*i+31)  ≤  m := by
    by_contra! hf
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow hf).symm.trans h)
  have hh : 32*i+31< slot m+16384 := bisect_high hm 0 6 (by norm_num;omega)
  exact ⟨slot x/32,(slot m+16384-slot x)/32,by change slot x=_;omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 2000000 in
lemma drop_at (h : At a i=true) (hb : At b i=false) : At (dropM a b) i=true := by
  change (a ^^^ (a &&& b)).testBit (32*i+31)=true
  unfold At at *
  simp [h,hb]

set_option maxHeartbeats 2000000 in
lemma drop_no (h : At a i=true) (hb : At b i=true) : At (dropM a b) i=false := by
  change (a ^^^ (a &&& b)).testBit (32*i+31)=false
  unfold At at *
  simp [h,hb]

set_option maxHeartbeats 2000000 in
lemma untrim_at (ha : a ≤ i) (h : At b (i-a)=true) : At (Nat.shiftLeft b (32*a)) i=true := by
  change (b <<< (32*a)).testBit (32*i+31)=true
  simp only [Nat.testBit_shiftLeft]
  rw [show 32*i+31-32*a=32*(i-a)+31 by omega]
  unfold At at h
  simp [h,show 32*a ≤ 32*i+31 by omega]

set_option maxHeartbeats 2000000 in
lemma trim_at (ha : a ≤ i) (h : At m i=true) : At (Nat.shiftRight m (32*a)) (i-a)=true := by
  change (m >>> (32*a)).testBit (32*(i-a)+31)=true
  rw [Nat.testBit_shiftRight]
  unfold At at h
  convert h using 2
  omega

end Sun.OG

namespace Sun.OG
open Sun.Geo
variable {g s m q k : ℤ} {xs : List V} {p : P} {i j : ℕ} {x u : V}

def Clear (g : ℤ) (x : V) : Prop :=
  88*g ≤ x.b-x.c ∧ (38*g ≤ x.a+2*x.c ∨ 38*g ≤ -x.a-2*x.b)

set_option maxHeartbeats 3000000 in
lemma intdef (h : Atlas p g xs) (hg : g≤91125) (hx : xs[i]?=some x)
    (hb : At (definite p.x p.y p.z p.q p.r p.s p.u) i=true) :
    Clear g x := by
  change ((p.u+p.y-(p.z+p.s+2*p.r)) &&&
    ((p.u+p.x+2*p.z-(3*p.q+38*(p.r/12))) |||
       (p.u+3*p.q-(p.x+2*p.y+38*(p.r/12))))).testBit (32*i+31)=true at hb
  simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at hb
  have hx' (z : V) (hz : z∈xs) := norm_small z (h.small _ hz) h.pos
  have h0 := h.pos
  have hr : ((p.r/12:ℕ):ℤ)=g*unit xs := by
    have hh := h.r
    rw [mul_assoc] at hh
    omega
  constructor
  · have h1 : InRange (fun z ↦ mid+z.b-z.c-88*g) xs := by
      intro z hz
      have := hx' z hz
      dsimp only [mid,radix]
      omega
    have he : ((p.u+p.y-(p.z+p.s+2*p.r) : ℕ):ℤ) =
        enc (fun z ↦ mid+z.b-z.c-88*g) xs := by
      apply trim_sub (enc_nn h1)
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h.u,h.y,h.z,h.s,h.r,
        enc_sub,enc_add,enc_const,agg]
      ring
    have h2 := (enc_high he h1 hx).mp hb.1
    omega
  rcases hb.2 with h2|h2
  · have h1 : InRange (fun z ↦ mid+z.a+2*z.c-38*g) xs := by
      intro z hz
      have := hx' z hz
      dsimp only [mid,radix]
      omega
    have he : ((p.u+p.x+2*p.z-(3*p.q+38*(p.r/12)) : ℕ):ℤ) =
        enc (fun z ↦ mid+z.a+2*z.c-38*g) xs := by
      apply trim_sub (enc_nn h1)
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h.u,h.x,h.z,h.q,hr,
        enc_sub,enc_add,enc_const,enc_scale,agg]
      ring
    have h3 := (enc_high he h1 hx).mp h2
    exact Or.inl (by omega)
  have h1 : InRange (fun z ↦ mid-z.a-2*z.b-38*g) xs := by
    intro z hz
    have := hx' z hz
    dsimp only [mid,radix]
    omega
  have he : ((p.u+3*p.q-(p.x+2*p.y+38*(p.r/12)) : ℕ):ℤ) =
      enc (fun z ↦ mid-z.a-2*z.b-38*g) xs := by
    apply trim_sub (enc_nn h1)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h.u,h.x,h.y,h.q,hr,
      enc_sub,enc_const,enc_scale,agg]
    ring
  have h3 := (enc_high he h1 hx).mp h2
  exact Or.inr (by omega)

set_option maxHeartbeats 3000000 in
lemma bounds_odd (x y z R : ℤ) (hr : 0≤R) (h : x^2+y^2+z^2 ≤ 2*(12*R)^2) :
    -24*R ≤ y-z ∧ -38*R ≤ x+2*z ∧ x+2*y ≤ 38*R := by
  have h1 : (y-z)^2 ≤ (24*R)^2 := by nlinarith [sq_nonneg x,sq_nonneg (y+z)]
  have h2 : (x+2*z)^2 ≤ (38*R)^2 := by
    nlinarith [sq_nonneg (2*x-z),sq_nonneg y,sq_nonneg R]
  have h3 : (x+2*y)^2 ≤ (38*R)^2 := by
    nlinarith [sq_nonneg (2*x-y),sq_nonneg z,sq_nonneg R]
  constructor
  · by_contra! hn;nlinarith
  constructor
  · by_contra! hn;nlinarith
  by_contra! hn;nlinarith

set_option maxHeartbeats 3000000 in
lemma clear_ok (hs : 0 ≤ s) (h : Ready s m u) (a : Near s q k (64*g) (12*g) u x)
    (b : Clear g x) : Cone s m := by
  obtain ⟨bd,bl⟩ := b
  obtain ⟨hq,hk,ht,hr,he⟩ := a
  rw [show k*(12*g)=12*(k*g) by ring] at he
  obtain ⟨d,y,z⟩ := bounds_odd _ _ _ _ (mul_nonneg hk.le (by omega : 0≤g)) he
  simp only [delta] at d y z
  refine ⟨u.a,u.b,u.c,h.hn,h.hs,h.hl,h.hp,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hq
    linarith only [d,ht,mul_le_mul_of_nonneg_left bd hk.le]
  rcases bl with b|b
  · apply le_trans _ (le_abs_self _)
    apply le_of_mul_le_mul_left _ hq
    linarith only [y,mul_nonneg hq.le hs,mul_le_mul_of_nonneg_left b hk.le]
  apply le_trans _ (neg_le_abs _)
  apply le_of_mul_le_mul_left _ hq
  linarith only [z,mul_nonneg hq.le hs,mul_le_mul_of_nonneg_left b hk.le]

def rotate (j : ℕ) (u : V) := if j=0 then u else if j=1 then U u else U (U u)

set_option maxHeartbeats 3000000 in
lemma dots_ok (h : Atlas p g xs) (hg : g≤91125) (hx : xs[i]?=some x)
    (hb : At (dots p j) i=true) :
    Clear g (rotate j x) ∨ Clear g (rotate j (F x)) := by
  have hxU := show (xs.map U)[i]?=some (U x) by simp [hx]
  have hxUU := show ((xs.map U).map U)[i]?=some (U (U x)) by simp [hx]
  have hxF := show (xs.map F)[i]?=some (F x) by simp [hx]
  have hxFU := show ((xs.map F).map U)[i]?=some (U (F x)) by simp [hx]
  have hxFUU := show (((xs.map F).map U).map U)[i]?=some (U (U (F x))) by simp [hx]
  simp only [dots,beq_iff_eq] at hb
  unfold rotate
  split_ifs at hb ⊢
  · unfold At at hb
    rw [Nat.testBit_or,Bool.or_eq_true] at hb
    exact hb.imp (intdef h hg hx) (intdef h.flip hg hxF)
  · unfold At at hb
    rw [Nat.testBit_or,Bool.or_eq_true] at hb
    exact hb.imp (intdef h.turn hg hxU) (intdef h.flip.turn hg hxFU)
  unfold At at hb
  rw [Nat.testBit_or,Bool.or_eq_true] at hb
  exact hb.imp (intdef h.turn.turn hg hxUU) (intdef h.flip.turn.turn hg hxFUU)

end Sun.OG

namespace Sun.OG
open Sun.Geo

def Mark (s g : ℤ) (p : P) (u : V) (i : ℕ) : Prop :=
  ∃ (xs : List V) (x : V) (q k : ℤ), Atlas p g xs ∧ xs[i]?=some x ∧
    Near s q k (64*g) (12*g) u x

set_option maxHeartbeats 3000000 in
lemma choose_bin (n : ℕ) (hn : 0<n) (a k : ℤ) (ha : 0≤a) (hb : a≤(n:ℤ)*k) :
    ∃ j : ℕ, j<n ∧ (j:ℤ)*k≤a ∧ a≤((j:ℤ)+1)*k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : (n:ℤ)*k≤a
    · exact ⟨n,by omega,h,by push_cast at hb;exact hb⟩
    have hn' : 0<n := by by_contra! ht;have e : n=0 := (by omega);subst n;simp at h;omega
    obtain ⟨j,hj,hl,hu⟩ := ih hn' (by omega)
    exact ⟨j,by omega,hl,hu⟩

set_option maxHeartbeats 3000000 in
lemma rounding {k a : ℤ} (ha : -k≤a ∧ a≤k) :
    ∃ i : ℕ, i<64 ∧ (768*a-k*(24*(i:ℤ)-756))^2 ≤ (12*k)^2 := by
  obtain ⟨i,hi,hl,hu⟩ := choose_bin 64 (by decide) (32*a+32*k) k (by omega) (by norm_num;omega)
  refine ⟨i,hi,?_⟩
  let z := 768*a-k*(24*(i:ℤ)-756)
  have h1 : 0≤12*k-z := by unfold z;linarith
  have h2 : 0≤12*k+z := by unfold z;linarith
  change z^2 ≤ (12*k)^2
  nlinarith [mul_nonneg h1 h2]

set_option maxHeartbeats 3000000 in
lemma orient_axis {k a : ℤ} (ha : a=k ∨ a= -k) :
    ∃ i : ℕ, i<2 ∧ 768*a-k*(1536*(i:ℤ)-768)=0 := by
  rcases ha with rfl|rfl
  · exact ⟨1,by decide,by norm_num;ring⟩
  exact ⟨0,by decide,by norm_num;ring⟩

set_option maxHeartbeats 3000000 in
lemma point_eq (a i j : ℕ) (ha : a<2) (hi : i<64) (hj : j<64) :
    let t := a*4096+i*64+j
    let x := 1536*(a:ℤ)-768
    let y := 24*(i:ℤ)-756
    let z := 24*(j:ℤ)-756
    point t=⟨x,y,z⟩ ∧ point (8192+t)=⟨z,x,y⟩ ∧ point (16384+t)=⟨y,z,x⟩ := by
  let t := a*4096+i*64+j
  have ht : t<8192 := by unfold t;omega
  have eq (m : ℕ) :
      fixed (8192*m+t)=768+1536*a ∧ slow (8192*m+t)=780+24*i ∧ fast (8192*m+t)=780+24*j := by
    unfold fixed slow fast t
    omega
  have e0 := eq 0
  have e1 := eq 1
  have e2 := eq 2
  norm_num at e0 e1 e2
  change point t=_ ∧ point (8192+t)=_ ∧ point (16384+t)=_
  simp only [point,gx,gy,gz,V.mk.injEq,if_pos ht, if_neg (show ¬8192+t<8192 by omega),
    if_pos (show 8192+t<16384 by omega),if_neg (show ¬16384+t<8192 by omega),
    if_neg (show ¬16384+t<16384 by omega)]
  omega

set_option maxHeartbeats 3000000 in
lemma pick_point (u : V) (k : ℤ) (ha : -k≤u.a ∧ u.a≤k) (hb : -k≤u.b ∧ u.b≤k)
    (hc : -k≤u.c ∧ u.c≤k)
    (he : (u.a=k ∨ u.a= -k) ∨ (u.b=k ∨ u.b= -k) ∨ (u.c=k ∨ u.c= -k)) :
    ∃ i : ℕ, i<24576 ∧ Geo.norm (delta 768 k u (point i)) ≤ 2*(12*k)^2 := by
  rcases he with h|h|h
  · obtain ⟨a,h1,e⟩ := orient_axis h
    obtain ⟨i,h2,f⟩ := rounding hb
    obtain ⟨j,h3,g⟩ := rounding hc
    refine ⟨a*4096+i*64+j,by omega,?_⟩
    rw [(point_eq a i j h1 h2 h3).1]
    simp only [Geo.norm,delta,e]
    linarith only [f,g]
  · obtain ⟨a,h1,e⟩ := orient_axis h
    obtain ⟨i,h2,f⟩ := rounding hc
    obtain ⟨j,h3,g⟩ := rounding ha
    refine ⟨8192+(a*4096+i*64+j),by omega,?_⟩
    rw [(point_eq a i j h1 h2 h3).2.1]
    simp only [Geo.norm,delta,e]
    linarith only [f,g]
  obtain ⟨a,h1,e⟩ := orient_axis h
  obtain ⟨i,h2,f⟩ := rounding ha
  obtain ⟨j,h3,g⟩ := rounding hb
  refine ⟨16384+(a*4096+i*64+j),by omega,?_⟩
  rw [(point_eq a i j h1 h2 h3).2.2]
  simp only [Geo.norm,delta,e]
  linarith only [f,g]

set_option maxHeartbeats 3000000 in
lemma seed {s : ℤ} {u : V} (hs : 0<s) (hm : 432*s^2≤Geo.norm u) :
    ∃ i : ℕ, i<24576 ∧ Mark s 1 grid u i ∧ At grid.u i=true := by
  let k := max u.a (max (-u.a) (max u.b (max (-u.b) (max u.c (-u.c)))))
  have ha : -k≤u.a ∧ u.a≤k := by unfold k;omega
  have hb : -k≤u.b ∧ u.b≤k := by unfold k;omega
  have hc : -k≤u.c ∧ u.c≤k := by unfold k;omega
  have hk : 12*s≤k := by
    have aux (x : ℤ) (h : -k≤x ∧ x≤k) : x^2≤k^2 :=
      by nlinarith [mul_nonneg (show 0 ≤ k+x by omega) (show 0 ≤ k-x by omega)]
    unfold Geo.norm at hm
    by_contra! hl
    have h0 : 0≤k := by omega
    nlinarith [aux _ ha,aux _ hb,aux _ hc]
  obtain ⟨i,hi,h⟩ := pick_point u k ha hb hc (by unfold k;omega)
  refine ⟨i,by omega,⟨cube,point i,768,k,initial,cube_at _ hi,
    ⟨by decide,by omega,by linarith,by decide,by simpa [mul_comm] using h⟩⟩,?_⟩
  have H : (grid.u:ℤ)=enc (fun _ ↦ mid) cube := by rw [enc_const];exact initial.u
  exact (enc_high H (by intro x h;dsimp only;decide) (cube_at _ hi)).mpr le_rfl

end Sun.OG

/- Matching an integer vector to a state. -/
namespace Sun.OG
open Sun.Geo

def Mixed (i : ℕ) (u : V) : Prop :=
  i≤2 ∧ ((rotate i u).b-(rotate i u).c)%2=0 ∧
    ((rotate i u).a-(rotate i u).b)%2=1

structure Realized (s m : ℤ) (u : V) (i : ℕ) : Prop where
  hn : Geo.norm u=m
  h0 : u.a%3=0
  h1 : (u.b+s)%3=0
  h2 : (u.c-s)%3=0
  hp : Mixed i u

variable {s m g : ℤ} {i l k e a : ℕ} {p : P} {x y u v : V}

set_option maxHeartbeats 3000000 in
lemma choose_parity (he : Geo.norm x=m) (hm : m%4=1 ∨ m%4=2) :
    ∃ i, Mixed i x := by
  have ha := sq8 x.a
  have hb := sq8 x.b
  have hc := sq8 x.c
  unfold Geo.norm at he
  by_cases h : (x.b-x.c)%2=0
  · exact ⟨0,by decide,h,by change (x.a-x.b)%2=1;omega⟩
  by_cases h' : (x.c-x.a)%2=0
  · exact ⟨1,by decide,h',by change (x.b-x.c)%2=1;omega⟩
  exact ⟨2,by decide,by change (x.a-x.b)%2=0;omega,by change (x.c-x.a)%2=1;omega⟩

set_option maxHeartbeats 3000000 in
lemma Realized.ready (h : Realized s m u i) : Ready s m (rotate i u) := by
  obtain ⟨hn,h0,h1,h2,hi,hp,_⟩ := h
  refine ⟨?_,?_,?_,hp⟩
  · unfold rotate;split_ifs <;> simp only [normU,hn]
  all_goals unfold rotate;split_ifs <;> (try simp only [U]) <;> omega

set_option maxHeartbeats 3000000 in
lemma Realized.flip (h : Realized s m u i) : Realized s m (F u) i := by
  obtain ⟨hn,h0,h1,h2,hi,hp,hq⟩ := h
  refine ⟨by simpa only [Geo.norm,F,neg_sq] using hn,by simp only [F];omega,h1,h2,hi,?_,?_⟩
  all_goals unfold rotate at *;split_ifs at * <;> simp only [F,U] at * <;> omega

set_option maxHeartbeats 3000000 in
lemma Near.rotate {q r t b : ℤ} (h : Near s q b t r u x) (l : ℕ) :
    Near s q b t r (Sun.OG.rotate l u) (Sun.OG.rotate l x) := by
  unfold Sun.OG.rotate
  split_ifs
  · exact h
  · exact h.turn
  exact h.turn.turn

set_option maxHeartbeats 3000000 in
lemma no_dot (hs : 0<s) (hn : ¬ Cone s m) (hv : Realized s m u i)
    (hp : Mark s g p u a) (hg : g≤91125) : At (dots p i) a=false := by
  obtain ⟨xs,x,q,b,h,hx,ha⟩ := hp
  by_contra! hb
  have hbt : At (dots p i) a=true := by simpa using hb
  apply hn
  rcases dots_ok h hg hx hbt with c|c
  · exact clear_ok hs.le hv.ready (Near.rotate ha i) c
  exact clear_ok hs.le hv.flip.ready (Near.rotate ha.f i) c

def jump (u : V) (l : ℕ) := divV 5 (H l u)
def Link (u : V) (l : ℕ) := l≤5 ∧ scale 5 (jump u l) = H l u

set_option maxHeartbeats 3000000 in
lemma Link.legal (h : Link u l) : Geo.legal l u=true := by
  simp only [Geo.legal,← h.2,scale,Bool.and_eq_true,beq_iff_eq]
  omega

set_option maxHeartbeats 3000000 in
lemma Realized.walk (h : Realized s m u i) (hl : Link u l) :
    Realized s m (jump u l) (par i l) := by
  have hn := (conserve (by decide : (0:ℤ)<5) (simH _ hl.1) hl.2).trans h.hn
  obtain ⟨_,h0,h1,h2,hi,hp,hq⟩ := h
  obtain ⟨hl,he⟩ := hl
  generalize jump u l=y at *
  refine ⟨hn,?_,?_,?_,?_⟩
  · interval_cases l <;> simp only [scale,H,V.mk.injEq] at he <;> omega
  · interval_cases l <;> simp only [scale,H,V.mk.injEq] at he <;> omega
  · interval_cases l <;> simp only [scale,H,V.mk.injEq] at he <;> omega
  interval_cases l <;> interval_cases i <;>
    norm_num [scale,H,Mixed,par,rotate,U] at he hp hq ⊢ <;> omega

set_option maxHeartbeats 3000000 in
lemma Mark.walk (h : Mark s g p u a) (hl : Link u l) :
    Mark s (5*g) (mapH p l) (jump u l) a := by
  obtain ⟨xs,x,q,b,ht,hx,ha⟩ := h
  refine ⟨xs.map (H l),H l x,5*q,b,ht.five l hl.1,by simp [hx],?_⟩
  rw [show 64*(5*g)=5*(64*g) by ring,show 12*(5*g)=5*(12*g) by ring]
  exact ha.map (by decide) (simH _ hl.1) (linH _ hl.1) hl.2

def nextIndex (i e : ℕ) := (i+3-e)%3
def pre (u : V) (k e : ℕ) := rotate e (if k=0 then u else F u)
def G (u : V) (k e : ℕ) := T (pre u k e)
def jump3 (u : V) (k e : ℕ) := divV 3 (G u k e)
def Step3 (u : V) (k e : ℕ) : Prop :=
  e≤2 ∧ scale 3 (jump3 u k e)=G u k e

set_option maxHeartbeats 3000000 in
lemma Realized.reflect (h : Realized s m u i) (hs : s%3≠0) (k : ℕ) :
    ∃ e, Step3 u k e ∧ Realized s m (jump3 u k e) (nextIndex i e) := by
  let z := if k=0 then u else F u
  have hz : Realized s m z i := by unfold z;split;exact h;exact h.flip
  have hx : ∃ e : ℕ, e≤2 ∧ Leading (rotate e z) := by
    obtain ⟨_,a,b,c,_⟩ := hz
    have h1 : ∀ r : ℤ, (z.a-r)%3=0 ∨ (z.b-r)%3=0 ∨ (z.c-r)%3=0 := by
      intro r
      have t : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
      have t' : s%3=1 ∨ s%3=2 := by omega
      rcases t with t|t|t <;> rcases t' with t'|t' <;> omega
    rcases h1 (2*(z.a+z.b+z.c)/3) with t|t|t
    · exact ⟨0,by decide,t⟩
    · exact ⟨1,by decide,by simpa [Leading,rotate,U,add_comm,add_left_comm,add_assoc] using t⟩
    exact ⟨2,by decide,by simpa [Leading,rotate,U,add_comm,add_left_comm,add_assoc] using t⟩
  obtain ⟨e,he,ht⟩ := hx
  let w := jump3 u k e
  have hn : Geo.norm (rotate e z)=m := by unfold rotate;split_ifs <;> simp [normU,hz.hn]
  obtain ⟨_,a,b,c,hi,hp,hq⟩ := hz
  have hx : scale 3 w=T (rotate e z) := by
    change scale 3 (divV 3 (T (rotate e z)))=_
    interval_cases e <;> norm_num [scale,divV,T,rotate,U,V.mk.injEq] <;> omega
  refine ⟨e,⟨he,hx⟩,(conserve (by decide : (0:ℤ)<3) simT hx).trans hn,?_,?_,?_,?_⟩
  · unfold Leading at ht; simp only [scale,T,V.mk.injEq] at hx
    change w.a%3=0;omega
  · change (w.b+s)%3=0
    interval_cases e <;> norm_num [scale,T,Leading,rotate,U,V.mk.injEq] at ht hx <;> omega
  · change (w.c-s)%3=0
    interval_cases e <;> norm_num [scale,T,Leading,rotate,U,V.mk.injEq] at ht hx <;> omega
  change Mixed (nextIndex i e) w
  interval_cases e <;> interval_cases i <;>
    norm_num [scale,T,Mixed,nextIndex,rotate,U,V.mk.injEq] at hx hp hq ⊢ <;> omega

end Sun.OG

/- Interchanging a denominator-three step and a denominator-five step. -/
namespace Sun.OG
open Sun.Geo

instance : DecidableEq V := fun x y ↦
  decidable_of_iff (x.a=y.a ∧ x.b=y.b ∧ x.c=y.c) (by cases x;cases y;simp only [V.mk.injEq])

def E0 : V := ⟨1,0,0⟩
def E1 : V := ⟨0,1,0⟩
def E2 : V := ⟨0,0,1⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma linear_ext {f h : V → V} (a : Lin f) (b : Lin h)
    (h0 : f E0=h E0) (h1 : f E1=h E1) (h2 : f E2=h E2) (u : V) : f u=h u := by
  have eq : u=delta 1 (-u.c) (delta u.a (-u.b) E0 E1) E2 := by
    cases u
    simp [delta,E0,E1,E2]
  rw [eq,←a,←b,←a,←b,h0,h1,h2]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma compLin {f h : V → V} (a : Lin f) (b : Lin h) : Lin (fun u ↦ f (h u)) := by
  intro q k u v
  rw [a,b]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma linG (k e : ℕ) : Lin (fun u ↦ G u k e) := by
  apply compLin linT
  by_cases hk : k=0
  · simp only [pre,hk,if_true]
    unfold rotate
    split_ifs
    · exact fun _ _ _ _ ↦ rfl
    · exact linU
    exact compLin linU linU
  simp only [pre,hk,if_false]
  unfold rotate
  split_ifs
  · exact linF
  · exact compLin linU linF
  exact compLin linU (compLin linU linF)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma comm_table : ∀ k : Fin 2, ∀ e : Fin 3, ∀ l : Fin 6,
    let a := action k e l
    a%8≤5 ∧ a/8≤2 ∧
    H (a%8) (G E0 k e)=G (H l E0) k (a/8) ∧
    H (a%8) (G E1 k e)=G (H l E1) k (a/8) ∧
    H (a%8) (G E2 k e)=G (H l E2) k (a/8) ∧
    ∀ n : Fin 6, n.val≠inv l → action k (a/8) n % 8 ≠ inv (a%8) := by
  decide +kernel

variable {l k e n : ℕ} {u v : V}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma act_bounds (hk : k≤1) (he : e≤2) (hl : l≤5) :
    action k e l%8≤5 ∧ action k e l/8≤2 :=
  let h := comm_table ⟨k,by omega⟩ ⟨e,by omega⟩ ⟨l,by omega⟩
  ⟨h.1,h.2.1⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma avoid (hk : k≤1) (he : e≤2) (hl : l≤5) (hn : n≤5) (h : n≠inv l) :
    action k (action k e l/8) n%8≠inv (action k e l%8) :=
  (comm_table ⟨k,by omega⟩ ⟨e,by omega⟩ ⟨l,by omega⟩).2.2.2.2.2 ⟨n,by omega⟩ h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma commute (hk : k≤1) (he : e≤2) (hl : l≤5) (v : V) :
    H (action k e l%8) (G v k e)=G (H l v) k (action k e l/8) := by
  obtain ⟨hj,_,h0,h1,h2,_⟩ := comm_table ⟨k,by omega⟩ ⟨e,by omega⟩ ⟨l,by omega⟩
  exact linear_ext (compLin (linH _ hj) (linG _ _)) (compLin (linG _ _) (linH _ hl))
    h0 h1 h2 v

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma linScale {f : V → V} (hf : Lin f) (d : ℤ) (u : V) :
    f (scale d u)=scale d (f u) := by
  simpa only [scale,delta,zero_mul,sub_zero] using (hf d 0 u u).symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
lemma switch (hk : k≤1) (he : Step3 u k e) (hl : Link u l) :
    Link (jump3 u k e) (action k e l%8) ∧ Step3 (jump u l) k (action k e l/8) ∧
    jump (jump3 u k e) (action k e l%8) = jump3 (jump u l) k (action k e l/8) := by
  obtain ⟨hJ,hN⟩ := act_bounds hk he.1 hl.1
  have go (x y : V) (eq : scale 3 x=scale 5 y) :
      scale 5 (divV 5 x)=x ∧ scale 3 (divV 3 y)=y ∧ divV 5 x=divV 3 y := by
    cases x;cases y
    simp only [scale,divV,V.mk.injEq] at eq ⊢
    omega
  have eq0 := commute hk he.1 hl.1 u
  rw [← he.2,← hl.2,linScale (linH _ hJ),linScale (linG _ _)] at eq0
  obtain ⟨a,b,c⟩ := go _ _ eq0
  exact ⟨⟨hJ,a⟩,⟨hN,b⟩,c⟩

end Sun.OG

namespace Sun.OG
open Sun.Geo

structure Trail (u : V) (w : Word) : Prop where
  a : Link u w.a
  b : Link (jump u w.a) w.b
  c : Link (jump (jump u w.a) w.b) w.c
  f : w.b≠inv w.a
  g : w.c≠inv w.b

structure Located (s m : ℤ) (u : V) (z : State) : Prop where
  real : Realized s m u z.i
  l : Trail u z.l
  r : Trail u z.r
  ne : z.l.a≠z.r.a

variable {s m g : ℤ} {u : V} {w : Word} {k e i b a l : ℕ} {p : P} {z : State}

set_option maxHeartbeats 3000000 in
lemma Trail.transport (hw : Trail u w) (hk : k ≤ 1) (h : Step3 u k e) :
    Trail (jump3 u k e) (crossW k e w) := by
  obtain ⟨i,ha,ea⟩ := switch hk h hw.a
  obtain ⟨j,hb,eb⟩ := switch hk ha hw.b
  obtain ⟨t,_,_⟩ := switch hk hb hw.c
  refine ⟨i,?_,?_,avoid hk h.1 hw.a.1 hw.b.1 hw.f,avoid hk ha.1 hw.b.1 hw.c.1 hw.g⟩
  · simp only [crossW,ea];exact j
  simp only [crossW,ea,eb];exact t

set_option maxHeartbeats 3000000 in
lemma actInj : ∀ k : Fin 2, ∀ e : Fin 3, ∀ a b : Fin 6, a.val≠b.val →
    action k e a%8≠action k e b%8 := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma Located.transport (hv : Located s m u z) (hs : s%3≠0) (hk : k ≤ 1) :
    ∃ e : ℕ, Step3 u k e ∧ Located s m (jump3 u k e) (cross z k e) := by
  obtain ⟨e,he,hr⟩ := hv.real.reflect hs k
  exact ⟨e,he,hr,hv.l.transport hk he,hv.r.transport hk he,
    actInj ⟨k,by omega⟩ ⟨e,by have := he.1;omega⟩
      ⟨z.l.a,by have := hv.l.a.1;omega⟩ ⟨z.r.a,by have := hv.r.a.1;omega⟩ hv.ne⟩

set_option maxHeartbeats 3000000 in
lemma Mark.reflect (h : Mark s g p u i) (he : Step3 u k e) :
    Mark s (3*g) (refl (rot p k e)) (jump3 u k e) i := by
  obtain ⟨xs,x,q,b,ha,hx,hn⟩ := h
  have ht : ∃ ys, Atlas (rot p k e) g ys ∧ ys[i]?=some (pre x k e) ∧
      Near s q b (64*g) (12*g) (pre u k e) (pre x k e) := by
    unfold pre rot rotate
    simp only [beq_iff_eq]
    split_ifs
    · exact ⟨xs,ha,hx,hn⟩
    · exact ⟨_,ha.flip,by simp [hx],hn.f⟩
    · exact ⟨_,ha.turn,by simp [hx],hn.turn⟩
    · exact ⟨_,ha.flip.turn,by simp [hx],hn.f.turn⟩
    · exact ⟨_,ha.turn.turn,by simp [hx],hn.turn.turn⟩
    exact ⟨_,ha.flip.turn.turn,by simp [hx],hn.f.turn.turn⟩
  obtain ⟨ys,hy,hx',hn'⟩ := ht
  refine ⟨_,T (pre x k e),3*q,b,hy.refl,by simp [hx'],?_⟩
  rw [show 64*(3*g)=3*(64*g) by ring,show 12*(3*g)=3*(12*g) by ring]
  exact hn'.map (by decide) simT linT he.2

set_option maxHeartbeats 3000000 in
lemma Mark.slice (h : Mark s g p u i) (hg : g ≤ 729) (ha : a ≤ i) (hb : i<a+b) :
    Mark s g (trim p (32*a) (mask (32*b))) u (i-a) := by
  obtain ⟨xs,x,q,k,ht,hx,hn⟩ := h
  refine ⟨_,x,q,k,ht.slice (by omega) a b,?_,hn⟩
  simp [List.getElem?_take,List.getElem?_drop,show i-a<b by omega,show a+(i-a)=i by omega,hx]

set_option maxHeartbeats 3000000 in
lemma at_ne (h : At b i=true) : b≠0 := by
  intro e;subst b
  simp [At] at h

set_option maxHeartbeats 3000000 in
lemma one_ok (hs : 0<s) (hn : ¬Cone s m) (hu : Realized s m u l) (hp : Mark s g p u i)
    (hg : g ≤ 91125) (h : At b i=true) : At (one p l b) i=true :=
  drop_at h (no_dot hs hn hu hp hg)

set_option maxHeartbeats 3000000 in
lemma path_ok (hs : 0<s) (hn : ¬Cone s m) (hu : Realized s m u l) (hw : Trail u w)
    (hp : Mark s g p u i) (hg : g ≤ 729) (h : At b i=true) : At (path p l b w) i=true := by
  have h1 := one_ok hs hn (hu.walk hw.a) (hp.walk hw.a) (by omega) h
  have h2 := one_ok hs hn ((hu.walk hw.a).walk hw.b) ((hp.walk hw.a).walk hw.b)
    (by omega) h1
  have h3 := one_ok hs hn (((hu.walk hw.a).walk hw.b).walk hw.c)
    (((hp.walk hw.a).walk hw.b).walk hw.c) (by omega) h2
  simp only [path,step,beq_iff_eq,at_ne h,at_ne h1,at_ne h2,if_false]
  exact h3

set_option maxHeartbeats 3000000 in
lemma scan_ok (hs : 0<s) (hn : ¬Cone s m) (hu : Located s m u z) (hp : Mark s g p u i)
    (hg : g ≤ 729) (h : At b i=true) : At (scan p z b) i=true :=
  path_ok hs hn hu.real hu.r hp hg
    (path_ok hs hn hu.real hu.l hp hg (one_ok hs hn hu.real hp (by omega) h))

end Sun.OG

/- A blocked direction cannot be deleted in a minimum-rank state. -/

namespace Sun.OG
open Sun.Geo

def Bottom (s m : ℤ) (h : ℕ) : Prop :=
  ∀ (u : V) (z : State), Located s m u z → h ≤ rank z

def Keeps (s m : ℤ) (d : ℕ) (f : Probe) : Prop :=
  ∀ {i j : ℕ} {p : P} {u : V} {z : State} {g : ℤ},
    i < 32768 → Located s m u z → Mark s g p u i →
    g*3^d ≤ 729 → At j i=true → At (f p z j) i=true

variable {s m g : ℤ} {u : V} {z : State} {i j d h k : ℕ} {p : P} {f : Probe}

set_option maxHeartbeats 3000000 in
lemma branch_ok (ht : s%3≠0) (hmin : Bottom s m h) (hf : Keeps s m d f)
    (hi : i<32768) (hu : Located s m u z) (ha : Mark s g p u i)
    (hg : g*3^(d+1) ≤ 729) (hb : At j i=true) (hk : k ≤ 1) :
    At (branch h f p z j k) i=true := by
  obtain ⟨e,he,hy⟩ := hu.transport ht hk
  have hc (b : ℕ) (hb : At b i=true) : At (child h f p z b k e) i=true := by
    have hre := hmin _ _ hy
    simp only [child,beq_iff_eq,at_ne hb,if_false,not_lt.mpr hre]
    apply hf hi hy (ha.reflect he) _ hb
    rw [pow_succ] at hg
    linarith only [hg]
  let a := child h f p z j k 0
  let b := child h f p z (dropM j a) k 1
  let c := child h f p z (dropM (dropM j a) b) k 2
  change (a ||| b ||| c).testBit (32*i+31)=true
  simp only [Nat.testBit_or,Bool.or_eq_true]
  cases ea : At a i with
  | true => exact Or.inl (Or.inl ea)
  | false =>
    cases eb : At b i with
    | true => exact Or.inl (Or.inr eb)
    | false =>
      have he' := he.1
      interval_cases e
      · exact Or.inl (Or.inl (hc _ hb))
      · exact Or.inl (Or.inr (hc _ (drop_at hb ea)))
      exact Or.inr (hc _ (drop_at (drop_at hb ea) eb))

set_option maxHeartbeats 3000000 in
lemma descend_ok (ht : s%3≠0) (hmin : Bottom s m h) (hf : Keeps s m d f)
    (both : Bool) (hi : i<32768) (hu : Located s m u z) (ha : Mark s g p u i)
    (hg : g*3^(d+1) ≤ 729) (hb : At j i=true) : At (descend h f both p z j) i=true := by
  have h0 : g ≤ 729 := by
    by_contra! hn
    have h1 : (1:ℤ) ≤ 3^(d+1) := one_le_pow₀ (by decide)
    nlinarith
  obtain ⟨a,b,elo,ehi,hl,hu'⟩ := bounds_slot hi hb
  simp only [descend,beq_iff_eq,at_ne hb,if_false,elo,ehi,show 32*(a+b)-32*a=32*b by omega]
  apply untrim_at hl
  have hh : i-a < 32768 := by omega
  have hx := ha.slice h0 hl hu'
  have hy := branch_ok ht hmin hf hh hu hx hg (trim_at hl hb) (by decide : 0 ≤ 1)
  cases both
  · exact hy
  exact branch_ok ht hmin hf hh hu hx hg hy (by decide : 1 ≤ 1)

set_option maxHeartbeats 3000000 in
lemma run_ok (hs : 0<s) (ht : s%3≠0) (hn : ¬Cone s m) (hmin : Bottom s m h)
    (d : ℕ) : Keeps s m d (run h d) := by
  induction d with
  | zero =>
    intro i j p u z g hi hu ha hg hb
    exact scan_ok hs hn hu ha (by simpa using hg) hb
  | succ d ih =>
    intro i j p u z g hi hu ha hg hb
    have h0 : g ≤ 729 := by
      by_contra! h1
      have h2 : (1:ℤ) ≤ 3^(d+1) := one_le_pow₀ (by decide)
      nlinarith
    exact descend_ok ht hmin ih false hi hu ha hg (scan_ok hs hn hu ha h0 hb)

set_option maxHeartbeats 3000000 in
lemma geometric (hs : 0<s) (ht : s%3≠0) (hm : 432*s^2 ≤ m) (hn : ¬Cone s m)
    (hmin : Bottom s m (rank z)) (h : Located s m u z) (ha : ∀ q : ℕ, q<3 → accept z q=true) : False := by
  obtain ⟨i,hi,hp,hb⟩ := seed (u:=u) hs (by rw [h.real.hn];exact hm)
  let q := i/8192
  let a := q*8192
  have hl : a ≤ i := by unfold a q;omega
  have hu : i<a+8192 := by unfold a q;omega
  let p := trim grid (32*a) (mask (32*8192))
  have hp' : Mark s 1 p u (i-a) := hp.slice (by decide) hl hu
  have hb' : At p.u (i-a)=true := by
    change ((grid.u >>> (32*a)) &&& mask (32*8192)).testBit (32*(i-a)+31)=true
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨trim_at hl hb,(Bits.low_mem (32*8192) _).mpr (by omega)⟩
  have h0 := scan_ok hs hn h hp' (by decide) hb'
  have h1 := descend_ok ht hmin (run_ok hs ht hn hmin 5) true (by omega : i-a<32768)
    h hp' (by decide) h0
  exact at_ne h1 (Nat.eq_of_beq_eq_true (ha q (by unfold q;omega)))

end Sun.OG

namespace Sun.OG

def Checked (f : ℕ → Bool) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i<b → f i=true

variable {f : ℕ → Bool} {a b c : ℕ}

set_option maxHeartbeats 3000000 in
lemma Q (h : Checked f a b) (g : Checked f b c) : Checked f a c := by
  intro i ha hc
  rcases lt_or_ge i b with h'|h'
  · exact h i ha h'
  exact g i h' hc

set_option maxHeartbeats 3000000 in
lemma C (h : f a=true) : Checked f a (a+1) := by
  intro i ha hb
  rwa [show i=a by omega]

set_option maxHeartbeats 3000000 in
lemma manyB (h : many f a b=true) : Checked f a (a+b) := by
  induction b with
  | zero => intro i h1 h2;omega
  | succ n ih =>
    change (many f a n && f (a+n))=true at h
    rw [Bool.and_eq_true] at h
    exact Q (ih h.1) (C h.2)

set_option maxHeartbeats 3000000 in
lemma three (h : all3 f=true) (ha : a≤2) : f a=true := by
  simp only [all3,Bool.and_eq_true] at h
  interval_cases a <;> tauto

set_option maxHeartbeats 3000000 in
lemma six (h : all6 f=true) (ha : a≤5) : f a=true := by
  simp only [all6,all3,Bool.and_eq_true] at h
  interval_cases a <;> tauto

set_option maxHeartbeats 3000000 in
lemma has_true (h : has a b=true) : a.testBit b=true := by
  have hx := congrArg (fun n : ℕ ↦ n.testBit 0) (Nat.eq_of_beq_eq_true h)
  change ((a >>> b) &&& 1).testBit 0 = _ at hx
  simpa [Nat.testBit_and,Nat.testBit_shiftRight] using hx

end Sun.OG

namespace Sun.OG
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
lemma ok_basic : Checked basic 0 28125 :=
  (Q (Q (Q (Q (Q (Q (manyB GTests0) (manyB GTests375)) (Q (manyB GTests750) (manyB GTests1125))) (Q (Q (manyB GTests1500) (manyB GTests1875)) (Q (manyB GTests2250) (Q (manyB GTests2625) (manyB GTests3000))))) (Q (Q (Q (manyB GTests3375) (manyB GTests3750)) (Q (manyB GTests4125) (manyB GTests4500))) (Q (Q (manyB GTests4875) (manyB GTests5250)) (Q (manyB GTests5625) (Q (manyB GTests6000) (manyB GTests6375)))))) (Q (Q (Q (Q (manyB GTests6750) (manyB GTests7125)) (Q (manyB GTests7500) (manyB GTests7875))) (Q (Q (manyB GTests8250) (manyB GTests8625)) (Q (manyB GTests9000) (Q (manyB GTests9375) (manyB GTests9750))))) (Q (Q (Q (manyB GTests10125) (manyB GTests10500)) (Q (manyB GTests10875) (Q (manyB GTests11250) (manyB GTests11625)))) (Q (Q (manyB GTests12000) (manyB GTests12375)) (Q (manyB GTests12750) (Q (manyB GTests13125) (manyB GTests13500))))))) (Q (Q (Q (Q (Q (manyB GTests13875) (manyB GTests14250)) (Q (manyB GTests14625) (manyB GTests15000))) (Q (Q (manyB GTests15375) (manyB GTests15750)) (Q (manyB GTests16125) (Q (manyB GTests16500) (manyB GTests16875))))) (Q (Q (Q (manyB GTests17250) (manyB GTests17625)) (Q (manyB GTests18000) (Q (manyB GTests18375) (manyB GTests18750)))) (Q (Q (manyB GTests19125) (manyB GTests19500)) (Q (manyB GTests19875) (Q (manyB GTests20250) (manyB GTests20625)))))) (Q (Q (Q (Q (manyB GTests21000) (manyB GTests21375)) (Q (manyB GTests21750) (manyB GTests22125))) (Q (Q (manyB GTests22500) (manyB GTests22875)) (Q (manyB GTests23250) (Q (manyB GTests23625) (manyB GTests24000))))) (Q (Q (Q (manyB GTests24375) (manyB GTests24750)) (Q (manyB GTests25125) (Q (manyB GTests25500) (manyB GTests25875)))) (Q (Q (manyB GTests26250) (manyB GTests26625)) (Q (manyB GTests27000) (Q (manyB GTests27375) (manyB GTests27750))))))))
end Sun.OG

/- Every actual direction has two paths, and sorting them recovers a unique code. -/
namespace Sun.OG
open Sun.Geo

variable {s m : ℤ} {u : V} {z : State} {i l n : ℕ} {w : Word}

set_option maxHeartbeats 3000000 in
def inv_tbl : ∀ l : Fin 6, inv l ≤ 5 ∧ inv (inv l)=l := by decide +kernel
set_option maxHeartbeats 3000000 in
lemma inv_b (hl : l≤5) : inv l ≤5 := (inv_tbl ⟨l,by omega⟩).1
set_option maxHeartbeats 3000000 in
lemma inv_i (hl : l≤5) : inv (inv l)=l := (inv_tbl ⟨l,by omega⟩).2

set_option maxHeartbeats 3000000 in
lemma rev2 (z : State) : rev (rev z)=z := rfl

set_option maxHeartbeats 3000000 in
lemma Located.back (h : Located s m u z) : Located s m u (rev z) :=
  ⟨h.real,h.r,h.l,h.ne.symm⟩

set_option maxHeartbeats 3000000 in
lemma Located.eqRev (h : Located s m u z) : encode (rev z) = encode z := by
  rcases lt_or_gt_of_ne h.ne with p|p
  · exact Eq.trans (show encode (rev z)=pair z.i z.l z.r from if_neg (not_lt.mpr p.le))
      (Eq.symm (if_pos p))
  exact Eq.trans (show encode (rev z)=pair z.i z.r z.l from if_pos p)
    (Eq.symm (if_neg (not_lt.mpr p.le)))

set_option maxHeartbeats 3000000 in
lemma unpack_tbl : ∀ a b c : Fin 6, b.val≠inv a → c.val≠inv b →
    let x := suffix ⟨a,b,c⟩
    x<25 ∧ (unpack a x).b=b ∧ (unpack a x).c=c := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma Trail.unpack (h : Trail u w) : suffix w<25 ∧ Sun.OG.unpack w.a (suffix w)=w := by
  have := h.a.1
  have := h.b.1
  have := h.c.1
  obtain ⟨p,q,r⟩ := unpack_tbl ⟨w.a,by omega⟩ ⟨w.b,by omega⟩ ⟨w.c,by omega⟩ h.f h.g
  exact ⟨p,congrArg₂ (Word.mk w.a) q r⟩

set_option maxHeartbeats 3000000 in
lemma pair_tbl : ∀ a b : Fin 6, a.val<b.val →
    let x := a.val+b.val*(b.val-1)/2
    x<15 ∧ top x=b.val := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma Located.sorted (h : Located s m u z) (hs : z.l.a<z.r.a) :
    encode z<28125 ∧ decode (encode z)=z := by
  have := h.l.a.1
  have := h.r.a.1
  obtain ⟨p,q⟩ := pair_tbl ⟨z.l.a,by omega⟩ ⟨z.r.a,by omega⟩ hs
  let d := z.l.a+z.r.a*(z.r.a-1)/2
  change d<15 at p
  change top d=z.r.a at q
  obtain ⟨ha,ea⟩ := h.l.unpack
  obtain ⟨hb,eb⟩ := h.r.unpack
  have hi := h.real.hp.1
  have e : encode z=z.i+3*(suffix z.l+25*(suffix z.r+25*d)) := if_pos hs
  have e0 : encode z%3=z.i := by omega
  have e1 : encode z/3%25=suffix z.l := by omega
  have e2 : encode z/3/25%25=suffix z.r := by omega
  have e3 : encode z/3/625=d := by omega
  refine ⟨by omega,?_⟩
  simp only [decode,e0,e1,e2,e3,q,show d-z.r.a*(z.r.a-1)/2=z.l.a by unfold d;omega,ea,eb]

set_option maxHeartbeats 3000000 in
lemma Located.bound (h : Located s m u z) : encode z<28125 := by
  rcases lt_or_gt_of_ne h.ne with p|p
  · exact (h.sorted p).1
  rw [←h.eqRev];exact (h.back.sorted p).1

set_option maxHeartbeats 3000000 in
lemma choices : ∀ a b c : Fin 5,
    let v : V := ⟨a,b,c⟩
    (Geo.norm v%5=1 ∨ Geo.norm v%5=4) →
    ∀ l : Fin 7, [0,1,2,3,4,5].any (fun n ↦ n != l.val && legal n v)=true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma Realized.more (h : Realized s m u i) (h5 : m%5=1 ∨ m%5=4) (hl : l≤6) :
    ∃ n, Link u n ∧ n≠l := by
  let t := fun x : ℤ ↦ (⟨(x%5).toNat,by omega⟩ : Fin 5)
  have e (x : ℤ) : ((t x).val:ℤ)=x%5 := by dsimp [t];omega
  have ee (x : ℤ) : (x%5) ≡ x [ZMOD 5] := by show (x%5)%5=x%5;omega
  let v : V := ⟨t u.a,t u.b,t u.c⟩
  have hv : Geo.norm v%5=m%5 := by
    rw [← h.hn]
    simp only [v,Geo.norm,e]
    exact (((ee u.a).pow 2).add ((ee u.b).pow 2)).add ((ee u.c).pow 2)
  have hx : Related u v := by
    refine ⟨1,?_⟩;simp only [v,e,one_mul];omega
  have h0 := choices (t u.a) (t u.b) (t u.c) (by rw [show Geo.norm _%5=m%5 from hv];exact h5)
    ⟨l,by omega⟩
  obtain ⟨n,hn,hd⟩ := List.any_eq_true.mp h0
  simp only [Bool.and_eq_true,bne_iff_ne] at hd
  have ht : n≤5 := by simp at hn;omega
  exact ⟨n,⟨ht,five_exact (hx.five n ht hd.2)⟩,hd.1⟩

set_option maxHeartbeats 3000000 in
lemma Realized.locate (h : Realized s m u i) (h5 : m%5=1 ∨ m%5=4) :
    ∃ z, Located s m u z := by
  have aux (l : ℕ) (hl : Link u l) : ∃ w, Trail u w ∧ w.a=l := by
    obtain ⟨b,hb,eb⟩ := (h.walk hl).more h5 (Nat.le.step (inv_b hl.1))
    obtain ⟨c,hc,ec⟩ := ((h.walk hl).walk hb).more h5 (Nat.le.step (inv_b hb.1))
    exact ⟨⟨l,b,c⟩,⟨hl,hb,hc,eb,ec⟩,rfl⟩
  obtain ⟨l,hl,_⟩ := h.more h5 (by decide : 6≤6)
  obtain ⟨r,hr,er⟩ := h.more h5 (Nat.le.step hl.1)
  obtain ⟨a,ha,ea⟩ := aux l hl
  obtain ⟨b,hb,eb⟩ := aux r hr
  exact ⟨⟨i,a,b⟩,h,ha,hb,by simp only [ea,eb];exact Ne.symm er⟩

end Sun.OG

namespace Sun.OG
open Sun.Geo

variable {s m : ℤ} {u v : V} {z : State} {i l a b : ℕ} {w : Word}

set_option maxHeartbeats 3000000 in
lemma divV_scale (u : V) : divV 5 (scale 5 u)=u := by
  cases u
  simp only [divV,scale,V.mk.injEq]
  omega

set_option maxHeartbeats 3000000 in
lemma Link.back (h : Link u l) : Link (jump u l) (inv l) ∧ jump (jump u l) (inv l)=u := by
  have h' := h.1
  have eq : H (inv l) (jump u l)=scale 5 u := by
    have hx := h.2
    generalize jump u l=t at *
    interval_cases l <;> norm_num [inv,H,scale,V.mk.injEq] at hx ⊢ <;> omega
  have ey : jump (jump u l) (inv l)=u := by rw [jump,eq,divV_scale]
  exact ⟨⟨inv_b h',by rw [ey,eq]⟩,ey⟩

def follow (u : V) (w : Word) := jump (jump (jump u w.a) w.b) w.c
def More (u : V) (w : Word) (a : ℕ) := Link (follow u w) a ∧ a≠inv w.c

set_option maxHeartbeats 3000000 in
lemma Trail.find (h : Trail u w) (hv : Realized s m u i) (h5 : m%5=1 ∨ m%5=4) :
    ∃ a, More u w a :=
  (((hv.walk h.a).walk h.b).walk h.c).more h5 (Nat.le.step (inv_b h.c.1))

set_option maxHeartbeats 3000000 in
lemma Located.slide (h : Located s m u z) (ha : More u z.l a) :
    Located s m (jump u z.l.a) (shift z a) := by
  obtain ⟨hl,eq⟩ := h.l.a.back
  refine ⟨h.real.walk h.l.a,⟨h.l.b,h.l.c,ha.1,h.l.g,ha.2⟩,
    ⟨hl,?_,?_,?_,h.r.f⟩,h.l.f⟩
  · simp only [shift,eq];exact h.r.a
  · simp only [shift,eq];exact h.r.b
  simp only [shift,inv_i h.l.a.1];exact h.ne.symm

def mirror (u : V) : V := ⟨u.a,-u.c,-u.b⟩
set_option maxHeartbeats 3000000 in
lemma Realized.mirror (h : Realized s m u i) :
    Realized s m (Sun.OG.mirror u) ((3-i)%3) := by
  obtain ⟨hn,h0,h1,h2,hi,hp,hq⟩ := h
  refine ⟨?_,h0,?_,?_,?_⟩
  · simp only [Sun.OG.mirror,Geo.norm,neg_sq] at hn ⊢;linarith
  · simp only [Sun.OG.mirror];omega
  · simp only [Sun.OG.mirror];omega
  interval_cases i <;> norm_num [Mixed,rotate,U,Sun.OG.mirror] at hp hq ⊢ <;> omega

def Matches (f : V → V) (r : ℕ → ℕ) : Prop :=
  ∀ l : ℕ, l≤5 → r l≤5 ∧ (∀ n, n≤5 → n≠l → r n≠r l) ∧
    (∀ n, n≤5 → n≠inv l → r n≠inv (r l)) ∧ ∀ x, H (r l) (f x)=f (H l x)

set_option maxHeartbeats 3000000 in
lemma matches_east : Matches F mer := by
  intro l hl
  interval_cases l <;> refine ⟨by decide,?_,?_,?_⟩
  all_goals first
    | intro n hn;interval_cases n <;> decide
    | intro x;norm_num [mer,inv,H,F,V.mk.injEq] <;> ring_nf

set_option maxHeartbeats 3000000 in
lemma matches_west : Matches mirror lat := by
  intro l hl
  interval_cases l <;> refine ⟨by decide,?_,?_,?_⟩
  all_goals first
    | intro n hn;interval_cases n <;> decide
    | intro x;norm_num [lat,inv,H,mirror,V.mk.injEq] <;> ring_nf <;> simp

variable {f : V → V} {r : ℕ → ℕ}
set_option maxHeartbeats 3000000 in
lemma Link.preserve (h : Link u l) (hf : Lin f) (hr : Matches f r) :
    Link (f u) (r l) ∧ jump (f u) (r l)=f (jump u l) := by
  have hx := hr _ h.1
  have eq := hx.2.2.2 u
  rw [←h.2,linScale hf] at eq
  have ey : jump (f u) (r l)=f (jump u l) := by rw [jump,eq,divV_scale]
  exact ⟨⟨hx.1,by rw [ey,eq]⟩,ey⟩

set_option maxHeartbeats 3000000 in
lemma Trail.preserve (h : Trail u w) (hf : Lin f) (hr : Matches f r) :
    Trail (f u) (repl w r) := by
  obtain ⟨ha,ea⟩ := h.a.preserve hf hr
  obtain ⟨hb,eb⟩ := h.b.preserve hf hr
  obtain ⟨hc,_⟩ := h.c.preserve hf hr
  refine ⟨ha,?_,?_,(hr _ h.a.1).2.2.1 _ h.b.1 h.f,(hr _ h.b.1).2.2.1 _ h.c.1 h.g⟩
  · simp only [repl,ea];exact hb
  simp only [repl,ea,eb];exact hc

set_option maxHeartbeats 3000000 in
lemma Located.e (h : Located s m u z) : Located s m (F u) (east z) :=
  ⟨h.real.flip,h.l.preserve linF matches_east,h.r.preserve linF matches_east,
    (matches_east _ h.r.a.1).2.1 _ h.l.a.1 h.ne⟩

set_option maxHeartbeats 3000000 in
lemma Located.westR (h : Located s m u z) : Located s m (mirror u) (west z) := by
  have hm : Lin mirror := by
    intro a b v w
    simp only [delta,mirror,V.mk.injEq]
    constructor; trivial
    constructor <;> ring
  exact ⟨h.real.mirror,h.l.preserve hm matches_west,h.r.preserve hm matches_west,
    (matches_west _ h.r.a.1).2.1 _ h.l.a.1 h.ne⟩

end Sun.OG

/- Minimum-rank argument. -/
namespace Sun.OG
open Sun.Geo

structure Hard (s m : ℤ) : Prop where
  pos : 0<s
  three : s%3≠0
  five : m%5=1 ∨ m%5=4
  tall : 432*s^2 ≤ m
  no : ¬Cone s m
  verified : Checked batch 0 790

variable {s m : ℤ} {u : V} {z : State} {i k : ℕ}

set_option maxHeartbeats 3000000 in
lemma byMask (jobsOK : Checked batch 0 790) (h : has geoSet i=true) (hi : i<28125) :
    ∀ q : ℕ, q<3 → accept (decode i) q=true := by
  intro q hq
  obtain ⟨j,hj,ej⟩ := Bits.shiftTable_mem _ _ _ (has_true h)
  have ht := jobsOK (j/4) (Nat.zero_le _) (by omega)
  simp only [batch,Bool.and_eq_true] at ht
  have hb : partBatch (j/4) q=true := by interval_cases q <;> tauto
  simp only [partBatch,Bool.and_eq_true] at hb
  have ha : job j q=true := by
    have he : j=4*(j/4) ∨ j=4*(j/4)+1 ∨ j=4*(j/4)+2 ∨ j=4*(j/4)+3 := by omega
    rcases he with a|a|a|a <;> rw [a] <;> tauto
  change geoIndex j=i at ej
  simp only [job,ej,Bool.or_eq_true,beq_iff_eq] at ha
  exact ha.resolve_left (by omega)

def Minimum (s m : ℤ) (z : State) :=
  ∀ (v : V) (x : State), Located s m v x → weight z ≤ weight x

set_option maxHeartbeats 3000000 in
lemma Minimum.bottom (h : Minimum s m z) : Bottom s m (rank z) := by
  intro v x hx
  have ht := h _ _ hx
  have := hx.bound
  unfold weight at ht
  omega

set_option maxHeartbeats 3000000 in
lemma Minimum.done (h : Minimum s m z) (g : Hard s m) (hz : Located s m u z)
    (hs : z.l.a<z.r.a) : rank z=777 := by
  have hb := ok_basic (encode z) (Nat.zero_le _) hz.bound
  have hd := (hz.sorted hs).2
  by_contra hn
  simp only [basic,hd,beq_iff_eq,hn,if_false,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq] at hb
  have c3 (k : ℕ) (h1 : k≤1) (ht : lower3 (rank z) z k=true) : False := by
    obtain ⟨e,he,hy⟩ := hz.transport g.three h1
    exact (Nat.not_lt.mpr (h.bottom _ _ hy)) (Nat.blt_eq.mp (three (f:=fun e ↦ Nat.blt (rank (cross z k e)) (rank z)) ht he.1))
  have c5 (x : State) (hx : Located s m u x) (ht : lower5 (rank z) x=true) : False := by
    obtain ⟨a,ha⟩ := hx.l.find hx.real g.five
    have hd := six ht ha.1.1
    simp only [Bool.or_eq_true,beq_iff_eq,Nat.blt_eq] at hd
    exact (Nat.not_lt.mpr (h.bottom _ _ (hx.slide ha))) (hd.resolve_left ha.2)
  rcases hb.2 with ((((((a|a)|a)|a)|a)|a)|a)|a
  · exact Nat.not_lt.mpr (h _ _ hz.e) a
  · exact Nat.not_lt.mpr (h _ _ hz.westR) a
  · exact Nat.not_lt.mpr (h _ _ hz.westR.e) a
  · exact geometric g.pos g.three g.tall g.no h.bottom hz (hd ▸ byMask g.verified a hz.bound)
  · exact c3 0 (by decide) a
  · exact c3 1 (by decide) a
  · exact c5 _ hz a
  exact c5 _ hz.back a

set_option maxHeartbeats 3000000 in
lemma terminal_sorted (g : Hard s m) (hz : Located s m u z) (hs : z.l.a<z.r.a) :
    rank z=777 ∧ code (index (encode z))=encode z := by
  classical
  have hv : ∃ t, ∃ y : State, ∃ v : V, Located s m v y ∧ y.l.a<y.r.a ∧ t=weight y :=
    ⟨_,z,u,hz,hs,rfl⟩
  obtain ⟨y,v,hy,ha,eq⟩ := Nat.find_spec hv
  have h : Minimum s m y := by
    intro w x hx
    rw [←eq]
    apply Nat.find_min' hv
    rcases lt_or_gt_of_ne hx.ne with a|a
    · exact ⟨x,w,hx,a,rfl⟩
    exact ⟨_,w,hx.back,a,by simp only [weight,rank,hx.eqRev]⟩
  have ht := h.bottom u z hz
  rw [h.done g hy ha] at ht
  have hb := ok_basic (encode z) (Nat.zero_le _) hz.bound
  simp only [basic,(hz.sorted hs).2,beq_iff_eq] at hb
  split at hb
  · exact ⟨by assumption,beq_iff_eq.mp hb⟩
  simp only [Bool.and_eq_true,Nat.blt_eq] at hb
  exact False.elim (Nat.not_lt.mpr ht hb.1)

set_option maxHeartbeats 3000000 in
lemma terminal (g : Hard s m) (hz : Located s m u z) :
    rank z=777 ∧ code (index (encode z))=encode z := by
  rcases lt_or_gt_of_ne hz.ne with a|a
  · exact terminal_sorted g hz a
  simpa only [rank,hz.eqRev] using terminal_sorted g hz.back a

end Sun.OG

namespace Sun.OG
lemma ok_tailCheck : Checked tailCheck 0 1604 :=
  (Q (Q (Q (Q (Q (manyB LTests0) (manyB LTests50)) (Q (manyB LTests100) (manyB LTests150))) (Q (Q (manyB LTests200) (manyB LTests250)) (Q (manyB LTests300) (manyB LTests350)))) (Q (Q (Q (manyB LTests400) (manyB LTests450)) (Q (manyB LTests500) (manyB LTests550))) (Q (Q (manyB LTests600) (manyB LTests650)) (Q (manyB LTests700) (manyB LTests750))))) (Q (Q (Q (Q (manyB LTests800) (manyB LTests850)) (Q (manyB LTests900) (manyB LTests950))) (Q (Q (manyB LTests1000) (manyB LTests1050)) (Q (manyB LTests1100) (manyB LTests1150)))) (Q (Q (Q (manyB LTests1200) (manyB LTests1250)) (Q (manyB LTests1300) (manyB LTests1350))) (Q (Q (manyB LTests1400) (manyB LTests1450)) (Q (manyB LTests1500) (Q (manyB LTests1550) (manyB LTests1600)))))))
end Sun.OG

/- Length-four and length-five paths for actual vectors. -/
namespace Sun.OG
open Sun.Geo

def Further (u : V) (w : Word) (x a : ℕ) :=
  Link (jump (follow u w) x) a ∧ a≠inv x

structure Loc4 (s m : ℤ) (u : V) (p : P4) : Prop where
  h : Located s m u p.z
  l : More u p.z.l p.x
  r : More u p.z.r p.y

structure Loc5 (s m : ℤ) (u : V) (w : P5) : Prop where
  h : Loc4 s m u w.p
  l : Further u w.p.z.l w.p.x w.x
  r : Further u w.p.z.r w.p.y w.y

variable {s m : ℤ} {u : V} {p : P4} {z : State} {w : P5} {v : Word}
  {k e a x i : ℕ}

set_option maxHeartbeats 3000000 in
lemma Loc4.back (h : Loc4 s m u p) : Loc4 s m u (back4 p) := ⟨h.h.back,h.r,h.l⟩
set_option maxHeartbeats 3000000 in
lemma Loc5.back (h : Loc5 s m u w) : Loc5 s m u (back5 w) := ⟨h.h.back,h.r,h.l⟩

set_option maxHeartbeats 3000000 in
lemma Located.grow (h : Located s m u z) (g : Hard s m) :
    ∃ p, Loc4 s m u p := by
  obtain ⟨x,hx⟩ := h.l.find h.real g.five
  obtain ⟨y,hy⟩ := h.r.find h.real g.five
  exact ⟨⟨z,x,y⟩,h,hx,hy⟩

set_option maxHeartbeats 3000000 in
lemma Loc4.more (h : Loc4 s m u p) (g : Hard s m) :
    ∃ a, Further u p.z.l p.x a :=
  (h.h.slide h.l).l.find (h.h.slide h.l).real g.five

set_option maxHeartbeats 3000000 in
lemma Loc4.grow (h : Loc4 s m u p) (g : Hard s m) :
    ∃ w, Loc5 s m u w := by
  obtain ⟨x,hx⟩ := h.more g
  obtain ⟨y,hy⟩ := h.back.more g
  exact ⟨⟨p,x,y⟩,h,hx,hy⟩

set_option maxHeartbeats 3000000 in
lemma Loc4.slide (h : Loc4 s m u p) (ha : Further u p.z.l p.x a) :
    Loc4 s m (jump u p.z.l.a) (left4 p a) := by
  refine ⟨h.h.slide h.l,ha,?_,h.h.r.g⟩
  simp only [left4,shift,follow,h.h.l.a.back.2]
  exact h.h.r.c

set_option maxHeartbeats 3000000 in
lemma Trail.post (h : Trail u v) (hk : k≤1) (he : Step3 u k e) :
    Step3 (follow u v) k (Sun.OG.post v k e) ∧
    follow (jump3 u k e) (crossW k e v)=jump3 (follow u v) k (Sun.OG.post v k e) := by
  obtain ⟨_,ha,ea⟩ := switch hk he h.a
  obtain ⟨_,hb,eb⟩ := switch hk ha h.b
  obtain ⟨_,hc,ec⟩ := switch hk hb h.c
  exact ⟨hc,by simp only [crossW,follow,ea,eb,ec];rfl⟩

set_option maxHeartbeats 3000000 in
lemma More.post (h : More u v x) (hv : Trail u v) (hk : k≤1) (he : Step3 u k e) :
    More (jump3 u k e) (crossW k e v) (act4 v k e x%8) ∧
    Step3 (jump (follow u v) x) k (act4 v k e x/8) ∧
    jump (follow (jump3 u k e) (crossW k e v)) (act4 v k e x%8)=
       jump3 (jump (follow u v) x) k (act4 v k e x/8) := by
  obtain ⟨ha,ea⟩ := hv.post hk he
  obtain ⟨hl,hb,eb⟩ := switch hk ha h.1
  refine ⟨⟨by rw [ea];exact hl,?_⟩,hb,by rw [ea];exact eb⟩
  have h1 := (act_bounds hk he.1 hv.a.1).2
  have h2 := (act_bounds hk h1 hv.b.1).2
  exact avoid hk h2 hv.c.1 h.1.1 h.2

set_option maxHeartbeats 3000000 in
lemma Further.post (h : Further u v x a) (hv : Trail u v) (hx : More u v x)
    (hk : k≤1) (he : Step3 u k e) :
    Further (jump3 u k e) (crossW k e v) (act4 v k e x%8) (act5 v k e x a) := by
  obtain ⟨_,hc,ec⟩ := hx.post hv hk he
  refine ⟨?_,avoid hk (hv.post hk he).1.1 hx.1.1 h.1.1 h.2⟩
  rw [ec]
  exact (switch hk hc h.1).1

set_option maxHeartbeats 3000000 in
lemma Loc4.transport (h : Loc4 s m u p) (g : Hard s m) (hk : k≤1) :
    ∃ e, Step3 u k e ∧ Loc4 s m (jump3 u k e) (tr4 p k e) := by
  obtain ⟨e,he,hz⟩ := h.h.transport g.three hk
  exact ⟨e,he,hz,(h.l.post h.h.l hk he).1,(h.r.post h.h.r hk he).1⟩

set_option maxHeartbeats 3000000 in
lemma Loc5.transport (h : Loc5 s m u w) (g : Hard s m) (hk : k≤1) :
    ∃ e, Step3 u k e ∧ Loc5 s m (jump3 u k e) (tr5 w k e) := by
  obtain ⟨e,he,hz⟩ := h.h.transport g hk
  exact ⟨e,he,hz,h.l.post h.h.h.l h.h.l hk he,h.r.post h.h.h.r h.h.r hk he⟩

end Sun.OG

namespace Sun.OG
open Sun.Geo

variable {s m : ℤ} {u : V} {p : P4} {z : State} {w : P5}
  {k a x i : ℕ}

set_option maxHeartbeats 3000000 in
lemma revKey (hz : z.l.a≠z.r.a) (j x y : ℕ) :
    stepKey (rev z) j y x=stepKey z j x y := by
  change 25*j+(if z.r.a<z.l.a then 5*y+x else 5*x+y)=
    25*j+(if z.l.a<z.r.a then 5*x+y else 5*y+x)
  split_ifs <;> omega

set_option maxHeartbeats 3000000 in
lemma Loc4.key (h : Loc4 s m u p) : key4 (back4 p)=key4 p := by
  unfold key4
  rw [show (back4 p).z=rev p.z from rfl,h.h.eqRev]
  exact revKey h.h.ne _ _ _

set_option maxHeartbeats 3000000 in
lemma Loc4.revD (h : Loc4 s m u p) : d4 (back4 p)=d4 p := by
  have he : rank (back4 p).z=rank p.z := by change rank (rev p.z)=_;unfold rank;rw [h.h.eqRev]
  unfold d4
  rw [h.key,he]

set_option maxHeartbeats 3000000 in
lemma Loc5.revPtr (h : Loc5 s m u w) : ptr (back5 w)=ptr w := by
  have he : key5 (back5 w)=key5 w := by
    unfold key5
    rw [show (back5 w).p=back4 w.p from rfl,h.h.key]
    exact revKey h.h.h.ne _ _ _
  simp only [ptr,he]

set_option maxHeartbeats 3000000 in
lemma Loc4.allowed (h : Loc4 s m u p) (g : Hard s m) :
    Sun.OG.allowed p.z p.x=true := by
  simp only [Sun.OG.allowed,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨h.l.2,(terminal g (h.h.slide h.l)).1⟩

set_option maxHeartbeats 3000000 in
lemma Loc4.ck (h : Loc4 s m u p) (g : Hard s m) (hs : p.z.l.a<p.z.r.a) :
    ck4 p=true := by
  have hi : index (encode p.z)<1604 := Nat.mod_lt _ (by decide)
  have hb := ok_tailCheck _ (Nat.zero_le _) hi
  simp only [tailCheck,(terminal g h.h).2,(h.h.sorted hs).2] at hb
  have hl := six hb h.l.1.1
  rw [h.allowed g] at hl
  change (false || _) = true at hl
  rw [Bool.or_eq_true] at hl
  have hr := six (hl.resolve_left (by decide)) h.r.1.1
  have ha : Sun.OG.allowed (rev p.z) p.y=true := h.back.allowed g
  rw [ha] at hr
  exact hr

set_option maxHeartbeats 3000000 in
lemma lower_D4 (g : Hard s m) (h : Loc4 s m u p) (hs : p.z.l.a<p.z.r.a)
    (hn : d4 p≠4) : ∃ (q : P4) (v : V), Loc4 s m v q ∧ d4 q<d4 p ∧ d4 p<4 := by
  have hp := h.ck g hs
  simp only [ck4,beq_iff_eq,hn,if_false,prune4,Bool.and_eq_true,Bool.or_eq_true] at hp
  have hc (k : ℕ) (hk : k≤1) (he : low4 p k=true) :
      ∃ (q : P4) (v : V), Loc4 s m v q ∧ d4 q<d4 p ∧ d4 p<4 := by
    obtain ⟨e,he',ht⟩ := h.transport g hk
    unfold low4 at he
    have hx := three he he'.1
    exact ⟨_,_,ht,Nat.blt_eq.mp hx,Nat.blt_eq.mp hp.1.2⟩
  rcases hp.2 with (e|e)|e
  · exact hc 0 (by decide) e
  · exact hc 1 (by decide) e
  obtain ⟨a,ha⟩ := h.more g
  have ht := six e ha.1.1
  simp only [Bool.or_eq_true,beq_iff_eq,Nat.blt_eq] at ht
  exact ⟨_,_,h.slide ha,ht.resolve_left ha.2,Nat.blt_eq.mp hp.1.2⟩

set_option maxHeartbeats 3000000 in
lemma live4 (g : Hard s m) (h : Loc4 s m u p) : d4 p=4 := by
  generalize he : d4 p=n
  induction n using Nat.strong_induction_on generalizing u p with
  | h n ih =>
    subst n
    by_contra hn
    obtain ⟨q,v,hq,hq',ht⟩ : ∃ (q : P4) (v : V), Loc4 s m v q ∧ d4 q<d4 p ∧ d4 p<4 := by
      rcases lt_or_gt_of_ne h.h.ne with a|a
      · exact lower_D4 g h a hn
      rw [←h.revD] at hn ⊢
      exact lower_D4 g h.back a hn
    have he := ih _ hq' hq rfl
    omega

end Sun.OG

namespace Sun.OG
open Sun.Geo

variable {s m : ℤ} {u v : V} {w : P5} {k e : ℕ}

set_option maxHeartbeats 3000000 in
lemma Loc5.next (h : Loc5 s m u w) (g : Hard s m) : next4 w.p w.x=true := by
  simp only [next4,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨h.l.2,live4 g (h.h.slide h.l)⟩

set_option maxHeartbeats 3000000 in
lemma Loc5.init (h : Loc5 s m u w) (g : Hard s m) : initial5 w=true := by
  simp only [initial5,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨live4 g h.h,h.next g⟩,h.back.next g⟩

set_option maxHeartbeats 3000000 in
lemma Loc5.ck (h : Loc5 s m u w) (g : Hard s m) (hs : w.p.z.l.a<w.p.z.r.a) :
    ck5 w=true := by
  have hb := h.h.ck g hs
  simp only [ck4,beq_iff_eq,live4 g h.h,if_true] at hb
  have hl := six hb h.l.1.1
  rw [h.next g] at hl
  rw [Bool.or_eq_true] at hl
  have hr := six (hl.resolve_left (by decide)) h.r.1.1
  have ha : next4 (back4 w.p) w.y=true := h.back.next g
  rw [ha] at hr
  exact hr

set_option maxHeartbeats 3000000 in
lemma Loc5.live (h : Loc5 s m u w) (g : Hard s m) (hs : w.p.z.l.a<w.p.z.r.a) :
    ptr w≠0 := by
  intro hn
  have hb := h.ck g hs
  simp only [ck5,beq_iff_eq,hn,if_true,Bool.or_eq_true] at hb
  have hk (k : ℕ) (ha : k≤1) (ht : low5 w k=true) : False := by
    obtain ⟨e,he,hy⟩ := h.transport g ha
    unfold low5 at ht
    have hx := three ht he.1
    rw [hy.init g] at hx
    contradiction
  rcases hb with a|a
  · exact hk 0 (by decide) a
  exact hk 1 (by decide) a

set_option maxHeartbeats 3000000 in
lemma Loc5.nonzero (h : Loc5 s m u w) (g : Hard s m) : ptr w≠0 := by
  rcases lt_or_gt_of_ne h.h.h.ne with a|a
  · exact h.live g a
  rw [←h.revPtr]
  exact h.back.live g a

def Axis (s m : ℤ) (u v : V) : Prop :=
  ∃ w, Loc5 s m u w ∧ w.p.z.l.a<w.p.z.r.a ∧ target w=v

set_option maxHeartbeats 3000000 in
lemma Loc5.axis (h : Loc5 s m u w) : Axis s m u (target w) := by
  rcases lt_or_gt_of_ne h.h.h.ne with a|a
  · exact ⟨w,h,a,rfl⟩
  exact ⟨_,h.back,a,by simp only [target,h.revPtr]⟩

set_option maxHeartbeats 3000000 in
lemma Loc5.checked (h : Loc5 s m u w) (g : Hard s m) (hs : w.p.z.l.a<w.p.z.r.a) :
    (admissible (target w)=true ∧ compatible w 0=true) ∧ compatible w 1=true := by
  have hn := h.nonzero g
  simpa only [ck5,beq_iff_eq,hn,if_false,Bool.and_eq_true] using h.ck g hs

set_option maxHeartbeats 3000000 in
lemma Axis.info (h : Axis s m u v) (g : Hard s m) :
    (v.a%3=0 ∧ v.b%3=2) ∧ v.c%3=1 ∧ Geo.norm v≤478934 := by
  obtain ⟨w,hw,hs,rfl⟩ := h
  have hr := (hw.checked g hs).1.1
  simp only [admissible,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
  exact ⟨hr.1.1,hr.1.2,by simpa only [Geo.norm,pow_two] using hr.2⟩

set_option maxHeartbeats 3000000 in
lemma Axis.move (h : Axis s m u v) (g : Hard s m) (hk : k≤1) :
    ∃ e y, Step3 u k e ∧ scale 3 y=G v k e ∧ Axis s m (jump3 u k e) y := by
  obtain ⟨w,hw,hs,rfl⟩ := h
  have hr := hw.checked g hs
  have hc : compatible w k=true := by interval_cases k;exact hr.1.2;exact hr.2
  obtain ⟨e,he,hy⟩ := hw.transport g hk
  unfold compatible at hc
  have hx := three hc he.1
  simp only [hy.init g,Bool.or_eq_true,beq_iff_eq,hy.nonzero g,Bool.not_true,
    Bool.false_eq_true,false_or,coherent,Bool.and_eq_true] at hx
  refine ⟨e,_,he,?_,hy.axis⟩
  have eq : mulG (target w) k e=G (target w) k e := by
    simp only [mulG,G,pre,rotate,beq_iff_eq]
  rw [←eq]
  generalize mulG (target w) k e=r at *
  cases r
  symm
  simp only [scale,V.mk.injEq]
  exact ⟨hx.1.1,hx.1.2,hx.2⟩

end Sun.OG

/- Cross products and divisibility. -/
namespace Sun.OG
open Sun.Geo

def skew (u v : V) : V :=
  ⟨u.b*v.c-u.c*v.b,u.c*v.a-u.a*v.c,u.a*v.b-u.b*v.a⟩

def dot (u v : V) : ℤ := u.a*v.a+u.b*v.b+u.c*v.c

set_option maxHeartbeats 3000000 in
lemma skew_zero (u v : V) : dot (skew u v) v=0 := by simp only [dot,skew];ring

set_option maxHeartbeats 3000000 in
lemma skew_scale (u v : V) : skew (scale 3 u) (scale 3 v)=scale 9 (skew u v) := by
  simp only [scale,skew,V.mk.injEq]
  constructor;ring
  constructor <;> ring

set_option maxHeartbeats 3000000 in
lemma skewG (u v : V) (k e : ℕ) :
    skew (G u k e) (G v k e)=scale (if k=0 then 3 else -3) (G (skew u v) k e) := by
  unfold G pre rotate
  split_ifs <;> simp only [T,scale,U,F,skew,V.mk.injEq] <;>
    (constructor;ring;constructor <;> ring)

variable {k e : ℕ} {u v x y z : V}
set_option maxHeartbeats 3000000 in
lemma skew_move (hx : scale 3 x=G u k e) (hy : scale 3 y=G v k e) :
    G (skew u v) k e=scale (if k=0 then 3 else -3) (skew x y) := by
  have he := skewG u v k e
  rw [←hx,←hy,skew_scale] at he
  generalize G (skew u v) k e=a at *
  generalize skew x y=b at *
  cases a;cases b
  split_ifs at * <;> simp only [scale,V.mk.injEq] at he ⊢ <;> omega

set_option maxHeartbeats 3000000 in
lemma scale_inj (d : ℤ) (hd : d≠0) (h : scale d u=scale d v) : u=v := by
  cases u;cases v
  simp only [scale,V.mk.injEq] at h ⊢
  exact ⟨mul_left_cancel₀ hd h.1,mul_left_cancel₀ hd h.2.1,mul_left_cancel₀ hd h.2.2⟩

set_option maxHeartbeats 3000000 in
lemma reduceG {d : ℤ} (hd : d≠0) (a : V)
    (h : scale d a=skew u v) (hx : scale 3 x=G u k e) (hy : scale 3 y=G v k e)
    (hz : scale d z=skew x y) :
    ((if k=0 then a.a else -a.a)+a.b+a.c)%3=0 := by
  have he := skew_move hx hy
  rw [←h,←hz,linScale (linG _ _)] at he
  have ha : G a k e=scale (if k=0 then 3 else -3) z := by
    apply scale_inj d hd
    rw [he]
    simp only [scale,V.mk.injEq]
    constructor;ring
    constructor <;> ring
  have hm := congrArg V.a ha
  unfold G pre rotate at hm
  split_ifs at * <;> simp only [T,F,U,scale] at hm <;> split_ifs at hm <;> (try dsimp at hm) <;> omega

set_option maxHeartbeats 3000000 in
lemma third {d : ℤ} (hd : d≠0) (h : scale d x=skew u v)
    (hv : v.a%3=0 ∧ v.b%3=2 ∧ v.c%3=1)
    (h0 : (x.a+x.b+x.c)%3=0) (h1 : (-x.a+x.b+x.c)%3=0) :
    scale 3 (divV 3 x)=x := by
  have ho : dot x v=0 := by
    apply mul_left_cancel₀ hd
    rw [mul_zero,←skew_zero u v,←h]
    simp only [dot,scale];ring
  have ha : v.a ≡ 0 [ZMOD 3] := hv.1
  have hb : v.b ≡ 2 [ZMOD 3] := hv.2.1
  have hc : v.c ≡ 1 [ZMOD 3] := hv.2.2
  have he : dot x v % 3=(x.a*0+x.b*2+x.c*1)%3 :=
    ((ha.mul_left x.a).add (hb.mul_left x.b)).add (hc.mul_left x.c)
  rw [ho] at he
  cases x
  simp only [scale,divV,V.mk.injEq] at he h0 h1 ⊢
  omega

set_option maxHeartbeats 3000000 in
lemma pow3_zero (x : ℤ) (h : ∀ j : ℕ, (3:ℤ)^j ∣ x) : x=0 := by
  by_contra hn
  have hp : ∀ j : ℕ, j<3^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ];omega
  have hd := Int.natAbs_dvd_natAbs.mpr (h x.natAbs)
  rw [Int.natAbs_pow] at hd
  have he : 3^x.natAbs ≤ x.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  exact (hp _).not_ge he

end Sun.OG

/- The primitive obstruction and the two conclusions. -/
namespace Sun.OG
open Sun.Geo

variable {s m : ℤ} {u v : V}

set_option maxHeartbeats 3000000 in
lemma Axis.power (g : Hard s m) (h : Axis s m u v) (j : ℕ) :
    ∃ x, scale (3^j) x=skew u v := by
  induction j generalizing u v with
  | zero =>
    refine ⟨skew u v,?_⟩
    simp [scale]
  | succ j ih =>
    obtain ⟨a,ha⟩ := ih h
    have hd : (3:ℤ)^j≠0 := by positivity
    have aux (k : ℕ) (hk : k≤1) : ((if k=0 then a.a else -a.a)+a.b+a.c)%3=0 := by
      obtain ⟨e,y,he,hy,ht⟩ := h.move g hk
      obtain ⟨z,hz⟩ := ih ht
      exact reduceG hd a ha he.2 hy hz
    obtain ⟨⟨e,f⟩,l,_⟩ := h.info g
    have hx := third hd ha ⟨e,f,l⟩ (aux 0 (by decide)) (aux 1 (by decide))
    refine ⟨divV 3 a,?_⟩
    calc
      _ = scale (3^j) (scale 3 (divV 3 a)) := by simp only [pow_succ,scale,mul_assoc]
      _ = _ := by rw [hx,ha]

set_option maxHeartbeats 3000000 in
lemma Axis.parallel (g : Hard s m) (h : Axis s m u v) :
    skew u v=⟨0,0,0⟩ := by
  have h0 (p : V → ℤ) (hp : ∀ d x, p (scale d x)=d*p x) : p (skew u v)=0 := by
    apply pow3_zero
    intro j
    obtain ⟨x,hx⟩ := h.power g j
    exact ⟨p x,by rw [←hx,hp]⟩
  exact congrArg₂ (fun a b : ℤ ↦ V.mk a b (skew u v).c) (h0 V.a (by intros;rfl))
    (h0 V.b (by intros;rfl)) |>.trans (congrArg (V.mk 0 0) (h0 V.c (by intros;rfl)))

set_option maxHeartbeats 3000000 in
lemma bezout (h : primitive u.a u.b u.c) : ∃ z, dot u z=1 := by
  let r := (Int.gcd u.a u.b : ℤ)
  have h1 : Int.gcd r u.c=1 := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    have hp' : (p:ℤ) ∣ (Int.gcd r u.c:ℤ) := by exact_mod_cast hd
    have hr : (p:ℤ) ∣ r := hp'.trans (Int.gcd_dvd_left _ _)
    exact h p hp (hr.trans (Int.gcd_dvd_left _ _)) (hr.trans (Int.gcd_dvd_right _ _))
      (hp'.trans (Int.gcd_dvd_right _ _))
  refine ⟨⟨Int.gcdA u.a u.b * Int.gcdA r u.c,Int.gcdB u.a u.b * Int.gcdA r u.c,
    Int.gcdB r u.c⟩,?_⟩
  have he := Int.gcd_eq_gcd_ab r u.c
  rw [h1,Nat.cast_one] at he
  have hz : r=u.a*Int.gcdA u.a u.b+u.b*Int.gcdB u.a u.b := Int.gcd_eq_gcd_ab _ _
  simp only [dot]
  rw [he,mul_comm r,show Int.gcdA r u.c * r=Int.gcdA r u.c *
    (u.a*Int.gcdA u.a u.b+u.b*Int.gcdB u.a u.b) by exact congrArg (Int.gcdA r u.c * ·) hz]
  ring

set_option maxHeartbeats 3000000 in
lemma bound (h : primitive u.a u.b u.c) (hs : skew u v=⟨0,0,0⟩)
    (hv : v.c%3=1) : Geo.norm u≤Geo.norm v := by
  obtain ⟨z,hz⟩ := bezout h
  have eq : scale (dot v z) u=v := by
    have e : scale (dot u z) v=v := by rw [hz];simp [scale]
    apply Eq.trans _ e
    simp only [skew,V.mk.injEq] at hs
    simp only [scale,dot,V.mk.injEq]
    obtain ⟨a,b,c⟩ := hs
    constructor
    · linear_combination z.b*c-z.c*b
    constructor
    · linear_combination z.c*a-z.a*c
    linear_combination z.a*b-z.b*a
  let d := dot v z
  have hn : d≠0 := by
    intro hd
    have hh := congrArg V.c eq
    change d*u.c=v.c at hh
    rw [hd,zero_mul] at hh
    omega
  have he : Geo.norm v=d^2*Geo.norm u := by
    exact (congrArg Geo.norm eq.symm).trans (by simp only [Geo.norm,scale,d];ring)
  rw [he]
  exact le_mul_of_one_le_left (by unfold Geo.norm;positivity) (by nlinarith [sq_pos_of_ne_zero hn])

set_option maxHeartbeats 3000000 in
lemma odd_grid (hb : Checked batch 0 790) : OddGrid := by
  intro s m hs ht hl hm h3 h5 h4 h
  obtain ⟨a,b,c,he,hp⟩ := h
  obtain ⟨u,hu⟩ := orient (d:=1) ht h3 hp (by simpa using he)
  have he' : Geo.norm u=m := by simpa [scale] using hu.hn
  obtain ⟨i,hi⟩ := choose_parity he' h4
  have hv : Realized s m u i :=
    ⟨he',by simpa using hu.h0,by simpa using hu.h1,by simpa using hu.h2,hi⟩
  by_contra hn
  have g : Hard s m := ⟨hs,ht,h5,hm,hn,hb⟩
  obtain ⟨z,hz⟩ := hv.locate h5
  obtain ⟨p,hp⟩ := hz.grow g
  obtain ⟨w,hw⟩ := hp.grow g
  obtain ⟨_,hc,hn⟩ := hw.axis.info g
  have hh := bound hu.hp (hw.axis.parallel g) hc
  omega

end Sun.OG

/- Geometric checks. Each of the 3,157 roots occurs once in the list. -/
namespace Sun.OG
def b0:Z 0:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b1:Z 1:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b2:Z 2:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b3:Z 3:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b4:Z 4:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b5:Z 5:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b6:Z 6:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b7:Z 7:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b8:Z 8:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b9:Z 9:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b10:Z 10:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b11:Z 11:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b12:Z 12:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b13:Z 13:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b14:Z 14:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b15:Z 15:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b16:Z 16:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b17:Z 17:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b18:Z 18:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b19:Z 19:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b20:Z 20:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b21:Z 21:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b22:Z 22:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b23:Z 23:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b24:Z 24:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b25:Z 25:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b26:Z 26:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b27:Z 27:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b28:Z 28:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b29:Z 29:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b30:Z 30:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b31:Z 31:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b32:Z 32:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b33:Z 33:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b34:Z 34:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b35:Z 35:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b36:Z 36:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b37:Z 37:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b38:Z 38:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b39:Z 39:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b40:Z 40:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b41:Z 41:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b42:Z 42:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b43:Z 43:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b44:Z 44:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b45:Z 45:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b46:Z 46:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b47:Z 47:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b48:Z 48:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b49:Z 49:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b50:Z 50:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b51:Z 51:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b52:Z 52:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b53:Z 53:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b54:Z 54:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b55:Z 55:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b56:Z 56:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b57:Z 57:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b58:Z 58:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b59:Z 59:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b60:Z 60:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b61:Z 61:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b62:Z 62:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b63:Z 63:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b64:Z 64:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b65:Z 65:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b66:Z 66:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b67:Z 67:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b68:Z 68:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b69:Z 69:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b70:Z 70:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b71:Z 71:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b72:Z 72:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b73:Z 73:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b74:Z 74:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b75:Z 75:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b76:Z 76:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b77:Z 77:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b78:Z 78:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b79:Z 79:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b80:Z 80:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b81:Z 81:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b82:Z 82:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b83:Z 83:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b84:Z 84:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b85:Z 85:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b86:Z 86:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b87:Z 87:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b88:Z 88:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b89:Z 89:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b90:Z 90:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b91:Z 91:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b92:Z 92:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b93:Z 93:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b94:Z 94:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b95:Z 95:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b96:Z 96:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b97:Z 97:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b98:Z 98:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b99:Z 99:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b100:Z 100:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b101:Z 101:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b102:Z 102:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b103:Z 103:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b104:Z 104:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b105:Z 105:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b106:Z 106:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b107:Z 107:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b108:Z 108:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b109:Z 109:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b110:Z 110:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b111:Z 111:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b112:Z 112:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b113:Z 113:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b114:Z 114:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b115:Z 115:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b116:Z 116:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b117:Z 117:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b118:Z 118:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b119:Z 119:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b120:Z 120:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b121:Z 121:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b122:Z 122:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b123:Z 123:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b124:Z 124:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b125:Z 125:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b126:Z 126:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b127:Z 127:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b128:Z 128:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b129:Z 129:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b130:Z 130:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b131:Z 131:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b132:Z 132:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b133:Z 133:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b134:Z 134:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b135:Z 135:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b136:Z 136:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b137:Z 137:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b138:Z 138:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b139:Z 139:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b140:Z 140:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b141:Z 141:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b142:Z 142:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b143:Z 143:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b144:Z 144:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b145:Z 145:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b146:Z 146:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b147:Z 147:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b148:Z 148:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b149:Z 149:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b150:Z 150:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b151:Z 151:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b152:Z 152:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b153:Z 153:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b154:Z 154:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b155:Z 155:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b156:Z 156:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b157:Z 157:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b158:Z 158:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b159:Z 159:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b160:Z 160:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b161:Z 161:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b162:Z 162:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b163:Z 163:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b164:Z 164:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b165:Z 165:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b166:Z 166:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b167:Z 167:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b168:Z 168:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b169:Z 169:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b170:Z 170:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b171:Z 171:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b172:Z 172:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b173:Z 173:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b174:Z 174:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b175:Z 175:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b176:Z 176:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b177:Z 177:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b178:Z 178:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b179:Z 179:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b180:Z 180:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b181:Z 181:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b182:Z 182:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b183:Z 183:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b184:Z 184:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b185:Z 185:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b186:Z 186:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b187:Z 187:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b188:Z 188:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b189:Z 189:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b190:Z 190:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b191:Z 191:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b192:Z 192:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b193:Z 193:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b194:Z 194:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b195:Z 195:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b196:Z 196:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b197:Z 197:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b198:Z 198:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b199:Z 199:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b200:Z 200:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b201:Z 201:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b202:Z 202:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b203:Z 203:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b204:Z 204:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b205:Z 205:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b206:Z 206:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b207:Z 207:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b208:Z 208:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b209:Z 209:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b210:Z 210:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b211:Z 211:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b212:Z 212:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b213:Z 213:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b214:Z 214:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b215:Z 215:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b216:Z 216:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b217:Z 217:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b218:Z 218:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b219:Z 219:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b220:Z 220:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b221:Z 221:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b222:Z 222:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b223:Z 223:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b224:Z 224:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b225:Z 225:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b226:Z 226:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b227:Z 227:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b228:Z 228:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b229:Z 229:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b230:Z 230:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b231:Z 231:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b232:Z 232:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b233:Z 233:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b234:Z 234:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b235:Z 235:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b236:Z 236:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b237:Z 237:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b238:Z 238:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b239:Z 239:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b240:Z 240:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b241:Z 241:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b242:Z 242:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b243:Z 243:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b244:Z 244:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b245:Z 245:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b246:Z 246:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b247:Z 247:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b248:Z 248:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b249:Z 249:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b250:Z 250:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b251:Z 251:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b252:Z 252:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b253:Z 253:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b254:Z 254:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b255:Z 255:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b256:Z 256:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b257:Z 257:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b258:Z 258:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b259:Z 259:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b260:Z 260:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b261:Z 261:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b262:Z 262:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b263:Z 263:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b264:Z 264:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b265:Z 265:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b266:Z 266:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b267:Z 267:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b268:Z 268:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b269:Z 269:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b270:Z 270:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b271:Z 271:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b272:Z 272:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b273:Z 273:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b274:Z 274:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b275:Z 275:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b276:Z 276:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b277:Z 277:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b278:Z 278:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b279:Z 279:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b280:Z 280:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b281:Z 281:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b282:Z 282:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b283:Z 283:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b284:Z 284:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b285:Z 285:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b286:Z 286:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b287:Z 287:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b288:Z 288:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b289:Z 289:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b290:Z 290:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b291:Z 291:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b292:Z 292:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b293:Z 293:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b294:Z 294:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b295:Z 295:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b296:Z 296:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b297:Z 297:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b298:Z 298:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b299:Z 299:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b300:Z 300:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b301:Z 301:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b302:Z 302:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b303:Z 303:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b304:Z 304:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b305:Z 305:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b306:Z 306:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b307:Z 307:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b308:Z 308:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b309:Z 309:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b310:Z 310:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b311:Z 311:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b312:Z 312:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b313:Z 313:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b314:Z 314:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b315:Z 315:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b316:Z 316:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b317:Z 317:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b318:Z 318:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b319:Z 319:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b320:Z 320:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b321:Z 321:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b322:Z 322:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b323:Z 323:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b324:Z 324:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b325:Z 325:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b326:Z 326:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b327:Z 327:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b328:Z 328:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b329:Z 329:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b330:Z 330:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b331:Z 331:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b332:Z 332:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b333:Z 333:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b334:Z 334:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b335:Z 335:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b336:Z 336:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b337:Z 337:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b338:Z 338:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b339:Z 339:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b340:Z 340:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b341:Z 341:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b342:Z 342:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b343:Z 343:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b344:Z 344:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b345:Z 345:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b346:Z 346:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b347:Z 347:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b348:Z 348:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b349:Z 349:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b350:Z 350:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b351:Z 351:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b352:Z 352:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b353:Z 353:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b354:Z 354:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b355:Z 355:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b356:Z 356:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b357:Z 357:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b358:Z 358:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b359:Z 359:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b360:Z 360:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b361:Z 361:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b362:Z 362:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b363:Z 363:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b364:Z 364:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b365:Z 365:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b366:Z 366:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b367:Z 367:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b368:Z 368:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b369:Z 369:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b370:Z 370:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b371:Z 371:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b372:Z 372:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b373:Z 373:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b374:Z 374:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b375:Z 375:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b376:Z 376:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b377:Z 377:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b378:Z 378:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b379:Z 379:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b380:Z 380:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b381:Z 381:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b382:Z 382:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b383:Z 383:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b384:Z 384:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b385:Z 385:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b386:Z 386:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b387:Z 387:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b388:Z 388:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b389:Z 389:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b390:Z 390:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b391:Z 391:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b392:Z 392:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b393:Z 393:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b394:Z 394:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b395:Z 395:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b396:Z 396:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b397:Z 397:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b398:Z 398:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b399:Z 399:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b400:Z 400:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b401:Z 401:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b402:Z 402:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b403:Z 403:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b404:Z 404:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b405:Z 405:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b406:Z 406:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b407:Z 407:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b408:Z 408:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b409:Z 409:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b410:Z 410:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b411:Z 411:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b412:Z 412:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b413:Z 413:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b414:Z 414:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b415:Z 415:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b416:Z 416:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b417:Z 417:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b418:Z 418:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b419:Z 419:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b420:Z 420:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b421:Z 421:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b422:Z 422:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b423:Z 423:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b424:Z 424:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b425:Z 425:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b426:Z 426:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b427:Z 427:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b428:Z 428:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b429:Z 429:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b430:Z 430:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b431:Z 431:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b432:Z 432:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b433:Z 433:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b434:Z 434:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b435:Z 435:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b436:Z 436:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b437:Z 437:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b438:Z 438:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b439:Z 439:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b440:Z 440:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b441:Z 441:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b442:Z 442:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b443:Z 443:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b444:Z 444:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b445:Z 445:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b446:Z 446:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b447:Z 447:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b448:Z 448:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b449:Z 449:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b450:Z 450:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b451:Z 451:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b452:Z 452:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b453:Z 453:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b454:Z 454:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b455:Z 455:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b456:Z 456:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b457:Z 457:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b458:Z 458:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b459:Z 459:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b460:Z 460:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b461:Z 461:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b462:Z 462:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b463:Z 463:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b464:Z 464:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b465:Z 465:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b466:Z 466:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b467:Z 467:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b468:Z 468:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b469:Z 469:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b470:Z 470:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b471:Z 471:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b472:Z 472:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b473:Z 473:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b474:Z 474:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b475:Z 475:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b476:Z 476:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b477:Z 477:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b478:Z 478:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b479:Z 479:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b480:Z 480:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b481:Z 481:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b482:Z 482:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b483:Z 483:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b484:Z 484:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b485:Z 485:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b486:Z 486:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b487:Z 487:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b488:Z 488:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b489:Z 489:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b490:Z 490:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b491:Z 491:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b492:Z 492:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b493:Z 493:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b494:Z 494:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b495:Z 495:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b496:Z 496:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b497:Z 497:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b498:Z 498:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b499:Z 499:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b500:Z 500:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b501:Z 501:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b502:Z 502:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b503:Z 503:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b504:Z 504:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b505:Z 505:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b506:Z 506:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b507:Z 507:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b508:Z 508:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b509:Z 509:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b510:Z 510:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b511:Z 511:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b512:Z 512:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b513:Z 513:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b514:Z 514:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b515:Z 515:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b516:Z 516:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b517:Z 517:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b518:Z 518:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b519:Z 519:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b520:Z 520:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b521:Z 521:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b522:Z 522:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b523:Z 523:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b524:Z 524:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b525:Z 525:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b526:Z 526:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b527:Z 527:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b528:Z 528:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b529:Z 529:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b530:Z 530:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b531:Z 531:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b532:Z 532:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b533:Z 533:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b534:Z 534:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b535:Z 535:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b536:Z 536:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b537:Z 537:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b538:Z 538:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b539:Z 539:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b540:Z 540:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b541:Z 541:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b542:Z 542:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b543:Z 543:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b544:Z 544:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b545:Z 545:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b546:Z 546:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b547:Z 547:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b548:Z 548:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b549:Z 549:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b550:Z 550:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b551:Z 551:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b552:Z 552:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b553:Z 553:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b554:Z 554:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b555:Z 555:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b556:Z 556:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b557:Z 557:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b558:Z 558:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b559:Z 559:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b560:Z 560:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b561:Z 561:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b562:Z 562:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b563:Z 563:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b564:Z 564:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b565:Z 565:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b566:Z 566:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b567:Z 567:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b568:Z 568:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b569:Z 569:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b570:Z 570:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b571:Z 571:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b572:Z 572:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b573:Z 573:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b574:Z 574:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b575:Z 575:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b576:Z 576:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b577:Z 577:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b578:Z 578:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b579:Z 579:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b580:Z 580:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b581:Z 581:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b582:Z 582:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b583:Z 583:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b584:Z 584:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b585:Z 585:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b586:Z 586:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b587:Z 587:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b588:Z 588:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b589:Z 589:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b590:Z 590:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b591:Z 591:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b592:Z 592:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b593:Z 593:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b594:Z 594:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b595:Z 595:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b596:Z 596:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b597:Z 597:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b598:Z 598:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b599:Z 599:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b600:Z 600:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b601:Z 601:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b602:Z 602:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b603:Z 603:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b604:Z 604:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b605:Z 605:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b606:Z 606:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b607:Z 607:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b608:Z 608:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b609:Z 609:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b610:Z 610:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b611:Z 611:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b612:Z 612:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b613:Z 613:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b614:Z 614:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b615:Z 615:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b616:Z 616:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b617:Z 617:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b618:Z 618:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b619:Z 619:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b620:Z 620:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b621:Z 621:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b622:Z 622:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b623:Z 623:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b624:Z 624:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b625:Z 625:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b626:Z 626:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b627:Z 627:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b628:Z 628:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b629:Z 629:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b630:Z 630:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b631:Z 631:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b632:Z 632:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b633:Z 633:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b634:Z 634:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b635:Z 635:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b636:Z 636:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b637:Z 637:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b638:Z 638:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b639:Z 639:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b640:Z 640:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b641:Z 641:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b642:Z 642:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b643:Z 643:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b644:Z 644:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b645:Z 645:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b646:Z 646:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b647:Z 647:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b648:Z 648:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b649:Z 649:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b650:Z 650:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b651:Z 651:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b652:Z 652:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b653:Z 653:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b654:Z 654:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b655:Z 655:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b656:Z 656:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b657:Z 657:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b658:Z 658:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b659:Z 659:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b660:Z 660:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b661:Z 661:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b662:Z 662:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b663:Z 663:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b664:Z 664:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b665:Z 665:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b666:Z 666:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b667:Z 667:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b668:Z 668:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b669:Z 669:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b670:Z 670:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b671:Z 671:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b672:Z 672:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b673:Z 673:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b674:Z 674:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b675:Z 675:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b676:Z 676:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b677:Z 677:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b678:Z 678:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b679:Z 679:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b680:Z 680:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b681:Z 681:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b682:Z 682:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b683:Z 683:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b684:Z 684:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b685:Z 685:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b686:Z 686:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b687:Z 687:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b688:Z 688:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b689:Z 689:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b690:Z 690:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b691:Z 691:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b692:Z 692:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b693:Z 693:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b694:Z 694:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b695:Z 695:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b696:Z 696:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b697:Z 697:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b698:Z 698:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b699:Z 699:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b700:Z 700:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b701:Z 701:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b702:Z 702:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b703:Z 703:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b704:Z 704:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b705:Z 705:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b706:Z 706:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b707:Z 707:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b708:Z 708:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b709:Z 709:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b710:Z 710:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b711:Z 711:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b712:Z 712:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b713:Z 713:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b714:Z 714:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b715:Z 715:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b716:Z 716:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b717:Z 717:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b718:Z 718:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b719:Z 719:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b720:Z 720:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b721:Z 721:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b722:Z 722:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b723:Z 723:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b724:Z 724:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b725:Z 725:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b726:Z 726:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b727:Z 727:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b728:Z 728:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b729:Z 729:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b730:Z 730:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b731:Z 731:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b732:Z 732:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b733:Z 733:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b734:Z 734:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b735:Z 735:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b736:Z 736:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b737:Z 737:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b738:Z 738:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b739:Z 739:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b740:Z 740:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b741:Z 741:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b742:Z 742:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b743:Z 743:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b744:Z 744:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b745:Z 745:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b746:Z 746:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b747:Z 747:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b748:Z 748:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b749:Z 749:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b750:Z 750:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b751:Z 751:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b752:Z 752:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b753:Z 753:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b754:Z 754:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b755:Z 755:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b756:Z 756:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b757:Z 757:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b758:Z 758:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b759:Z 759:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b760:Z 760:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b761:Z 761:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b762:Z 762:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b763:Z 763:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b764:Z 764:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b765:Z 765:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b766:Z 766:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b767:Z 767:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b768:Z 768:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b769:Z 769:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b770:Z 770:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b771:Z 771:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b772:Z 772:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b773:Z 773:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b774:Z 774:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b775:Z 775:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b776:Z 776:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b777:Z 777:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b778:Z 778:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b779:Z 779:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b780:Z 780:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b781:Z 781:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b782:Z 782:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b783:Z 783:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b784:Z 784:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b785:Z 785:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b786:Z 786:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b787:Z 787:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b788:Z 788:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
def b789:Z 789:=certParts (by decide +kernel) (by decide +kernel) (by decide +kernel)
end Sun.OG

namespace Sun.OG
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16000 in
lemma ok_batch : Checked batch 0 790 :=
(Q (Q (Q (Q (Q (Q (Q (Q (Q (C b0) (Q (C b1) (C b2))) (Q (C b3) (Q (C b4) (C b5)))) (Q (Q (C b6) (Q (C b7) (C b8))) (Q (C b9) (Q (C b10) (C b11))))) (Q (Q (Q (C b12) (Q (C b13) (C b14))) (Q (C b15) (Q (C b16) (C b17)))) (Q (Q (C b18) (Q (C b19) (C b20))) (Q (C b21) (Q (C b22) (C b23)))))) (Q (Q (Q (Q (C b24) (Q (C b25) (C b26))) (Q (C b27) (Q (C b28) (C b29)))) (Q (Q (C b30) (Q (C b31) (C b32))) (Q (C b33) (Q (C b34) (C b35))))) (Q (Q (Q (C b36) (Q (C b37) (C b38))) (Q (C b39) (Q (C b40) (C b41)))) (Q (Q (C b42) (Q (C b43) (C b44))) (Q (Q (C b45) (C b46)) (Q (C b47) (C b48))))))) (Q (Q (Q (Q (Q (C b49) (Q (C b50) (C b51))) (Q (C b52) (Q (C b53) (C b54)))) (Q (Q (C b55) (Q (C b56) (C b57))) (Q (C b58) (Q (C b59) (C b60))))) (Q (Q (Q (C b61) (Q (C b62) (C b63))) (Q (C b64) (Q (C b65) (C b66)))) (Q (Q (C b67) (Q (C b68) (C b69))) (Q (C b70) (Q (C b71) (C b72)))))) (Q (Q (Q (Q (C b73) (Q (C b74) (C b75))) (Q (C b76) (Q (C b77) (C b78)))) (Q (Q (C b79) (Q (C b80) (C b81))) (Q (C b82) (Q (C b83) (C b84))))) (Q (Q (Q (C b85) (Q (C b86) (C b87))) (Q (C b88) (Q (C b89) (C b90)))) (Q (Q (C b91) (Q (C b92) (C b93))) (Q (Q (C b94) (C b95)) (Q (C b96) (C b97)))))))) (Q (Q (Q (Q (Q (Q (C b98) (Q (C b99) (C b100))) (Q (C b101) (Q (C b102) (C b103)))) (Q (Q (C b104) (Q (C b105) (C b106))) (Q (C b107) (Q (C b108) (C b109))))) (Q (Q (Q (C b110) (Q (C b111) (C b112))) (Q (C b113) (Q (C b114) (C b115)))) (Q (Q (C b116) (Q (C b117) (C b118))) (Q (C b119) (Q (C b120) (C b121)))))) (Q (Q (Q (Q (C b122) (Q (C b123) (C b124))) (Q (C b125) (Q (C b126) (C b127)))) (Q (Q (C b128) (Q (C b129) (C b130))) (Q (C b131) (Q (C b132) (C b133))))) (Q (Q (Q (C b134) (Q (C b135) (C b136))) (Q (C b137) (Q (C b138) (C b139)))) (Q (Q (C b140) (Q (C b141) (C b142))) (Q (Q (C b143) (C b144)) (Q (C b145) (C b146))))))) (Q (Q (Q (Q (Q (C b147) (Q (C b148) (C b149))) (Q (C b150) (Q (C b151) (C b152)))) (Q (Q (C b153) (Q (C b154) (C b155))) (Q (C b156) (Q (C b157) (C b158))))) (Q (Q (Q (C b159) (Q (C b160) (C b161))) (Q (C b162) (Q (C b163) (C b164)))) (Q (Q (C b165) (Q (C b166) (C b167))) (Q (Q (C b168) (C b169)) (Q (C b170) (C b171)))))) (Q (Q (Q (Q (C b172) (Q (C b173) (C b174))) (Q (C b175) (Q (C b176) (C b177)))) (Q (Q (C b178) (Q (C b179) (C b180))) (Q (C b181) (Q (C b182) (C b183))))) (Q (Q (Q (C b184) (Q (C b185) (C b186))) (Q (C b187) (Q (C b188) (C b189)))) (Q (Q (C b190) (Q (C b191) (C b192))) (Q (Q (C b193) (C b194)) (Q (C b195) (C b196))))))))) (Q (Q (Q (Q (Q (Q (Q (C b197) (Q (C b198) (C b199))) (Q (C b200) (Q (C b201) (C b202)))) (Q (Q (C b203) (Q (C b204) (C b205))) (Q (C b206) (Q (C b207) (C b208))))) (Q (Q (Q (C b209) (Q (C b210) (C b211))) (Q (C b212) (Q (C b213) (C b214)))) (Q (Q (C b215) (Q (C b216) (C b217))) (Q (C b218) (Q (C b219) (C b220)))))) (Q (Q (Q (Q (C b221) (Q (C b222) (C b223))) (Q (C b224) (Q (C b225) (C b226)))) (Q (Q (C b227) (Q (C b228) (C b229))) (Q (C b230) (Q (C b231) (C b232))))) (Q (Q (Q (C b233) (Q (C b234) (C b235))) (Q (C b236) (Q (C b237) (C b238)))) (Q (Q (C b239) (Q (C b240) (C b241))) (Q (Q (C b242) (C b243)) (Q (C b244) (C b245))))))) (Q (Q (Q (Q (Q (C b246) (Q (C b247) (C b248))) (Q (C b249) (Q (C b250) (C b251)))) (Q (Q (C b252) (Q (C b253) (C b254))) (Q (C b255) (Q (C b256) (C b257))))) (Q (Q (Q (C b258) (Q (C b259) (C b260))) (Q (C b261) (Q (C b262) (C b263)))) (Q (Q (C b264) (Q (C b265) (C b266))) (Q (Q (C b267) (C b268)) (Q (C b269) (C b270)))))) (Q (Q (Q (Q (C b271) (Q (C b272) (C b273))) (Q (C b274) (Q (C b275) (C b276)))) (Q (Q (C b277) (Q (C b278) (C b279))) (Q (C b280) (Q (C b281) (C b282))))) (Q (Q (Q (C b283) (Q (C b284) (C b285))) (Q (C b286) (Q (C b287) (C b288)))) (Q (Q (C b289) (Q (C b290) (C b291))) (Q (Q (C b292) (C b293)) (Q (C b294) (C b295)))))))) (Q (Q (Q (Q (Q (Q (C b296) (Q (C b297) (C b298))) (Q (C b299) (Q (C b300) (C b301)))) (Q (Q (C b302) (Q (C b303) (C b304))) (Q (C b305) (Q (C b306) (C b307))))) (Q (Q (Q (C b308) (Q (C b309) (C b310))) (Q (C b311) (Q (C b312) (C b313)))) (Q (Q (C b314) (Q (C b315) (C b316))) (Q (C b317) (Q (C b318) (C b319)))))) (Q (Q (Q (Q (C b320) (Q (C b321) (C b322))) (Q (C b323) (Q (C b324) (C b325)))) (Q (Q (C b326) (Q (C b327) (C b328))) (Q (C b329) (Q (C b330) (C b331))))) (Q (Q (Q (C b332) (Q (C b333) (C b334))) (Q (C b335) (Q (C b336) (C b337)))) (Q (Q (C b338) (Q (C b339) (C b340))) (Q (Q (C b341) (C b342)) (Q (C b343) (C b344))))))) (Q (Q (Q (Q (Q (C b345) (Q (C b346) (C b347))) (Q (C b348) (Q (C b349) (C b350)))) (Q (Q (C b351) (Q (C b352) (C b353))) (Q (C b354) (Q (C b355) (C b356))))) (Q (Q (Q (C b357) (Q (C b358) (C b359))) (Q (C b360) (Q (C b361) (C b362)))) (Q (Q (C b363) (Q (C b364) (C b365))) (Q (Q (C b366) (C b367)) (Q (C b368) (C b369)))))) (Q (Q (Q (Q (C b370) (Q (C b371) (C b372))) (Q (C b373) (Q (C b374) (C b375)))) (Q (Q (C b376) (Q (C b377) (C b378))) (Q (C b379) (Q (C b380) (C b381))))) (Q (Q (Q (C b382) (Q (C b383) (C b384))) (Q (C b385) (Q (C b386) (C b387)))) (Q (Q (C b388) (Q (C b389) (C b390))) (Q (Q (C b391) (C b392)) (Q (C b393) (C b394)))))))))) (Q (Q (Q (Q (Q (Q (Q (Q (C b395) (Q (C b396) (C b397))) (Q (C b398) (Q (C b399) (C b400)))) (Q (Q (C b401) (Q (C b402) (C b403))) (Q (C b404) (Q (C b405) (C b406))))) (Q (Q (Q (C b407) (Q (C b408) (C b409))) (Q (C b410) (Q (C b411) (C b412)))) (Q (Q (C b413) (Q (C b414) (C b415))) (Q (C b416) (Q (C b417) (C b418)))))) (Q (Q (Q (Q (C b419) (Q (C b420) (C b421))) (Q (C b422) (Q (C b423) (C b424)))) (Q (Q (C b425) (Q (C b426) (C b427))) (Q (C b428) (Q (C b429) (C b430))))) (Q (Q (Q (C b431) (Q (C b432) (C b433))) (Q (C b434) (Q (C b435) (C b436)))) (Q (Q (C b437) (Q (C b438) (C b439))) (Q (Q (C b440) (C b441)) (Q (C b442) (C b443))))))) (Q (Q (Q (Q (Q (C b444) (Q (C b445) (C b446))) (Q (C b447) (Q (C b448) (C b449)))) (Q (Q (C b450) (Q (C b451) (C b452))) (Q (C b453) (Q (C b454) (C b455))))) (Q (Q (Q (C b456) (Q (C b457) (C b458))) (Q (C b459) (Q (C b460) (C b461)))) (Q (Q (C b462) (Q (C b463) (C b464))) (Q (C b465) (Q (C b466) (C b467)))))) (Q (Q (Q (Q (C b468) (Q (C b469) (C b470))) (Q (C b471) (Q (C b472) (C b473)))) (Q (Q (C b474) (Q (C b475) (C b476))) (Q (C b477) (Q (C b478) (C b479))))) (Q (Q (Q (C b480) (Q (C b481) (C b482))) (Q (C b483) (Q (C b484) (C b485)))) (Q (Q (C b486) (Q (C b487) (C b488))) (Q (Q (C b489) (C b490)) (Q (C b491) (C b492)))))))) (Q (Q (Q (Q (Q (Q (C b493) (Q (C b494) (C b495))) (Q (C b496) (Q (C b497) (C b498)))) (Q (Q (C b499) (Q (C b500) (C b501))) (Q (C b502) (Q (C b503) (C b504))))) (Q (Q (Q (C b505) (Q (C b506) (C b507))) (Q (C b508) (Q (C b509) (C b510)))) (Q (Q (C b511) (Q (C b512) (C b513))) (Q (C b514) (Q (C b515) (C b516)))))) (Q (Q (Q (Q (C b517) (Q (C b518) (C b519))) (Q (C b520) (Q (C b521) (C b522)))) (Q (Q (C b523) (Q (C b524) (C b525))) (Q (C b526) (Q (C b527) (C b528))))) (Q (Q (Q (C b529) (Q (C b530) (C b531))) (Q (C b532) (Q (C b533) (C b534)))) (Q (Q (C b535) (Q (C b536) (C b537))) (Q (Q (C b538) (C b539)) (Q (C b540) (C b541))))))) (Q (Q (Q (Q (Q (C b542) (Q (C b543) (C b544))) (Q (C b545) (Q (C b546) (C b547)))) (Q (Q (C b548) (Q (C b549) (C b550))) (Q (C b551) (Q (C b552) (C b553))))) (Q (Q (Q (C b554) (Q (C b555) (C b556))) (Q (C b557) (Q (C b558) (C b559)))) (Q (Q (C b560) (Q (C b561) (C b562))) (Q (Q (C b563) (C b564)) (Q (C b565) (C b566)))))) (Q (Q (Q (Q (C b567) (Q (C b568) (C b569))) (Q (C b570) (Q (C b571) (C b572)))) (Q (Q (C b573) (Q (C b574) (C b575))) (Q (C b576) (Q (C b577) (C b578))))) (Q (Q (Q (C b579) (Q (C b580) (C b581))) (Q (C b582) (Q (C b583) (C b584)))) (Q (Q (C b585) (Q (C b586) (C b587))) (Q (Q (C b588) (C b589)) (Q (C b590) (C b591))))))))) (Q (Q (Q (Q (Q (Q (Q (C b592) (Q (C b593) (C b594))) (Q (C b595) (Q (C b596) (C b597)))) (Q (Q (C b598) (Q (C b599) (C b600))) (Q (C b601) (Q (C b602) (C b603))))) (Q (Q (Q (C b604) (Q (C b605) (C b606))) (Q (C b607) (Q (C b608) (C b609)))) (Q (Q (C b610) (Q (C b611) (C b612))) (Q (C b613) (Q (C b614) (C b615)))))) (Q (Q (Q (Q (C b616) (Q (C b617) (C b618))) (Q (C b619) (Q (C b620) (C b621)))) (Q (Q (C b622) (Q (C b623) (C b624))) (Q (C b625) (Q (C b626) (C b627))))) (Q (Q (Q (C b628) (Q (C b629) (C b630))) (Q (C b631) (Q (C b632) (C b633)))) (Q (Q (C b634) (Q (C b635) (C b636))) (Q (Q (C b637) (C b638)) (Q (C b639) (C b640))))))) (Q (Q (Q (Q (Q (C b641) (Q (C b642) (C b643))) (Q (C b644) (Q (C b645) (C b646)))) (Q (Q (C b647) (Q (C b648) (C b649))) (Q (C b650) (Q (C b651) (C b652))))) (Q (Q (Q (C b653) (Q (C b654) (C b655))) (Q (C b656) (Q (C b657) (C b658)))) (Q (Q (C b659) (Q (C b660) (C b661))) (Q (Q (C b662) (C b663)) (Q (C b664) (C b665)))))) (Q (Q (Q (Q (C b666) (Q (C b667) (C b668))) (Q (C b669) (Q (C b670) (C b671)))) (Q (Q (C b672) (Q (C b673) (C b674))) (Q (C b675) (Q (C b676) (C b677))))) (Q (Q (Q (C b678) (Q (C b679) (C b680))) (Q (C b681) (Q (C b682) (C b683)))) (Q (Q (C b684) (Q (C b685) (C b686))) (Q (Q (C b687) (C b688)) (Q (C b689) (C b690)))))))) (Q (Q (Q (Q (Q (Q (C b691) (Q (C b692) (C b693))) (Q (C b694) (Q (C b695) (C b696)))) (Q (Q (C b697) (Q (C b698) (C b699))) (Q (C b700) (Q (C b701) (C b702))))) (Q (Q (Q (C b703) (Q (C b704) (C b705))) (Q (C b706) (Q (C b707) (C b708)))) (Q (Q (C b709) (Q (C b710) (C b711))) (Q (C b712) (Q (C b713) (C b714)))))) (Q (Q (Q (Q (C b715) (Q (C b716) (C b717))) (Q (C b718) (Q (C b719) (C b720)))) (Q (Q (C b721) (Q (C b722) (C b723))) (Q (C b724) (Q (C b725) (C b726))))) (Q (Q (Q (C b727) (Q (C b728) (C b729))) (Q (C b730) (Q (C b731) (C b732)))) (Q (Q (C b733) (Q (C b734) (C b735))) (Q (Q (C b736) (C b737)) (Q (C b738) (C b739))))))) (Q (Q (Q (Q (Q (C b740) (Q (C b741) (C b742))) (Q (C b743) (Q (C b744) (C b745)))) (Q (Q (C b746) (Q (C b747) (C b748))) (Q (C b749) (Q (C b750) (C b751))))) (Q (Q (Q (C b752) (Q (C b753) (C b754))) (Q (C b755) (Q (C b756) (C b757)))) (Q (Q (C b758) (Q (C b759) (C b760))) (Q (Q (C b761) (C b762)) (Q (C b763) (C b764)))))) (Q (Q (Q (Q (C b765) (Q (C b766) (C b767))) (Q (C b768) (Q (C b769) (C b770)))) (Q (Q (C b771) (Q (C b772) (C b773))) (Q (C b774) (Q (C b775) (C b776))))) (Q (Q (Q (C b777) (Q (C b778) (C b779))) (Q (C b780) (Q (C b781) (C b782)))) (Q (Q (C b783) (Q (C b784) (C b785))) (Q (Q (C b786) (C b787)) (Q (C b788) (C b789)))))))))))
end Sun.OG

theorem OMA.solution : type_of% @OMA.S_oeis_a273432.main :=
  ⟨Sun.first_finish (Sun.first_of_grids (Sun.OG.odd_grid Sun.OG.ok_batch) Sun.Geo.even_grid),
    Sun.Bits.clause_two⟩
