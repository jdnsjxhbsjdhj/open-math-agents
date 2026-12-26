import OMAReductions.R_oeis_a359337_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @Pampasgras
-- The exact tie step for every row below 1498, by a kernel computation with packed rows.
-- The split of that step into live positions and a tie at the next prime is due to @qtyan0721.

namespace A359
open Finset Polynomial

/-- prime number `i`, counted from 0 -/
noncomputable def q (i : ℕ) : ℕ := Nat.nth Nat.Prime i

/-- the row with `n` factors, of sizes 3, 4, ..., n+2 -/
noncomputable def B (n : ℕ) : ℕ[X] :=
  ∏ k ∈ range n, ∑ i ∈ range (k+3), (X : ℕ[X]) ^ Nat.nth Nat.Prime i

end A359

/-! Packed-lane engine for the finite rows: definitions only. A row of coefficients is one number with 92 bits per lane. -/

namespace A359.Fin

/-- lane modulus `2^92` and guard bit `2^91` -/
def BB : ℕ := 4951760157141521099596496896
def HB : ℕ := 2475880078570760549798248448

/-- one row of the table: prime, lanes dropped, bits dropped, start of the window -/
abbrev Row := ℕ × ℕ × ℕ × ℕ

/-- packed sum of the first primes, one prime more -/
noncomputable def nS (S p : ℕ) : ℕ := Nat.add S (Nat.shiftLeft 1 (Nat.mul 92 p))

/-- multiply by the next factor, drop `t` lanes and `e` bits per lane (`M` has a one in every lane) -/
noncomputable def stp (M A S t e : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.mul A S) (Nat.add (Nat.mul 92 t) e))
    (Nat.mul M (Nat.sub (Nat.pow 2 (Nat.sub 92 e)) 1))

noncomputable def runA (M : ℕ) (l : List Row) : ℕ → ℕ → ℕ :=
  List.rec (fun A _ => A) (fun r _ ih A S => ih (stp M A (nS S r.1) r.2.1 r.2.2.1) (nS S r.1)) l

noncomputable def runS (l : List Row) : ℕ → ℕ :=
  List.rec (fun S => S) (fun r _ ih S => ih (nS S r.1)) l

/-- `l` lanes equal to one, cut from `Rb` which has `2^21` -/
noncomputable def rp (Rb l : ℕ) : ℕ := Nat.shiftRight Rb (Nat.mul 92 (Nat.sub 2097152 l))

/-- all lanes of `Y` under `R` are at most `c` -/
noncomputable def cbd (Y R c : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.add Y (Nat.mul (Nat.sub (Nat.sub HB 1) c) R)) (Nat.mul HB R)) 0

/-- the lanes of `Y` under `R'` are at most those of `X` -/
noncomputable def cmp (X Y R R' : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add X (Nat.mul HB R)) Y) (Nat.mul HB R')) (Nat.mul HB R')

/-- lanes `i` and `i+2` of `w` differ by at least `c`, for every lane `i` under `R'` -/
noncomputable def sep (w R R' c : ℕ) : Bool :=
  Nat.beq (Nat.add
      (Nat.land (Nat.sub (Nat.add w (Nat.mul HB R)) (Nat.add (Nat.shiftRight w 184) (Nat.mul c R))) (Nat.mul HB R'))
      (Nat.land (Nat.sub (Nat.add (Nat.shiftRight w 184) (Nat.mul HB R)) (Nat.add w (Nat.mul c R))) (Nat.mul HB R')))
    (Nat.mul HB R')

/-- products of the primes up to 113 and up to 7 -/
def PP : ℕ := 31610054640417607788145206291543662493274686990

/-- for `7 ≤ p`: `q` is the first prime after `p` (gcd with the product of the small primes) -/
noncomputable def pch (P p q : ℕ) : Bool :=
  and (Nat.beq (Nat.gcd q P) 1)
    (Nat.rec true (fun i b => and b (Nat.ble 2 (Nat.gcd (Nat.succ (Nat.add p i)) P))) (Nat.sub (Nat.sub q p) 1))
noncomputable def pchk (p q : ℕ) : Bool :=
  and (Nat.ble (Nat.succ p) q) <|
  or (and (Nat.ble 7 p) (and (Nat.ble q 120) (pch 210 p q)))
    (and (Nat.ble 113 p) (and (Nat.ble q 16128) (pch PP p q)))

noncomputable def mid (w Lw : ℕ) : ℕ :=
  Nat.sub (Nat.mod (Nat.shiftRight w (Nat.mul 92 (Nat.div Lw 2))) BB)
    (Nat.sub (Nat.mod (Nat.shiftRight w (Nat.mul 92 (Nat.div Lw 2))) BB)
      (Nat.mod (Nat.shiftRight w (Nat.mul 92 (Nat.add (Nat.div Lw 2) 1))) BB))

noncomputable def nE (k E e : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul k E) (Nat.mul 2 (Nat.sub (Nat.pow 2 e) 1))) (Nat.pow 2 e)
noncomputable def nF (k F e : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul k F) (Nat.pow 2 e)) 1
noncomputable def nm (a : ℕ) : ℕ := Nat.add a (Nat.div a 16)
noncomputable def win (A l Lw : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight A (Nat.mul 92 l)) (Nat.shiftLeft 1 (Nat.mul 92 Lw))
noncomputable def gapX (m E e : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul 2 (Nat.add m E)) (Nat.pow 2 e)) 1
noncomputable def gapY (F e : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul 2 F) (Nat.pow 2 e)) 1

/-- the product fits: nothing is lost by dropping lanes, no lane overflows -/
noncomputable def okT (T L t k m e : ℕ) : Bool :=
  and (Nat.beq (Nat.mod T (Nat.shiftLeft 1 (Nat.mul 92 t))) 0) <|
  and (Nat.beq (Nat.shiftRight T (Nat.mul 92 (Nat.add L t))) 0) <|
  and (Nat.ble (Nat.succ (Nat.mul k m)) BB) <|
  and (Nat.ble e 92) (Nat.ble L 2097152)

/-- `A` is the new row, `w` its window, `a` the smaller of the two middle lanes; `E'`, `X`, `Y` the error terms -/
noncomputable def okR (Rb L Lw Lh A w a l mb E' X Y : ℕ) : Bool :=
  and (sep w (rp Rb Lw) (rp Rb (Nat.sub Lw 2)) (Nat.succ E')) <|
  and (Nat.ble (Nat.mul 4 mb) HB) <|
  and (Nat.ble (Nat.add (Nat.mul 2 mb) (Nat.add (Nat.mul 2 E') (Nat.add Y 1))) HB) <|
  and (Nat.ble (Nat.add E' (Nat.add X 1)) a) <|
  and (Nat.ble (Nat.succ (nm a)) HB) <|
  and (Nat.ble L (Nat.add l (Nat.add Lw Lh))) <|
  and (Nat.ble l 2097152) <| and (Nat.ble Lw 2097152) <| and (Nat.ble Lh 2097152) <| and (Nat.ble 4 Lw) <|
  and (cbd w (rp Rb Lw) (nm a)) <|
  and (cmp (Nat.add (Nat.shiftRight w 92) (Nat.shiftRight w 184))
    (Nat.add (Nat.add w (Nat.shiftRight w 276)) (Nat.mul (Nat.add (Nat.mul 2 E') (Nat.add Y 1)) (rp Rb Lw)))
    (rp Rb Lw) (rp Rb (Nat.sub Lw 3))) <|
  and (cbd A (rp Rb l) (Nat.sub a (Nat.add E' (Nat.add X 1))))
    (cbd (Nat.shiftRight A (Nat.mul 92 (Nat.add l Lw))) (rp Rb Lh) (Nat.sub a (Nat.add E' (Nat.add X 1))))

/-- one row with all its checks; the old row is number `n`, so the new factor has `k = n + 3` terms -/
noncomputable def okRow (Rb L Lw Lh A S p n E m F q t e l : ℕ) : Bool :=
  and (pchk p q) <|
  and (okT (Nat.mul A S) L t (Nat.add n 3) m e)
    (okR Rb L Lw Lh (stp (rp Rb L) A S t e) (win (stp (rp Rb L) A S t e) l Lw)
      (mid (win (stp (rp Rb L) A S t e) l Lw) Lw) l
      (Nat.div (Nat.mul (Nat.add n 3) m) (Nat.pow 2 e)) (nE (Nat.add n 3) E e) (gapX m E e) (gapY F e))

/-- the final test of a chunk: the stored numbers `Af`, `Sf` and the bounds for the next chunk -/
noncomputable def okEnd (Af Sf pf nf Ef mf Ff A S p n E m F : ℕ) : Bool :=
  and (Nat.beq A Af) <| and (Nat.beq S Sf) <| and (Nat.beq p pf) <| and (Nat.beq n nf) <|
  and (Nat.ble E Ef) <| and (Nat.ble m mf) (Nat.ble F Ff)

noncomputable def chk (Rb L Lw Lh Af Sf pf nf Ef mf Ff : ℕ) (rows : List Row) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (fun A S p n E m F => okEnd Af Sf pf nf Ef mf Ff A S p n E m F)
    (fun r _ ih A S p n E m F =>
      and (okRow Rb L Lw Lh A (nS S r.1) p n E m F r.1 r.2.1 r.2.2.1 r.2.2.2)
        (ih (stp (rp Rb L) A (nS S r.1) r.2.1 r.2.2.1) (nS S r.1) r.1 (Nat.succ n)
          (nE (Nat.add n 3) E r.2.2.1)
          (nm (mid (win (stp (rp Rb L) A (nS S r.1) r.2.1 r.2.2.1) r.2.2.2 Lw) Lw))
          (nF (Nat.add n 3) F r.2.2.1))) rows

/-- a new bound `F` for the four-term differences of the whole row -/
noncomputable def phk (Rb L A E m f F : ℕ) : Bool :=
  and (Nat.beq (Nat.shiftRight A (Nat.mul 92 (Nat.sub L 3))) 0) <|
  and (Nat.ble 3 L) <| and (Nat.ble L 2097152) <|
  and (Nat.ble (Nat.succ (Nat.add (Nat.mul 2 m) f)) HB) <|
  and (Nat.ble (Nat.add f (Nat.mul 2 E)) F) <|
  and (cmp (Nat.add (Nat.add (Nat.shiftLeft A 276) A) (Nat.mul f (rp Rb L)))
    (Nat.add (Nat.shiftRight (Nat.shiftLeft A 276) 92) (Nat.shiftRight (Nat.shiftLeft A 276) 184)) (rp Rb L) (rp Rb L))
    (cmp (Nat.add (Nat.add (Nat.shiftRight (Nat.shiftLeft A 276) 92) (Nat.shiftRight (Nat.shiftLeft A 276) 184))
      (Nat.mul f (rp Rb L))) (Nat.add (Nat.shiftLeft A 276) A) (rp Rb L) (rp Rb L))

/-! Blocks: several rows with one product. `D` holds the lanes of the exact product near the window. -/

/-- a block: its primes, lanes dropped, bits dropped, start of the window, sum of its primes, bounds for the
lanes inside and outside the window of the row it starts from -/
abbrev Block := List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def pS (l : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (fun _ P => P) (fun p _ ih S P => ih (nS S p) (Nat.mul P (nS S p))) l
noncomputable def lS (l : List ℕ) : ℕ → ℕ :=
  List.rec (fun S => S) (fun p _ ih S => ih (nS S p)) l

/-- the row the block starts from: length, lanes inside the window at most `m1`, outside at most `th` -/
noncomputable def okS (Rb L Lw Lh A l m m1 th : ℕ) : Bool :=
  and (Nat.beq (Nat.shiftRight A (Nat.mul 92 L)) 0) <|
  and (Nat.ble L (Nat.add l (Nat.add Lw Lh))) <|
  and (Nat.ble l 2097152) <| and (Nat.ble Lw 2097152) <| and (Nat.ble Lh 2097152) <|
  and (Nat.ble m HB) <| and (Nat.ble (Nat.succ m1) HB) <| and (Nat.ble th m1) <|
  and (cbd (win A l Lw) (rp Rb Lw) m1) <|
  and (cbd A (rp Rb l) th) (cbd (Nat.shiftRight A (Nat.mul 92 (Nat.add l Lw))) (rp Rb Lh) th)

/-- one window: `mb` bounds the lanes, four-term differences above `d`, middle lanes above `out` -/
noncomputable def okW (Rb Lx w mb d out c : ℕ) : Bool :=
  and (sep w (rp Rb Lx) (rp Rb (Nat.sub Lx 2)) c) <|
  and (Nat.ble (Nat.add (Nat.mul 2 mb) d) HB) <| and (Nat.ble 1 d) <|
  and (Nat.ble 4 Lx) <| and (Nat.ble Lx 2097152) <|
  and (Nat.ble (Nat.succ out) (mid w Lx))
    (cmp (Nat.add (Nat.shiftRight w 92) (Nat.shiftRight w 184))
      (Nat.add (Nat.add w (Nat.shiftRight w 276)) (Nat.mul d (rp Rb Lx))) (rp Rb Lx) (rp Rb (Nat.sub Lx 3)))

noncomputable def okB (Rb Lw Q E m1 th F : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (fun _ _ _ _ _ _ => true)
    (fun p' _ ih D S p n K q =>
      and (pchk p p') <| and (Nat.ble (Nat.add q p') Q) <|
      and (okW Rb (Nat.add Lw (Nat.add q p')) (win (Nat.mul D (nS S p')) Q (Nat.add Lw (Nat.add q p')))
          (Nat.mul (Nat.mul K (Nat.add n 3)) m1)
          (Nat.succ (Nat.add (Nat.mul 2 (Nat.mul (Nat.mul K (Nat.add n 3)) E)) (Nat.mul 2 (Nat.mul K F))))
          (Nat.add (Nat.mul (Nat.mul K (Nat.add n 3)) (Nat.add th E)) (Nat.mul 2 (Nat.mul K (Nat.add m1 E))))
          (Nat.succ (Nat.mul (Nat.mul K (Nat.add n 3)) E)))
        (ih (Nat.mul D (nS S p')) (nS S p') p' (Nat.succ n) (Nat.mul K (Nat.add n 3)) (Nat.add q p'))) l

noncomputable def lp (l : List ℕ) (p : ℕ) : ℕ := List.rec (fun p => p) (fun p' _ ih _ => ih p') l p
noncomputable def lK (l : List ℕ) : ℕ → ℕ → ℕ :=
  List.rec (fun _ K => K) (fun _ _ ih n K => ih (Nat.succ n) (Nat.mul K (Nat.add n 3))) l
noncomputable def lN (l : List ℕ) : ℕ → ℕ := List.rec (fun n => n) (fun _ _ ih n => ih (Nat.succ n)) l

noncomputable def okBlock (Rb L Lw Lh A S p n E m F : ℕ) (b : List ℕ) (t e l Q m1 th : ℕ) : Bool :=
  and (okS Rb L Lw Lh A l m m1 th) <| and (Nat.ble Q l) <|
  and (okB Rb Lw Q E m1 th F b (win A (Nat.sub l Q) (Nat.add Q (Nat.add Lw Q))) S p n 1 0)
    (okT (Nat.mul A (pS b S 1)) L t (lK b n 1) m1 e)

/-- the stored rows of a chunk of blocks -/
noncomputable def runB (M : ℕ) (l : List Block) : ℕ → ℕ → ℕ :=
  List.rec (fun A _ => A) (fun b _ ih A S => ih (stp M A (pS b.1 S 1) b.2.1 b.2.2.1) (lS b.1 S)) l
noncomputable def rlS (l : List Block) : ℕ → ℕ :=
  List.rec (fun S => S) (fun b _ ih S => ih (lS b.1 S)) l

noncomputable def chb (Rb L Lw Lh Af Sf pf nf Ef mf Ff : ℕ) (bs : List Block) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (fun A S p n E m F => okEnd Af Sf pf nf Ef mf Ff A S p n E m F)
    (fun b _ ih A S p n E m F =>
      and (okBlock Rb L Lw Lh A S p n E m F b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2.1 b.2.2.2.2.2.2)
        (ih (stp (rp Rb L) A (pS b.1 S 1) b.2.1 b.2.2.1) (lS b.1 S) (lp b.1 p) (lN b.1 n)
          (nE (lK b.1 n 1) E b.2.2.1)
          (Nat.div (Nat.mul (lK b.1 n 1) b.2.2.2.2.2.1) (Nat.pow 2 b.2.2.1))
          (nF (lK b.1 n 1) F b.2.2.1))) bs

/-- repunit by doubling -/
noncomputable def dbl (k : ℕ) : ℕ :=
  Nat.rec 1 (fun i r => Nat.add r (Nat.mul r (Nat.rec BB (fun _ q => Nat.mul q q) i))) k

end A359.Fin

/-! Lanes of a packed number: `ln A i` is lane `i`. Soundness of the packed operations. -/

namespace A359.Fin
open Finset

noncomputable def ln (A i : ℕ) : ℕ := A / BB ^ i % BB
def Rep (L : ℕ) : ℕ := ∑ i ∈ range L, BB ^ i

theorem BB_pos : 0 < BB := by decide
theorem BB_eq : BB = 2 ^ 92 := by decide
theorem HB_eq : HB = 2 ^ 91 := by decide
theorem BB_two : BB = HB + HB := by decide
theorem ln_zero_right (A : ℕ) : ln A 0 = A % BB := by simp [ln]
theorem ln_succ (A i : ℕ) : ln A (i+1) = ln (A / BB) i := by
  simp only [ln, pow_succ', Nat.div_div_eq_div_mul]
theorem ln_shr (A t i : ℕ) : ln (A / BB ^ t) i = ln A (t+i) := by
  simp only [ln, Nat.div_div_eq_div_mul, pow_add]
theorem ln_nil (i : ℕ) : ln 0 i = 0 := by simp [ln]

theorem ln_add (i : ℕ) : ∀ X Y : ℕ, (∀ j, ln X j + ln Y j < BB) → ln (X+Y) i = ln X i + ln Y i := by
  induction i with
  | zero =>
    intro X Y h
    have := h 0
    simp only [ln_zero_right] at *
    exact Nat.add_mod_of_add_mod_lt this
  | succ i ih =>
    intro X Y h
    have h0 := h 0
    simp only [ln_zero_right] at h0
    simp only [ln_succ]
    rw [Nat.add_div_eq_of_add_mod_lt h0]
    exact ih _ _ (fun j => by have := h (j+1); simpa only [ln_succ] using this)

theorem ln_mul_pow (X t i : ℕ) : ln (X * BB ^ t) i = if t ≤ i then ln X (i - t) else 0 := by
  split_ifs with h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, ← ln_shr, Nat.mul_div_cancel _ (pow_pos BB_pos t)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp h)
    have e : X * BB ^ (i+d+1) = (X * BB ^ d * BB) * BB ^ i := by ring
    rw [ln, e, Nat.mul_div_cancel _ (pow_pos BB_pos i), Nat.mul_mod_left]

theorem le_of_ln : ∀ Y X : ℕ, (∀ i, ln Y i ≤ ln X i) → Y ≤ X := by
  intro Y
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    intro X h
    rcases Nat.eq_zero_or_pos Y with h0 | h0
    · omega
    have hd : Y / BB < Y := Nat.div_lt_self h0 (by decide)
    have h1 := ih _ hd (X / BB) (fun i => by simpa only [ln_succ] using h (i+1))
    have h2 := h 0
    simp only [ln_zero_right] at h2
    calc Y = BB * (Y / BB) + Y % BB := (Nat.div_add_mod _ _).symm
      _ ≤ BB * (X / BB) + X % BB := Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
      _ = X := Nat.div_add_mod _ _

theorem ln_sub (X Y : ℕ) (h : ∀ i, ln Y i ≤ ln X i) (i : ℕ) : ln (X - Y) i = ln X i - ln Y i := by
  induction i generalizing X Y with
  | zero =>
    have h2 := h 0
    simp only [ln_zero_right] at *
    have h1 : Y / BB ≤ X / BB := le_of_ln _ _ (fun i => by simpa only [ln_succ] using h (i+1))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    have eX := Nat.div_add_mod X BB
    have eY := Nat.div_add_mod Y BB
    have hlt := Nat.mod_lt X BB_pos
    have e : X - Y = (X % BB - Y % BB) + BB * d := by
      rw [hd, Nat.mul_add] at eX
      omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  | succ i ih =>
    have h2 := h 0
    simp only [ln_zero_right] at h2
    have h1 : Y / BB ≤ X / BB := le_of_ln _ _ (fun i => by simpa only [ln_succ] using h (i+1))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
    have eX := Nat.div_add_mod X BB
    have eY := Nat.div_add_mod Y BB
    have hlt := Nat.mod_lt X BB_pos
    have e : X - Y = (X % BB - Y % BB) + BB * d := by
      rw [hd, Nat.mul_add] at eX
      omega
    have e2 : (X - Y) / BB = X / BB - Y / BB := by
      rw [e, Nat.add_mul_div_left _ _ BB_pos, Nat.div_eq_of_lt (by omega)]
      omega
    simp only [ln_succ]
    rw [e2]
    exact ih _ _ (fun j => by simpa only [ln_succ] using h (j+1))

theorem ln_const (c i : ℕ) (hc : c < BB) : ln c i = if i = 0 then c else 0 := by
  cases i with
  | zero => simp [ln_zero_right, Nat.mod_eq_of_lt hc]
  | succ i => rw [ln_succ, Nat.div_eq_of_lt hc, ln_nil]; simp

theorem ln_rep (c L i : ℕ) (hc : c < BB) : ln (c * Rep L) i = if i < L then c else 0 := by
  induction L generalizing i with
  | zero => simp [Rep, ln_nil]
  | succ L ih =>
    have e : c * Rep (L+1) = c * Rep L + c * BB ^ L := by
      rw [Rep, sum_range_succ, mul_add, Rep]
    have h2 : ∀ j, ln (c * BB ^ L) j = if j = L then c else 0 := by
      intro j
      rw [ln_mul_pow, ln_const _ _ hc]
      split_ifs <;> first | rfl | omega
    rw [e, ln_add _ _ _ (fun j => ?_), ih, h2]
    · split_ifs <;> omega
    · rw [ih, h2]; split_ifs <;> omega

theorem ln_land (X Y i : ℕ) : ln (X &&& Y) i = ln X i &&& ln Y i := by
  simp only [ln, BB_eq, ← pow_mul]
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem ln_mod (X L i : ℕ) : ln (X % BB ^ L) i = if i < L then ln X i else 0 := by
  split_ifs with h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    have e : BB ^ (i+d+1) = BB ^ i * (BB * BB ^ d) := by ring
    rw [ln, e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, ln]
  · rw [ln, Nat.div_eq_of_lt, Nat.zero_mod]
    exact lt_of_lt_of_le (Nat.mod_lt _ (pow_pos BB_pos _)) (Nat.pow_le_pow_right BB_pos (not_lt.mp h))

theorem ln_round (X L e i : ℕ) (he : e ≤ 92) :
    ln ((X / 2 ^ e) &&& (Rep L * (2 ^ (92 - e) - 1))) i = if i < L then ln X i / 2 ^ e else 0 := by
  have hp : 2 ^ (92-e) ≤ 2 ^ 92 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : 0 < 2 ^ (92-e) := by positivity
  have hB : (2:ℕ) ^ e * 2 ^ (92-e) = BB := by rw [← pow_add, BB_eq]; congr 1; omega
  rw [ln_land, mul_comm, ln_rep _ _ _ (by rw [BB_eq]; omega)]
  split_ifs with h
  · have r : ∀ y, y % BB / 2^e = y / 2^e % 2^(92-e) := by
      intro y; rw [← hB, Nat.mod_mul_right_div_self]
    rw [Nat.and_two_pow_sub_one_eq_mod, ln, ln, r, Nat.div_div_eq_div_mul, mul_comm (2^e) (BB^i),
      ← Nat.div_div_eq_div_mul]
    exact Nat.mod_mod_of_dvd _ (Dvd.intro _ (by rw [mul_comm]; exact hB))
  · simp

theorem guard (v : ℕ) (h : v < BB) : v &&& HB = if HB ≤ v then HB else 0 := by
  rw [HB_eq, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  rw [BB_two, HB_eq] at h
  split_ifs with h1
  · have : v / 2 ^ 91 = 1 := by omega
    rw [this]; decide
  · have : v / 2 ^ 91 = 0 := by omega
    rw [this]; decide

theorem Rep_add (a l : ℕ) : Rep (a+l) = Rep a + BB ^ a * Rep l := by
  simp only [Rep, sum_range_add, mul_sum, pow_add]

theorem Rep_lt (a : ℕ) : Rep a < BB ^ a := by
  induction a with
  | zero => simp [Rep]
  | succ a ih =>
    have e : Rep (a+1) = Rep a + BB ^ a := by rw [Rep, sum_range_succ, Rep]
    have : 2 ≤ BB := by decide
    calc Rep (a+1) < BB ^ a * 2 := by omega
      _ ≤ BB ^ a * BB := Nat.mul_le_mul_left _ this
      _ = BB ^ (a+1) := (pow_succ _ _).symm

theorem two_pow_60 (t : ℕ) : 2 ^ (92 * t) = BB ^ t := by rw [BB_eq, pow_mul]

theorem shr_eq (A t : ℕ) : Nat.shiftRight A (Nat.mul 92 t) = A / BB ^ t := by
  rw [← two_pow_60]; exact Nat.shiftRight_eq_div_pow _ _
theorem shl_eq (A t : ℕ) : Nat.shiftLeft A (Nat.mul 92 t) = A * BB ^ t := by
  rw [← two_pow_60]; exact Nat.shiftLeft_eq _ _

theorem rp_eq (l : ℕ) (h : l ≤ 2097152) : rp (Rep 2097152) l = Rep l := by
  rw [rp, shr_eq]
  change Rep 2097152 / BB ^ (2097152 - l) = _
  generalize hN : 2097152 = N at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.add_comm l d, Rep_add, Nat.add_mul_div_left _ _ (pow_pos BB_pos _),
    Nat.div_eq_of_lt (Rep_lt _), Nat.zero_add]

theorem cbd_sound (Y L c : ℕ) (hY : ∀ i, ln Y i ≤ HB) (hc : c < HB) (h : cbd Y (Rep L) c = true) :
    ∀ i, i < L → ln Y i ≤ c := by
  intro i hi
  have h1 : (Y + (HB - 1 - c) * Rep L) &&& (HB * Rep L) = 0 := Nat.eq_of_beq_eq_true h
  have hH : HB < BB := by decide
  have h2 := congrArg (fun z => ln z i) h1
  simp only [ln_land, ln_nil] at h2
  rw [ln_add _ _ _ (fun j => ?_), ln_rep _ _ _ (by omega), ln_rep _ _ _ hH, if_pos hi, if_pos hi, guard] at h2
  · by_contra hlt
    rw [if_pos (by omega)] at h2
    exact absurd h2 (by decide)
  · have := hY i; have := BB_two; omega
  · rw [ln_rep _ _ _ (by omega)]
    have := hY j; have := BB_two
    split_ifs <;> omega

theorem cmp_sound (X Y L L' : ℕ) (hX : ∀ i, ln X i < HB) (hY : ∀ i, ln Y i ≤ HB)
    (hs : ∀ i, L ≤ i → ln Y i ≤ ln X i) (hL : L' ≤ L) (h : cmp X Y (Rep L) (Rep L') = true) :
    ∀ i, i < L' → ln Y i ≤ ln X i := by
  intro i hi
  have h1 : ((X + HB * Rep L) - Y) &&& (HB * Rep L') = HB * Rep L' := Nat.eq_of_beq_eq_true h
  have hH : HB < BB := by decide
  have ha : ∀ j, ln (X + HB * Rep L) j = ln X j + if j < L then HB else 0 := by
    intro j
    rw [ln_add _ _ _ (fun j => ?_), ln_rep _ _ _ hH]
    rw [ln_rep _ _ _ hH]
    have := hX j; have := BB_two
    split_ifs <;> omega
  have hle : ∀ j, ln Y j ≤ ln (X + HB * Rep L) j := by
    intro j
    rw [ha]
    split_ifs with hj
    · have := hY j; omega
    · have := hs j (not_lt.mp hj); omega
  have h2 := congrArg (fun z => ln z i) h1
  have hH0 : 0 < HB := by decide
  simp only [ln_land] at h2
  rw [ln_sub _ _ hle, ha, ln_rep _ _ _ hH, if_pos hi, if_pos (lt_of_lt_of_le hi hL), guard] at h2
  · by_contra hlt
    rw [if_neg (by omega)] at h2
    exact absurd h2 (by decide)
  · have := hX i; have := BB_two; omega

theorem ln_mul_sum (A m : ℕ) (hA : ∀ i, ln A i ≤ m) (f : ℕ → ℕ) (k : ℕ) (hk : k * m < BB) :
    (∀ i, ln (A * ∑ j ∈ range k, BB ^ (f j)) i = ∑ j ∈ range k, if f j ≤ i then ln A (i - f j) else 0) ∧
    ∀ i, ln (A * ∑ j ∈ range k, BB ^ (f j)) i ≤ k * m := by
  induction k with
  | zero => simp [ln_nil]
  | succ k ih =>
    have e1 : (k+1) * m = k * m + m := by ring
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : ∀ i, ln (A * BB ^ (f k)) i ≤ m := by
      intro i; rw [ln_mul_pow]; split_ifs
      · exact hA _
      · exact Nat.zero_le _
    have h4 : ∀ i, ln (A * ∑ j ∈ range (k+1), BB ^ (f j)) i =
        ln (A * ∑ j ∈ range k, BB ^ (f j)) i + ln (A * BB ^ (f k)) i := by
      intro i
      rw [sum_range_succ, mul_add, ln_add _ _ _ (fun j => ?_)]
      have := h2 j; have := h3 j; omega
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [h4, h1, sum_range_succ, ln_mul_pow]
    · rw [h4]; have := h2 i; have := h3 i; omega

theorem ln_win (A l Lw i : ℕ) : ln (win A l Lw) i = if i < Lw then ln A (l+i) else 0 := by
  have : win A l Lw = (A / BB ^ l) % BB ^ Lw := by
    rw [win, shr_eq, shl_eq, one_mul]; rfl
  rw [this, ln_mod, ln_shr]

theorem ln_stp (L A S t e i : ℕ) (he : e ≤ 92) :
    ln (stp (Rep L) A S t e) i = if i < L then ln (A * S) (t+i) / 2 ^ e else 0 := by
  have : stp (Rep L) A S t e = ((A * S / BB ^ t) / 2 ^ e) &&& (Rep L * (2 ^ (92 - e) - 1)) := by
    rw [Nat.div_div_eq_div_mul, ← two_pow_60, ← pow_add, ← Nat.shiftRight_eq_div_pow]
    rfl
  rw [this, ln_round _ _ _ _ he, ln_shr]

end A359.Fin

/-! One row: the packed step encloses the true coefficients, and the checks give the shape of the row. -/

namespace A359.Fin
open Finset Polynomial

noncomputable def bz (n : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then ((B n).coeff j.toNat : ℤ) else 0
noncomputable def lz (A : ℕ) (j : ℤ) : ℤ := if 0 ≤ j then (ln A j.toNat : ℤ) else 0
def FT (f : ℤ → ℤ) (j : ℤ) : ℤ := f (j+1) + f (j+2) - f j - f (j+3)

theorem bz_nat (n j : ℕ) : bz n j = (B n).coeff j := by simp [bz]
theorem bz_nonneg (n : ℕ) (j : ℤ) : 0 ≤ bz n j := by
  unfold bz; split_ifs
  · exact Int.natCast_nonneg _
  · exact le_refl _
theorem lz_nat (A i : ℕ) : lz A i = ln A i := by simp [lz]
theorem lz_neg (A : ℕ) (j : ℤ) (h : j < 0) : lz A j = 0 := if_neg (not_le.mpr h)

theorem B_succ (n : ℕ) : B (n+1) = B n * ∑ i ∈ range (n+3), (X : ℕ[X]) ^ q i := by
  rw [B, prod_range_succ]; rfl

theorem bz_succ (n : ℕ) (j : ℤ) : bz (n+1) j = ∑ i ∈ range (n+3), bz n (j - q i) := by
  rcases lt_or_ge j 0 with h | h
  · rw [bz, if_neg (not_le.mpr h)]
    symm; apply sum_eq_zero; intro i _
    rw [bz, if_neg (by omega)]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [bz_nat, B_succ, mul_sum, finsetSum_coeff]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_mul_X_pow']
    split_ifs with h1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      have : ((q i + d : ℕ) : ℤ) - q i = (d : ℕ) := by push_cast; ring
      rw [this, bz_nat, Nat.add_sub_cancel_left]
    · rw [bz, if_neg (by omega)]; rfl

theorem lz_mul (A m k : ℕ) (hA : ∀ i, ln A i ≤ m) (hk : k * m < BB) (j : ℤ) :
    lz (A * ∑ i ∈ range k, BB ^ q i) j = ∑ i ∈ range k, lz A (j - q i) := by
  rcases lt_or_ge j 0 with h | h
  · rw [lz_neg _ _ h]
    symm; apply sum_eq_zero; intro i _
    exact lz_neg _ _ (by omega)
  · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [lz_nat, (ln_mul_sum A m hA q k hk).1]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      have : ((q i + d : ℕ) : ℤ) - q i = (d : ℕ) := by push_cast; ring
      rw [this, lz_nat, Nat.add_sub_cancel_left]
    · rw [lz_neg _ _ (by omega)]

theorem FT_succ (n : ℕ) (j : ℤ) : FT (bz (n+1)) j = ∑ i ∈ range (n+3), FT (bz n) (j - q i) := by
  simp only [FT, bz_succ, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show j + 1 - (q i : ℤ) = j - q i + 1 by ring, show j + 2 - (q i : ℤ) = j - q i + 2 by ring,
    show j + 3 - (q i : ℤ) = j - q i + 3 by ring]

/-! primes -/

theorem q_prime (i : ℕ) : (q i).Prime := Nat.prime_nth_prime i
theorem q_mono : StrictMono q := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem q_next (n p p' : ℕ) (h : q n = p) (hp : p'.Prime) (hlt : p < p')
    (hc : ∀ x, p < x → x < p' → ¬ x.Prime) : q (n+1) = p' := by
  have h1 : q n < q (n+1) := q_mono (Nat.lt_succ_self n)
  rcases lt_trichotomy (q (n+1)) p' with h2 | h2 | h2
  · exact absurd (q_prime (n+1)) (hc _ (h ▸ h1) h2)
  · exact h2
  · have := Nat.le_nth_of_lt_nth_succ (k := n) h2 hp
    change p' ≤ q n at this
    omega

theorem rec_and (f : ℕ → Bool) (n : ℕ)
    (h : Nat.rec (motive := fun _ => Bool) true (fun i b => and b (f i)) n = true) : ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact ih h.1 i h1
    · exact h1 ▸ h.2

theorem pch_sound (P b p p' : ℕ) (hP : ∀ r, r.Prime → r < b → r ∣ P) (hP' : ∀ r, r.Prime → r ∣ P → r ≤ p)
    (hb : p' < b * b) (hp' : 1 < p') (h : pch P p p' = true) :
    p'.Prime ∧ ∀ x, p < x → x < p' → ¬ x.Prime := by
  simp only [pch, Bool.and_eq_true] at h
  have h1 : Nat.gcd p' P = 1 := Nat.eq_of_beq_eq_true h.1
  have h2 := rec_and _ _ h.2
  constructor
  · rw [Nat.prime_def_minFac]
    refine ⟨hp', ?_⟩
    by_contra hne
    have hm : (p'.minFac).Prime := Nat.minFac_prime (by omega)
    have hs : p'.minFac ^ 2 ≤ p' := Nat.minFac_sq_le_self (by omega) (fun hh => hne (Nat.prime_def_minFac.mp hh).2)
    have hlt : p'.minFac < b := by
      by_contra hge
      have := Nat.mul_le_mul (not_lt.mp hge) (not_lt.mp hge)
      nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p') (hP _ hm hlt)
    rw [h1] at hd
    exact hm.one_lt.ne' (Nat.dvd_one.mp hd)
  · intro x hx hx' hxp
    have h3 := h2 (x - p - 1) (by change _ < p' - p - 1; omega)
    have h4 : 2 ≤ Nat.gcd (p + (x - p - 1) + 1) P := Nat.le_of_ble_eq_true h3
    rw [show p + (x - p - 1) + 1 = x by omega] at h4
    rcases (Nat.dvd_prime hxp).mp (Nat.gcd_dvd_left x P) with h5 | h5
    · omega
    · have := hP' x hxp (h5 ▸ Nat.gcd_dvd_right x P)
      omega

theorem small_dvd : ∀ r < 127, r.Prime → r ∣ PP := by decide +kernel
theorem small_dvd' : ∀ r < 11, r.Prime → r ∣ 210 := by decide +kernel
theorem PP_fac : PP = ∏ r ∈ (range 114).filter Nat.Prime, r := by decide +kernel

theorem pchk_sound (p p' : ℕ) (h : pchk p p' = true) : p < p' ∧ p'.Prime ∧ ∀ x, p < x → x < p' → ¬ x.Prime := by
  simp only [pchk, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h0, h⟩ := h
  have h0' : p + 1 ≤ p' := Nat.le_of_ble_eq_true h0
  refine ⟨h0', ?_⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    refine pch_sound 210 11 p p' (fun r hr hb => small_dvd' r hb hr) ?_ (by omega) (by omega) h3
    intro r hr hd
    have e : 210 = 2 * 3 * 5 * 7 := by norm_num
    rw [e, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul] at hd
    rcases hd with ((hd | hd) | hd) | hd <;> have := Nat.le_of_dvd (by norm_num) hd <;> omega
  · have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    refine pch_sound PP 127 p p' (fun r hr hb => small_dvd r hb hr) ?_ (by omega) (by omega) h3
    intro r hr hd
    rw [PP_fac, hr.prime.dvd_finsetProd_iff] at hd
    obtain ⟨x, hx, hx'⟩ := hd
    simp only [mem_filter, mem_range] at hx
    rw [(Nat.prime_dvd_prime_iff_eq hr hx.2).mp hx']
    omega

/-! the invariant -/

structure Inv (n p A S E m F : ℕ) : Prop where
  hS : S = ∑ i ∈ range (n+2), BB ^ q i
  hp : q (n+1) = p
  hm : ∀ i, ln A i ≤ m
  ex : ∃ (o : ℤ) (s : ℕ), (∀ j, lz A (j-o) * 2^s ≤ bz n j) ∧ (∀ j, bz n j ≤ (lz A (j-o) + E) * 2^s) ∧
    ∀ j, |FT (bz n) j| ≤ F * 2^s

/-- what a checked row gives: `n+1` has its parity maxima in a window with positive four-term differences,
and no two positions of the window two apart carry the same coefficient -/
def Good (n : ℕ) : Prop := ∃ lo hi c U G : ℤ, lo ≤ c ∧ c + 1 < hi ∧
  (∀ j, bz n j ≤ U) ∧ (∀ j, |FT (bz n) j| ≤ G) ∧
  (∀ j, j < lo ∨ hi ≤ j → bz (n+1) j + 2*U < bz (n+1) c ∧ bz (n+1) j + 2*U < bz (n+1) (c+1)) ∧
  (∀ j, lo ≤ j → j+3 < hi → 2*G < FT (bz (n+1)) j) ∧
  ∀ j, lo ≤ j → j+2 < hi → bz (n+1) j ≠ bz (n+1) (j+2)

theorem nS_eq (S p : ℕ) : nS S p = S + BB ^ p := by
  rw [nS, shl_eq, one_mul]; rfl

theorem lz_stp (L A S t k m e : ℕ) (hT : ∀ i, ln (A*S) i ≤ k*m) (h : okT (Nat.mul A S) L t k m e = true) :
    (∀ j : ℤ, lz (stp (Rep L) A S t e) (j - t) = lz (A*S) j / 2^e) ∧
    (∀ i, ln (stp (Rep L) A S t e) i ≤ k*m / 2^e) ∧ (∀ i, L ≤ i → ln (stp (Rep L) A S t e) i = 0) ∧
    k * m < BB ∧ L ≤ 2097152 := by
  simp only [okT, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have he := Nat.le_of_ble_eq_true h4
  have h1' : (A*S) % BB ^ t = 0 := by
    have := Nat.eq_of_beq_eq_true h1
    rw [shl_eq, one_mul] at this; exact this
  have h2' : (A*S) / BB ^ (L+t) = 0 := by
    have := Nat.eq_of_beq_eq_true h2
    rw [shr_eq] at this; exact this
  have z1 : ∀ i, i < t → ln (A*S) i = 0 := by
    intro i hi
    have := ln_mod (A*S) t i
    rw [h1', ln_nil, if_pos hi] at this
    exact this.symm
  have z2 : ∀ i, L + t ≤ i → ln (A*S) i = 0 := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [← ln_shr, h2', ln_nil]
  refine ⟨?_, ?_, ?_, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h5⟩
  · intro j
    rcases lt_or_ge j t with hj | hj
    · rw [lz_neg _ _ (by omega)]
      rcases lt_or_ge j 0 with h0 | h0
      · rw [lz_neg _ _ h0]; simp
      · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le h0
        rw [lz_nat, z1 x (by omega)]; simp
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hj)
      have : j = ((t + d : ℕ) : ℤ) := by push_cast; omega
      rw [hd, this]
      change lz _ ((d : ℕ) : ℤ) = _
      rw [lz_nat, lz_nat, ln_stp _ _ _ _ _ _ he]
      split_ifs with hL
      · push_cast; rfl
      · rw [z2 _ (by omega)]; simp
  · intro i
    rw [ln_stp _ _ _ _ _ _ he]
    split_ifs
    · exact Nat.div_le_div_right (hT _)
    · exact Nat.zero_le _
  · intro i hi
    rw [ln_stp _ _ _ _ _ _ he, if_neg (by omega)]

theorem nE_le (k E e : ℕ) : k * E + 2^e - 1 ≤ nE k E e * 2^e := by
  have hp : 0 < 2^e := by positivity
  change _ ≤ (k * E + 2 * (2^e - 1)) / 2^e * 2^e
  have := Nat.div_add_mod (k * E + 2 * (2^e - 1)) (2^e)
  have h2 := Nat.mod_lt (k * E + 2 * (2^e - 1)) hp
  rw [mul_comm] at this
  omega

theorem gap_lt (x e : ℕ) : x < (x / 2^e + 1) * 2^e := by
  have hp : 0 < 2^e := by positivity
  have := Nat.div_add_mod x (2^e)
  have h2 := Nat.mod_lt x hp
  rw [add_mul, mul_comm (x / 2^e)]; omega

/-- enclosure of the next row -/
theorem enclose (n p A S E m F p' L t e : ℕ) (I : Inv n p A S E m F) (hq : q (n+2) = p')
    (h : okT (Nat.mul A (nS S p')) L t (n+3) m e = true) :
    nS S p' = ∑ i ∈ range (n+3), BB ^ q i ∧
    (∀ i, ln (stp (Rep L) A (nS S p') t e) i ≤ (n+3)*m / 2^e) ∧
    (∀ i, L ≤ i → ln (stp (Rep L) A (nS S p') t e) i = 0) ∧ L ≤ 2097152 ∧
    ∃ (o : ℤ) (s : ℕ), (∀ j, bz n j ≤ (m + E : ℕ) * 2^s) ∧ (∀ j, |FT (bz n) j| ≤ F * 2^s) ∧
      (∀ j, lz (stp (Rep L) A (nS S p') t e) (j-o) * 2^(s+e) ≤ bz (n+1) j) ∧
      (∀ j, bz (n+1) j ≤ (lz (stp (Rep L) A (nS S p') t e) (j-o) + nE (n+3) E e) * 2^(s+e)) ∧
      ∀ j, |FT (bz (n+1)) j| ≤ nF (n+3) F e * 2^(s+e) := by
  have hS : nS S p' = ∑ i ∈ range (n+3), BB ^ q i := by
    rw [nS_eq, I.hS, sum_range_succ _ (n+2), hq]
  have hk : (n+3) * m < BB := by
    simp only [okT, Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.2.2.1
  have hT : ∀ i, ln (A * nS S p') i ≤ (n+3)*m := by
    rw [hS]; exact (ln_mul_sum A m I.hm q (n+3) hk).2
  obtain ⟨h1, h2, h3, -, h5⟩ := lz_stp L A (nS S p') t (n+3) m e hT h
  refine ⟨hS, h2, h3, h5, ?_⟩
  obtain ⟨o, s, lo, up, ft⟩ := I.ex
  refine ⟨o + t, s, ?_, ft, ?_, ?_, ?_⟩
  · intro j
    refine (up j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : lz A (j-o) ≤ m := by
      unfold lz; split_ifs
      · exact_mod_cast I.hm _
      · exact Int.natCast_nonneg _
    push_cast; omega
  · intro j
    rw [← sub_sub, h1, bz_succ, pow_add]
    have e1 : lz (A * nS S p') (j-o) = ∑ i ∈ range (n+3), lz A (j - q i - o) := by
      rw [hS, lz_mul A m _ I.hm hk]
      exact sum_congr rfl fun i _ => by congr 1; ring
    have e2 : lz (A * nS S p') (j-o) * 2^s ≤ ∑ i ∈ range (n+3), bz n (j - q i) := by
      rw [e1, sum_mul]; exact sum_le_sum fun i _ => lo _
    refine le_trans ?_ e2
    have e3 := Int.ediv_mul_le (lz (A * nS S p') (j-o)) (b := 2^e) (by positivity)
    calc _ = (lz (A * nS S p') (j-o) / 2^e * 2^e) * 2^s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e3 (by positivity)
  · intro j
    rw [← sub_sub, h1, bz_succ, pow_add]
    have e1 : lz (A * nS S p') (j-o) = ∑ i ∈ range (n+3), lz A (j - q i - o) := by
      rw [hS, lz_mul A m _ I.hm hk]
      exact sum_congr rfl fun i _ => by congr 1; ring
    have e2 : ∑ i ∈ range (n+3), bz n (j - q i) ≤ (lz (A * nS S p') (j-o) + ((n+3)*E : ℕ)) * 2^s := by
      have : (lz (A * nS S p') (j-o) + ((n+3)*E : ℕ)) = ∑ i ∈ range (n+3), (lz A (j - q i - o) + E) := by
        rw [e1, sum_add_distrib]; simp
      rw [this, sum_mul]; exact sum_le_sum fun i _ => up _
    refine e2.trans ?_
    have hp : (0:ℤ) < 2^e := by positivity
    have e3 := Int.mul_ediv_add_emod (lz (A * nS S p') (j-o)) (2^e)
    have e4 := Int.emod_lt_of_pos (lz (A * nS S p') (j-o)) hp
    have e5 : (((n+3)*E : ℕ) : ℤ) + 2^e - 1 ≤ nE (n+3) E e * 2^e := by
      have h7 := nE_le (n+3) E e
      have h8 : 0 < 2^e := by positivity
      have h9 : ((n+3)*E + 2^e : ℕ) ≤ nE (n+3) E e * 2^e + 1 := by omega
      have := (Int.ofNat_le.mpr h9)
      push_cast at this ⊢; linarith
    have e6 : lz (A * nS S p') (j-o) + ((n+3)*E : ℕ) ≤ (lz (A * nS S p') (j-o) / 2^e + nE (n+3) E e) * 2^e := by
      have e7 : (lz (A * nS S p') (j-o) / 2^e + nE (n+3) E e) * 2^e =
        2^e * (lz (A * nS S p') (j-o) / 2^e) + nE (n+3) E e * 2^e := by ring
      rw [e7]; linarith
    refine (mul_le_mul_of_nonneg_right e6 (by positivity)).trans (le_of_eq ?_)
    ring
  · intro j
    rw [FT_succ, pow_add]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i _ => ft (j - q i)).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have h7 : ((n+3)*F : ℕ) ≤ nF (n+3) F e * 2^e := (gap_lt ((n+3)*F) e).le
    have h8 := Int.ofNat_le.mpr h7
    push_cast at h8 ⊢
    calc _ = ((n+3)*F : ℤ) * 2^s := by ring
      _ ≤ (nF (n+3) F e * 2^e) * 2^s := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by ring

end A359.Fin

/-! The checks of one row, of a chunk of rows, and the refresh of the four-term bound. -/

namespace A359.Fin
open Finset Polynomial

theorem shr60 (w : ℕ) : Nat.shiftRight w 92 = w / BB ^ 1 := shr_eq w 1
theorem shr120 (w : ℕ) : Nat.shiftRight w 184 = w / BB ^ 2 := shr_eq w 2
theorem shr180 (w : ℕ) : Nat.shiftRight w 276 = w / BB ^ 3 := shr_eq w 3
theorem shl180 (w : ℕ) : Nat.shiftLeft w 276 = w * BB ^ 3 := shl_eq w 3

theorem mid_le (w Lw : ℕ) : mid w Lw ≤ ln w (Lw/2) ∧ mid w Lw ≤ ln w (Lw/2+1) := by
  have : mid w Lw = ln w (Lw/2) - (ln w (Lw/2) - ln w (Lw/2+1)) := by
    unfold mid; rw [shr_eq, shr_eq]; rfl
  omega

theorem sep_sound (w Lx c mb : ℕ) (hw : ∀ i, ln w i ≤ mb) (hz : ∀ i, Lx ≤ i → ln w i = 0)
    (hb : mb + c ≤ HB) (hc : 1 ≤ c) (h : sep w (Rep Lx) (Rep (Lx - 2)) c = true) :
    ∀ i, i + 2 < Lx → ln w i + c ≤ ln w (i+2) ∨ ln w (i+2) + c ≤ ln w i := by
  have h1 : (((w + HB * Rep Lx) - (Nat.shiftRight w 184 + c * Rep Lx)) &&& (HB * Rep (Lx - 2))) +
      (((Nat.shiftRight w 184 + HB * Rep Lx) - (w + c * Rep Lx)) &&& (HB * Rep (Lx - 2))) = HB * Rep (Lx - 2) :=
    Nat.eq_of_beq_eq_true h
  rw [shr120] at h1
  have hH : HB < BB := by decide
  have hBB := BB_two
  have hH0 : 0 < HB := by decide
  have hcB : c < BB := by omega
  have hY : ∀ j, ln (w / BB ^ 2) j = ln w (2 + j) := fun j => ln_shr w 2 j
  have a1 : ∀ j, ln (w + HB * Rep Lx) j = ln w j + if j < Lx then HB else 0 := by
    intro j
    rw [ln_add _ _ _ (fun j => ?_), ln_rep _ _ _ hH]
    rw [ln_rep _ _ _ hH]
    have := hw j
    split_ifs <;> omega
  have b1 : ∀ j, ln (w / BB ^ 2 + c * Rep Lx) j = ln w (2 + j) + if j < Lx then c else 0 := by
    intro j
    rw [ln_add _ _ _ (fun j => ?_), hY, ln_rep _ _ _ hcB]
    rw [hY, ln_rep _ _ _ hcB]
    have := hw (2 + j)
    split_ifs <;> omega
  have a2 : ∀ j, ln (w / BB ^ 2 + HB * Rep Lx) j = ln w (2 + j) + if j < Lx then HB else 0 := by
    intro j
    rw [ln_add _ _ _ (fun j => ?_), hY, ln_rep _ _ _ hH]
    rw [hY, ln_rep _ _ _ hH]
    have := hw (2 + j)
    split_ifs <;> omega
  have b2 : ∀ j, ln (w + c * Rep Lx) j = ln w j + if j < Lx then c else 0 := by
    intro j
    rw [ln_add _ _ _ (fun j => ?_), ln_rep _ _ _ hcB]
    rw [ln_rep _ _ _ hcB]
    have := hw j
    split_ifs <;> omega
  have le1 : ∀ j, ln (w / BB ^ 2 + c * Rep Lx) j ≤ ln (w + HB * Rep Lx) j := by
    intro j
    rw [a1, b1]
    have := hw (2 + j)
    split_ifs with hj
    · omega
    · rw [hz (2 + j) (by omega)]; omega
  have le2 : ∀ j, ln (w + c * Rep Lx) j ≤ ln (w / BB ^ 2 + HB * Rep Lx) j := by
    intro j
    rw [a2, b2]
    have := hw j
    split_ifs with hj
    · omega
    · rw [hz j (by omega)]; omega
  have g1 : ∀ j, j < Lx - 2 → ln (((w + HB * Rep Lx) - (w / BB ^ 2 + c * Rep Lx)) &&& (HB * Rep (Lx - 2))) j =
      if HB ≤ ln w j + HB - (ln w (2 + j) + c) then HB else 0 := by
    intro j hj
    rw [ln_land, ln_sub _ _ le1, a1, b1, ln_rep _ _ _ hH, if_pos (by omega), if_pos (by omega), if_pos hj]
    exact guard _ (by have := hw j; omega)
  have g1' : ∀ j, Lx - 2 ≤ j → ln (((w + HB * Rep Lx) - (w / BB ^ 2 + c * Rep Lx)) &&& (HB * Rep (Lx - 2))) j = 0 := by
    intro j hj
    rw [ln_land, ln_rep _ _ _ hH, if_neg (by omega), Nat.and_zero]
  have g2 : ∀ j, j < Lx - 2 → ln (((w / BB ^ 2 + HB * Rep Lx) - (w + c * Rep Lx)) &&& (HB * Rep (Lx - 2))) j =
      if HB ≤ ln w (2 + j) + HB - (ln w j + c) then HB else 0 := by
    intro j hj
    rw [ln_land, ln_sub _ _ le2, a2, b2, ln_rep _ _ _ hH, if_pos (by omega), if_pos (by omega), if_pos hj]
    exact guard _ (by have := hw (2 + j); omega)
  have g2' : ∀ j, Lx - 2 ≤ j → ln (((w / BB ^ 2 + HB * Rep Lx) - (w + c * Rep Lx)) &&& (HB * Rep (Lx - 2))) j = 0 := by
    intro j hj
    rw [ln_land, ln_rep _ _ _ hH, if_neg (by omega), Nat.and_zero]
  intro i hi
  have hi2 : i < Lx - 2 := by omega
  have key : ln ((((w + HB * Rep Lx) - (w / BB ^ 2 + c * Rep Lx)) &&& (HB * Rep (Lx - 2))) +
      (((w / BB ^ 2 + HB * Rep Lx) - (w + c * Rep Lx)) &&& (HB * Rep (Lx - 2)))) i = ln (HB * Rep (Lx - 2)) i :=
    congrArg (fun z => ln z i) h1
  rw [ln_add _ _ _ (fun j => ?_), g1 i hi2, g2 i hi2, ln_rep _ _ _ hH, if_pos hi2] at key
  · rw [show i + 2 = 2 + i by ring]
    split_ifs at key with k1 k2 <;> omega
  · rcases lt_or_ge j (Lx - 2) with hj | hj
    · rw [g1 j hj, g2 j hj]; split_ifs with k1 k2 <;> omega
    · rw [g1' j hj, g2' j hj]; omega

/-- what `okR` says about the lanes of the new row -/
theorem okR_sound (L Lw Lh A l mb E' X Y : ℕ) (hmb : ∀ i, ln A i ≤ mb) (hL : ∀ i, L ≤ i → ln A i = 0)
    (h : okR (Rep 2097152) L Lw Lh A (win A l Lw) (mid (win A l Lw) Lw) l mb E' X Y = true) :
    4 ≤ Lw ∧ (∀ i, ln A i ≤ nm (mid (win A l Lw) Lw)) ∧
    (∀ i, i < l ∨ l + Lw ≤ i → ln A i + (E' + X + 1) ≤ ln A (l + Lw/2) ∧
      ln A i + (E' + X + 1) ≤ ln A (l + Lw/2 + 1)) ∧
    (∀ i, l ≤ i → i + 3 < l + Lw → ln A i + ln A (i+3) + (2*E' + (Y+1)) ≤ ln A (i+1) + ln A (i+2)) ∧
    (∀ i, l ≤ i → i + 2 < l + Lw → ln A i + (E' + 1) ≤ ln A (i+2) ∨ ln A (i+2) + (E' + 1) ≤ ln A i) := by
  simp only [okR, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have h1 : 4 * mb ≤ HB := Nat.le_of_ble_eq_true h1
  have h2 : 2 * mb + (2 * E' + (Y + 1)) ≤ HB := Nat.le_of_ble_eq_true h2
  have h3 : E' + (X + 1) ≤ mid (win A l Lw) Lw := Nat.le_of_ble_eq_true h3
  have h4 : nm (mid (win A l Lw) Lw) + 1 ≤ HB := Nat.le_of_ble_eq_true h4
  have h5 : L ≤ l + (Lw + Lh) := Nat.le_of_ble_eq_true h5
  have h6 : l ≤ 2097152 := Nat.le_of_ble_eq_true h6
  have h7 : Lw ≤ 2097152 := Nat.le_of_ble_eq_true h7
  have h8 : Lh ≤ 2097152 := Nat.le_of_ble_eq_true h8
  have h9 : 4 ≤ Lw := Nat.le_of_ble_eq_true h9
  rw [rp_eq _ h7] at h10
  rw [rp_eq _ h7, rp_eq _ (by exact (Nat.sub_le _ _).trans h7), shr60, shr120, shr180] at h11
  rw [rp_eq _ h6] at h12
  rw [rp_eq _ h8, shr_eq] at h13
  rw [rp_eq _ h7, rp_eq _ (by exact (Nat.sub_le _ _).trans h7)] at h0
  have hHB : 0 < HB := by decide
  have hBB := BB_two
  generalize ha : mid (win A l Lw) Lw = a at *
  have hnm : a ≤ nm a := Nat.le_add_right _ _
  have w0 : ∀ i, ln (win A l Lw) i = if i < Lw then ln A (l+i) else 0 := ln_win A l Lw
  have wle : ∀ i, ln (win A l Lw) i ≤ mb := by
    intro i; rw [w0]; split_ifs
    · exact hmb _
    · exact Nat.zero_le _
  have s0 := sep_sound (win A l Lw) Lw (E' + 1) mb wle (fun i hi => by rw [w0, if_neg (by omega)]) (by omega)
    (by omega) h0
  have c1 := cbd_sound _ _ _ (fun i => (wle i).trans (by omega)) (by omega) h10
  have c3 := cbd_sound A _ _ (fun i => (hmb i).trans (by omega))
    (show Nat.sub a (Nat.add E' (Nat.add X 1)) < HB from lt_of_le_of_lt (Nat.sub_le _ _) (by omega)) h12
  have c4 := cbd_sound _ _ _ (fun i => by rw [ln_shr]; exact (hmb _).trans (by omega))
    (show Nat.sub a (Nat.add E' (Nat.add X 1)) < HB from lt_of_le_of_lt (Nat.sub_le _ _) (by omega)) h13
  have hth : Nat.sub a (Nat.add E' (Nat.add X 1)) = a - (E' + (X + 1)) := rfl
  rw [hth] at c3 c4
  have hout : ∀ i, i < l ∨ l + Lw ≤ i → ln A i ≤ a - (E' + (X + 1)) := by
    intro i hi
    rcases hi with hi | hi
    · exact c3 i hi
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      rcases lt_or_ge d Lh with hd | hd
      · have := c4 d hd
        rw [ln_shr] at this; exact this
      · rw [hL _ (by omega)]; exact Nat.zero_le _
  have hmid := mid_le (win A l Lw) Lw
  rw [ha, w0, w0, if_pos (by omega), if_pos (by omega)] at hmid
  refine ⟨h9, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < l ∨ l + Lw ≤ i
    · have := hout i hi; omega
    · push Not at hi
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi.1
      have := c1 d (by omega)
      rw [w0, if_pos (by omega)] at this; exact this
  · intro i hi
    have := hout i hi
    rw [show l + Lw/2 + 1 = l + (Lw/2+1) by ring]
    omega
  · have x1 : ∀ i, ln (win A l Lw / BB^1 + win A l Lw / BB^2) i =
        ln (win A l Lw) (1+i) + ln (win A l Lw) (2+i) := by
      intro i
      rw [ln_add _ _ _ (fun j => ?_), ln_shr, ln_shr]
      rw [ln_shr, ln_shr]
      have := wle (1+j); have := wle (2+j); omega
    have y1 : ∀ i, ln (win A l Lw + win A l Lw / BB^3) i =
        ln (win A l Lw) i + ln (win A l Lw) (3+i) := by
      intro i
      rw [ln_add _ _ _ (fun j => ?_), ln_shr]
      rw [ln_shr]
      have := wle j; have := wle (3+j); omega
    have y2 : ∀ i, ln (win A l Lw + win A l Lw / BB^3 + (2 * E' + (Y + 1)) * Rep Lw) i =
        ln (win A l Lw) i + ln (win A l Lw) (3+i) + if i < Lw then 2 * E' + (Y+1) else 0 := by
      intro i
      rw [ln_add _ _ _ (fun j => ?_), y1, ln_rep _ _ _ (by omega)]
      rw [y1, ln_rep _ _ _ (by omega)]
      have := wle j; have := wle (3+j)
      split_ifs <;> omega
    have c2 := cmp_sound (win A l Lw / BB^1 + win A l Lw / BB^2)
      (win A l Lw + win A l Lw / BB^3 + (2 * E' + (Y + 1)) * Rep Lw) Lw (Lw - 3)
      (fun i => by rw [x1]; have := wle (1+i); have := wle (2+i); omega)
      (fun i => by rw [y2]; have := wle i; have := wle (3+i); split_ifs <;> omega)
      (fun i hi => by rw [y2, x1, w0 i, w0 (3+i), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega)
      (Nat.sub_le _ _) h11
    intro i hi hi'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := c2 d (by omega)
    rw [y2, x1, w0, w0, w0, w0, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
      if_pos (by omega)] at this
    rw [show l + d + 3 = l + (3+d) by ring, show l + d + 1 = l + (1+d) by ring, show l + d + 2 = l + (2+d) by ring]
    exact this
  · intro i hi hi'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    have := s0 d (by omega)
    rw [w0, w0, if_pos (by omega), if_pos (by omega)] at this
    rw [show l + d + 2 = l + (d + 2) by ring]
    exact this

theorem row_sound (L Lw Lh A S p n E m F p' t e l : ℕ) (I : Inv n p A S E m F)
    (h : okRow (Rep 2097152) L Lw Lh A (nS S p') p n E m F p' t e l = true) :
    Good n ∧ Inv (n+1) p' (stp (rp (Rep 2097152) L) A (nS S p') t e) (nS S p') (nE (n+3) E e)
      (nm (mid (win (stp (rp (Rep 2097152) L) A (nS S p') t e) l Lw) Lw)) (nF (n+3) F e) := by
  simp only [okRow, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨p1, p2, p3⟩ := pchk_sound _ _ h1
  have hq : q (n+2) = p' := q_next (n+1) p p' I.hp p2 p1 p3
  obtain ⟨hS, hmb, hL, hL2, o, s, hU, hG, lo, up, ft⟩ := enclose n p A S E m F p' L t e I hq h2
  rw [rp_eq _ hL2] at h3 ⊢
  obtain ⟨r1, r2, r3, r4, r5⟩ := okR_sound L Lw Lh _ l _ _ _ _ hmb hL h3
  generalize stp (Rep L) A (nS S p') t e = A' at *
  refine ⟨?_, ⟨hS, hq, r2, o, s+e, lo, up, ft⟩⟩
  have hps : (0:ℤ) < 2^(s+e) := by positivity
  have hX : ((2 * (m+E) : ℕ) : ℤ) * 2^s < gapX m E e * 2^(s+e) := by
    have := Int.ofNat_lt.mpr (gap_lt (2*(m+E)) e)
    calc _ < (((2*(m+E)) / 2^e + 1) * 2^e : ℕ) * (2:ℤ)^s := mul_lt_mul_of_pos_right this (by positivity)
      _ = _ := by rw [pow_add, show gapX m E e = (2*(m+E)) / 2^e + 1 from rfl]; push_cast; ring
  have hY : ((2 * F : ℕ) : ℤ) * 2^s < gapY F e * 2^(s+e) := by
    have := Int.ofNat_lt.mpr (gap_lt (2*F) e)
    calc _ < (((2*F) / 2^e + 1) * 2^e : ℕ) * (2:ℤ)^s := mul_lt_mul_of_pos_right this (by positivity)
      _ = _ := by rw [pow_add, show gapY F e = (2*F) / 2^e + 1 from rfl]; push_cast; ring
  have hE : (0:ℤ) ≤ nE (n+3) E e := Int.natCast_nonneg _
  generalize nE (n+3) E e = E' at *
  generalize gapX m E e = X at *
  generalize gapY F e = Y at *
  have key : ∀ (x : ℕ) (j : ℤ), (∀ i, i < l ∨ l + Lw ≤ i → ln A' i + (E' + X + 1) ≤ ln A' x) →
      (j < o + l ∨ o + l + Lw ≤ j) → bz (n+1) j + 2 * (((m+E : ℕ) : ℤ) * 2^s) < bz (n+1) (o + x) := by
    intro x j hx hj
    have h7 := lo (o + x)
    rw [add_sub_cancel_left, lz_nat] at h7
    have h8 : lz A' (j-o) + (E' + X + 1) ≤ ln A' x := by
      rcases lt_or_ge (j-o) 0 with h0 | h0
      · rw [lz_neg _ _ h0]
        have := hx (l+Lw) (Or.inr le_rfl)
        omega
      · obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h0
        rw [hy, lz_nat]
        have := hx y (by omega)
        exact_mod_cast this
    have h9 := up j
    have h10 := mul_le_mul_of_nonneg_right h8 hps.le
    push_cast at hX ⊢
    nlinarith
  refine ⟨o + l, o + l + Lw, o + (l + Lw/2 : ℕ), ((m+E : ℕ) : ℤ) * 2^s, F * 2^s, ?_, ?_, hU, hG, ?_, ?_, ?_⟩
  · push_cast; omega
  · push_cast; omega
  · intro j hj
    refine ⟨key _ j (fun i hi => (r3 i hi).1) hj, ?_⟩
    have := key (l + Lw/2 + 1) j (fun i hi => (r3 i hi).2) hj
    rw [show o + ((l + Lw/2 : ℕ) : ℤ) + 1 = o + ((l + Lw/2 + 1 : ℕ) : ℤ) by push_cast; ring]
    exact this
  · intro j hj hj'
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - o by omega)
    have ej : j = o + i := by omega
    subst ej
    have h7 := r4 i (by omega) (by omega)
    have a0 := up (o+i)
    have a3 := up (o+i+3)
    have a1 := lo (o+i+1)
    have a2 := lo (o+i+2)
    rw [show o + (i:ℤ) - o = (i:ℕ) by ring, lz_nat] at a0
    rw [show o + (i:ℤ) + 3 - o = ((i+3:ℕ):ℤ) by push_cast; ring, lz_nat] at a3
    rw [show o + (i:ℤ) + 1 - o = ((i+1:ℕ):ℤ) by push_cast; ring, lz_nat] at a1
    rw [show o + (i:ℤ) + 2 - o = ((i+2:ℕ):ℤ) by push_cast; ring, lz_nat] at a2
    have h8 : ((ln A' i : ℤ) + ln A' (i+3) + (2*E' + (Y+1))) ≤ ln A' (i+1) + ln A' (i+2) := by exact_mod_cast h7
    have h10 := mul_le_mul_of_nonneg_right h8 hps.le
    push_cast at hY
    unfold FT
    nlinarith
  · intro j hj hj'
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - o by omega)
    have ej : j = o + i := by omega
    subst ej
    have a0 := up (o+i)
    have b0 := lo (o+i)
    have a2 := up (o+i+2)
    have b2 := lo (o+i+2)
    rw [show o + (i:ℤ) - o = (i:ℕ) by ring, lz_nat] at a0 b0
    rw [show o + (i:ℤ) + 2 - o = ((i+2:ℕ):ℤ) by push_cast; ring, lz_nat] at a2 b2
    intro heq
    rcases r5 i (by omega) (by omega) with h7 | h7
    · have h8 : ((ln A' i : ℤ) + (E' + 1)) ≤ ln A' (i+2) := by exact_mod_cast h7
      have h10 := mul_le_mul_of_nonneg_right h8 hps.le
      linarith
    · have h8 : ((ln A' (i+2) : ℤ) + (E' + 1)) ≤ ln A' i := by exact_mod_cast h7
      have h10 := mul_le_mul_of_nonneg_right h8 hps.le
      linarith

theorem chk_sound (L Lw Lh Af Sf pf nf Ef mf Ff : ℕ) (rows : List Row) : ∀ A S p n E m F : ℕ,
    Inv n p A S E m F → chk (Rep 2097152) L Lw Lh Af Sf pf nf Ef mf Ff rows A S p n E m F = true →
    (∀ i, n ≤ i → i < nf → Good i) ∧ n ≤ nf ∧ Inv nf pf Af Sf Ef mf Ff := by
  induction rows with
  | nil =>
    intro A S p n E m F I h
    change okEnd Af Sf pf nf Ef mf Ff A S p n E m F = true at h
    simp only [okEnd, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true h1
    obtain rfl := Nat.eq_of_beq_eq_true h2
    obtain rfl := Nat.eq_of_beq_eq_true h3
    obtain rfl := Nat.eq_of_beq_eq_true h4
    have h5 := Nat.le_of_ble_eq_true h5
    have h6 := Nat.le_of_ble_eq_true h6
    have h7 := Nat.le_of_ble_eq_true h7
    refine ⟨fun i hi hi' => by omega, le_rfl, I.hS, I.hp, fun i => (I.hm i).trans h6, ?_⟩
    obtain ⟨o, s, lo, up, ft⟩ := I.ex
    refine ⟨o, s, lo, fun j => (up j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)),
      fun j => (ft j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
    · have : (E:ℤ) ≤ Ef := by exact_mod_cast h5
      linarith
    · exact_mod_cast h7
  | cons r rows ih =>
    intro A S p n E m F I h
    change and (okRow (Rep 2097152) L Lw Lh A (nS S r.1) p n E m F r.1 r.2.1 r.2.2.1 r.2.2.2)
      (chk (Rep 2097152) L Lw Lh Af Sf pf nf Ef mf Ff rows
        (stp (rp (Rep 2097152) L) A (nS S r.1) r.2.1 r.2.2.1) (nS S r.1) r.1 (n+1) (nE (n+3) E r.2.2.1)
          (nm (mid (win (stp (rp (Rep 2097152) L) A (nS S r.1) r.2.1 r.2.2.1) r.2.2.2 Lw) Lw))
          (nF (n+3) F r.2.2.1)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨g, I'⟩ := row_sound L Lw Lh A S p n E m F r.1 r.2.1 r.2.2.1 r.2.2.2 I h.1
    obtain ⟨g2, hn, I2⟩ := ih _ _ _ _ _ _ _ I' h.2
    refine ⟨fun i hi hi' => ?_, by omega, I2⟩
    rcases Nat.eq_or_lt_of_le hi with h0 | h0
    · exact h0 ▸ g
    · exact g2 i h0 hi'

theorem phk_sound (L n p A S E m F0 f F : ℕ) (I : Inv n p A S E m F0)
    (h : phk (Rep 2097152) L A E m f F = true) : Inv n p A S E m F := by
  simp only [phk, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h2 : 3 ≤ L := Nat.le_of_ble_eq_true h2
  have h3 : L ≤ 2097152 := Nat.le_of_ble_eq_true h3
  have h4 : 2 * m + f + 1 ≤ HB := Nat.le_of_ble_eq_true h4
  have h5 : f + 2 * E ≤ F := Nat.le_of_ble_eq_true h5
  have h1' : A / BB ^ (L-3) = 0 := by
    have := Nat.eq_of_beq_eq_true h1
    rw [shr_eq] at this; exact this
  have hz : ∀ i, L - 3 ≤ i → ln A i = 0 := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [← ln_shr, h1', ln_nil]
  have hBB := BB_two
  have hm := I.hm
  rw [rp_eq _ h3, shr60, shr120, shl180] at h6 h7
  change cmp (A * BB^3 + A + f * Rep L) (A * BB^3 / BB^1 + A * BB^3 / BB^2) (Rep L) (Rep L) = true at h6
  change cmp (A * BB^3 / BB^1 + A * BB^3 / BB^2 + f * Rep L) (A * BB^3 + A) (Rep L) (Rep L) = true at h7
  have x1 : ∀ i, ln (A * BB^3 / BB^1 + A * BB^3 / BB^2) i = ln (A * BB^3) (1+i) + ln (A * BB^3) (2+i) := by
    intro i
    have b : ∀ j, ln (A * BB^3) j ≤ m := by
      intro j; rw [ln_mul_pow]; split_ifs
      · exact hm _
      · exact Nat.zero_le _
    rw [ln_add _ _ _ (fun j => ?_), ln_shr, ln_shr]
    rw [ln_shr, ln_shr]
    have := b (1+j); have := b (2+j); omega
  have b : ∀ j, ln (A * BB^3) j ≤ m := by
    intro j; rw [ln_mul_pow]; split_ifs
    · exact hm _
    · exact Nat.zero_le _
  have y1 : ∀ i, ln (A * BB^3 + A) i = ln (A * BB^3) i + ln A i := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_)]
    have := b j; have := hm j; omega
  have x2 : ∀ i, ln (A * BB^3 / BB^1 + A * BB^3 / BB^2 + f * Rep L) i =
      ln (A * BB^3) (1+i) + ln (A * BB^3) (2+i) + if i < L then f else 0 := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_), x1, ln_rep _ _ _ (by omega)]
    rw [x1, ln_rep _ _ _ (by omega)]
    have := b (1+j); have := b (2+j); split_ifs <;> omega
  have y2 : ∀ i, ln (A * BB^3 + A + f * Rep L) i = ln (A * BB^3) i + ln A i + if i < L then f else 0 := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_), y1, ln_rep _ _ _ (by omega)]
    rw [y1, ln_rep _ _ _ (by omega)]
    have := b j; have := hm j; split_ifs <;> omega
  have z3 : ∀ i, L ≤ i → ln (A * BB^3) i = 0 := by
    intro i hi
    rw [ln_mul_pow, if_pos (by omega)]; exact hz _ (by omega)
  have c1 := cmp_sound _ _ L L (fun i => by rw [y2]; have := b i; have := hm i; split_ifs <;> omega)
    (fun i => by rw [x1]; have := b (1+i); have := b (2+i); omega)
    (fun i hi => by rw [x1, z3 _ (by omega), z3 _ (by omega)]; exact Nat.zero_le _) le_rfl h6
  have c2 := cmp_sound _ _ L L (fun i => by rw [x2]; have := b (1+i); have := b (2+i); split_ifs <;> omega)
    (fun i => by rw [y1]; have := b i; have := hm i; omega)
    (fun i hi => by rw [y1, z3 _ hi, hz _ (by omega)]; exact Nat.zero_le _) le_rfl h7
  refine ⟨I.hS, I.hp, I.hm, ?_⟩
  obtain ⟨o, s, lo, up, -⟩ := I.ex
  refine ⟨o, s, lo, up, fun j => ?_⟩
  have hl : ∀ (r : ℕ) (x : ℤ) , x = r - 3 → lz A x = ln (A * BB^3) r := by
    intro r x hx
    rw [ln_mul_pow]
    split_ifs with h0
    · rw [show x = ((r-3 : ℕ) : ℤ) by omega, lz_nat]
    · exact_mod_cast lz_neg _ _ (by omega)
  have main : |lz A (j-o+1) + lz A (j-o+2) - lz A (j-o) - lz A (j-o+3)| ≤ f := by
    rcases lt_or_ge (j-o+3) 0 with h0 | h0
    · rw [lz_neg _ _ (by omega), lz_neg _ _ (by omega), lz_neg _ _ (by omega), lz_neg _ _ (by omega)]
      simp
    · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hl r (j-o) (by omega), hl (1+r) (j-o+1) (by push_cast; omega), hl (2+r) (j-o+2) (by push_cast; omega),
        show j-o+3 = (r:ℕ) from hr, lz_nat]
      rcases lt_or_ge r L with hL | hL
      · have g1 := c1 r hL
        have g2 := c2 r hL
        rw [x1, y2, if_pos hL] at g1
        rw [x2, y1, if_pos hL] at g2
        rw [abs_le]; constructor <;> omega
      · rw [z3 _ (by omega), z3 _ (by omega), z3 _ (by omega), hz _ (by omega)]; simp
  have hp : (0:ℤ) < 2^s := by positivity
  have h5' : (f:ℤ) + 2*E ≤ F := by exact_mod_cast h5
  have h9 := mul_le_mul_of_nonneg_right h5' hp.le
  have l0 := lo j; have l1 := lo (j+1); have l2 := lo (j+2); have l3 := lo (j+3)
  have u0 := up j; have u1 := up (j+1); have u2 := up (j+2); have u3 := up (j+3)
  rw [show j + 1 - o = j - o + 1 by ring] at l1 u1
  rw [show j + 2 - o = j - o + 2 by ring] at l2 u2
  rw [show j + 3 - o = j - o + 3 by ring] at l3 u3
  obtain ⟨m1, m2⟩ := abs_le.mp main
  have m1' := mul_le_mul_of_nonneg_right m1 hp.le
  have m2' := mul_le_mul_of_nonneg_right m2 hp.le
  unfold FT
  rw [abs_le]
  constructor <;> nlinarith

end A359.Fin

/-! Blocks of rows: one exact product for several rows, checked near the window only. -/

namespace A359.Fin
open Finset Polynomial

theorem okS_sound (L Lw Lh A l m m1 th : ℕ) (hm : ∀ i, ln A i ≤ m)
    (h : okS (Rep 2097152) L Lw Lh A l m m1 th = true) :
    m1 < HB ∧ (∀ i, ln A i ≤ m1) ∧ ∀ i, i < l ∨ l + Lw ≤ i → ln A i ≤ th := by
  simp only [okS, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have h2 : L ≤ l + (Lw + Lh) := Nat.le_of_ble_eq_true h2
  have h3 : l ≤ 2097152 := Nat.le_of_ble_eq_true h3
  have h4 : Lw ≤ 2097152 := Nat.le_of_ble_eq_true h4
  have h5 : Lh ≤ 2097152 := Nat.le_of_ble_eq_true h5
  have h6 : m ≤ HB := Nat.le_of_ble_eq_true h6
  have h7 : m1 + 1 ≤ HB := Nat.le_of_ble_eq_true h7
  have h8 : th ≤ m1 := Nat.le_of_ble_eq_true h8
  have h1' : A / BB ^ L = 0 := by
    have := Nat.eq_of_beq_eq_true h1
    rw [shr_eq] at this; exact this
  rw [rp_eq _ h4] at h9
  rw [rp_eq _ h3] at h10
  rw [rp_eq _ h5, shr_eq] at h11
  have c1 := cbd_sound _ _ _ (fun i => by rw [ln_win]; split_ifs <;> [exact (hm _).trans h6; exact Nat.zero_le _]) h7 h9
  have c2 := cbd_sound _ _ _ (fun i => (hm i).trans h6) (by omega) h10
  have c3 := cbd_sound _ _ _ (fun i => by rw [ln_shr]; exact (hm _).trans h6) (by omega) h11
  have hout : ∀ i, i < l ∨ l + Lw ≤ i → ln A i ≤ th := by
    intro i hi
    rcases hi with hi | hi
    · exact c2 i hi
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      rcases lt_or_ge d Lh with hd | hd
      · have := c3 d hd
        rw [ln_shr] at this; exact this
      · obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show L ≤ l + Lw + d by omega)
        rw [hx, ← ln_shr, h1', ln_nil]; exact Nat.zero_le _
  refine ⟨h7, fun i => ?_, hout⟩
  by_cases hi : i < l ∨ l + Lw ≤ i
  · exact (hout i hi).trans h8
  · push Not at hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi.1
    have := c1 d (by omega)
    rw [ln_win, if_pos (by omega)] at this; exact this

theorem okW_sound (Lx w mb d out c : ℕ) (hw : ∀ i, ln w i ≤ mb) (hz : ∀ i, Lx ≤ i → ln w i = 0)
    (hc : 1 ≤ c) (hcd : c ≤ d) (h : okW (Rep 2097152) Lx w mb d out c = true) :
    2 * mb + d ≤ HB ∧ 4 ≤ Lx ∧ out < ln w (Lx/2) ∧ out < ln w (Lx/2+1) ∧
    (∀ i, i + 3 < Lx → ln w i + ln w (i+3) + d ≤ ln w (i+1) + ln w (i+2)) ∧
    ∀ i, i + 2 < Lx → ln w i + c ≤ ln w (i+2) ∨ ln w (i+2) + c ≤ ln w i := by
  simp only [okW, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
  have h1 : 2 * mb + d ≤ HB := Nat.le_of_ble_eq_true h1
  have h2 : 1 ≤ d := Nat.le_of_ble_eq_true h2
  have h3 : 4 ≤ Lx := Nat.le_of_ble_eq_true h3
  have h4 : Lx ≤ 2097152 := Nat.le_of_ble_eq_true h4
  have h5 : out + 1 ≤ mid w Lx := Nat.le_of_ble_eq_true h5
  rw [rp_eq _ h4, rp_eq _ (by exact (Nat.sub_le _ _).trans h4), shr60, shr120, shr180] at h6
  change cmp (w / BB^1 + w / BB^2) (w + w / BB^3 + d * Rep Lx) (Rep Lx) (Rep (Lx - 3)) = true at h6
  rw [rp_eq _ h4, rp_eq _ (by exact (Nat.sub_le _ _).trans h4)] at h0
  have s0 := sep_sound w Lx c mb hw hz (by omega) hc h0
  have hBB := BB_two
  have hmid := mid_le w Lx
  have x1 : ∀ i, ln (w / BB^1 + w / BB^2) i = ln w (1+i) + ln w (2+i) := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_), ln_shr, ln_shr]
    rw [ln_shr, ln_shr]
    have := hw (1+j); have := hw (2+j); omega
  have y1 : ∀ i, ln (w + w / BB^3) i = ln w i + ln w (3+i) := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_), ln_shr]
    rw [ln_shr]
    have := hw j; have := hw (3+j); omega
  have y2 : ∀ i, ln (w + w / BB^3 + d * Rep Lx) i = ln w i + ln w (3+i) + if i < Lx then d else 0 := by
    intro i
    rw [ln_add _ _ _ (fun j => ?_), y1, ln_rep _ _ _ (by omega)]
    rw [y1, ln_rep _ _ _ (by omega)]
    have := hw j; have := hw (3+j)
    split_ifs <;> omega
  have c2 := cmp_sound _ _ Lx (Lx - 3)
    (fun i => by rw [x1]; have := hw (1+i); have := hw (2+i); omega)
    (fun i => by rw [y2]; have := hw i; have := hw (3+i); split_ifs <;> omega)
    (fun i hi => by rw [y2, x1, hz i hi, hz (3+i) (by omega), if_neg (by omega)]; omega)
    (Nat.sub_le _ _) h6
  refine ⟨h1, h3, by omega, by omega, fun i hi => ?_, s0⟩
  have := c2 i (by omega)
  rw [y2, x1, if_pos (by omega)] at this
  rw [show i + 3 = 3 + i by ring, show i + 1 = 1 + i by ring, show i + 2 = 2 + i by ring]
  exact this

theorem sum_bound (k : ℕ) (f : ℤ → ℤ) (C j : ℤ) (h : ∀ i, i < k → f (j - q i) ≤ C) :
    ∑ i ∈ range k, f (j - q i) ≤ k * C := by
  refine (sum_le_sum fun i hi => h i (mem_range.mp hi)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

/-- state inside a block: `A * P` is the exact product so far, `D` its part near the window -/
structure Run (o : ℤ) (s A m1 th E F l Lw x0 N0 n p K r D S P : ℕ) : Prop where
  hS : S = ∑ i ∈ range (n+2), BB ^ q i
  hp : q (n+1) = p
  hT : ∀ i, ln (A * P) i ≤ K * m1
  hD : ∀ i, ln D i ≤ K * m1
  lo : ∀ j, lz (A * P) (j-o) * 2^s ≤ bz n j
  up : ∀ j, bz n j ≤ (lz (A * P) (j-o) + (K * E : ℕ)) * 2^s
  ft : ∀ j, |FT (bz n) j| ≤ (K * F : ℕ) * 2^s
  out : ∀ j, j < o + l ∨ o + l + Lw + r ≤ j → bz n j ≤ (K * (th + E) : ℕ) * 2^s
  dd : ∀ x, r ≤ x → x < N0 → ln D x = ln (A * P) (x0 + x)

theorem run_step (o : ℤ) (s A m1 th E F l Lw Q n p K r D S P p' : ℕ) (hQ : Q ≤ l)
    (R : Run o s A m1 th E F l Lw (l - Q) (Q + (Lw + Q)) n p K r D S P)
    (h1 : pchk p p' = true) (h2 : r + p' ≤ Q)
    (h3 : okW (Rep 2097152) (Lw + (r + p')) (win (D * nS S p') Q (Lw + (r + p'))) (K * (n+3) * m1)
      (2 * (K * (n+3) * E) + 2 * (K * F) + 1) (K * (n+3) * (th + E) + 2 * (K * (m1 + E)))
      (K * (n+3) * E + 1) = true) :
    Good n ∧ Run o s A m1 th E F l Lw (l - Q) (Q + (Lw + Q)) (n+1) p' (K * (n+3)) (r + p') (D * nS S p')
      (nS S p') (P * nS S p') := by
  obtain ⟨p1, p2, p3⟩ := pchk_sound _ _ h1
  have hq : q (n+2) = p' := q_next (n+1) p p' R.hp p2 p1 p3
  have hS : nS S p' = ∑ i ∈ range (n+3), BB ^ q i := by
    rw [nS_eq, R.hS, sum_range_succ _ (n+2), hq]
  have hk0 : 2 * (K * (n+3) * m1) + (2 * (K * (n+3) * E) + 2 * (K * F) + 1) ≤ HB := by
    simp only [okW, Bool.and_eq_true] at h3
    exact Nat.le_of_ble_eq_true h3.2.1
  have ek : K * (n+3) * m1 = (n+3) * (K * m1) := by ring
  have hk : (n+3) * (K * m1) < BB := by have := BB_two; have : 0 < HB := by decide
                                        omega
  have eP : A * (P * nS S p') = (A * P) * nS S p' := (mul_assoc _ _ _).symm
  have m1T := ln_mul_sum (A * P) (K * m1) R.hT q (n+3) hk
  have m1D := ln_mul_sum D (K * m1) R.hD q (n+3) hk
  rw [← hS] at m1T m1D
  have hD' : ∀ i, ln (D * nS S p') i ≤ K * (n+3) * m1 := fun i => by rw [ek]; exact m1D.2 i
  have hT' : ∀ i, ln (A * (P * nS S p')) i ≤ K * (n+3) * m1 := fun i => by rw [ek, eP]; exact m1T.2 i
  have small : ∀ i, i < n+3 → q i ≤ p' := by
    intro i hi
    rw [← hq]; exact q_mono.monotone (by omega)
  have dd' : ∀ x, r + p' ≤ x → x < Q + (Lw + Q) → ln (D * nS S p') x = ln (A * (P * nS S p')) (l - Q + x) := by
    intro x h5 h6
    rw [eP, m1T.1, m1D.1]
    refine sum_congr rfl fun i hi => ?_
    have h7 := small i (mem_range.mp hi)
    rw [if_pos (by omega), if_pos (by omega), R.dd _ (by omega) (by omega)]
    congr 1; omega
  have hps : (0:ℤ) < 2^s := by positivity
  have esum : ∀ j, lz (A * (P * nS S p')) (j-o) = ∑ i ∈ range (n+3), lz (A * P) (j - q i - o) := by
    intro j
    rw [eP, hS, lz_mul _ (K * m1) _ R.hT hk]
    exact sum_congr rfl fun i _ => by congr 1; ring
  have lo' : ∀ j, lz (A * (P * nS S p')) (j-o) * 2^s ≤ bz (n+1) j := by
    intro j
    rw [bz_succ, esum, sum_mul]; exact sum_le_sum fun i _ => R.lo _
  have up' : ∀ j, bz (n+1) j ≤ (lz (A * (P * nS S p')) (j-o) + (K * (n+3) * E : ℕ)) * 2^s := by
    intro j
    have : (lz (A * (P * nS S p')) (j-o) + (K * (n+3) * E : ℕ)) =
        ∑ i ∈ range (n+3), (lz (A * P) (j - q i - o) + (K * E : ℕ)) := by
      rw [esum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    rw [bz_succ, this, sum_mul]; exact sum_le_sum fun i _ => R.up _
  have ft' : ∀ j, |FT (bz (n+1)) j| ≤ (K * (n+3) * F : ℕ) * 2^s := by
    intro j
    rw [FT_succ]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_bound (n+3) (fun x => |FT (bz n) x|) _ j (fun i _ => R.ft _)).trans (le_of_eq ?_)
    push_cast; ring
  have out' : ∀ j, j < o + l ∨ o + l + Lw + (r + p' : ℕ) ≤ j → bz (n+1) j ≤ (K * (n+3) * (th + E) : ℕ) * 2^s := by
    intro j hj
    rw [bz_succ]
    refine (sum_bound (n+3) (bz n) _ j (fun i hi => R.out _ ?_)).trans (le_of_eq ?_)
    · have := small i hi
      push_cast at hj
      omega
    · push_cast; ring
  have wl : ∀ i, ln (win (D * nS S p') Q (Lw + (r + p'))) i = if i < Lw + (r + p') then ln (A * (P * nS S p')) (l + i) else 0 := by
    intro i
    rw [ln_win]
    split_ifs with h5
    · rw [dd' _ (by omega) (by omega)]; congr 1; omega
    · rfl
  obtain ⟨-, w2, w3, w4, w5, w6⟩ := okW_sound _ _ _ _ _ _
    (fun i => by rw [ln_win]; split_ifs <;> [exact hD' _; exact Nat.zero_le _])
    (fun i hi => by rw [ln_win, if_neg (by omega)]) (Nat.succ_pos _) (by omega) h3
  rw [wl, if_pos (by omega)] at w3 w4
  refine ⟨?_, ⟨hS, hq, hT', hD', lo', up', ft', out', dd'⟩⟩
  have hU : ∀ j, bz n j ≤ (K * (m1 + E) : ℕ) * 2^s := by
    intro j
    refine (R.up j).trans (mul_le_mul_of_nonneg_right ?_ hps.le)
    have : lz (A * P) (j-o) ≤ (K * m1 : ℕ) := by
      unfold lz; split_ifs
      · exact_mod_cast R.hT _
      · exact Int.natCast_nonneg _
    push_cast at this ⊢; linarith
  have key : ∀ (x : ℕ) (j : ℤ), K * (n+3) * (th + E) + 2 * (K * (m1 + E)) < ln (A * (P * nS S p')) x →
      (j < o + l ∨ o + l + Lw + (r + p' : ℕ) ≤ j) →
      bz (n+1) j + 2 * (((K * (m1 + E) : ℕ) : ℤ) * 2^s) < bz (n+1) (o + x) := by
    intro x j hx hj
    have h7 := lo' (o + x)
    rw [add_sub_cancel_left, lz_nat] at h7
    have h8 := out' j hj
    have h9 : ((K * (n+3) * (th + E) : ℕ) : ℤ) + 2 * (K * (m1 + E) : ℕ) < ln (A * (P * nS S p')) x := by exact_mod_cast hx
    have h10 := mul_lt_mul_of_pos_right h9 hps
    linarith
  refine ⟨o + l, o + l + Lw + (r + p' : ℕ), o + (l + (Lw + (r + p'))/2 : ℕ), ((K * (m1 + E) : ℕ) : ℤ) * 2^s,
    (K * F : ℕ) * 2^s, ?_, ?_, hU, R.ft, ?_, ?_, ?_⟩
  · push_cast; omega
  · push_cast; omega
  · intro j hj
    refine ⟨key _ j w3 hj, ?_⟩
    have := key _ j w4 hj
    rw [show o + ((l + (Lw + (r + p'))/2 : ℕ) : ℤ) + 1 = o + ((l + ((Lw + (r + p'))/2 + 1) : ℕ) : ℤ) by push_cast; ring]
    exact this
  · intro j hj hj'
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - o - l by omega)
    have ej : j = o + (l + i : ℕ) := by push_cast; omega
    have hi2 : i + 3 < Lw + (r + p') := by push_cast at hj'; omega
    subst ej
    have h7 := w5 i hi2
    rw [wl, wl, wl, wl, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)] at h7
    have a0 := up' (o+(l+i : ℕ))
    have a3 := up' (o+(l+i : ℕ)+3)
    have a1 := lo' (o+(l+i : ℕ)+1)
    have a2 := lo' (o+(l+i : ℕ)+2)
    rw [show o + ((l+i : ℕ):ℤ) - o = (l+i:ℕ) by ring, lz_nat] at a0
    rw [show o + ((l+i : ℕ):ℤ) + 3 - o = ((l+(i+3):ℕ):ℤ) by push_cast; ring, lz_nat] at a3
    rw [show o + ((l+i : ℕ):ℤ) + 1 - o = ((l+(i+1):ℕ):ℤ) by push_cast; ring, lz_nat] at a1
    rw [show o + ((l+i : ℕ):ℤ) + 2 - o = ((l+(i+2):ℕ):ℤ) by push_cast; ring, lz_nat] at a2
    have h8 : ((ln (A * (P * nS S p')) (l+i) : ℤ) + ln (A * (P * nS S p')) (l+(i+3)) +
      (2 * (K * (n+3) * E : ℕ) + 2 * (K * F : ℕ) + 1)) ≤
      ln (A * (P * nS S p')) (l+(i+1)) + ln (A * (P * nS S p')) (l+(i+2)) := by exact_mod_cast h7
    have h10 := mul_le_mul_of_nonneg_right h8 hps.le
    unfold FT
    linarith
  · intro j hj hj'
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - o - l by omega)
    have ej : j = o + (l + i : ℕ) := by push_cast; omega
    have hi2 : i + 2 < Lw + (r + p') := by push_cast at hj'; omega
    subst ej
    have h7 := w6 i hi2
    rw [wl, wl, if_pos (by omega), if_pos (by omega)] at h7
    have a0 := up' (o+(l+i : ℕ))
    have b0 := lo' (o+(l+i : ℕ))
    have a2 := up' (o+(l+i : ℕ)+2)
    have b2 := lo' (o+(l+i : ℕ)+2)
    rw [show o + ((l+i : ℕ):ℤ) - o = (l+i:ℕ) by ring, lz_nat] at a0 b0
    rw [show o + ((l+i : ℕ):ℤ) + 2 - o = ((l+(i+2):ℕ):ℤ) by push_cast; ring, lz_nat] at a2 b2
    intro heq
    rcases h7 with h7 | h7
    · have h8 : ((ln (A * (P * nS S p')) (l+i) : ℤ) + ((K * (n+3) * E : ℕ) + 1)) ≤
        ln (A * (P * nS S p')) (l+(i+2)) := by exact_mod_cast h7
      have h10 := mul_le_mul_of_nonneg_right h8 hps.le
      linarith
    · have h8 : ((ln (A * (P * nS S p')) (l+(i+2)) : ℤ) + ((K * (n+3) * E : ℕ) + 1)) ≤
        ln (A * (P * nS S p')) (l+i) := by exact_mod_cast h7
      have h10 := mul_le_mul_of_nonneg_right h8 hps.le
      linarith

theorem okB_sound (o : ℤ) (s A m1 th E F l Lw Q : ℕ) (hQ : Q ≤ l) (b : List ℕ) : ∀ n p K r D S P : ℕ,
    Run o s A m1 th E F l Lw (l - Q) (Q + (Lw + Q)) n p K r D S P →
    okB (Rep 2097152) Lw Q E m1 th F b D S p n K r = true →
    n ≤ lN b n ∧ (∀ i, n ≤ i → i < lN b n → Good i) ∧
    ∃ r' D', Run o s A m1 th E F l Lw (l - Q) (Q + (Lw + Q)) (lN b n) (lp b p) (lK b n K) r' D' (lS b S) (pS b S P) := by
  induction b with
  | nil =>
    intro n p K r D S P R _
    exact ⟨le_rfl, fun i h1 h2 => absurd h2 (not_lt.mpr h1), r, D, R⟩
  | cons p' b ih =>
    intro n p K r D S P R h
    change and (pchk p p') (and (Nat.ble (Nat.add r p') Q) (and _
      (okB (Rep 2097152) Lw Q E m1 th F b (D * nS S p') (nS S p') p' (n+1) (K * (n+3)) (r + p')))) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨g, R'⟩ := run_step o s A m1 th E F l Lw Q n p K r D S P p' hQ R h1 (Nat.le_of_ble_eq_true h2) h3
    obtain ⟨g1, g2, g3⟩ := ih _ _ _ _ _ _ _ R' h4
    change n ≤ lN b (n+1) ∧ (∀ i, n ≤ i → i < lN b (n+1) → Good i) ∧ _
    refine ⟨by omega, fun i a1 a2 => ?_, g3⟩
    rcases Nat.eq_or_lt_of_le a1 with h0 | h0
    · exact h0 ▸ g
    · exact g2 i h0 a2

theorem block_sound (L Lw Lh A S p n E m F t e l Q m1 th : ℕ) (b : List ℕ) (I : Inv n p A S E m F)
    (h : okBlock (Rep 2097152) L Lw Lh A S p n E m F b t e l Q m1 th = true) :
    n ≤ lN b n ∧ (∀ i, n ≤ i → i < lN b n → Good i) ∧
    Inv (lN b n) (lp b p) (stp (rp (Rep 2097152) L) A (pS b S 1) t e) (lS b S) (nE (lK b n 1) E e)
      (lK b n 1 * m1 / 2^e) (nF (lK b n 1) F e) := by
  simp only [okBlock, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h2 : Q ≤ l := Nat.le_of_ble_eq_true h2
  obtain ⟨a1, a2, a3⟩ := okS_sound L Lw Lh A l m m1 th I.hm h1
  obtain ⟨o, s, lo, up, ft⟩ := I.ex
  have hps : (0:ℤ) < 2^s := by positivity
  have R0 : Run o s A m1 th E F l Lw (l - Q) (Q + (Lw + Q)) n p 1 0 (win A (l - Q) (Q + (Lw + Q))) S 1 := by
    refine ⟨I.hS, I.hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using a2
    · intro i; rw [ln_win]; split_ifs
      · simpa using a2 _
      · exact Nat.zero_le _
    · simpa using lo
    · simpa using up
    · simpa using ft
    · intro j hj
      refine (up j).trans (mul_le_mul_of_nonneg_right ?_ hps.le)
      have : lz A (j-o) ≤ th := by
        rcases lt_or_ge (j-o) 0 with h0 | h0
        · rw [lz_neg _ _ h0]; exact Int.natCast_nonneg _
        · obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le h0
          rw [hy, lz_nat]
          exact_mod_cast a3 y (by push_cast at hj; omega)
      push_cast; linarith
    · intro x _ hx
      rw [ln_win, if_pos hx, mul_one]
  obtain ⟨g1, g2, r', D', R⟩ := okB_sound o s A m1 th E F l Lw Q h2 b n p 1 0 _ S 1 R0 h3
  refine ⟨g1, g2, ?_⟩
  obtain ⟨b1, b2, -, -, b5⟩ := lz_stp L A (pS b S 1) t (lK b n 1) m1 e R.hT h4
  rw [rp_eq _ b5]
  generalize lK b n 1 = K at *
  generalize pS b S 1 = P at *
  refine ⟨R.hS, R.hp, b2, o + t, s + e, ?_, ?_, ?_⟩
  · intro j
    rw [← sub_sub, b1, pow_add]
    refine le_trans ?_ (R.lo j)
    have e3 := Int.ediv_mul_le (lz (A * P) (j-o)) (b := 2^e) (by positivity)
    calc _ = (lz (A * P) (j-o) / 2^e * 2^e) * 2^s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e3 (by positivity)
  · intro j
    rw [← sub_sub, b1, pow_add]
    refine (R.up j).trans ?_
    have hp : (0:ℤ) < 2^e := by positivity
    have e3 := Int.mul_ediv_add_emod (lz (A * P) (j-o)) (2^e)
    have e4 := Int.emod_lt_of_pos (lz (A * P) (j-o)) hp
    have e5 : ((K*E : ℕ) : ℤ) + 2^e - 1 ≤ nE K E e * 2^e := by
      have h7 := nE_le K E e
      have h8 : 0 < 2^e := by positivity
      have h9 : (K*E + 2^e : ℕ) ≤ nE K E e * 2^e + 1 := by omega
      have := (Int.ofNat_le.mpr h9)
      push_cast at this ⊢; linarith
    have e6 : lz (A * P) (j-o) + (K*E : ℕ) ≤ (lz (A * P) (j-o) / 2^e + nE K E e) * 2^e := by
      have e7 : (lz (A * P) (j-o) / 2^e + nE K E e) * 2^e =
        2^e * (lz (A * P) (j-o) / 2^e) + nE K E e * 2^e := by ring
      rw [e7]; linarith
    refine (mul_le_mul_of_nonneg_right e6 (by positivity)).trans (le_of_eq ?_)
    ring
  · intro j
    refine (R.ft j).trans ?_
    have h7 : (K*F : ℕ) ≤ nF K F e * 2^e := (gap_lt (K*F) e).le
    have h8 := Int.ofNat_le.mpr h7
    rw [pow_add]
    calc _ ≤ ((nF K F e * 2^e : ℕ) : ℤ) * 2^s := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by push_cast; ring

theorem chb_sound (L Lw Lh Af Sf pf nf Ef mf Ff : ℕ) (bs : List Block) : ∀ A S p n E m F : ℕ,
    Inv n p A S E m F → chb (Rep 2097152) L Lw Lh Af Sf pf nf Ef mf Ff bs A S p n E m F = true →
    (∀ i, n ≤ i → i < nf → Good i) ∧ n ≤ nf ∧ Inv nf pf Af Sf Ef mf Ff := by
  induction bs with
  | nil =>
    intro A S p n E m F I h
    exact chk_sound L Lw Lh Af Sf pf nf Ef mf Ff [] A S p n E m F I h
  | cons b bs ih =>
    intro A S p n E m F I h
    change and _ (chb (Rep 2097152) L Lw Lh Af Sf pf nf Ef mf Ff bs
      (stp (rp (Rep 2097152) L) A (pS b.1 S 1) b.2.1 b.2.2.1) (lS b.1 S) (lp b.1 p) (lN b.1 n)
      (nE (lK b.1 n 1) E b.2.2.1) (lK b.1 n 1 * b.2.2.2.2.2.1 / 2 ^ b.2.2.1) (nF (lK b.1 n 1) F b.2.2.1)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨g1, g2, I'⟩ := block_sound L Lw Lh A S p n E m F _ _ _ _ _ _ b.1 I h.1
    obtain ⟨g3, hn, I2⟩ := ih _ _ _ _ _ _ _ I' h.2
    refine ⟨fun i hi hi' => ?_, by omega, I2⟩
    rcases lt_or_ge i (lN b.1 n) with h0 | h0
    · exact g2 i hi h0
    · exact g3 i h0 hi'

end A359.Fin

/-! From the shape of a row to the tie step. -/

namespace A359.Fin
open Finset Polynomial

/-- last factor with the free prime replaced by any shift `s`, and the statement of the step for one `m` -/
noncomputable def ff (m s j : ℕ) : ℕ :=
  (B m * (∑ i ∈ range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff j + (B m * X^s).coeff j
def TieAt (m : ℕ) : Prop := ∀ j : ℕ,
  (∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, ff m s i ≤ ff m s j) →
  (∀ i : ℕ, i % 2 = (j+2) % 2 → ∃ s : ℕ, ff m s i ≤ ff m s (j+2)) →
  ∀ p : ℕ, Nat.Prime p → Nat.nth Nat.Prime (m+1) < p → ff m p j = ff m p (j+2) →
    ∃ r : ℕ, Nat.Prime r ∧ Nat.nth Nat.Prime (m+1) < r ∧ r < p

theorem shift_coeff (m s j : ℕ) : (((B m) * X^s).coeff j : ℤ) = bz m (j - s) := by
  rw [coeff_mul_X_pow']
  split_ifs with h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show ((s + d : ℕ) : ℤ) - s = (d : ℕ) by push_cast; ring, bz_nat, Nat.add_sub_cancel_left]
  · rw [bz, if_neg (by omega)]; rfl

/-- live positions lie in the window; a tie at the next prime would be a tie of row `m+1` inside the window -/
theorem tie_core (m : ℕ) (lo hi : ℤ) (c : ℤ → ℤ)
    (hc : ∀ j : ℕ, ((B m * (∑ i ∈ range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i)).coeff j : ℤ) = c j)
    (hout : ∀ j : ℕ, (j:ℤ) < lo ∨ hi < j → ∃ i : ℕ, i % 2 = j % 2 ∧ ∀ s : ℕ, c j + bz m (j - s) < c i + bz m (i - s))
    (hsep : ∀ t : ℤ, lo ≤ t → t + 2 ≤ hi → bz (m+1) t ≠ bz (m+1) (t+2)) : TieAt m := by
  intro j lj lj2 p hp hlt tie
  have ef : ∀ s j : ℕ, ((ff m s j : ℕ) : ℤ) = c j + bz m (j - s) := by
    intro s j
    rw [ff, Nat.cast_add, shift_coeff, hc]
  have hull : ∀ j : ℕ, (∀ i : ℕ, i % 2 = j % 2 → ∃ s : ℕ, ff m s i ≤ ff m s j) → lo ≤ j ∧ (j:ℤ) ≤ hi := by
    intro j hj
    by_contra hh
    obtain ⟨i, hi1, hi2⟩ := hout j (by omega)
    obtain ⟨s, hs⟩ := hj i hi1
    have h1 := hi2 s
    have h2 : ((ff m s i : ℕ) : ℤ) ≤ (ff m s j : ℕ) := by exact_mod_cast hs
    rw [ef, ef] at h2
    omega
  by_cases hq : p = q (m+2)
  · exfalso
    subst hq
    have eB : ∀ j : ℕ, bz (m+1) j = c j + bz m (j - q (m+2)) := by
      intro j
      have e : B (m+1) = B m * (∑ i ∈ range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i) + B m * X ^ q (m+2) := by
        rw [B_succ, sum_range_succ _ (m+2), mul_add]; rfl
      have e2 := congrArg (fun p => ((p.coeff j : ℕ) : ℤ)) e
      simp only [coeff_add, Nat.cast_add] at e2
      rw [shift_coeff, hc, ← bz_nat] at e2
      exact e2
    have h1 := hull j lj
    have h2 := hull (j+2) lj2
    refine hsep j h1.1 (by push_cast at h2; exact h2.2) ?_
    have t1 : ((ff m (q (m+2)) j : ℕ) : ℤ) = (ff m (q (m+2)) (j+2) : ℕ) := by exact_mod_cast tie
    rw [ef, ef, ← eB, ← eB] at t1
    rw [show ((j+2 : ℕ) : ℤ) = (j:ℤ) + 2 by push_cast; ring] at t1
    exact t1
  · refine ⟨q (m+2), q_prime _, q_mono (Nat.lt_succ_self (m+1)), ?_⟩
    by_contra hge
    have h5 : p < q (m+2) := lt_of_le_of_ne (not_lt.mp hge) hq
    have h6 := Nat.le_nth_of_lt_nth_succ (k := m+1) h5 hp
    exact absurd hlt (not_lt.mpr h6)

theorem tie_of (m : ℕ) (g : Good m) : TieAt m := by
  obtain ⟨lo, hi, c, U, G, h1, h2, hU, hG, ho, hw, sp⟩ := g
  refine tie_core m lo (hi-1) (fun j => bz (m+1) j - bz m (j - q (m+2))) ?_ ?_ ?_
  · intro j
    have e : B (m+1) = B m * (∑ i ∈ range (m+2), (X : ℕ[X]) ^ Nat.nth Nat.Prime i) + B m * X ^ q (m+2) := by
      rw [B_succ, sum_range_succ _ (m+2), mul_add]; rfl
    have e2 := congrArg (fun p => ((p.coeff j : ℕ) : ℤ)) e
    simp only [coeff_add, Nat.cast_add] at e2
    rw [shift_coeff, ← bz_nat] at e2
    linarith
  · intro j hj
    have hj' := ho j (by omega)
    have main : ∀ i : ℕ, bz (m+1) j + 2*U < bz (m+1) i → ∀ s : ℕ,
        (bz (m+1) j - bz m (j - q (m+2))) + bz m (j - s) < (bz (m+1) i - bz m (i - q (m+2))) + bz m (i - s) := by
      intro i hi s
      have b1 := bz_nonneg m (j - q (m+2)); have b2 := hU (j - s)
      have b3 := hU (i - q (m+2)); have b4 := bz_nonneg m (i - s)
      linarith
    have hU0 : 0 ≤ U := (bz_nonneg m 0).trans (hU 0)
    have nonneg : ∀ a, bz (m+1) j + 2*U < bz (m+1) a → 0 ≤ a := by
      intro a ha; by_contra hh
      have := bz_nonneg (m+1) j
      rw [bz, bz, if_neg hh] at ha
      rw [bz] at this; omega
    obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (nonneg c hj'.1)
    subst hx
    have e : (x:ℤ) + 1 = ((x+1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at hj'
    by_cases hp : x % 2 = j % 2
    · exact ⟨x, hp, main x hj'.1⟩
    · exact ⟨x+1, by omega, main (x+1) hj'.2⟩
  · intro t ht1 ht2
    exact sp t ht1 (by omega)

end A359.Fin

/-! Rows up to 17: exact packed products, checked directly. -/

namespace A359.Fin
open Finset Polynomial

def prl : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
def pr (i : ℕ) : ℕ := prl.getD i 0

theorem pr_ok : ∀ i < 20, (pr i).Prime ∧ Nat.count Nat.Prime (pr i) = i := by decide +kernel
theorem q_small (i : ℕ) (h : i < 20) : q i = pr i := by
  obtain ⟨h1, h2⟩ := pr_ok i h
  have := Nat.nth_count h1
  rw [h2] at this; exact this

/-- packed sum of the first `k` primes, exact packed rows, and a bound for their lanes -/
def sk (k : ℕ) : ℕ := Nat.rec 0 (fun i r => Nat.add r (Nat.pow BB (pr i))) k
def pk (n : ℕ) : ℕ := Nat.rec 1 (fun n r => Nat.mul r (sk (Nat.add n 3))) n
def fc (n : ℕ) : ℕ := Nat.rec 1 (fun n r => Nat.mul (Nat.add n 3) r) n

theorem sk_eq (k : ℕ) (h : k ≤ 20) : sk k = ∑ i ∈ range k, BB ^ q i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ, ← ih (by omega), q_small k (by omega)]; rfl

theorem fc_ok' : ∀ n < 17, (n+3) * fc n < BB := by decide +kernel

theorem pk_ok (n : ℕ) (h : n ≤ 17) : (∀ j, bz n j = lz (pk n) j) ∧ ∀ i, ln (pk n) i ≤ fc n := by
  induction n with
  | zero =>
    have h1 : ∀ i, ln (pk 0) i = if i = 0 then 1 else 0 := fun i => ln_const 1 i (by decide)
    constructor
    · intro j
      rcases lt_or_ge j 0 with hj | hj
      · rw [lz_neg _ _ hj, bz, if_neg (by omega)]
      · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hj
        rw [bz_nat, lz_nat, h1]
        simp [B, coeff_one]
    · intro i; rw [h1]; change _ ≤ 1; split_ifs <;> omega
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : pk (n+1) = pk n * ∑ i ∈ range (n+3), BB ^ q i := by
      rw [← sk_eq _ (by omega)]; rfl
    constructor
    · intro j
      rw [bz_succ, e, lz_mul _ (fc n) _ h2 (fc_ok' n (by omega))]
      exact sum_congr rfl fun i _ => h1 _
    · rw [e]; exact (ln_mul_sum _ _ h2 q _ (fc_ok' n (by omega))).2

theorem big_zero (A L i : ℕ) (h : A < BB ^ L) (hi : L ≤ i) : ln A i = 0 := by
  rw [ln, Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right BB_pos hi)), Nat.zero_mod]

theorem pk_lt : ∀ n < 18, pk n < BB ^ 600 := by decide +kernel

/-! the step for rows 4 to 16 -/

/-- centre, window and largest coefficient of the row -/
def tab2 (m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  [(25, 24, 28, 24), (36, 33, 38, 127), (46, 46, 49, 796), (58, 52, 66, 5839),
    (73, 65, 82, 47755), (88, 80, 100, 440205), (107, 97, 119, 4475314),
    (126, 116, 140, 49932632), (149, 136, 163, 610330716), (172, 159, 187, 8095193910),
    (197, 184, 213, 115395036780), (226, 211, 242, 1757214866847),
    (255, 239, 273, 28542878732204)].getD (m - 4) (0, 0, 0, 0)

/-- the row times the sum over the first `m+2` primes, and the row moved up by 60 lanes -/
def ck (m : ℕ) : ℕ := Nat.mul (pk m) (sk (m+2))
def p60 (m : ℕ) : ℕ := Nat.mul (pk m) (Nat.pow BB 60)

/-- outside position `j`: beaten by the centre of its parity, by more than any shifted term or for every shift -/
def beat (m i0 U j i : ℕ) : Prop := ln (ck m) j + U < ln (ck m) i ∨ (j < 59 ∧ i0 < 58 ∧
  ∀ s < 60, ln (ck m) j + ln (p60 m) (60 + j - s) < ln (ck m) i + ln (p60 m) (60 + i - s))
noncomputable instance (m i0 U j i : ℕ) : Decidable (beat m i0 U j i) := by unfold beat; infer_instance

theorem small2a : ∀ m < 17, 4 ≤ m → pk m < BB ^ 600 ∧ ck m < BB ^ 600 ∧ (m+2) * fc m < BB ∧
    (∀ i < 600, ln (pk m) i ≤ (tab2 m).2.2.2) := by decide +kernel
theorem small2b : ∀ m < 17, 4 ≤ m →
    (∀ j < 600, (j < (tab2 m).2.1 ∨ (tab2 m).2.2.1 < j) →
      beat m (tab2 m).1 (tab2 m).2.2.2 j ((tab2 m).1 + (j + (tab2 m).1) % 2)) ∧
    (tab2 m).2.2.2 < ln (ck m) (tab2 m).1 ∧ (tab2 m).2.2.2 < ln (ck m) ((tab2 m).1 + 1) := by decide +kernel
set_option synthInstance.maxSize 4000 in
theorem small2d : ∀ m < 17, 4 ≤ m → (tab2 m).2.2.1 < 600 ∧ ∀ t < 600, (tab2 m).2.1 ≤ t → t + 2 ≤ (tab2 m).2.2.1 →
      (ln (pk (m+1)) t < ln (pk (m+1)) (t+2) ∨ ln (pk (m+1)) (t+2) < ln (pk (m+1)) t) := by decide +kernel

theorem tie_small (m : ℕ) (h4 : 4 ≤ m) (h : m < 17) : TieAt m := by
  obtain ⟨a1, a2, a3, a4⟩ := small2a m h h4
  obtain ⟨b1, b2, b3⟩ := small2b m h h4
  obtain ⟨c1, c2⟩ := small2d m h h4
  obtain ⟨e1, e2⟩ := pk_ok m (by omega)
  obtain ⟨e3, -⟩ := pk_ok (m+1) (by omega)
  generalize tab2 m = T at *
  obtain ⟨i0, lo, hi, U⟩ := T
  simp only at *
  have ec : ∀ j : ℤ, lz (ck m) j = ∑ i ∈ range (m+2), bz m (j - q i) := by
    intro j
    have : ck m = pk m * ∑ i ∈ range (m+2), BB ^ q i := by rw [← sk_eq _ (by omega)]; rfl
    rw [this, lz_mul _ (fc m) _ e2 a3]
    exact sum_congr rfl fun i _ => (e1 _).symm
  have hU : ∀ j, bz m j ≤ U := by
    intro j
    rw [e1]
    rcases lt_or_ge j 0 with hj | hj
    · rw [lz_neg _ _ hj]; exact Int.natCast_nonneg _
    · obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      rw [lz_nat]
      rcases lt_or_ge x 600 with hx | hx
      · exact_mod_cast a4 x hx
      · rw [big_zero _ _ _ a1 hx]; exact_mod_cast Nat.zero_le _
  have h60 : ∀ i s : ℕ, s < 60 → bz m (i - s) = ln (p60 m) (60 + i - s) := by
    intro i s hs
    change _ = ((ln (pk m * BB ^ 60) (60 + i - s) : ℕ) : ℤ)
    rw [e1, ln_mul_pow]
    split_ifs with h1
    · rw [show (i:ℤ) - s = ((60 + i - s - 60 : ℕ) : ℤ) by omega, lz_nat]
    · rw [lz_neg _ _ (by omega)]; rfl
  refine tie_core m lo hi (lz (ck m)) ?_ ?_ ?_
  · intro j
    rw [ec, mul_sum, finsetSum_coeff]
    push_cast
    exact sum_congr rfl fun i _ => shift_coeff m _ j
  · intro j hj
    refine ⟨i0 + (j + i0) % 2, by omega, ?_⟩
    have crude : ln (ck m) j + U < ln (ck m) (i0 + (j + i0) % 2) → ∀ s : ℕ,
        lz (ck m) j + bz m (j - s) < lz (ck m) (i0 + (j + i0) % 2 : ℕ) + bz m ((i0 + (j + i0) % 2 : ℕ) - s) := by
      intro hh s
      have h1 := hU (j - s)
      have h2 := bz_nonneg m ((i0 + (j + i0) % 2 : ℕ) - s)
      rw [lz_nat, lz_nat]
      have h3 : ((ln (ck m) j : ℕ) : ℤ) + U < (ln (ck m) (i0 + (j + i0) % 2) : ℕ) := by exact_mod_cast hh
      linarith
    rcases lt_or_ge j 600 with hx | hx
    · rcases b1 j hx (by omega) with hh | ⟨g1, g2, g3⟩
      · exact crude hh
      · intro s
        rcases lt_or_ge s 60 with hs | hs
        · rw [h60 _ _ hs, h60 _ _ hs, lz_nat, lz_nat]
          exact_mod_cast g3 s hs
        · have g4 := g3 59 (by norm_num)
          have z : ∀ i : ℕ, i < 59 → ln (p60 m) (60 + i - 59) = 0 := by
            intro i hi
            have := h60 i 59 (by norm_num)
            rw [bz, if_neg (by push_cast; omega)] at this
            exact_mod_cast this.symm
          rw [z j g1, z _ (by omega)] at g4
          rw [bz, if_neg (by omega), bz, if_neg (by omega), lz_nat, lz_nat]
          exact_mod_cast g4
    · apply crude
      rw [big_zero _ _ _ a2 hx]
      rcases Nat.mod_two_eq_zero_or_one (j + i0) with h2 | h2 <;> rw [h2]
      · simpa using b2
      · simpa using b3
  · intro t h1 h2
    obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t by omega)
    have := c2 y (by omega) (by omega) (by omega)
    rw [e3, e3, show (y:ℤ) + 2 = ((y+2 : ℕ) : ℤ) by push_cast; ring, lz_nat, lz_nat]
    intro heq
    have h3 : ln (pk (m+1)) y = ln (pk (m+1)) (y+2) := by exact_mod_cast heq
    omega

end A359.Fin

/-! Linking the chunks: start from the exact row 17, follow the stored rows. -/

namespace A359.Fin
open Finset Polynomial

theorem sq_eq (i : ℕ) : (Nat.rec BB (fun _ q => Nat.mul q q) i : ℕ) = BB ^ 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    change (Nat.rec BB (fun _ q => Nat.mul q q) i : ℕ) * (Nat.rec BB (fun _ q => Nat.mul q q) i : ℕ) = _
    rw [ih, ← pow_add]; congr 1; ring

theorem dbl_eq (k : ℕ) : dbl k = Rep (2 ^ k) := by
  induction k with
  | zero => simp [dbl, Rep]
  | succ k ih =>
    have e : dbl (k+1) = dbl k + dbl k * (Nat.rec BB (fun _ q => Nat.mul q q) k : ℕ) := rfl
    rw [e, sq_eq, ih, pow_succ, mul_two, Rep_add, mul_comm]

theorem rep_eq (x : ℕ) (h : Nat.beq (dbl 21) x = true) : x = Rep 2097152 := by
  rw [← Nat.eq_of_beq_eq_true h, dbl_eq]; norm_num

/-- all rows from 18 to `n` have the right shape, and row `n` is enclosed by the stored number -/
def Upto (n p A S E m F : ℕ) : Prop := Inv n p A S E m F ∧ ∀ i, 17 ≤ i → i < n → Good i

theorem start_max : ∀ i < 600, ln (pk 17) i ≤ 492122031272157 := by decide +kernel

theorem start (x : ℕ × ℕ) (h : and (Nat.beq (pk 17) x.1) (Nat.beq (sk 19) x.2) = true) :
    Upto 17 67 x.1 x.2 0 492122031272157 984244062544314 := by
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [← Nat.eq_of_beq_eq_true h1, ← Nat.eq_of_beq_eq_true h2]
  obtain ⟨e1, -⟩ := pk_ok 17 le_rfl
  have hm : ∀ i, ln (pk 17) i ≤ 492122031272157 := by
    intro i
    rcases lt_or_ge i 600 with hi | hi
    · exact start_max i hi
    · rw [big_zero _ _ _ (pk_lt 17 (by norm_num)) hi]; exact Nat.zero_le _
  have hb : ∀ j, bz 17 j ≤ 492122031272157 := by
    intro j
    rw [e1]; unfold lz; split_ifs
    · exact_mod_cast hm _
    · norm_num
  refine ⟨⟨sk_eq 19 (by norm_num), ?_, hm, 0, 0, fun j => ?_, fun j => ?_, fun j => ?_⟩, fun i h1 h2 => by omega⟩
  · rw [q_small 18 (by norm_num)]; decide
  · rw [e1]; simp
  · rw [e1]; simp
  · have a0 := hb j; have a1 := hb (j+1); have a2 := hb (j+2); have a3 := hb (j+3)
    have b0 := bz_nonneg 17 j; have b1 := bz_nonneg 17 (j+1)
    have b2 := bz_nonneg 17 (j+2); have b3 := bz_nonneg 17 (j+3)
    unfold FT
    rw [abs_le]; push_cast; constructor <;> linarith

theorem next {Rb L Lw Lh Af Sf pf nf Ef mf Ff : ℕ} {rows : List Row} {A S p n E m F : ℕ}
    (hR : Rb = Rep 2097152) (I : Upto n p A S E m F)
    (h : chk Rb L Lw Lh Af Sf pf nf Ef mf Ff rows A S p n E m F = true) : Upto nf pf Af Sf Ef mf Ff := by
  rw [hR] at h
  obtain ⟨g, -, I2⟩ := chk_sound L Lw Lh Af Sf pf nf Ef mf Ff rows A S p n E m F I.1 h
  refine ⟨I2, fun i h1 h2 => ?_⟩
  rcases lt_or_ge i n with hi | hi
  · exact I.2 i h1 hi
  · exact g i hi h2

theorem nextB {Rb L Lw Lh Af Sf pf nf Ef mf Ff : ℕ} {bs : List Block} {A S p n E m F : ℕ}
    (hR : Rb = Rep 2097152) (I : Upto n p A S E m F)
    (h : chb Rb L Lw Lh Af Sf pf nf Ef mf Ff bs A S p n E m F = true) : Upto nf pf Af Sf Ef mf Ff := by
  rw [hR] at h
  obtain ⟨g, -, I2⟩ := chb_sound L Lw Lh Af Sf pf nf Ef mf Ff bs A S p n E m F I.1 h
  refine ⟨I2, fun i h1 h2 => ?_⟩
  rcases lt_or_ge i n with hi | hi
  · exact I.2 i h1 hi
  · exact g i hi h2

theorem fresh {Rb L n p A S E m F0 f F : ℕ} (hR : Rb = Rep 2097152) (I : Upto n p A S E m F0)
    (h : phk Rb L A E m f F = true) : Upto n p A S E m F := by
  rw [hR] at h
  exact ⟨phk_sound L n p A S E m F0 f F I.1 h, I.2⟩

theorem tie_all {p A S E m F : ℕ} (I : Upto 1498 p A S E m F) : OMA.R_oeis_a359337_R1_H1_R1_H2_R1.H1 := by
  intro n h4 hn
  rcases lt_or_ge n 17 with h | h
  · exact tie_small n h4 h
  · exact tie_of n (I.2 n h hn)

end A359.Fin

/-! generated by emit5.py: the rows in chunks; every chunk stores its last row as an evaluated number -/

namespace A359.Fin

noncomputable def R21 : {x : ℕ // Nat.beq (dbl 21) x = true} := by
  refine Subtype.mk ?a ?_
  rotate_left
  · have h : dbl 21 = ?a := by conv => lhs; whnf
    decide +kernel

theorem hR : R21.1 = Rep 2097152 := rep_eq _ R21.2

noncomputable def c0 : {x : ℕ × ℕ // and (Nat.beq (pk 17) x.1) (Nat.beq (sk 19) x.2) = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : pk 17 = ?a := by conv => lhs; whnf
    have h : sk 19 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k0 : Upto 17 67 c0.1.1 c0.1.2 0 492122031272157 984244062544314 := start c0.1 c0.2

theorem f1 : phk R21.1 747 c0.1.1 0 492122031272157 595711657935 595711657936 = true := by decide +kernel

def r1 : List Row := [(71,36,0,216), (73,2,0,248), (79,2,0,282)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c1 : {x : ℕ × ℕ // chk R21.1 747 74 457 x.1 x.2 79 20 0 3710963370846067109 5504375719329125 r1
    c0.1.1 c0.1.2 67 17 0 492122031272157 595711657936 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 747) r1 c0.1.1 c0.1.2 = ?a := by conv => lhs; whnf
    have h : runS r1 c0.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k1 : Upto 20 79 c1.1.1 c1.1.2 0 3710963370846067109 5504375719329125 :=
  next hR (fresh hR k0 f1) c1.2

theorem f2 : phk R21.1 1088 c1.1.1 0 3710963370846067109 2494571269087461 2494571269087462 = true := by decide +kernel

def r2 : List Row := [(83,2,5,311), (89,4,4,347), (97,3,5,386), (101,4,4,427)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c2 : {x : ℕ × ℕ // chk R21.1 1088 88 689 x.1 x.2 101 24 8 3802202933695968766 3414353070635157 r2
    c1.1.1 c1.1.2 79 20 0 3710963370846067109 2494571269087462 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 1088) r2 c1.1.1 c1.1.2 = ?a := by conv => lhs; whnf
    have h : runS r2 c1.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k2 : Upto 24 101 c2.1.1 c2.1.2 8 3802202933695968766 3414353070635157 :=
  next hR (fresh hR k1 f2) c2.2

theorem f3 : phk R21.1 1466 c2.1.1 8 3802202933695968766 1400157915870102 1400157915870119 = true := by decide +kernel

def r3 : List Row := [(103,4,5,461), (107,5,5,505), (109,5,4,551), (113,6,5,598)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c3 : {x : ℕ × ℕ // chk R21.1 1466 104 901 x.1 x.2 113 28 16 3731248027665568275 1756499985553924 r3
    c2.1.1 c2.1.2 101 24 8 3802202933695968766 1400157915870119 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 1466) r3 c2.1.1 c2.1.2 = ?a := by conv => lhs; whnf
    have h : runS r3 c2.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k3 : Upto 28 113 c3.1.1 c3.1.2 16 3731248027665568275 1756499985553924 :=
  next hR (fresh hR k2 f3) c3.2

theorem f4 : phk R21.1 1909 c3.1.1 16 3731248027665568275 824185146082493 824185146082526 = true := by decide +kernel

def r4 : List Row := [(127,6,5,640), (131,8,5,689), (137,8,5,741), (139,9,5,795)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c4 : {x : ℕ × ℕ // chk R21.1 1909 120 1149 x.1 x.2 139 32 23 3191928112618890994 874841545136795 r4
    c3.1.1 c3.1.2 113 28 16 3731248027665568275 824185146082526 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 1909) r4 c3.1.1 c3.1.2 = ?a := by conv => lhs; whnf
    have h : runS r4 c3.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k4 : Upto 32 139 c4.1.1 c4.1.2 23 3191928112618890994 874841545136795 :=
  next hR (fresh hR k3 f4) c4.2

theorem f5 : phk R21.1 2405 c4.1.1 23 3191928112618890994 450591528374902 450591528374949 = true := by decide +kernel

def r5 : List Row := [(149,10,5,842), (151,10,5,899), (157,12,5,957), (163,12,5,1017)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c5 : {x : ℕ × ℕ // chk R21.1 2405 136 1427 x.1 x.2 163 36 47 4437059962860580575 761270454414298 r5
    c4.1.1 c4.1.2 139 32 23 3191928112618890994 450591528374949 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 2405) r5 c4.1.1 c4.1.2 = ?a := by conv => lhs; whnf
    have h : runS r5 c4.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k5 : Upto 36 163 c5.1.1 c5.1.2 47 4437059962860580575 761270454414298 :=
  next hR (fresh hR k4 f5) c5.2

theorem f6 : phk R21.1 2939 c5.1.1 47 4437059962860580575 418317328847958 418317328848053 = true := by decide +kernel

def r6 : List Row := [(167,12,6,1071), (173,17,5,1131), (179,15,5,1195), (181,16,5,1261)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c6 : {x : ℕ × ℕ // chk R21.1 2939 154 1714 x.1 x.2 181 40 68 4769052692238849019 535838225760988 r6
    c5.1.1 c5.1.2 163 36 47 4437059962860580575 418317328848053 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 2939) r6 c5.1.1 c5.1.2 = ?a := by conv => lhs; whnf
    have h : runS r6 c5.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k6 : Upto 40 181 c6.1.1 c6.1.2 68 4769052692238849019 535838225760988 :=
  next hR (fresh hR k5 f6) c6.2

theorem f7 : phk R21.1 3669 c6.1.1 68 4769052692238849019 312685386253024 312685386253161 = true := by decide +kernel

def r7 : List Row := [(191,16,6,1320), (193,21,5,1386), (197,18,6,1457), (199,24,5,1525), (211,20,6,1599)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c7 : {x : ℕ × ℕ // chk R21.1 3669 174 2175 x.1 x.2 211 45 53 2690320844530036766 214415926651862 r7
    c6.1.1 c6.1.2 181 40 68 4769052692238849019 312685386253161 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 3669) r7 c6.1.1 c6.1.2 = ?a := by conv => lhs; whnf
    have h : runS r7 c6.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k7 : Upto 45 211 c7.1.1 c7.1.2 53 2690320844530036766 214415926651862 :=
  next hR (fresh hR k6 f7) c7.2

theorem f8 : phk R21.1 4465 c7.1.1 53 2690320844530036766 117730395396104 117730395396211 = true := by decide +kernel

def r8 : List Row := [(223,26,5,1659), (227,22,6,1737), (229,29,5,1810), (233,23,6,1892), (239,31,6,1968)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c8 : {x : ℕ × ℕ // chk R21.1 4465 196 2610 x.1 x.2 239 50 67 2621507921734980627 136782193967227 r8
    c7.1.1 c7.1.2 211 45 53 2690320844530036766 117730395396211 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 4465) r8 c7.1.1 c7.1.2 = ?a := by conv => lhs; whnf
    have h : runS r8 c7.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k8 : Upto 50 239 c8.1.1 c8.1.2 67 2621507921734980627 136782193967227 :=
  next hR (fresh hR k7 f8) c8.2

theorem f9 : phk R21.1 5334 c8.1.1 67 2621507921734980627 79749126962603 79749126962738 = true := by decide +kernel

def r9 : List Row := [(241,33,5,2034), (251,27,6,2120), (257,35,6,2200), (263,37,5,2281), (269,28,6,2373)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c9 : {x : ℕ × ℕ // chk R21.1 5334 218 3082 x.1 x.2 269 55 133 4187168177635016018 149272999763689 r9
    c8.1.1 c8.1.2 239 50 67 2621507921734980627 79749126962738 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 5334) r9 c8.1.1 c8.1.2 = ?a := by conv => lhs; whnf
    have h : runS r9 c8.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k9 : Upto 55 269 c9.1.1 c9.1.2 133 4187168177635016018 149272999763689 :=
  next hR (fresh hR k8 f9) c9.2

theorem f10 : phk R21.1 6218 c9.1.1 133 4187168177635016018 91773996166984 91773996167251 = true := by decide +kernel

def r10 : List Row := [(271,38,6,2447), (277,40,6,2533), (281,42,6,2619), (283,44,6,2706), (293,45,6,2794)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c10 : {x : ℕ × ℕ // chk R21.1 6218 240 3531 x.1 x.2 293 60 102 2622312933566087725 66370112383325 r10
    c9.1.1 c9.1.2 269 55 133 4187168177635016018 91773996167251 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 6218) r10 c9.1.1 c9.1.2 = ?a := by conv => lhs; whnf
    have h : runS r10 c9.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k10 : Upto 60 293 c10.1.1 c10.1.2 102 2622312933566087725 66370112383325 :=
  next hR (fresh hR k9 f10) c10.2

theorem f11 : phk R21.1 7389 c10.1.1 102 2622312933566087725 42691316906173 42691316906378 = true := by decide +kernel

def r11 : List Row := [(307,46,6,2871), (311,47,5,2963), (313,36,6,3069), (317,48,6,3165), (331,50,7,3262), (337,66,6,3346)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c11 : {x : ℕ × ℕ // chk R21.1 7389 266 4252 x.1 x.2 337 66 125 2568541782238337519 48957726169033 r11
    c10.1.1 c10.1.2 293 60 102 2622312933566087725 42691316906378 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 7389) r11 c10.1.1 c10.1.2 = ?a := by conv => lhs; whnf
    have h : runS r11 c10.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k11 : Upto 66 337 c11.1.1 c11.1.2 125 2568541782238337519 48957726169033 :=
  next hR (fresh hR k10 f11) c11.2

theorem f12 : phk R21.1 8670 c11.1.1 125 2568541782238337519 30198626335407 30198626335658 = true := by decide +kernel

def r12 : List Row := [(347,55,6,3428), (349,56,6,3528), (353,56,6,3630), (359,57,6,3734), (367,58,6,3840), (373,59,6,3947)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c12 : {x : ℕ × ℕ // chk R21.1 8670 296 4946 x.1 x.2 373 72 254 4310023704819623528 58613802985301 r12
    c11.1.1 c11.1.2 337 66 125 2568541782238337519 30198626335658 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 8670) r12 c11.1.1 c11.1.2 = ?a := by conv => lhs; whnf
    have h : runS r12 c11.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k12 : Upto 72 373 c12.1.1 c12.1.2 254 4310023704819623528 58613802985301 :=
  next hR (fresh hR k11 f12) c12.2

theorem f13 : phk R21.1 10032 c12.1.1 254 4310023704819623528 37545833848607 37545833849116 = true := by decide +kernel

def r13 : List Row := [(379,60,7,4043), (383,80,6,4135), (389,65,6,4245), (397,65,6,4358), (401,66,6,4473), (409,66,7,4590)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c13 : {x : ℕ × ℕ // chk R21.1 10032 324 5665 x.1 x.2 409 78 208 2966044167754255693 29552837143259 r13
    c12.1.1 c12.1.2 373 72 254 4310023704819623528 37545833849116 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 10032) r13 c12.1.1 c12.1.2 = ?a := by conv => lhs; whnf
    have h : runS r13 c12.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k13 : Upto 78 409 c13.1.1 c13.1.2 208 2966044167754255693 29552837143259 :=
  next hR (fresh hR k12 f13) c13.2

theorem f14 : phk R21.1 11455 c13.1.1 208 2966044167754255693 19597423291730 19597423292147 = true := by decide +kernel

def r14 : List Row := [(419,88,6,4675), (421,71,6,4793), (431,70,7,4916), (433,94,6,5017), (439,74,6,5141), (443,74,7,5268)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c14 : {x : ℕ × ℕ // chk R21.1 11455 352 6428 x.1 x.2 443 84 265 3224868672008038604 24134192066354 r14
    c13.1.1 c13.1.2 409 78 208 2966044167754255693 19597423292147 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 11455) r14 c13.1.1 c13.1.2 = ?a := by conv => lhs; whnf
    have h : runS r14 c13.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k14 : Upto 84 443 c14.1.1 c14.1.2 265 3224868672008038604 24134192066354 :=
  next hR (fresh hR k13 f14) c14.2

theorem f15 : phk R21.1 13140 c14.1.1 265 3224868672008038604 16492380685633 16492380686164 = true := by decide +kernel

def r15 : List Row := [(449,100,6,5354), (457,78,7,5483), (461,103,6,5589), (463,81,7,5721), (467,106,6,5830), (479,84,7,5964), (487,110,6,6074)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c15 : {x : ℕ × ℕ // chk R21.1 13140 386 7400 x.1 x.2 487 91 372 3828675448857696846 22381034416136 r15
    c14.1.1 c14.1.2 443 84 265 3224868672008038604 16492380686164 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 13140) r15 c14.1.1 c14.1.2 = ?a := by conv => lhs; whnf
    have h : runS r15 c14.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k15 : Upto 91 487 c15.1.1 c15.1.2 372 3828675448857696846 22381034416136 :=
  next hR (fresh hR k14 f15) c15.2

theorem f16 : phk R21.1 14961 c15.1.1 372 3828675448857696846 14874168687246 14874168687991 = true := by decide +kernel

def r16 : List Row := [(491,87,7,6194), (499,112,6,6309), (503,89,7,6449), (509,115,6,6567), (521,92,7,6710), (523,118,7,6830), (541,125,6,6946)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c16 : {x : ℕ × ℕ // chk R21.1 14961 420 8347 x.1 x.2 541 98 441 3881579217338741602 17053306528646 r16
    c15.1.1 c15.1.2 487 91 372 3828675448857696846 14874168687991 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 14961) r16 c15.1.1 c15.1.2 = ?a := by conv => lhs; whnf
    have h : runS r16 c15.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k16 : Upto 98 541 c16.1.1 c16.1.2 441 3881579217338741602 17053306528646 :=
  next hR (fresh hR k15 f16) c16.2

theorem f17 : phk R21.1 16948 c16.1.1 441 3881579217338741602 11711156653479 11711156654362 = true := by decide +kernel

def r17 : List Row := [(547,96,7,6974), (557,123,6,7098), (563,97,7,7325), (569,126,7,7325), (571,133,6,7578), (577,100,7,7578), (587,132,7,7871)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c17 : {x : ℕ × ℕ // chk R21.1 16948 662 9312 x.1 x.2 587 105 422 3219339843804880254 10936064064863 r17
    c16.1.1 c16.1.2 541 98 441 3881579217338741602 11711156654362 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 16948) r17 c16.1.1 c16.1.2 = ?a := by conv => lhs; whnf
    have h : runS r17 c16.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k17 : Upto 105 587 c17.1.1 c17.1.2 422 3219339843804880254 10936064064863 :=
  next hR (fresh hR k16 f17) c17.2

def r18 : List Row := [(593,138,7,7977), (599,141,6,7977), (601,106,7,8272), (607,137,7,8272), (613,145,7,8546), (617,148,6,8546), (619,109,7,8856), (631,144,7,8856)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c18 : {x : ℕ × ℕ // chk R21.1 19286 708 10601 x.1 x.2 631 113 572 3775711057393613475 14477926085402 r18
    c17.1.1 c17.1.2 587 105 422 3219339843804880254 10936064064863 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 19286) r18 c17.1.1 c17.1.2 = ?a := by conv => lhs; whnf
    have h : runS r18 c17.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k18 : Upto 113 631 c18.1.1 c18.1.2 572 3775711057393613475 14477926085402 :=
  next hR k17 c18.2

def r19 : List Row := [(641,150,7,9108), (643,154,7,9108), (647,157,7,9388), (653,158,7,9388), (659,160,6,9673), (661,118,7,9673), (673,153,7,10017), (677,160,7,10017)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c19 : {x : ℕ × ℕ // chk R21.1 21709 774 11827 x.1 x.2 677 121 672 3883641760870796649 16686335512825 r19
    c18.1.1 c18.1.2 631 113 572 3775711057393613475 14477926085402 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 21709) r19 c18.1.1 c18.1.2 = ?a := by conv => lhs; whnf
    have h : runS r19 c18.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k19 : Upto 121 677 c19.1.1 c19.1.2 672 3883641760870796649 16686335512825 :=
  next hR k18 c19.2

def r20 : List Row := [(683,164,7,10276), (691,166,7,10276), (701,170,7,10579), (709,172,7,10579), (719,173,7,10886), (727,173,7,10886), (733,176,7,11201), (739,177,7,11201), (743,179,7,11522)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c20 : {x : ℕ × ℕ // chk R21.1 24524 864 13384 x.1 x.2 743 130 684 3433929533126073916 16655798886937 r20
    c19.1.1 c19.1.2 677 121 672 3883641760870796649 16686335512825 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 24524) r20 c19.1.1 c19.1.2 = ?a := by conv => lhs; whnf
    have h : runS r20 c19.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k20 : Upto 130 743 c20.1.1 c20.1.2 684 3433929533126073916 16655798886937 :=
  next hR k19 c20.2

def r21 : List Row := [(751,181,7,11643), (757,181,7,11643), (761,181,7,11977), (769,183,7,11977), (773,186,7,12315), (787,187,7,12315), (797,188,7,12660), (809,190,8,12660), (811,253,7,12950)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c21 : {x : ℕ × ℕ // chk R21.1 27486 944 14899 x.1 x.2 811 139 640 2827806617985397942 15326269714753 r21
    c20.1.1 c20.1.2 743 130 684 3433929533126073916 16655798886937 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 27486) r21 c20.1.1 c20.1.2 = ?a := by conv => lhs; whnf
    have h : runS r21 c20.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k21 : Upto 139 811 c21.1.1 c21.1.2 640 2827806617985397942 15326269714753 :=
  next hR k20 c21.2

def r22 : List Row := [(821,202,7,13077), (823,199,7,13077), (827,197,7,13433), (829,198,7,13433), (839,198,7,13801), (853,198,8,13801), (857,269,7,14112), (859,214,7,14112), (863,209,7,14479)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c22 : {x : ℕ × ℕ // chk R21.1 30654 1030 16547 x.1 x.2 863 148 1061 4157170521945050441 25008120377246 r22
    c21.1.1 c21.1.2 811 139 640 2827806617985397942 15326269714753 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 30654) r22 c21.1.1 c21.1.2 = ?a := by conv => lhs; whnf
    have h : runS r22 c21.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k22 : Upto 148 863 c22.1.1 c22.1.2 1061 4157170521945050441 25008120377246 :=
  next hR k21 c22.2

def r23 : List Row := [(877,205,7,14631), (881,206,8,14631), (883,277,7,14957), (887,222,7,14957), (907,215,7,15342), (911,212,8,15342), (919,286,7,15679), (929,227,7,15679), (937,220,8,16079), (941,295,7,16079)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c23 : {x : ℕ × ℕ // chk R21.1 34237 1114 18492 x.1 x.2 941 158 941 3268354981772551379 21850138666332 r23
    c22.1.1 c22.1.2 863 148 1061 4157170521945050441 25008120377246 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 34237) r23 c22.1.1 c22.1.2 = ?a := by conv => lhs; whnf
    have h : runS r23 c22.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k23 : Upto 158 941 c23.1.1 c23.1.2 941 3268354981772551379 21850138666332 :=
  next hR k22 c23.2

def r24 : List Row := [(947,231,7,16327), (953,225,8,16327), (967,302,7,16674), (971,236,7,16674), (977,228,8,17096), (983,308,7,17096), (991,239,7,17096), (997,231,8,17673), (1009,312,7,17673), (1013,243,7,17673)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c24 : {x : ℕ × ℕ // chk R21.1 38097 1288 20482 x.1 x.2 1013 168 1555 4790430200986415391 35611500086446 r24
    c23.1.1 c23.1.2 941 158 941 3268354981772551379 21850138666332 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 38097) r24 c23.1.1 c23.1.2 = ?a := by conv => lhs; whnf
    have h : runS r24 c23.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k24 : Upto 168 1013 c24.1.1 c24.1.2 1555 4790430200986415391 35611500086446 :=
  next hR k23 c24.2

theorem f25 : phk R21.1 42440 c24.1.1 1555 4790430200986415391 2308630693661 2308630696772 = true := by decide +kernel

def r25 : List Row := [(1019,235,8,18216), (1021,317,7,18216), (1031,247,8,18216), (1033,327,7,18739), (1039,251,8,18739), (1049,332,7,18739), (1051,256,7,19342), (1061,244,8,19342), (1063,331,7,19745), (1069,256,8,19745), (1087,337,7,19745)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c25 : {x : ℕ × ℕ // chk R21.1 42440 1388 22836 x.1 x.2 1087 179 1635 4466938018482452410 2392009093603 r25
    c24.1.1 c24.1.2 1013 168 1555 4790430200986415391 2308630696772 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 42440) r25 c24.1.1 c24.1.2 = ?a := by conv => lhs; whnf
    have h : runS r25 c24.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k25 : Upto 179 1087 c25.1.1 c25.1.2 1635 4466938018482452410 2392009093603 :=
  next hR (fresh hR k24 f25) c25.2

def r26 : List Row := [(1091,261,8,20356), (1093,342,7,20356), (1097,264,8,20356), (1103,347,7,20924), (1109,267,8,20924), (1117,350,7,20924), (1123,269,8,21588), (1129,353,8,21588), (1151,375,7,21588), (1153,274,8,22165), (1163,367,7,22165)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c26 : {x : ℕ × ℕ // chk R21.1 46882 1440 25086 x.1 x.2 1163 190 1671 4099276676078717292 2414613455791 r26
    c25.1.1 c25.1.2 1087 179 1635 4466938018482452410 2392009093603 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 46882) r26 c25.1.1 c25.1.2 = ?a := by conv => lhs; whnf
    have h : runS r26 c25.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k26 : Upto 190 1163 c26.1.1 c26.1.2 1671 4099276676078717292 2414613455791 :=
  next hR k25 c26.2

def r27 : List Row := [(1171,273,8,22522), (1181,367,7,22522), (1187,275,8,22522), (1193,368,8,23141), (1201,385,7,23141), (1213,283,8,23141), (1217,379,7,23753), (1223,281,8,23753), (1229,377,8,23753), (1231,393,7,24391), (1237,289,8,24391), (1249,386,8,24391)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c27 : {x : ℕ × ℕ // chk R21.1 52108 1584 28002 x.1 x.2 1249 202 1277 2785362358379924063 1821486084549 r27
    c26.1.1 c26.1.2 1163 190 1671 4099276676078717292 2414613455791 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 52108) r27 c26.1.1 c26.1.2 = ?a := by conv => lhs; whnf
    have h : runS r27 c26.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k27 : Upto 202 1249 c27.1.1 c27.1.2 1277 2785362358379924063 1821486084549 :=
  next hR k26 c27.2

def r28 : List Row := [(1259,401,7,24967), (1277,294,8,24967), (1279,389,8,24967), (1283,409,7,25624), (1289,298,8,25624), (1291,394,8,25624), (1297,411,8,26301), (1301,424,7,26301), (1303,307,8,26301), (1307,401,8,26979), (1319,421,7,26979), (1321,309,8,26979), (1327,401,8,27688)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c28 : {x : ℕ × ℕ // chk R21.1 57910 1720 31223 x.1 x.2 1327 215 1671 3249303855387578246 2356189802080 r28
    c27.1.1 c27.1.2 1249 202 1277 2785362358379924063 1821486084549 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 57910) r28 c27.1.1 c27.1.2 = ?a := by conv => lhs; whnf
    have h : runS r28 c27.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k28 : Upto 215 1327 c28.1.1 c28.1.2 1671 3249303855387578246 2356189802080 :=
  next hR k27 c28.2

def r29 : List Row := [(1361,425,8,27810), (1367,433,7,27810), (1373,313,8,27810), (1381,411,8,28534), (1399,433,8,28534), (1409,439,8,28534), (1423,448,7,29125), (1427,324,8,29125), (1429,420,8,29125), (1433,438,8,29887), (1439,448,8,29887), (1447,457,7,29887), (1451,331,8,30625)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c29 : {x : ℕ × ℕ // chk R21.1 64001 1866 34325 x.1 x.2 1451 228 2377 4148172568747355118 3316019749912 r29
    c28.1.1 c28.1.2 1327 215 1671 3249303855387578246 2356189802080 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 64001) r29 c28.1.1 c28.1.2 = ?a := by conv => lhs; whnf
    have h : runS r29 c28.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k29 : Upto 228 1451 c29.1.1 c29.1.2 2377 4148172568747355118 3316019749912 :=
  next hR k28 c29.2

def r30 : List Row := [(1453,425,8,30789), (1459,443,8,30789), (1471,457,8,30789), (1481,465,8,31440), (1483,467,8,31440), (1487,473,7,31440), (1489,338,8,32209), (1493,437,8,32209), (1499,457,8,32209), (1511,467,8,32926), (1523,473,8,32926), (1531,479,8,32926), (1543,481,8,33602), (1549,485,8,33602)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c30 : {x : ℕ × ℕ // chk R21.1 70570 2018 37763 x.1 x.2 1549 242 1677 2630937441092843161 2315805880969 r30
    c29.1.1 c29.1.2 1451 228 2377 4148172568747355118 3316019749912 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 70570) r30 c29.1.1 c29.1.2 = ?a := by conv => lhs; whnf
    have h : runS r30 c29.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k30 : Upto 242 1549 c30.1.1 c30.1.2 1677 2630937441092843161 2315805880969 :=
  next hR k29 c30.2

def r31 : List Row := [(1553,488,8,33969), (1559,490,7,33969), (1567,349,8,33969), (1571,449,8,34842), (1579,470,8,34842), (1583,481,8,34842), (1597,488,8,35594), (1601,491,8,35594), (1607,496,8,35594), (1609,499,8,36331), (1613,500,8,36331), (1619,502,8,36331), (1621,504,8,37078), (1627,506,8,37078), (1637,506,8,37078)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c31 : {x : ℕ × ℕ // chk R21.1 78276 2184 42123 x.1 x.2 1637 257 2663 3749940790723398978 3649077515603 r31
    c30.1.1 c30.1.2 1549 242 1677 2630937441092843161 2315805880969 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 78276) r31 c30.1.1 c30.1.2 = ?a := by conv => lhs; whnf
    have h : runS r31 c30.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k31 : Upto 257 1637 c31.1.1 c31.1.2 2663 3749940790723398978 3649077515603 :=
  next hR k30 c31.2

def r32 : List Row := [(1657,509,8,37743), (1663,509,8,37743), (1667,511,8,37743), (1669,512,8,38526), (1693,514,8,38526), (1697,515,8,38526), (1699,517,8,39326), (1709,519,8,39326), (1721,519,8,39326), (1723,520,8,40146), (1733,521,9,40146), (1741,708,8,40146), (1747,565,8,40146), (1753,547,8,41024), (1759,541,8,41024)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c32 : {x : ℕ × ℕ // chk R21.1 85904 2382 45779 x.1 x.2 1759 272 2518 3203604622547221352 3422704852065 r32
    c31.1.1 c31.1.2 1637 257 2663 3749940790723398978 3649077515603 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 85904) r32 c31.1.1 c31.1.2 = ?a := by conv => lhs; whnf
    have h : runS r32 c31.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k32 : Upto 272 1759 c32.1.1 c32.1.2 2518 3203604622547221352 3422704852065 :=
  next hR k31 c32.2

def r33 : List Row := [(1777,537,8,41476), (1783,537,8,41476), (1787,535,8,41476), (1789,535,8,42341), (1801,535,8,42341), (1811,535,9,42341), (1823,731,8,42341), (1831,579,8,43306), (1847,563,8,43306), (1861,555,8,43306), (1867,549,8,44185), (1871,547,8,44185), (1873,547,9,44185), (1877,746,8,44185), (1879,592,8,45198), (1889,569,8,45198)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c33 : {x : ℕ × ℕ // chk R21.1 94538 2582 50480 x.1 x.2 1889 288 3062 3516254396542035766 4128952738133 r33
    c32.1.1 c32.1.2 1759 272 2518 3203604622547221352 3422704852065 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 94538) r33 c32.1.1 c32.1.2 = ?a := by conv => lhs; whnf
    have h : runS r33 c32.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k33 : Upto 288 1889 c33.1.1 c33.1.2 3062 3516254396542035766 4128952738133 :=
  next hR k32 c33.2

def r34 : List Row := [(1901,563,8,45699), (1907,558,8,45699), (1913,557,9,45699), (1931,760,8,45699), (1933,600,8,46754), (1949,577,8,46754), (1951,571,8,46754), (1973,566,9,47725), (1979,770,8,47725), (1987,611,8,47725), (1993,586,8,47725), (1997,573,8,48816), (1999,571,9,48816), (2003,782,8,48816), (2011,616,8,48816), (2017,591,8,49945), (2027,581,9,49945)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c34 : {x : ℕ × ℕ // chk R21.1 104400 2802 55899 x.1 x.2 2027 305 2695 2792937269032108563 3606280349792 r34
    c33.1.1 c33.1.2 1889 288 3062 3516254396542035766 4128952738133 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 104400) r34 c33.1.1 c33.1.2 = ?a := by conv => lhs; whnf
    have h : runS r34 c33.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k34 : Upto 305 2027 c34.1.1 c34.1.2 2695 2792937269032108563 3606280349792 :=
  next hR k33 c34.2

def r35 : List Row := [(2029,791,8,50319), (2039,619,8,50319), (2053,604,8,50319), (2063,587,9,51335), (2069,797,8,51335), (2081,626,8,51335), (2083,608,9,51335), (2087,813,8,51335), (2089,634,8,52639), (2099,613,8,52639), (2111,601,9,52639), (2113,811,8,52639), (2129,633,8,53871), (2131,615,9,53871), (2137,829,8,53871), (2141,641,8,53871), (2143,619,9,55115), (2153,838,8,55115)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c35 : {x : ℕ × ℕ // chk R21.1 114592 3040 61233 x.1 x.2 2153 323 3856 3600519106450277053 5119958815397 r35
    c34.1.1 c34.1.2 2027 305 2695 2792937269032108563 3606280349792 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 114592) r35 c34.1.1 c34.1.2 = ?a := by conv => lhs; whnf
    have h : runS r35 c34.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k35 : Upto 323 2153 c35.1.1 c35.1.2 3856 3600519106450277053 5119958815397 :=
  next hR k34 c35.2

theorem f36 : phk R21.1 126190 c35.1.1 3856 3600519106450277053 190461604703 190461612416 = true := by decide +kernel

def r36 : List Row := [(2161,645,8,55426), (2179,623,9,55426), (2203,844,8,55426), (2207,647,8,55426), (2213,629,9,56718), (2221,850,8,56718), (2237,651,9,56718), (2239,875,8,56718), (2243,662,8,56718), (2251,641,9,58164), (2267,864,8,58164), (2269,661,8,58164), (2273,637,9,58164), (2281,864,8,58164), (2287,661,9,59695), (2293,887,8,59695), (2297,676,8,59695), (2309,644,9,59695), (2311,877,8,59695)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c36 : {x : ℕ × ℕ // chk R21.1 126190 3442 67322 x.1 x.2 2311 342 5014 4219043986546359882 245915728527 r36
    c35.1.1 c35.1.2 2153 323 3856 3600519106450277053 190461612416 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 126190) r36 c35.1.1 c35.1.2 = ?a := by conv => lhs; whnf
    have h : runS r36 c35.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k36 : Upto 342 2311 c36.1.1 c36.1.2 5014 4219043986546359882 245915728527 :=
  next hR (fresh hR k35 f36) c36.2

def r37 : List Row := [(2333,671,9,61143), (2339,896,8,61143), (2341,682,9,61143), (2347,909,8,61143), (2351,689,8,61143), (2357,654,9,62714), (2371,888,8,62714), (2377,681,9,62714), (2381,909,8,62714), (2383,691,9,62714), (2389,918,8,64119), (2393,697,9,64119), (2399,924,8,64119), (2411,701,9,64119), (2417,929,8,64119), (2423,703,9,65748), (2437,933,8,65748), (2441,707,9,65748), (2447,937,8,65748), (2459,710,9,65748)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c37 : {x : ℕ × ℕ // chk R21.1 138697 3652 73902 x.1 x.2 2459 362 3308 2514418571312811688 161013577425 r37
    c36.1.1 c36.1.2 2311 342 5014 4219043986546359882 245915728527 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 138697) r37 c36.1.1 c36.1.2 = ?a := by conv => lhs; whnf
    have h : runS r37 c36.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k37 : Upto 362 2459 c37.1.1 c37.1.2 3308 2514418571312811688 161013577425 :=
  next hR k36 c37.2

def r38 : List Row := [(2467,941,8,67047), (2473,712,9,67047), (2477,941,8,67047), (2503,717,9,67047), (2521,945,8,67047), (2531,718,9,68779), (2539,947,8,68779), (2543,719,9,68779), (2549,949,8,68779), (2551,719,9,68779), (2557,952,8,70351), (2579,721,9,70351), (2591,954,8,70351), (2593,724,9,70351), (2609,955,9,71751), (2617,1016,8,71751), (2621,749,9,71751), (2633,980,8,71751), (2647,738,9,71751), (2657,974,8,73320), (2659,734,9,73320)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c38 : {x : ℕ × ℕ // chk R21.1 152679 3946 81686 x.1 x.2 2659 383 4915 3390543834018709006 237662476206 r38
    c37.1.1 c37.1.2 2459 362 3308 2514418571312811688 161013577425 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 152679) r38 c37.1.1 c37.1.2 = ?a := by conv => lhs; whnf
    have h : runS r38 c37.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k38 : Upto 383 2659 c38.1.1 c38.1.2 4915 3390543834018709006 237662476206 :=
  next hR k37 c38.2

def r39 : List Row := [(2663,971,9,73917), (2671,1029,8,73917), (2677,759,9,73917), (2683,991,8,73917), (2687,744,9,73917), (2689,982,9,75571), (2693,1040,8,75571), (2699,769,9,75571), (2707,998,8,75571), (2711,752,9,75571), (2713,988,9,77275), (2719,1049,8,77275), (2729,772,9,77275), (2731,1002,9,77275), (2741,1063,8,77275), (2749,782,9,78951), (2753,1011,8,78951), (2767,766,9,78951), (2777,997,9,78951), (2789,1060,8,78951), (2791,782,9,80771), (2797,1013,9,80771)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c39 : {x : ℕ × ℕ // chk R21.1 167428 4216 89295 x.1 x.2 2797 405 4560 2844638133557760744 218971852354 r39
    c38.1.1 c38.1.2 2659 383 4915 3390543834018709006 237662476206 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 167428) r39 c38.1.1 c38.1.2 = ?a := by conv => lhs; whnf
    have h : runS r39 c38.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k39 : Upto 405 2797 c39.1.1 c39.1.2 4560 2844638133557760744 218971852354 :=
  next hR k38 c39.2

def r40 : List Row := [(2801,1072,8,81140), (2803,787,9,81140), (2819,1019,9,81140), (2833,1083,8,81140), (2837,788,9,81140), (2843,1027,9,83002), (2851,1087,8,83002), (2857,793,9,83002), (2861,1031,9,83002), (2879,1090,9,83002), (2887,1122,8,83002), (2897,809,9,85072), (2903,1049,9,85072), (2909,1105,8,85072), (2917,803,9,85072)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c40 : {x : ℕ × ℕ // chk R21.1 177954 4508 92306 x.1 x.2 2917 420 6268 3670232758783428010 299817679597 r40
    c39.1.1 c39.1.2 2797 405 4560 2844638133557760744 218971852354 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runA (rp R21.1 177954) r40 c39.1.1 c39.1.2 = ?a := by conv => lhs; whnf
    have h : runS r40 c39.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k40 : Upto 420 2917 c40.1.1 c40.1.2 6268 3670232758783428010 299817679597 :=
  next hR k39 c40.2

def r41 : List Block := [([2927,2939],1049,17,85778,5866,3456074550142290055,3395101786786560973), ([2953,2957],1691,18,87442,5910,4692152123815695197,4610726987082504302), ([2963,2969],2131,17,88479,5932,3215436193249603252,3160488641409980261), ([2971,2999],1823,18,89091,5970,4448641427394818210,4373702747747229165), ([3001,3011],2215,17,90026,6012,3106386732352962411,3054855124143301533), ([3019,3023],1863,18,90584,6042,4378896276361124284,4307420271314317755), ([3037,3041],2250,17,91509,6078,3115129331682233055,3065041824091449823), ([3049,3061],1884,18,92062,6110,4473331967970442660,4402456446756653650), ([3067,3079],2270,17,92996,6146,3241540014908738901,3190961709347138466), ([3083,3089],1894,18,93560,6172,4741092367392596459,4668165840622959645), ([3109,3119],2284,18,94514,6228,3498921269085887060,3445923928814485963), ([3121,3137],2366,17,95094,6258,2605735314879326814,2566832911553058360)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c41 : {x : ℕ × ℕ // chb R21.1 198012 3712 108522 x.1 x.2 3137 444 7803 3945619872620391790 372383005056 r41
    c40.1.1 c40.1.2 2917 420 6268 3670232758783428010 299817679597 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 198012) r41 c40.1.1 c40.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r41 c40.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k41 : Upto 444 3137 c41.1.1 c41.1.2 7803 3945619872620391790 372383005056 :=
  nextB hR k40 c41.2

def r42 : List Block := [([3163,3167],1938,18,95489,6330,3916326721836125229,3851288175441718326), ([3169,3181],2324,17,96445,6350,2969624093421128373,2921019647942064568), ([3187,3191],1928,18,97030,6378,4544024787288355937,4470714770203136836), ([3203,3209],2319,18,98027,6412,3507675225805914152,3451899788133631732), ([3217,3221],2398,17,98648,6438,2731809891651556997,2688990702719836058), ([3229,3251],1959,18,99206,6480,4292863771596331565,4226576283340155418), ([3253,3257],2348,18,100218,6510,3402768832771919248,3350933806726383154), ([3259,3271],2422,17,100856,6530,2720943758400170470,2680094803981432008), ([3299,3301],1975,18,101435,6600,4389573828362259643,4324610103929598295), ([3307,3313],2364,18,102478,6620,3571607193168950761,3519548537354365020), ([3319,3323],2437,18,103146,6642,2931280797212385808,2889137852483020816), ([3329,3331],2477,17,103757,6660,2426541375492054479,2392148943457382121), ([3343,3347],2004,18,104343,6690,4051994792924724815,3995337605613844414)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c42 : {x : ℕ × ℕ // chb R21.1 218074 3948 118637 x.1 x.2 3347 470 7489 3436306253069616024 356459168593 r42
    c41.1.1 c41.1.2 3137 444 7803 3945619872620391790 372383005056 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 218074) r42 c41.1.1 c41.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r42 c41.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k42 : Upto 470 3347 c42.1.1 c42.1.2 7489 3436306253069616024 356459168593 :=
  nextB hR k41 c42.2

def r43 : List Block := [([3359,3361],2393,18,105288,6720,3412127691835379049,3358764258473585370), ([3371,3373],2462,18,105989,6744,2897818627049998544,2853128799875117249), ([3389,3391],2500,17,106636,6780,2481939758578907947,2444162830639345850), ([3407,3413],2018,18,107261,6820,4287458242407525434,4223152968264707186), ([3433,3449],2410,18,108383,6882,3734407876388863400,3679165239334712818), ([3457,3461],2478,18,109128,6918,3279979068535430927,3232077249840424605), ([3463,3467],2514,18,109821,6930,2904908644413088310,2863081581172825523), ([3469,3491],2538,17,110494,6960,2594128210574160272,2557265732640741259), ([3499,3511],2040,18,111158,7010,4671575554793676699,4606094609224356432), ([3517,3527],2434,18,112335,7044,4241048117300997110,4182433333050784771), ([3529,3533],2498,18,113134,7062,3881827821135344516,3828848686213501932), ([3539,3541],2534,18,113885,7080,3582105207960266929,3533939227771189119), ([3547,3557],2557,18,114614,7104,3332463404163397003,3288182663895295284)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c43 : {x : ℕ × ℕ // chb R21.1 238349 4208 128853 x.1 x.2 3557 496 7519 3146380185359442667 356963058652 r43
    c42.1.1 c42.1.2 3347 470 7489 3436306253069616024 356459168593 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 238349) r43 c42.1.1 c42.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r43 c42.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k43 : Upto 496 3557 c43.1.1 c43.1.2 7519 3146380185359442667 356963058652 :=
  nextB hR k42 c43.2

def r44 : List Block := [([3559,3571,3581],2574,27,114863,10711,3125384392587239253,3064079670481625738), ([3583,3593,3607],3748,27,117237,10783,2881793902361317126,2826425305985187379), ([3613,3617,3623],3838,27,118471,10853,2705474058112910683,2654448328944769193), ([3631,3637,3643],3878,27,119650,10911,2585818635426251670,2537991815358131528), ([3659,3671,3673],3902,27,120824,11003,2515830208230714628,2470232647908933945), ([3677,3691,3697],3919,27,122009,11065,2491422485480283269,2447149230839963688), ([3701,3709,3719],3932,27,123211,11129,2511026178153958145,2467247554011069923), ([3727,3733,3739],3942,27,124435,11199,2575423035070084206,2531341886729716714), ([3761,3767,3769],3950,27,125683,11297,2687790807497645984,2642667487048525986)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c44 : {x : ℕ × ℕ // chb R21.1 263009 5156 142990 x.1 x.2 3769 523 7511 2881229552236058268 355849330548 r44
    c43.1.1 c43.1.2 3557 496 7519 3146380185359442667 356963058652 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 263009) r44 c43.1.1 c43.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r44 c43.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k44 : Upto 523 3769 c44.1.1 c44.1.2 7511 2881229552236058268 355849330548 :=
  nextB hR k43 c44.2

def r45 : List Block := [([3779,3793,3797],3957,27,126800,11369,2853960913891743047,2801043236435561785), ([3803,3821,3823],3963,27,128103,11447,3082926600703230829,3026778507449422948), ([3833,3847,3851],3968,27,129435,11531,3387648392657465086,3327089160048531836), ([3853,3863,3877],3973,28,130797,11593,3786266712252398170,3719874490425636779), ([3881,3889,3907],4672,27,132189,11677,2151941441429031026,2114899134229547969), ([3911,3917,3919],4121,27,132917,11747,2487567553210041168,2445499217897084033), ([3923,3929,3931],4059,27,134230,11783,2923975482887756830,2875423450879291408), ([3943,3947,3967],4036,28,135641,11857,3494520108624128316,3437504098597213641), ([3989,4001,4003],4732,27,137110,11993,2122985209890026060,2088975604457685878), ([4007,4013,4019],4161,27,137917,12039,2622234783035856774,2580952874392723652)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c45 : {x : ℕ × ℕ // chb R21.1 288281 5474 156007 x.1 x.2 4019 553 9517 3321923065135175659 450098259968 r45
    c44.1.1 c44.1.2 3769 523 7511 2881229552236058268 355849330548 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 288281) r45 c44.1.1 c44.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r45 c44.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k45 : Upto 553 4019 c45.1.1 c45.1.2 9517 3321923065135175659 450098259968 :=
  nextB hR k44 c45.2

def r46 : List Block := [([4021,4027,4049],4092,28,139157,12097,3292247928900183255,3234719107068298443), ([4051,4057,4073],4782,27,140675,12181,2100593205937122257,2064561047581996524), ([4079,4091,4093],4192,27,141538,12263,2724216437743517553,2678306971942615323), ([4099,4111,4127],4115,28,143026,12337,3590241651041084777,3530747599350582308), ([4129,4133,4139],4806,27,144626,12401,2403925760592678276,2364774710590358720), ([4153,4157,4159],4209,28,145570,12469,3270821236528812234,3218491769421464662), ([4177,4201,4211],4869,27,147147,12589,2260657424322482937,2225097101856969153), ([4217,4219,4229],4243,28,148098,12665,3174523011335338047,3125447503295265169), ([4231,4241,4243],4899,27,149711,12715,2264079704973349381,2229645188430496757), ([4253,4259,4261],4261,28,150704,12773,3280194494912611759,3231198011691068104)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c46 : {x : ℕ × ℕ // chb R21.1 314905 5822 169926 x.1 x.2 4261 583 7625 2433867798529765565 359938408223 r46
    c45.1.1 c45.1.2 4019 553 9517 3321923065135175659 450098259968 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 314905) r46 c45.1.1 c45.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r46 c45.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k46 : Upto 583 4261 c46.1.1 c46.1.2 7625 2433867798529765565 359938408223 :=
  nextB hR k45 c46.2

def r47 : List Block := [([4271,4273,4283],4917,28,152183,12827,2413278940406142668,2373152843808900804), ([4289,4297,4327],5053,27,153228,12913,1803064578711867641,1773605021915546848), ([4337,4339,4349],4331,28,154172,13025,2735940928569448458,2691978882664218109), ([4357,4363,4373],4973,28,155873,13093,2107653143124523316,2074313941972993026), ([4391,4397,4409],5099,27,156968,13197,1648485219330505613,1622855505915136978), ([4421,4423,4441],4357,28,157972,13285,2617947742049389282,2577899594782458119), ([4447,4451,4457],5001,28,159754,13355,2110249238415897891,2078491393543801920), ([4463,4481,4483],5121,27,160928,13427,1726636062040775305,1701076201279092766), ([4493,4507,4513],4374,28,162017,13513,2867874340902043312,2826067155738939398), ([4517,4519,4523],5018,28,163889,13559,2417239461745834581,2382586529672830365), ([4547,4549,4561],5135,28,165153,13657,2067655075958750665,2038472172341668564)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c47 : {x : ℕ × ℕ // chb R21.1 343446 6194 185069 x.1 x.2 4561 616 6224 1809224934944558392 293069456711 r47
    c46.1.1 c46.1.2 4261 583 7625 2433867798529765565 359938408223 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 343446) r47 c46.1.1 c46.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r47 c46.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k47 : Upto 616 4561 c47.1.1 c47.1.2 6224 1809224934944558392 293069456711 :=
  nextB hR k46 c47.2

def r48 : List Block := [([4567,4583,4591],5197,28,166133,13741,1794750743577060043,1766483331644928830), ([4597,4603,4621],5236,28,167289,13821,1580762713371105967,1556259227256817870), ([4637,4639,4643],5262,27,168442,13919,1412651178601570820,1391095969981009063), ([4649,4651,4657],4447,28,169605,13957,2561581792727455397,2523102679806205564), ([4663,4673,4679],5083,28,171619,14015,2356117107851667905,2321276239892963534), ([4691,4703,4721],5189,28,173033,14115,2198373400197762284,2166376343712947582), ([4723,4729,4733],5240,28,174376,14185,2080618069585704304,2050812333448544533), ([4751,4759,4783],5272,28,175704,14293,1997285513529785326,1969090308172820167), ([4787,4789,4793],5293,28,177036,14369,1944535180940773497,1917515979095515223), ([4799,4801,4813],5309,28,178384,14413,1919951710188903806,1893690088886356800), ([4817,4831,4861],5319,28,179751,14509,1922364305818714686,1896447351135726935)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c48 : {x : ℕ × ℕ // chb R21.1 373697 6598 200966 x.1 x.2 4861 649 7392 1966685235309100666 347282763520 r48
    c47.1.1 c47.1.2 4561 616 6224 1809224934944558392 293069456711 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 373697) r48 c47.1.1 c47.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r48 c47.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k48 : Upto 649 4861 c48.1.1 c48.1.2 7392 1966685235309100666 347282763520 :=
  nextB hR k47 c48.2

def r49 : List Block := [([4871,4877,4889],5328,28,180949,14637,1951748644625115755,1922696251612663388), ([4903,4909,4919],5335,28,182370,14731,2009214204649887035,1979763003142311282), ([4931,4933,4937],5341,28,183819,14801,2097079519688849050,2066801568455895745), ([4943,4951,4957],5345,29,185300,14851,2219026462415951600,2187459433765358806), ([4967,4969,4973],6307,28,186812,14909,1190178834477394492,1173493143433268652), ([4987,4993,4999],5556,28,187399,14979,1294188238093546011,1276323993287700525), ([5003,5009,5011],5469,28,188773,15023,1426466967259973342,1407054774205801100), ([5021,5023,5039],5431,28,190270,15083,1593598367971765953,1572239293447591326), ([5051,5059,5077],5411,28,191841,15187,1804359421703032426,1780511708183035095), ([5081,5087,5099],5398,29,193468,15267,2070466177933062036,2043509145435088519), ([5101,5107,5113],6361,28,195145,15321,1203810839197467600,1188368297411314771)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c49 : {x : ℕ × ℕ // chb R21.1 403757 6988 215820 x.1 x.2 5113 682 5846 1428826679460851347 273874478273 r49
    c48.1.1 c48.1.2 4861 649 7392 1966685235309100666 347282763520 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 403757) r49 c48.1.1 c48.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r49 c48.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k49 : Upto 682 5113 c49.1.1 c49.1.2 5846 1428826679460851347 273874478273 :=
  nextB hR k48 c49.2

theorem f50 : phk R21.1 433159 c49.1.1 5846 1428826679460851347 6537663233 6537674926 = true := by decide +kernel

def r50 : List Block := [([5119,5147,5153],5593,28,195688,15419,1418495785769798318,1398380024542388452), ([5167,5171,5179],5499,29,197242,15517,1693644713736871718,1669973043803057969), ([5189,5197,5209],6445,28,198926,15595,1024437844137154455,1010322398463761371), ([5227,5231,5233],5643,28,199700,15691,1255605370248156191,1238545696589112529), ([5237,5261,5273],5533,29,201313,15771,1559086326059627977,1538214526719155246), ([5279,5281,5297],6479,28,203072,15857,980578361265007891,967626305739354968), ([5303,5309,5323],5665,28,203922,15935,1249468136850887666,1233196329477095161), ([5333,5347,5351],5549,29,205623,16031,1612667706514173735,1591975918618092378), ([5381,5387,5393],6494,28,207476,16161,1054113885043214153,1040768771470726927), ([5399,5407,5413],5676,29,208420,16219,1395690602072560720,1378266286436778962)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c50 : {x : ℕ × ℕ // chb R21.1 433159 7400 230071 x.1 x.2 5413 712 4152 942295278824910502 4629547673 r50
    c49.1.1 c49.1.2 5113 682 5846 1428826679460851347 6537674926 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 433159) r50 c49.1.1 c49.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r50 c49.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k50 : Upto 712 5413 c50.1.1 c50.1.2 4152 942295278824910502 4629547673 :=
  nextB hR (fresh hR k49 f50) c50.2

def r51 : List Block := [([5417,5419,5431],6579,28,210040,16267,935764181495311660,923096743377645179), ([5437,5441,5443],5719,28,210974,16321,1270739201251776873,1253777159484869222), ([5449,5471,5477],5586,29,212804,16397,1747456827959336679,1724447482633843773), ([5479,5483,5501],6527,28,214804,16463,1216645092934061435,1200852388767287735), ([5503,5507,5519],5697,29,215899,16529,1715403070896502822,1693421077753602116), ([5521,5527,5531],6598,29,217861,16579,1224421622267038367,1208942113734468985), ([5557,5563,5569],6801,28,218959,16689,884843165452242954,873814604327002649), ([5573,5581,5591],5818,29,219890,16745,1294732284368372189,1278800564025677593), ([5623,5639,5641],6698,28,221841,16903,958937292935785339,947295602455205856), ([5647,5651,5653],5785,29,222948,16951,1437920541096853654,1420689638262486646)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c51 : {x : ℕ × ℕ // chb R21.1 463269 7760 245469 x.1 x.2 5653 742 5196 1098577419373163671 5778717920 r51
    c50.1.1 c50.1.2 5413 712 4152 942295278824910502 4629547673 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 463269) r51 c50.1.1 c50.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r51 c50.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k51 : Upto 742 5653 c51.1.1 c51.1.2 5196 1098577419373163671 5778717920 :=
  nextB hR k50 c51.2

def r52 : List Block := [([5657,5659,5669],6677,29,224818,16985,1091270561050506339,1077096857487958704), ([5683,5689,5693],6864,28,226020,17065,838285430020710560,827539466858138848), ([5701,5711,5717],5855,29,227072,17129,1303533633678234357,1287051140773026881), ([5737,5741,5743],6731,29,229170,17221,1025752327780463603,1012953977243957152), ([5749,5779,5783],6902,28,230428,17311,816886670653291056,806825239740717172), ([5791,5801,5807],5878,29,231552,17399,1316707977219829911,1300692012777695043), ([5813,5821,5827],6750,29,233737,17461,1073852889468121286,1060959905226927018), ([5839,5843,5849],6917,29,235086,17531,886211828074879184,875704594160625952), ([5851,5857,5861],7007,28,236306,17569,740027099506568741,731367285070561203)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c52 : {x : ℕ × ℕ // chb R21.1 488641 8136 255687 x.1 x.2 5861 769 6333 1258575253181776877 7023313460 r52
    c51.1.1 c51.1.2 5653 742 5196 1098577419373163671 5778717920 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 488641) r52 c51.1.1 c51.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r52 c51.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k52 : Upto 769 5861 c52.1.1 c52.1.2 6333 1258575253181776877 7023313460 :=
  nextB hR k51 c52.2

def r53 : List Block := [([5867,5869,5879],5928,29,237311,17615,1250504443202641486,1234903655144182173), ([5881,5897,5903],6794,29,239593,17681,1068982958791322102,1055810800499090204), ([5923,5927,5939],6949,29,241045,17789,924516507069659553,913271841608702613), ([5953,5981,5987],7029,29,242379,17921,808904341751778404,799189762703131695), ([6007,6011,6029],7080,28,243670,18047,715976185145710889,707482386156628244), ([6037,6043,6047],5968,29,244947,18127,1282121584964428895,1267102934458184071), ([6053,6067,6073],6825,29,247372,18193,1161207578226680384,1147768911397373455), ([6079,6089,6091],6972,29,248978,18259,1063779642683225301,1051621360421854084), ([6101,6113,6121],7046,29,250474,18335,985679864262270464,974558487126191526)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c53 : {x : ℕ × ℕ // chb R21.1 518159 8458 272390 x.1 x.2 6121 796 4965 929480517225324572 5490939483 r53
    c52.1.1 c52.1.2 5861 769 6333 1258575253181776877 7023313460 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 518159) r53 c52.1.1 c52.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r53 c52.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k53 : Upto 796 6121 c53.1.1 c53.1.2 4965 929480517225324572 5490939483 :=
  nextB hR k52 c53.2

def r54 : List Block := [([6131,6133,6143],7092,29,251764,18407,923727544584501948,912593469852100363), ([6151,6163,6173],7120,29,253214,18487,875502050244762165,865082778142813257), ([6197,6199,6203],7143,29,254673,18599,839184311360487140,829318517397040525), ([6211,6217,6221],7157,29,256147,18649,813440883861041307,803996965569626340), ([6229,6247,6257],7169,29,257643,18733,797342781610409931,788196058153725869), ([6263,6269,6271],7177,29,259165,18803,790308492078146781,781353676254708997), ([6277,6287,6299],7182,29,260715,18863,792068664687196544,783198945660696526), ([6301,6311,6317],7188,29,262298,18929,802649723395705372,793770010848513003)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c54 : {x : ℕ × ℕ // chb R21.1 542564 8796 282004 x.1 x.2 6317 820 4653 827341888205750780 5133102742 r54
    c53.1.1 c53.1.2 6121 796 4965 929480517225324572 5490939483 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 542564) r54 c53.1.1 c53.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r54 c53.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k54 : Upto 820 6317 c54.1.1 c54.1.2 4653 827341888205750780 5133102742 :=
  nextB hR k53 c54.2

def r55 : List Block := [([6323,6329,6337],7190,29,263760,18989,822372885347701620,812751096668327782), ([6343,6353,6359],7193,29,265409,19055,851870610690544684,842022659802515505), ([6361,6367,6373],7193,29,267091,19101,892120181832481859,881925204262928568), ([6379,6389,6397],7193,29,268811,19165,944497652618566736,933832495085365013), ([6421,6427,6449],7193,29,270568,19297,1010855834577358825,999582328585802173), ([6451,6469,6473],7192,30,272361,19393,1093632037686126069,1081569835200946063), ([6481,6491,6521],8515,29,274193,19493,597998147168952283,591483222550848031), ([6529,6547,6551],7490,29,274739,19627,661025566672428281,653908172649169332)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c55 : {x : ℕ × ℕ // chb R21.1 567952 9100 295092 x.1 x.2 6551 844 4391 742878691738412290 4833531340 r55
    c54.1.1 c54.1.2 6317 820 4653 827341888205750780 5133102742 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 567952) r55 c54.1.1 c54.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r55 c54.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k55 : Upto 844 6551 c55.1.1 c55.1.2 4391 742878691738412290 4833531340 :=
  nextB hR k54 c55.2

def r56 : List Block := [([6553,6563,6569],7363,29,276203,19685,738549426483198901,730182213935016496), ([6571,6577,6581],7303,29,277975,19729,834002364094155560,824660353681005723), ([6599,6607,6619],7268,30,279845,19825,951842756716001109,941303770091609732), ([6637,6653,6659],8585,29,281787,19949,548942845073750889,542936514458556510), ([6661,6673,6679],7533,29,282450,20013,639877273518525315,632954023156253618), ([6689,6691,6701],7393,29,284202,20081,753750873004786698,745687923203113988), ([6703,6709,6719],7323,30,286132,20131,897231910118409753,887744659266734654), ([6733,6737,6761],8633,29,288168,20231,539612094488116408,533968470005246402)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c56 : {x : ℕ × ℕ // chb R21.1 593525 9388 307934 x.1 x.2 6761 868 4095 659584672746804286 4494422542 r56
    c55.1.1 c55.1.2 6551 844 4391 742878691738412290 4833531340 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 593525) r56 c55.1.1 c55.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r56 c55.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k56 : Upto 868 6761 c56.1.1 c56.1.2 4095 659584672746804286 4494422542 :=
  nextB hR k55 c56.2

def r57 : List Block := [([6763,6779,6781],7561,29,288781,20323,655847714228523570,648626515311781567), ([6791,6793,6803],7410,30,290655,20387,805421124080219505,796653080476487802), ([6823,6827,6829],8705,29,292717,20479,499684940107700497,494303103809300114), ([6833,6841,6857],7599,29,293522,20531,626422498259711727,619753996056171202), ([6863,6869,6871],7436,30,295470,20603,793398038888894823,785044816670060723), ([6883,6899,6907],8726,29,297619,20689,507600964371722174,502316429572493962), ([6911,6917,6947],7612,29,298515,20775,656154731426491841,649395679766637802)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c57 : {x : ℕ × ℕ // chb R21.1 617223 9692 318750 x.1 x.2 6947 889 5580 861600341054222652 6106655679 r57
    c56.1.1 c56.1.2 6761 868 4095 659584672746804286 4494422542 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 617223) r57 c56.1.1 c56.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r57 c56.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k57 : Upto 889 6947 c57.1.1 c57.1.2 5580 861600341054222652 6106655679 :=
  nextB hR k56 c57.2

def r58 : List Block := [([6949,6959,6961],7443,30,300417,20869,856835803313549406,847580192260043741), ([6967,6971,6977],8729,29,302672,20915,565134073710390632,559095707828883957), ([6983,6991,6997],7613,30,303677,20971,753031732125851153,745074300223360890), ([7001,7013,7019],8844,29,305836,21033,506767129129376364,501467764763273723), ([7027,7039,7043],7670,30,306802,21109,688941715130227134,681819480464467376), ([7057,7069,7079],8892,29,308979,21205,472999817309026649,468162908016087070), ([7103,7109,7121],7697,30,309971,21333,655978325752496230,649338893050961480)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c58 : {x : ℕ × ℕ // chb R21.1 640916 9982 330517 x.1 x.2 7121 910 3117 461896028137629975 3401935707 r58
    c57.1.1 c57.1.2 6947 889 5580 861600341054222652 6106655679 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 640916) r58 c57.1.1 c57.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r58 c57.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k58 : Upto 910 7121 c58.1.1 c58.1.2 3117 461896028137629975 3401935707 :=
  nextB hR k57 c58.2

def r59 : List Block := [([7127,7129,7151],8916,29,312077,21407,459402736785548028,454582083917233136), ([7159,7177,7187],7711,30,313120,21523,649858804019342537,643111148372888022), ([7193,7207,7211],8927,29,315407,21611,464185530138748354,459420421222952288), ([7213,7219,7229],7716,30,316515,21661,669664468011840179,662863002917477378), ([7237,7243,7247],8930,29,318871,21727,487800425880613566,482895191685996103), ([7253,7283,7297],7718,30,320052,21833,717616821601377469,710478322072101133), ([7307,7309,7321],8928,29,322482,21937,533009375367422040,527764795415665009)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c59 : {x : ℕ × ℕ // chb R21.1 664407 10220 342110 x.1 x.2 7321 931 5646 803733760265468527 6145913517 r59
    c58.1.1 c58.1.2 7121 910 3117 461896028137629975 3401935707 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 664407) r59 c58.1.1 c58.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r59 c58.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k59 : Upto 931 7321 c59.1.1 c59.1.2 5646 803733760265468527 6145913517 :=
  nextB hR k58 c59.2

def r60 : List Block := [([7331,7333,7349],7715,30,323605,22013,799493718267081741,791294685931920018), ([7351,7369,7393],8923,30,326114,22113,605424128584307352,599278204939576141), ([7411,7417,7433],9192,29,327452,22261,462898076142561723,458246619894430942), ([7451,7457,7459],7826,30,328560,22367,714674634968411105,707570832693545889), ([7477,7481,7487],9011,30,331072,22445,557000120134871203,551518609491558131), ([7489,7499,7507],9255,29,332437,22495,438271207671439115,434003670292940217), ([7517,7523,7529],7859,30,333597,22569,696287032837341066,689578012930014360)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c60 : {x : ℕ × ℕ // chb R21.1 689806 10490 355711 x.1 x.2 7529 952 4101 561263320225976844 4452168482 r60
    c59.1.1 c59.1.2 7321 931 5646 803733760265468527 6145913517 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 689806) r60 c59.1.1 c59.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r60 c59.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k60 : Upto 952 7529 c60.1.1 c60.1.2 4101 561263320225976844 4452168482 :=
  nextB hR k59 c60.2

def r61 : List Block := [([7537,7541,7547],9039,30,336054,22625,558365289116383420,552758299955145174), ([7549,7559,7561],9274,29,337506,22669,452012436751960430,447520019869532276), ([7573,7577,7583],7869,30,338761,22733,738756781847371379,731489523109342131), ([7589,7591,7603],9045,30,341458,22783,609395163227476909,603461536528192856), ([7607,7621,7639],9274,30,343018,22867,507411535577836912,502521242794700252), ([7643,7649,7669],9401,29,344387,22961,426454684701365574,422386523912142882)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c61 : {x : ℕ × ℕ // chb R21.1 709025 10764 362207 x.1 x.2 7669 970 5492 727210673337884783 5949082230 r61
    c60.1.1 c60.1.2 7529 952 4101 561263320225976844 4452168482 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 709025) r61 c60.1.1 c60.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r61 c60.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k61 : Upto 970 7669 c61.1.1 c61.1.2 5492 727210673337884783 5949082230 :=
  nextB hR k60 c61.2

def r62 : List Block := [([7673,7681,7687],7929,30,345548,23041,723525818826016408,716387261112957451), ([7691,7699,7703],9091,30,348337,23093,619485684485419761,613435586322731361), ([7717,7723,7727],9305,30,350003,23167,535330868894616584,530155596415195744), ([7741,7753,7757],9419,30,351493,23251,466890233409922305,462422304714958835), ([7759,7789,7793],9492,30,352906,23341,410957145131107116,407061453066530169), ([7817,7823,7829],9542,29,354285,23469,365052506076560783,361626949905451524)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c62 : {x : ℕ × ℕ // chb R21.1 729360 11002 372810 x.1 x.2 7829 988 5133 657769740585099851 5546218883 r62
    c61.1.1 c61.1.2 7669 970 5492 727210673337884783 5949082230 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 729360) r62 c61.1.1 c61.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r62 c61.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k62 : Upto 988 7829 c62.1.1 c62.1.2 5133 657769740585099851 5546218883 :=
  nextB hR k61 c62.2

def r63 : List Block := [([7841,7853,7867],8001,30,355538,23561,654498886582751198,648165400502108272), ([7873,7877,7879],9148,30,358484,23629,592086574341437012,586414056690879527), ([7883,7901,7907],9344,30,360321,23691,540508165731987167,535380834351153509), ([7919,7927,7933],9444,30,362000,23779,497907040289909285,493230051648328672), ([7937,7949,7951],9505,30,363617,23837,462819233717434987,458514023259293786), ([7963,7993,8009],9545,30,365211,23965,434090185511572094,430091118589702284)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c63 : {x : ℕ × ℕ // chb R21.1 752040 11228 385274 x.1 x.2 8009 1006 3326 412826987382678435 3585773410 r63
    c62.1.1 c62.1.2 7829 988 5133 657769740585099851 5546218883 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 752040) r63 c62.1.1 c62.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r63 c62.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k63 : Upto 1006 8009 c63.1.1 c63.1.2 3326 412826987382678435 3585773410 :=
  nextB hR k62 c63.2

def r64 : List Block := [([8011,8017,8039],9574,30,366682,24067,410811182261666029,406901471310395643), ([8053,8059,8069],9594,30,368283,24181,392271286390419489,388573147846141855), ([8081,8087,8089],9608,30,369904,24257,377921102858247446,374393623146057479), ([8093,8101,8111],9619,30,371548,24305,367345438930236343,363947739209654005), ([8117,8123,8147],9625,30,373220,24387,360243164908509959,356943126097620395), ([8161,8167,8171],9631,30,374925,24499,356412679308777139,353180820090131861)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c64 : {x : ℕ × ℕ // chb R21.1 772143 11472 393989 x.1 x.2 8171 1024 2974 357457536883426168 3196697365 r64
    c63.1.1 c63.1.2 8009 1006 3326 412826987382678435 3585773410 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 772143) r64 c63.1.1 c63.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r64 c63.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k64 : Upto 1024 8171 c64.1.1 c64.1.2 2974 357457536883426168 3196697365 :=
  nextB hR k63 c64.2

def r65 : List Block := [([8179,8191,8209],9632,30,376550,24579,355742280845357858,352420889649090270), ([8219,8221,8231],9634,30,378325,24671,358204955320625719,354893220536884329), ([8233,8237,8243],9633,30,380135,24713,363856615097298988,360524786555640179), ([8263,8269,8273],9633,30,381986,24805,372838339837891988,369456286807392737), ([8287,8291,8293],9629,30,383874,24871,385382050052180185,381918376514757113), ([8297,8311,8317],9627,30,385805,24925,401820515757381141,398244124353249139)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c65 : {x : ℕ × ℕ // chb R21.1 794669 11694 406425 x.1 x.2 8317 1042 3645 424604666545929283 3907563481 r65
    c64.1.1 c64.1.2 8171 1024 2974 357457536883426168 3196697365 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 794669) r65 c64.1.1 c64.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r65 c64.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k65 : Upto 1042 8317 c65.1.1 c65.1.2 3645 424604666545929283 3907563481 :=
  nextB hR k64 c65.2

def r66 : List Block := [([8329,8353,8363],9623,30,387667,25045,422602099190216910,418735716232940894), ([8369,8377,8387],9617,30,389681,25133,448310852165387771,444247687485640510), ([8389,8419,8423],9613,30,391739,25231,479693778965516908,475386042910020145), ([8429,8431,8443],9607,31,393840,25303,517696776292062412,513089428884134976), ([8447,8461,8467],11414,30,395986,25375,281755708622970008,279271744998880705), ([8501,8513,8521],10031,30,396363,25535,309318115034265345,306616233798353745)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c66 : {x : ℕ × ℕ // chb R21.1 815880 11914 416299 x.1 x.2 8521 1060 3047 344073520370025139 3256894950 r66
    c65.1.1 c65.1.2 8317 1042 3645 424604666545929283 3907563481 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 815880) r66 c65.1.1 c65.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r66 c65.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k66 : Upto 1060 8521 c66.1.1 c66.1.2 3047 344073520370025139 3256894950 :=
  nextB hR k65 c66.2

def r67 : List Block := [([8527,8537,8539],9854,30,398044,25603,342478027093160337,339397130495566101), ([8543,8563,8573],9765,30,400059,25679,382423263869329392,379015062062686701), ([8581,8597,8599],9712,30,402201,25777,430655295972609624,426851971241842429), ([8609,8623,8627],9673,31,404435,25859,489078761805644672,484797319479384326), ([8629,8641,8647],11469,30,406747,25917,280059993572307978,277630685860425246)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c67 : {x : ℕ × ℕ // chb R21.1 834472 12150 424278 x.1 x.2 8647 1075 2952 324928378636576666 3147588603 r67
    c66.1.1 c66.1.2 8521 1060 3047 344073520370025139 3256894950 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 834472) r67 c66.1.1 c66.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r67 c66.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k67 : Upto 1075 8647 c67.1.1 c67.1.2 2952 324928378636576666 3147588603 :=
  nextB hR k66 c67.2

def r68 : List Block := [([8663,8669,8677],10061,30,407208,26009,323442011391326251,320576694680618417), ([8681,8689,8693],9871,30,409210,26063,376681871450581900,373375626467514247), ([8699,8707,8713],9771,31,411440,26119,442360042151045911,438512009888078846), ([8719,8731,8737],11553,30,413809,26187,261914762177226463,259656185967879836), ([8741,8747,8753],10108,30,414435,26241,312735388930540657,310063075534851561)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c68 : {x : ℕ × ℕ // chb R21.1 853168 12338 433622 x.1 x.2 8753 1090 3522 378225708847159641 3748375093 r68
    c67.1.1 c67.1.2 8647 1075 2952 324928378636576666 3147588603 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 853168) r68 c67.1.1 c67.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r68 c67.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k68 : Upto 1090 8753 c68.1.1 c68.1.2 3522 378225708847159641 3748375093 :=
  nextB hR k67 c68.2

def r69 : List Block := [([8761,8779,8783],9899,30,416446,26323,376519232186164823,373228683734502211), ([8803,8807,8819],9787,31,418803,26429,457067708097077709,453110284184433955), ([8821,8831,8837],11561,30,421311,26489,279715979180495366,277316024168714164), ([8839,8849,8861],10109,30,422083,26549,345181582940596975,342246038417450421), ([8863,8867,8887],9895,31,424346,26617,429469076819086472,425848126987176005)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c69 : {x : ℕ × ℕ // chb R21.1 874110 12534 445130 x.1 x.2 8887 1105 2582 270562160964203782 2742355359 r69
    c68.1.1 c68.1.2 8753 1090 3522 378225708847159641 3748375093 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 874110) r69 c68.1.1 c68.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r69 c68.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k69 : Upto 1105 8887 c69.1.1 c69.1.2 2582 270562160964203782 2742355359 :=
  nextB hR k68 c69.2

def r70 : List Block := [([8893,8923,8929],11645,30,426770,26745,269358383076283963,267041538721717971), ([8933,8941,8951],10152,30,427574,26825,340638497726056272,337734310012718436), ([8963,8969,8971],9921,31,429910,26903,434292150576996191,430623428904721946), ([8999,9001,9007],11665,30,432516,27007,279097378805571214,276760698571683634), ([9011,9013,9029],10160,30,433416,27053,361630931688501113,358629462137259913)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c70 : {x : ℕ × ℕ // chb R21.1 892403 12716 452917 x.1 x.2 9029 1120 4639 474440978067628705 4916640903 r70
    c69.1.1 c69.1.2 8887 1105 2582 270562160964203782 2742355359 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 892403) r70 c69.1.1 c69.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r70 c69.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k70 : Upto 1120 9029 c70.1.1 c70.1.2 4639 474440978067628705 4916640903 :=
  nextB hR k69 c70.2

def r71 : List Block := [([9041,9043,9049],9924,31,435758,27133,472358853161008799,468346063443039346), ([9059,9067,9091],11659,30,438477,27217,310982453367403758,308363786355687232), ([9103,9109,9127],10153,31,439499,27339,412769646613949605,409323559207592447), ([9133,9137,9151],11823,30,442067,27421,276133009842757637,273848137400645794), ([9157,9161,9173],10234,31,443003,27491,372407449078293953,369352444286660197)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c71 : {x : ℕ × ℕ // chb R21.1 912158 12920 463480 x.1 x.2 9173 1135 2547 254227865642896293 2692825361 r71
    c70.1.1 c70.1.2 9029 1120 4639 474440978067628705 4916640903 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 912158) r71 c70.1.1 c70.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r71 c70.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k71 : Upto 1135 9173 c71.1.1 c71.1.2 2547 254227865642896293 2692825361 :=
  nextB hR k70 c71.2

def r72 : List Block := [([9181,9187,9199],11893,30,445478,27567,253127145245488067,251011642452883025), ([9203,9209,9221],10272,31,446422,27633,346840906078507230,343967266357563886), ([9227,9239,9241],11926,30,449025,27707,239510249052842272,237542496915820454), ([9257,9277,9281],10291,31,450014,27815,333404214885416938,330688946139344890), ([9283,9293,9311],11941,30,452676,27887,233884951323872422,231996265279467964)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c72 : {x : ℕ × ℕ // chb R21.1 928695 13098 470119 x.1 x.2 9311 1150 3410 332145254895519445 3594883089 r72
    c71.1.1 c71.1.2 9173 1135 2547 254227865642896293 2692825361 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 928695) r72 c71.1.1 c71.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r72 c71.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k72 : Upto 1150 9311 c72.1.1 c72.1.2 3410 332145254895519445 3594883089 :=
  nextB hR k71 c72.2

def r73 : List Block := [([9319,9323,9337],10299,31,453634,27979,330726307599645322,328002744701417678), ([9341,9343,9349],11943,30,456366,28033,235668528703743428,233744229923223151), ([9371,9377,9391],10300,31,457493,28139,338494812546436465,335755217088545262), ([9397,9403,9413],11939,30,460302,28213,244991630555386703,243025681676833360), ([9419,9421,9431],10295,31,461510,28271,357396683697128437,354552319858970941)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c73 : {x : ℕ × ℕ // chb R21.1 950347 13284 483429 x.1 x.2 9431 1165 2774 263825022951834118 2916890241 r73
    c72.1.1 c72.1.2 9311 1150 3410 332145254895519445 3594883089 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 950347) r73 c72.1.1 c72.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r73 c72.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k73 : Upto 1165 9431 c73.1.1 c73.1.2 2774 263825022951834118 2916890241 :=
  nextB hR k72 c73.2

def r74 : List Block := [([9433,9437,9439],11930,30,464295,28309,262712768142834837,260572072025123028), ([9461,9463,9467],10286,31,465590,28391,389219552624218913,386074300577217759), ([9473,9479,9491],11916,31,468568,28443,290550988833731107,288223327949808105), ([9497,9511,9521],12295,30,469955,28529,218567600625712259,216831321613136493), ([9533,9539,9547],10441,31,471001,28619,331364831128116122,328754016198653169)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c74 : {x : ℕ × ℕ // chb R21.1 969669 13498 491876 x.1 x.2 9547 1180 2736 254170960007086730 2869820350 r74
    c73.1.1 c73.1.2 9431 1165 2774 263825022951834118 2916890241 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 969669) r74 c73.1.1 c73.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r74 c73.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k74 : Upto 1180 9547 c74.1.1 c74.1.2 2736 254170960007086730 2869820350 :=
  nextB hR k73 c74.2

def r75 : List Block := [([9551,9587,9601],12042,30,473848,28739,253113757150278871,251081185495839303), ([9613,9619,9623],10342,31,475225,28855,389641608403801440,386538546420390096), ([9629,9631,9643],11957,31,478341,28903,302194562775211247,299808494001803271), ([9649,9661,9677],12316,30,479881,28987,236157316726707967,234308085049264431), ([9679,9689,9697],10449,31,481101,29065,371904404301323889,369015491672384267)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c75 : {x : ℕ × ℕ // chb R21.1 990572 13682 503042 x.1 x.2 9697 1195 3265 296274784775683255 3415284281 r75
    c74.1.1 c74.1.2 9547 1180 2736 254170960007086730 2869820350 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 990572) r75 c74.1.1 c74.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r75 c74.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k75 : Upto 1195 9697 c75.1.1 c75.1.2 3265 296274784775683255 3415284281 :=
  nextB hR k74 c75.2

def r76 : List Block := [([9719,9721,9733],12037,31,484135,29173,295058498046384505,292724181534215356), ([9739,9743,9749],12369,30,485712,29231,235859607182267318,234009631151507961), ([9767,9769,9781],10474,31,486995,29317,379917659368537559,376960746845389913), ([9787,9791,9803],12054,31,490212,29381,308281697063054117,305901526938762767), ([9811,9817,9829],12376,31,491889,29457,252028854449177874,250099132250196153)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c76 : {x : ℕ × ℕ // chb R21.1 1008907 13864 510908 x.1 x.2 9829 1210 2350 208426306799084364 2452287346 r76
    c75.1.1 c75.1.2 9697 1195 3265 296274784775683255 3415284281 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1008907) r76 c75.1.1 c75.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r76 c75.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k76 : Upto 1210 9829 c76.1.1 c76.1.2 2350 208426306799084364 2452287346 :=
  nextB hR k75 c76.2

def r77 : List Block := [([9833,9839,9851],12560,30,493182,29523,207581674997821438,205959347221350237), ([9857,9859,9871],10564,31,494430,29587,344497422936168674,341827419914652063), ([9883,9887,9901],12126,31,497713,29671,287987221172975367,285773164688794048), ([9907,9923,9929],12425,31,499472,29759,242534093773811764,240684013418947233)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c77 : {x : ℕ × ℕ // chb R21.1 1024529 14064 517283 x.1 x.2 9929 1222 2372 206596049396236321 2470400570 r77
    c76.1.1 c76.1.2 9829 1210 2350 208426306799084364 2452287346 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1024529) r77 c76.1.1 c76.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r77 c76.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k77 : Upto 1222 9929 c77.1.1 c77.1.2 2372 206596049396236321 2470400570 :=
  nextB hR k76 c77.2

def r78 : List Block := [([9931,9941,9949],12591,30,500886,29821,205767511707625623,204172400884739306), ([9967,9973,10007],10578,31,502258,29947,351728361126436728,349023117877171630), ([10009,10037,10039],12132,31,505683,30085,302828470877874653,300518241148306173), ([10061,10067,10069],12420,31,507592,30197,262643618689048387,260655592148810527)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c78 : {x : ℕ × ℕ // chb R21.1 1041453 14236 526331 x.1 x.2 10069 1234 2692 230376181695219429 2799218635 r78
    c77.1.1 c77.1.2 9929 1222 2372 206596049396236321 2470400570 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1041453) r78 c77.1.1 c77.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r78 c77.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k78 : Upto 1234 10069 c78.1.1 c78.1.2 2692 230376181695219429 2799218635 :=
  nextB hR k77 c78.2

def r79 : List Block := [([10079,10091,10093],12579,31,509180,30263,229461601144943175,227702764913293364), ([10099,10103,10111],12680,31,510720,30313,201938214626966567,200402230995198300), ([10133,10139,10141],12751,30,512199,30413,179013053629592527,177662205939538156), ([10151,10159,10163],10657,31,513646,30473,319691392853838422,317298579877691523)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c79 : {x : ℕ × ℕ // chb R21.1 1057573 14382 534011 x.1 x.2 10163 1246 3435 288669007715452642 3563559454 r79
    c78.1.1 c78.1.2 10069 1234 2692 230376181695219429 2799218635 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1057573) r79 c78.1.1 c78.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r79 c78.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k79 : Upto 1246 10163 c79.1.1 c79.1.2 3435 288669007715452642 3563559454 :=
  nextB hR k78 c79.2

def r80 : List Block := [([10169,10177,10181],12191,31,517140,30527,287534307952464796,285347761667798822), ([10193,10211,10223],12456,31,519225,30627,260485382601187991,258519381982993413), ([10243,10247,10253],12595,31,521084,30743,237686481584102226,235906432515059509), ([10259,10267,10271],12681,31,522844,30797,218446700298287951,216823737067512516)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c80 : {x : ℕ × ℕ // chb R21.1 1072436 14554 540742 x.1 x.2 10271 1258 2459 202998364855252264 2545615482 r80
    c79.1.1 c79.1.2 10163 1246 3435 288669007715452642 3563559454 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1072436) r80 c79.1.1 c79.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r80 c79.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k80 : Upto 1258 10271 c80.1.1 c80.1.2 2459 202998364855252264 2545615482 :=
  nextB hR k79 c80.2

def r81 : List Block := [([10273,10289,10301],12741,31,524483,30863,202208286686591649,200687860705463848), ([10303,10313,10321],12782,31,526175,30937,188520023197787488,187113641248151769), ([10331,10333,10337],12812,31,527864,31001,177016485599158015,175705868738943892), ([10343,10357,10369],12834,31,529563,31069,167401872603440313,166172065699230117)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c81 : {x : ℕ × ℕ // chb R21.1 1086001 14700 546818 x.1 x.2 10369 1270 1974 160054109362315180 2038526269 r81
    c80.1.1 c80.1.2 10271 1258 2459 202998364855252264 2545615482 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1086001) r81 c80.1.1 c80.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r81 c80.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k81 : Upto 1270 10369 c81.1.1 c81.1.2 1974 160054109362315180 2038526269 :=
  nextB hR k80 c81.2

def r82 : List Block := [([10391,10399,10427],12848,30,531195,31217,159437326372776701,158248144057701352), ([10429,10433,10453],10701,31,532936,31315,305861939495852331,303598172093941952), ([10457,10459,10463],12212,31,536863,31379,295460426857554998,293290867992730567), ([10477,10487,10499],12453,31,539319,31463,287431555710822287,285336851027584567)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c82 : {x : ℕ × ℕ // chb R21.1 1106958 14866 560897 x.1 x.2 10499 1282 3546 282672972087973391 3656087970 r82
    c81.1.1 c81.1.2 10369 1270 1974 160054109362315180 2038526269 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1106958) r82 c81.1.1 c81.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r82 c81.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k82 : Upto 1282 10499 c82.1.1 c82.1.2 3546 282672972087973391 3656087970 :=
  nextB hR k81 c82.2

def r83 : List Block := [([10501,10513,10529],12571,31,541489,31543,281594170857131822,279511727526307584), ([10531,10559,10567],12641,31,543664,31657,277817641270858888,275779390826607428), ([10589,10597,10601],12687,31,545808,31787,276016970688651407,274007252659359884), ([10607,10613,10627],12715,31,547945,31847,276149590754470274,274153346418606775)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c83 : {x : ℕ × ℕ // chb R21.1 1124291 15032 567770 x.1 x.2 10627 1294 3563 279269549629942076 3667538112 r83
    c82.1.1 c82.1.2 10499 1282 3546 282672972087973391 3656087970 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1124291) r83 c82.1.1 c82.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r83 c82.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k83 : Upto 1294 10627 c83.1.1 c83.1.2 3563 279269549629942076 3667538112 :=
  nextB hR k82 c83.2

def r84 : List Block := [([10631,10639,10651],12737,31,550020,31921,278213788327521562,276179051979052886), ([10657,10663,10667],12749,32,552186,31987,282248426599894758,280199615415208131), ([10687,10691,10709],15222,31,554379,32087,144167074616577090,143128018350452577), ([10711,10723,10729],13382,31,554139,32163,148298025047470883,147237509796119967)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c84 : {x : ℕ × ℕ // chb R21.1 1135781 15180 570581 x.1 x.2 10729 1306 2003 154181409036516536 2055604965 r84
    c83.1.1 c83.1.2 10627 1294 3563 279269549629942076 3667538112 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1135781) r84 c83.1.1 c83.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r84 c83.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k84 : Upto 1306 10729 c84.1.1 c84.1.2 2003 154181409036516536 2055604965 :=
  nextB hR k83 c84.2

def r85 : List Block := [([10733,10739,10753],13150,31,555691,32225,153603975366914966,152488295369280108), ([10771,10781,10789],13037,31,557602,32341,160199256091037028,159044459680111004), ([10799,10831,10837],12967,31,559664,32467,168229677410973679,167025695019464924), ([10847,10853,10859],12918,31,561837,32559,177877879613570717,176614787551729540)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c85 : {x : ℕ × ℕ // chb R21.1 1152737 15354 581692 x.1 x.2 10859 1318 2513 190075532237231329 2572345563 r85
    c84.1.1 c84.1.2 10729 1306 2003 154181409036516536 2055604965 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1152737) r85 c84.1.1 c84.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r85 c84.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k85 : Upto 1318 10859 c85.1.1 c85.1.2 2513 190075532237231329 2572345563 :=
  nextB hR k84 c85.2

def r86 : List Block := [([10861,10867,10883],12881,31,564019,32611,189370207351821318,188007565682949552), ([10889,10891,10903],12853,31,566356,32683,202985507114044769,201535842690421627), ([10909,10937,10939],12827,31,568761,32785,219066194420965347,217512791220233951), ([10949,10957,10973],12805,31,571232,32879,238032335109099928,236357470265317246)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c86 : {x : ℕ × ℕ // chb R21.1 1172325 15512 592794 x.1 x.2 10973 1330 3514 261360536391289149 3589874390 r86
    c85.1.1 c85.1.2 10859 1318 2513 190075532237231329 2572345563 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1172325) r86 c85.1.1 c85.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r86 c85.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k86 : Upto 1330 10973 c86.1.1 c86.1.2 3514 261360536391289149 3589874390 :=
  nextB hR k85 c86.2

def r87 : List Block := [([10979,10987,10993],12785,32,573678,32959,260399483516502587,258540182643524538), ([11003,11027,11047],15227,31,576269,33077,143400681367744443,142383827905567041), ([11057,11059,11069],13369,31,576458,33185,159009335236458681,157890232589717653), ([11071,11083,11087],13122,31,578545,33241,177507908282464445,176267392859478421)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c87 : {x : ℕ × ℕ // chb R21.1 1186867 15684 597505 x.1 x.2 11087 1342 2739 200223771662820656 2790827343 r87
    c86.1.1 c86.1.2 10973 1330 3514 261360536391289149 3589874390 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1186867) r87 c86.1.1 c86.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r87 c86.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k87 : Upto 1342 11087 c87.1.1 c87.1.2 2739 200223771662820656 2790827343 :=
  nextB hR k86 c87.2

def r88 : List Block := [([11093,11113,11117],12994,31,580839,33323,199494052935866659,198082192078828690), ([11119,11131,11149],12911,31,583380,33399,225711072062687081,224125106810934211), ([11159,11161,11171],12851,32,586044,33491,257086905171244039,255293535420696988), ([11173,11177,11197],15275,31,588808,33547,147392289269231483,146371613994813020)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c88 : {x : ℕ × ℕ // chb R21.1 1203599 15844 606916 x.1 x.2 11197 1354 2375 170750721635043497 2414913328 r88
    c87.1.1 c87.1.2 11087 1342 2739 200223771662820656 2790827343 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1203599) r88 c87.1.1 c87.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r88 c87.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k88 : Upto 1354 11197 c88.1.1 c88.1.2 2375 170750721635043497 2414913328 :=
  nextB hR k87 c88.2

def r89 : List Block := [([11213,11239,11243],13389,31,589111,33695,170133909842612074,168941347495158393), ([11251,11257,11261],13126,31,591416,33769,197693263007174607,196317786244103155), ([11273,11279,11287],12984,32,594024,33839,231244453339473015,229646715617558303), ([11299,11311,11317],15392,31,596814,33927,136142253051165809,135208645031090592)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c89 : {x : ℕ × ℕ // chb R21.1 1219953 15996 614846 x.1 x.2 11317 1366 2290 161945311528047718 2323664885 r89
    c88.1.1 c88.1.2 11197 1354 2375 170750721635043497 2414913328 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1219953) r89 c88.1.1 c88.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r89 c88.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k89 : Upto 1366 11317 c89.1.1 c89.1.2 2290 161945311528047718 2323664885 :=
  nextB hR k88 c89.2

def r90 : List Block := [([11321,11329,11351],13452,31,597153,34001,161365383593289487,160244007229066706), ([11353,11369,11383],13165,31,599554,34105,192525107088318756,191196656848499622), ([11393,11399,11411],13005,32,602282,34203,231215876799215970,229631793696721281), ([11423,11437,11443],15401,31,605210,34303,139754228682860632,138803582848250142)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c90 : {x : ℕ × ℕ // chb R21.1 1237326 16160 624013 x.1 x.2 11443 1378 2454 170658397090334050 2483959618 r90
    c89.1.1 c89.1.2 11317 1366 2290 161945311528047718 2323664885 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1237326) r90 c89.1.1 c89.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r90 c89.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k90 : Upto 1378 11443 c90.1.1 c90.1.2 2454 170658397090334050 2483959618 :=
  nextB hR k89 c90.2

def r91 : List Block := [([11447,11467,11471],13452,31,605706,34385,170052516325865397,168882389370040355), ([11483,11489,11491],13157,32,608267,34463,208274350922706284,206851463501128612), ([11497,11503,11519],15524,31,611163,34519,128376931008685267,127506159336475417), ([11527,11549,11551],13516,31,611731,34627,159290752478988724,158217518136248312)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c91 : {x : ℕ × ℕ // chb R21.1 1254673 16310 632657 x.1 x.2 11551 1390 2919 199637380986826062 2947252926 r91
    c90.1.1 c90.1.2 11443 1378 2454 170658397090334050 2483959618 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1254673) r91 c90.1.1 c90.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r91 c90.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k91 : Upto 1390 11551 c91.1.1 c91.1.2 2919 199637380986826062 2947252926 :=
  nextB hR k90 c91.2

def r92 : List Block := [([11579,11587,11593],13197,32,614266,34759,198934637358664859,197577110976880233), ([11597,11617,11621],15555,31,617241,34835,125028896513913546,124181816169373722), ([11633,11657,11677],13531,31,617899,34967,158177417376137795,157113414691089615), ([11681,11689,11699],13201,32,620620,35069,201407949816458834,200062140465765769)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c92 : {x : ℕ × ℕ // chb R21.1 1273773 16472 643035 x.1 x.2 11699 1402 1926 129505895686868924 1938972840 r92
    c91.1.1 c91.1.2 11551 1390 2919 199637380986826062 2947252926 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1273773) r92 c91.1.1 c91.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r92 c91.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k92 : Upto 1402 11699 c92.1.1 c92.1.2 1926 129505895686868924 1938972840 :=
  nextB hR k91 c92.2

def r93 : List Block := [([11701,11717,11719],15551,31,623627,35137,129053784747053841,128180032214084911), ([11731,11743,11777],13523,31,624408,35251,166448900888909585,165329326078258397), ([11779,11783,11789],13191,32,627258,35351,216058434371075746,214615275335942651), ([11801,11807,11813],15527,31,630480,35421,141125556234515352,140189388270036850)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c93 : {x : ℕ × ℕ // chb R21.1 1289390 16642 649121 x.1 x.2 11813 1414 2814 186185092024563912 2826726212 r93
    c92.1.1 c92.1.2 11699 1402 1926 129505895686868924 1938972840 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1289390) r93 c92.1.1 c92.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r93 c92.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k93 : Upto 1414 11813 c93.1.1 c93.1.2 2814 186185092024563912 2826726212 :=
  nextB hR k92 c93.2

def r94 : List Block := [([11821,11827,11831],13503,32,631335,35479,185540352894801953,184297336016476665), ([11833,11839,11863],15756,31,634325,35535,122744919755288927,121928137561142484), ([11867,11887,11897],13617,31,635103,35651,163438850610908205,162358553841173013), ([11903,11909,11923],13244,32,638060,35735,219006933858201747,217569625113339981)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c94 : {x : ℕ × ℕ // chb R21.1 1309686 16786 661565 x.1 x.2 11923 1426 2277 148173216950824777 2280952534 r94
    c93.1.1 c93.1.2 11813 1414 2814 186185092024563912 2826726212 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1309686) r94 c93.1.1 c93.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r94 c93.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k94 : Upto 1426 11923 c94.1.1 c94.1.2 2277 148173216950824777 2280952534 :=
  nextB hR k93 c94.2

def r95 : List Block := [([11927,11933,11939],15563,31,641353,35799,147664269156407711,146684070028805507), ([11941,11953,11959],13515,32,642445,35853,200383613728412898,199062734613185537), ([11969,11971,11981],15749,31,645624,35921,136820923046468404,135924854728810502), ([11987,12007,12011],13605,32,646610,36005,188018526017544255,186795625828090436)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c95 : {x : ℕ × ℕ // chb R21.1 1326535 16940 668242 x.1 x.2 12011 1438 2037 130443653613020632 2035768243 r95
    c94.1.1 c94.1.2 11923 1426 2277 148173216950824777 2280952534 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1326535) r95 c94.1.1 c94.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r95 c94.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k95 : Upto 1438 12011 c95.1.1 c95.1.2 2037 130443653613020632 2035768243 :=
  nextB hR k94 c95.2

def r96 : List Block := [([12037,12041,12043],15827,31,649704,36121,129999269276316109,129144425735136631), ([12049,12071,12073],13645,32,650692,36193,180895433509823982,179713980229439798), ([12097,12101,12107],15860,31,653902,36305,126647053679496890,125825473024923281)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c96 : {x : ℕ × ℕ // chb R21.1 1337063 17092 670267 x.1 x.2 12107 1447 2830 179048506869987220 2823014619 r96
    c95.1.1 c95.1.2 12011 1438 2037 130443653613020632 2035768243 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1337063) r96 c95.1.1 c95.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r96 c95.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k96 : Upto 1447 12107 c96.1.1 c96.1.2 2830 179048506869987220 2823014619 :=
  nextB hR k95 c96.2

def r97 : List Block := [([12109,12113,12119],13662,32,654874,36341,178442258661579807,177275694988882648), ([12143,12149,12157],15872,31,658147,36449,126493992778000739,125672507992523725), ([12161,12163,12197],13667,32,659251,36521,180453816895421106,179289586499261306)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c97 : {x : ℕ × ℕ // chb R21.1 1352577 17218 680485 x.1 x.2 12197 1456 2078 129952506951242100 2069841238 r97
    c96.1.1 c96.1.2 12107 1447 2830 179048506869987220 2823014619 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1352577) r97 c96.1.1 c96.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r97 c96.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k97 : Upto 1456 12197 c97.1.1 c97.1.2 2078 129952506951242100 2069841238 :=
  nextB hR k96 c97.2

def r98 : List Block := [([12203,12211,12227],15870,31,662542,36641,129515183082085426,128674222793419497), ([12239,12241,12251],13661,32,663728,36731,187063114621766639,185856300338734768), ([12253,12263,12269],15859,31,667164,36785,135926140906962138,135055202142367294)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c98 : {x : ℕ × ℕ // chb R21.1 1364418 17334 684542 x.1 x.2 12269 1465 3226 199422809434627483 3208560930 r98
    c97.1.1 c97.1.2 12197 1456 2078 129952506951242100 2069841238 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1364418) r98 c97.1.1 c97.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r98 c97.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k98 : Upto 1465 12269 c98.1.1 c98.1.2 3226 199422809434627483 3208560930 :=
  nextB hR k97 c98.2

def r99 : List Block := [([12277,12281,12289],13651,32,668380,36847,198755743903267532,197472699530991487), ([12301,12323,12329],15841,32,671906,36953,146208570138898039,145271040178509238), ([12343,12347,12373],16372,31,673282,37063,108214875207452702,107525560832732391)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c99 : {x : ℕ × ℕ // chb R21.1 1376050 17456 690214 x.1 x.2 12373 1474 2648 161708540979796153 2627997695 r99
    c98.1.1 c98.1.2 12269 1465 3226 199422809434627483 3208560930 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1376050) r99 c98.1.1 c98.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r99 c98.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k99 : Upto 1474 12373 c99.1.1 c99.1.2 2648 161708540979796153 2627997695 :=
  nextB hR k98 c99.2

def r100 : List Block := [([12377,12379,12391],13874,32,674109,37147,161170900752003793,160137412469516421), ([12401,12409,12413],16030,31,677532,37223,120755365274850937,119986030929721801), ([12421,12433,12437],13739,32,678840,37291,182054322930258278,180902359749137295)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c100 : {x : ℕ × ℕ // chb R21.1 1392887 17574 701204 x.1 x.2 12437 1483 2296 138529619139164570 2273866580 r100
    c99.1.1 c99.1.2 12373 1474 2648 161708540979796153 2627997695 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1392887) r100 c99.1.1 c99.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r100 c99.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k100 : Upto 1483 12437 c100.1.1 c100.1.2 2296 138529619139164570 2273866580 :=
  nextB hR k99 c100.2

def r101 : List Block := [([12451,12457,12473],15910,32,682420,37381,138071798114235325,137192166949601896), ([12479,12487,12491],16415,31,683928,37457,105352065428946352,104685055954731313), ([12497,12503,12511],13893,32,684972,37511,161748364510393347,160731035497493736)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c101 : {x : ℕ × ℕ // chb R21.1 1405214 17694 705100 x.1 x.2 12511 1492 2102 125331219412348876 2077714822 r101
    c100.1.1 c100.1.2 12437 1483 2296 138529619139164570 2273866580 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1405214) r101 c100.1.1 c100.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r101 c100.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k101 : Upto 1492 12511 c101.1.1 c101.1.2 2102 125331219412348876 2077714822 :=
  nextB hR k100 c101.2

def r102 : List Block := [([12517,12527,12539],16032,31,688520,37583,124919504901406628,124128690038998362), ([12541,12547,12553],13732,32,690027,37641,194119365230331013,192898398407925778)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def c102 : {x : ℕ × ℕ // chb R21.1 1415954 17812 709622 x.1 x.2 12553 1498 2573 152234717806605185 2540361388 r102
    c101.1.1 c101.1.2 12511 1492 2102 125331219412348876 2077714822 = true} := by
  refine Subtype.mk (Prod.mk ?a ?s) ?_
  rotate_left 2
  · have h : runB (rp R21.1 1415954) r102 c101.1.1 c101.1.2 = ?a := by conv => lhs; whnf
    have h : rlS r102 c101.1.2 = ?s := by conv => lhs; whnf
    decide +kernel

theorem k102 : Upto 1498 12553 c102.1.1 c102.1.2 2573 152234717806605185 2540361388 :=
  nextB hR k101 c102.2

end A359.Fin

theorem OMA.solution : OMA.R_oeis_a359337_R1_H1_R1_H2_R1.H1 :=
  A359.Fin.tie_all A359.Fin.k102
