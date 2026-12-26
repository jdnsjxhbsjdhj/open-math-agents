import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1

namespace H12R2Certs

def dCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 ≤ d then 2
  else (2 * L) / (d + 3)

/-- Exact sharp single-cycle edge bound `eCSharp m d`. -/
def eCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))

/-- Interval `{2..d+1}`-free independence number on `[0, u)`. -/
def alphaIv (u d : ℕ) : ℕ :=
  2 * (u / (d + 3)) + min 2 (u % (d + 3))

/-- Forbidden difference predicate on `Z_{L2} x Z_{L1}` for Delsarte Cayley graph. -/
def isForbDelsarte (m d1 d2 dx dy : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let bad : ℕ → Bool := fun h => decide (m ≤ h ∧ h < m + d1)
  if dx = 0 ∧ dy = 0 then false
  else if dx = 0 then bad (1 + dy) || bad (1 + L1 - dy)
  else if dy = 0 then bad (1 + dx) || bad (1 + L2 - dx)
  else
    bad (1 + dx + dy) || bad (1 + dx + L1 - dy) ||
    bad (1 + L2 - dx + dy) || bad (1 + L2 - dx + L1 - dy)

/-- Analytic `1-chord+v` lower bound on killed chords for `d = 1` (`L = m + 1`, weight `W0`). -/
def minFcapD1 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let hi1 := min (W0 / 2) (L / 4)
    let vals : List ℕ :=
      (List.range (hi1 + 1)).flatMap fun n1 =>
        let n3_min := 4 * W0 - L - 3 * n1
        let n3_max := W0 - n1
        if n3_max < n3_min then []
        else
          (List.range (n3_max - n3_min + 1)).map fun k =>
            let n3 := n3_min + k
            (4 * n1 * n1 + W0 * n3) - (2 * n1 * min n1 n3 + 4 * n1 + 2 * n3)
    match vals with
    | [] => 0
    | v :: vs => vs.foldl min v

/-- Analytic `1-chord+v` lower bound on killed chords for `d = 2` (`L = m + 2`, weight `W0`). -/
def minFcapD2 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let c1 := (4 * W0 - L + 2) / 3
    6 * c1 * c1 - 8 * c1

/-- Exact cyclic `{1}`-free (no adjacent) independence number of a boolean mask on `Fin L`. -/
def alphaCycRuns (L : ℕ) (surv : ℕ → Bool) : ℕ :=
  if (List.range L).all surv then L / 2
  else
    match (List.range L).find? (fun i => !(surv i)) with
    | none => L / 2
    | some r0 =>
      let res := (List.range L).foldl (fun (st : ℕ × ℕ) idx =>
        if surv ((r0 + idx) % L) then (st.1 + 1, st.2)
        else (0, st.2 + (st.1 + 1) / 2)) (0, 0)
      res.2 + (res.1 + 1) / 2

/-- Exact `H3-1` equal-length bound for `d >= 2`. -/
def eC1C2EqualGen (m d : ℕ) : ℕ :=
  let L := m + d
  let smax := dCSharp m d
  let best :=
    ((List.range (smax + 1)).flatMap fun ns =>
      let zs := ((d + 1) * ns + 1) / 2
      let rem_s := L - (ns + zs)
      let a1 := min ns (L / 4)
      let b1 := ns - a1
      (List.range (smax + 1)).map fun nt =>
        let zt := ((d + 1) * nt + 1) / 2
        let rem_t := L - (nt + zt)
        let a2 := min nt (L / 4)
        let b2 := nt - a2
        let main := if L % 2 = 1 then ns * nt else 2 * (a1 * a2 + b1 * b2)
        main + d * (rem_s + rem_t)).foldl max 0
  2 * best

/-- Exact `H4-1C'` Case A bound for `d = 1`, odd `L = 2 * M + 1`. -/
def h41cPrimeCaseA (L : ℕ) : ℕ :=
  let M := (L - 1) / 2
  ((List.range (M + 1)).flatMap fun ns =>
    let zs := if ns ≥ 1 then ns + 1 else 0
    let rem_s := L - (ns + zs)
    (List.range (M + 1)).map fun nt =>
      if ns = M ∧ nt = M then 0
      else
        let zt := if nt ≥ 1 then nt + 1 else 0
        let rem_t := L - (nt + zt)
        ns * nt + rem_s + rem_t).foldl max 0

/-- Theorem H3-4 Divisor-Kneser coset cap `maxDfreeQR L d q r`. -/
def maxDfreeQR (L d q r : ℕ) : ℕ :=
  let h := L / q
  let cap_all := dCSharp (L - d) d
  if r = q then cap_all
  else
    let base0 :=
      if q = 2 then L / 4
      else if q % 2 = 1 then min r ((q - 1) / 2) * h
      else
        let v0 := min r (2 * (q / 4)) * h
        if q / 2 ≤ r then max v0 (L / 4 + min (r - q / 2) (q / 4) * h)
        else v0
    let base1 := if 2 ≤ q ∧ q ≤ d + 1 ∧ 2 ≤ h then min base0 (r * (h / 2)) else base0
    min cap_all base1

/-- Minimal number of `q`-cosets needed to hold a `{2..d+1}`-free set of size `w`. -/
def minRForQ (L d q w : ℕ) : ℕ :=
  if w = 0 then 0
  else
    match (List.range q).find? (fun k => decide (w ≤ maxDfreeQR L d q (k + 1))) with
    | some k => k + 1
    | none => q

/-- Maximum elements of a `d+3`-window hit by `c` cosets of `q Z_L`. -/
def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)

/-- Theorem H3-4 exact window intersection lower bound `kappaWin m d wa wb`. -/
def kappaWin (m d wa wb : ℕ) : ℕ :=
  if wa = 0 ∨ wb = 0 then 0
  else
    let L := m + d
    let divs := (List.range L).filterMap fun k =>
      let q := k + 1
      if L % q = 0 then some q else none
    divs.foldl (fun best q =>
      let h := L / q
      let ra := minRForQ L d q wa
      let rb := minRForQ L d q wb
      let c_min := min q (max ((wa + h - 1) / h) (max ((wb + h - 1) / h) (ra + rb - 1)))
      min best (c_min * h - missBound q c_min d)) (m - 3)

/-- Exact integer upper bound on `m_i + m_j` for `m_1 >= ... >= m_a >= 0`, `m_r <= cap`, `sum m <= S_tot`. -/
def maxPairSumFloor (i j cap S_tot : ℕ) : ℕ :=
  if i = j then
    if i = 0 then 2 * cap else 2 * min cap (S_tot / i)
  else
    let lo := min i j
    let hi := max i j
    let v1 := min (2 * cap) ((2 * S_tot) / hi)
    let x2 := min cap (S_tot / lo)
    let y2 := min x2 ((S_tot - lo * x2) / (hi - lo))
    max v1 (x2 + y2)

/-- Candidate zipper orderings of `rem_idxs` between endpoints `i1` and `i2` (1-indexed). -/
def bestPathMaxPairFloor (i1 i2 : ℕ) (rem : List ℕ) (cap S_tot : ℕ) : ℕ :=
  let hi_e := max i1 i2
  let lo_e := min i1 i2
  let zipA : List ℕ → Bool → List ℕ := fun l startLeft =>
    ((List.range l.length).foldl (fun (st : List ℕ × List ℕ × Bool) _ =>
      match st.1 with
      | [] => st
      | x :: xs =>
        if st.2.2 then (xs, x :: st.2.1, false)
        else
          match (x :: xs).reverse with
          | [] => st
          | y :: ys => (ys.reverse, y :: st.2.1, true)) (l, [], startLeft)).2.1.reverse
  let seqA := hi_e :: (zipA rem true ++ [lo_e])
  let seqB := hi_e :: (zipA rem false ++ [lo_e])
  let evalSeq : List ℕ → ℕ := fun s =>
    (s.zip s.tail).foldl (fun acc p => max acc (maxPairSumFloor p.1 p.2 cap S_tot)) 0
  min (evalSeq seqA) (evalSeq seqB)

/-- Exact-integer Dropped-Zipper-Hall verifier (`zhCheckOk a t y0 S_tot r_drop`). -/
def zhCheckOk (a t y0 S_tot r_drop : ℕ) : Bool :=
  let ap := a - r_drop
  if ¬ (2 ≤ t ∧ t ≤ a ∧ 2 * t > a ∧ r_drop + 2 ≤ t ∧ ap + 1 ≤ y0) then false
  else if a = t then true
  else
    let q := a - t
    let cap := y0 - t
    let Aprime := (List.range ap).map (fun j => r_drop + 1 + j)
    let i1s := (List.range (a - t + 1)).map (fun j => t + j)
    let i2s := (List.range (a - (t - 1) + 1)).map (fun j => (t - 1) + j)
    i1s.all fun i1 =>
      i2s.all fun i2 =>
        if i1 = i2 then true
        else
          let avail := Aprime.filter (fun x => decide (x ≠ i1 ∧ x ≠ i2))
          (List.range (ap - 1)).all fun k =>
            let rem := avail.drop (avail.length - k)
            let w := bestPathMaxPairFloor i1 i2 rem cap S_tot
            decide (w + 2 + min (2 * q) (k + 1) ≤ y0)

/- ### Engine Specifications `H1` and `H2` -/


def chordBound (m d W0 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then min (eCSharp m d) (2 * L + ((m - 3) * L - minFcapD1 L W0) / 2)
  else if d = 2 then min (eCSharp m d) (2 * L + ((m - 4) * L - minFcapD2 L W0) / 2)
  else eCSharp m d

def eC1C2EqualW (m d W1 W2 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    let base :=
      if L % 4 = 0 then (L * L) / 2
      else if L % 2 = 1 then ((L - 1) * (L - 1)) / 2
      else ((L - 2) * (L - 2)) / 2
    if L % 2 = 1 then
      let M := (L - 1) / 2
      let wmin := min W1 W2
      min base (2 * max (h41cPrimeCaseA L) (M * M - (M - wmin) * (M - wmin)))
    else base
  else eC1C2EqualGen m d

def eC1C2Base (m d1 d2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (2 * L2 * dCSharp m d1)
    (L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))
  if d1 = d2 then
    if d1 = 1 then
      let eq1 :=
        if L1 % 4 = 0 then (L1 * L1) / 2
        else if L1 % 2 = 1 then ((L1 - 1) * (L1 - 1)) / 2
        else ((L1 - 2) * (L1 - 2)) / 2
      min b0 eq1
    else min b0 (eC1C2EqualGen m d1)
  else
    let H := m - 1
    let z0 := if L1 % 2 = 0 then 2 else 1
    if 4 < H then
      let b1 := min b0 (2 * ((L2 * ((H * dCSharp m d1 + 2 * L1 - 3 * z0) / 2)) / H))
      let b2 :=
        if d1 = 1 ∧ d2 = 2 ∧ 3 ≤ H - 1 then
          min b1 (2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H))
        else b1
      if d1 = 1 ∧ d2 = 3 ∧ 4 ≤ H - 1 then
        let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
        min b2 (2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))
      else b2
    else b0

def e12EdgeBound (e12B : ℕ → ℕ → ℕ → ℕ) (m d1 d2 W1 W2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (e12B m d1 d2) (2 * L2 * W1)
  if d1 = d2 then min b0 (min (2 * L1 * W2) (eC1C2EqualW m d1 W1 W2)) else b0

def eC12_13 (m d W0 : ℕ) : ℕ :=
  if m = 12 ∧ d = 1 ∧ W0 = 3 then 71
  else if m = 12 ∧ d = 1 ∧ W0 = 4 then 64
  else if m = 12 ∧ d = 1 ∧ W0 = 5 then 54
  else if m = 12 ∧ d = 1 ∧ W0 = 6 then 46
  else if m = 12 ∧ d = 2 ∧ W0 = 4 then 53
  else if m = 12 ∧ d = 2 ∧ W0 = 5 then 46
  else if m = 13 ∧ d = 1 ∧ W0 = 3 then 83
  else if m = 13 ∧ d = 1 ∧ W0 = 4 then 74
  else if m = 13 ∧ d = 1 ∧ W0 = 5 then 63
  else if m = 13 ∧ d = 1 ∧ W0 = 6 then 58
  else if m = 13 ∧ d = 2 ∧ W0 = 4 then 63
  else if m = 13 ∧ d = 2 ∧ W0 = 5 then 51
  else if m = 13 ∧ d = 2 ∧ W0 = 6 then 48
  else chordBound m d W0

def e12_12_13 (m d1 d2 : ℕ) : ℕ :=
  if m = 12 ∧ d1 = 1 ∧ d2 = 2 then 72
  else if m = 12 ∧ d1 = 1 ∧ d2 = 3 then 78
  else if m = 12 ∧ d1 = 2 ∧ d2 = 2 then 66
  else if m = 12 ∧ d1 = 3 ∧ d2 = 3 then 42
  else if m = 13 ∧ d1 = 1 ∧ d2 = 3 then 76
  else if m = 13 ∧ d1 = 3 ∧ d2 = 3 then 42
  else eC1C2Base m d1 d2

def gapBound (L d k s1 : ℕ) : ℕ :=
  let n2 := (s1 + 1) / 2
  if L < (s1 - n2) + n2 * (d + 2) then 0 else
  let b1 := alphaIv (L - (s1 - n2) - (n2 - 1) * (d + 2) - k) d
  if k ≤ 2 * d + 2 ∧ 2 ≤ s1 then
    if d + 2 ≤ k then max b1 ((2 * (L - s1) - 2 * n2 * (k - d - 2)) / (d + 3))
    else max b1 ((2 * (L - s1) + 2 * (min s1 ((L - s1) / (d + 1))) * (d + 2 - k)) / (d + 3))
  else b1

def tradeT (m d k s : ℕ) : ℕ :=
  let L := m + d
  if s = 0 then dCSharp m d
  else if dCSharp m d < s ∨ L ≤ k then 0
  else
    let b0 := min (dCSharp m d) (gapBound L d k s)
    let b1 := if 2 * d + 3 ≤ k ∧ k < L then min b0 ((2 * (L + 2 * d + 3 - k)) / (d + 3) - s) else b0
    let b2 := if d + 2 ≤ k ∧ k ≤ 2 * d + 2 ∧ k < L then min b1 ((2 * L - (k - d) * s) / (d + 3)) else b1
    if d = 1 ∧ 3 ≤ k ∧ k < L ∧ 10 ≤ L then min b2 (L - k + 2 + L / (k - 1) - 2 * s) else b2

def zhWin (m d a : ℕ) : ℕ :=
  let L := m + d
  if m ≤ 2 * a + d + 3 ∧ a ≤ m - 1 then
    let lo := min (d + 2) (m - 1 - a)
    let hi := max (m - 2) (d + 1 + a)
    min L (hi - lo + 1)
  else min L a

def maxCFreeEG (a b m : ℕ) : ℕ :=
  let lo := min a b
  let hi := max a b
  if lo ≤ m - 1 then a * b
  else if lo ≤ 2 * m - 2 then (m - 1) * hi + lo - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))

def symStep (dmax : ℕ) (f : List ℕ) : List ℕ :=
  (List.range (dmax + 1)).map fun s1 =>
    if s1 = 0 then dmax
    else
      let hi := f.getD s1 0
      ((List.range hi).map (fun j => j + 1)).foldl
        (fun acc s2 => if s1 ≤ f.getD s2 0 then s2 else acc) 0

def getF (m d k : ℕ) (y0_del : Bool) : List ℕ :=
  let L := m + d
  let dmax := dCSharp m d
  let f0 : List ℕ :=
    (List.range (dmax + 1)).map fun s1 =>
      if s1 = 0 then dmax
      else
        let v0 := if k < 3 then dmax else tradeT m d k s1
        if y0_del then
          if d = 1 then min v0 ((4 * L) / 5 - s1)
          else if d = 2 then min v0 ((2 * L) / 3 - s1)
          else v0
        else v0
  symStep dmax (symStep dmax f0)

def getZhF (m d a : ℕ) : List ℕ :=
  getF m d (zhWin m d a) false

def m0OfF (f : List ℕ) (W : ℕ) : ℕ :=
  let Whi := min W (f.length - 1)
  ((List.range (Whi + 1)).find? (fun M0 =>
    (List.range (Whi - M0)).all (fun j => decide (f.getD (M0 + 1 + j) 0 ≤ M0)))).elim Whi id

def excOfF (f : List ℕ) (W deg_pen : ℕ) : ℕ × ℕ :=
  let M0 := m0OfF f W
  let Whi := min W (f.length - 1)
  let best :=
    (List.range (Whi - M0)).foldl (fun acc j =>
      let w := M0 + 1 + j
      let fw := f.getD w 0
      let val := (w - M0) - deg_pen * (M0 - fw)
      max acc val) 0
  (M0, best)

def coupledSideExcessR2 (M_cur M_new W1 W2 m1 m2 : ℕ) (f1 f2 : List ℕ) : ℕ :=
  if M_cur ≤ M_new then 0
  else
    let hi1 := min W1 (f1.length - 1)
    let hi2 := min W2 (f2.length - 1)
    (List.range (hi1 - m1)).foldl (fun acc1 j1 =>
      let s1 := m1 + 1 + j1
      let v21 := f1.getD s1 0
      (List.range (hi2 - m2)).foldl (fun acc2 j2 =>
        let s2 := m2 + 1 + j2
        let v12 := f2.getD s2 0
        let e1 := min M_cur (s1 + v12) - M_new
        let e2 := min M_cur (v21 + s2) - M_new
        max acc2 (e1 + e2)) acc1) (M_cur - M_new)

def zhFastPureT1 (a t y0 : ℕ) : Bool :=
  if ¬ (2 ≤ t ∧ t ≤ a ∧ a < 2 * t ∧ a + 1 ≤ y0 ∧ 6 ≤ a) then false
  else if a = t then true
  else
    let q := a - t
    if t ≤ 2 + 2 * q ∨ y0 < 2 + 2 * q then false
    else
      let rem := y0 - 2 - 2 * q
      let denom_a := if q = 1 then t - 2 else t - 1
      decide ((q - 1) * y0 + t ≤ denom_a * (t - 2 - 2 * q)) &&
      decide (2 * q * y0 ≤ (a / 2) * rem) &&
      decide (q * y0 ≤ ((t - 2) / 2) * rem)

def zhAllA (m t aR : ℕ) : Bool :=
  (List.range (m - t)).all fun j =>
    let a := t + j
    if a + 1 ≤ aR then zhFastPureT1 a t (a + 1) && zhFastPureT1 a t aR else true

def zhYInterval (a t aR : ℕ) : ℕ × ℕ :=
  if ¬ (2 ≤ t ∧ t ≤ a ∧ a < 2 * t ∧ 6 ≤ a) then (1, 0)
  else if a = t then (a + 1, aR)
  else
    let q := a - t
    if t ≤ 2 + 2 * q then (1, 0)
    else if a / 2 ≤ 2 * q ∨ (t - 2) / 2 ≤ q then (1, 0)
    else
      let c1 := a / 2 - 2 * q
      let c2 := (t - 2) / 2 - q
      let y1 := ((a / 2) * (2 + 2 * q) + c1 - 1) / c1
      let y2 := (((t - 2) / 2) * (2 + 2 * q) + c2 - 1) / c2
      let y_lo := max (a + 1) (max y1 y2)
      let denom_a := if q = 1 then t - 2 else t - 1
      let rhs_a := denom_a * (t - 2 - 2 * q)
      if rhs_a < t then (1, 0)
      else
        let y_hi := if q = 1 then aR else min aR ((rhs_a - t) / (q - 1))
        (y_lo, y_hi)

def insertSortedNat (x : ℕ) (l : List ℕ) : List ℕ :=
  (l.foldr (fun h (acc : List ℕ × List ℕ) =>
    if x < h then (x :: h :: acc.2, h :: acc.2)
    else if x = h then (h :: acc.2, h :: acc.2)
    else (h :: acc.1, h :: acc.2)) ([x], [])).1

def sortDedupNat (xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc x => insertSortedNat x acc) []

def checkLinearIv (a ylo yhi ea eb wA wya wyb lam C P_acc R_c1 mbYz extra_peel bad_tot n_max : ℕ) : Bool :=
  if yhi < ylo then true
  else
    [ylo, yhi].all fun y0 =>
      let n := a + y0
      let val_H := 1000 * (ea * y0 + eb) + lam * (wA + wya * y0 + wyb)
      decide (val_H + P_acc * n + R_c1 < C * (n - 2)) &&
      if n < n_max then
        decide (val_H + mbYz + extra_peel + lam * bad_tot + P_acc * (n + 1) + R_c1 < C * (n - 1)) &&
        decide (val_H + mbYz * (n_max - n) + extra_peel + lam * bad_tot + P_acc * n_max + R_c1 < C * (n_max - 2))
      else true

def checkCase1R1 (m d lam C W P_acc R_c1 delta1 : ℕ) : Bool :=
  if m ≤ delta1 then true
  else
    let aR := 3 * m - 1 - d
    let n_max := (m - 1) + aR
    let t_auto := max delta1 ((m + 2) / 2)
    let ts := (List.range (m - t_auto)).map (fun j => t_auto + j)
    let pK := excOfF (getF m d (delta1 - 1) false) W (delta1 - 1)
    let pKY := excOfF (getF m d (delta1 - 2) false) W (delta1 - 1)
    let M0_K := pK.1; let ex_K := pK.2
    let M0_KY := pKY.1; let ex_KY := pKY.2
    let cA0 := if delta1 < t_auto then min W M0_K else W
    let cY0 := if delta1 < t_auto then min W M0_KY else W
    let wsScan := ts.foldl (fun (st : ℕ × ℕ × ℕ × List (ℕ × ℕ)) t =>
      let cA := min st.1 (m0OfF (getF m d (t - 1) false) W)
      let cYm := min st.2.1 (m0OfF (getF m d (t - 2) false) W)
      let cYz0 := min st.2.2.1 cYm
      let cYz := if zhAllA m t aR then min cYz0 (m0OfF (getZhF m d t) W) else cYz0
      (cA, cYm, cYz, st.2.2.2 ++ [(cA, cYz)])) (cA0, cY0, cY0, [])
    let wsPairs := wsScan.2.2.2
    let deg0 := t_auto - 1
    let noCoreOk : Bool :=
      if delta1 < t_auto then
        let wslope := max M0_K M0_KY
        let wconst := ex_K + ex_KY
        let p1_hi := min (2 * deg0) n_max
        let p1 := if 2 * delta1 ≤ p1_hi then
          ([2 * delta1, p1_hi].all fun n =>
            decide (1000 * ((n * n) / 4) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
          ([2 * delta1, p1_hi].all fun n =>
            decide (1000 * ((n * n) / 4) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
          else true
        let n_lo2 := max (2 * delta1) (2 * deg0)
        let p2 := if n_lo2 ≤ n_max then
          ([n_lo2, n_max].all fun n =>
            decide (1000 * (deg0 * (n - deg0)) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
          ([n_lo2, n_max].all fun n =>
            decide (1000 * (deg0 * (n - deg0)) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
          else true
        p1 && p2
      else true
    if !noCoreOk then false
    else
      let K_lay := ts.length - 1
      (List.range ts.length).all fun r =>
        let tr := ts.getD r 0
        if n_max < 2 * tr then true
        else
          let pA := excOfF (getF m d (tr - 1) false) W (tr - 1)
          let pY := excOfF (getF m d (tr - 2) false) W (tr - 1)
          let deg_top := if r = K_lay then m - 1 else ts.getD (r + 1) 0 - 1
          let bA0 := if delta1 < t_auto then 1000 * deg0 + lam * M0_K else 0
          let bY0 := if delta1 < t_auto then 1000 * deg0 + lam * M0_KY else 0
          let mbA := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1)) bA0
          let mbYz := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2)) bY0
          let badA := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).1 else if delta1 < t_auto then W - M0_K else 0
          let badYz := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0_KY else 0
          let bad_tot := badA + badYz
          let extra_peel := 2 * (m - 1 - tr) * (mbA - mbYz)
          (List.range (m - tr)).all fun ja =>
            let a := tr + ja
            let wA := min (W * a) (pA.1 * a + pA.2)
            let zy := zhYInterval a tr aR
            let zy_lo := zy.1; let zy_hi := zy.2
            let fz := if zy_lo ≤ zy_hi then getZhF m d a else []
            let rawCuts := [tr, aR, aR + 1]
              ++ (if tr < deg_top + 1 ∧ deg_top + 1 ≤ aR then [deg_top + 1] else [])
              ++ (if tr < zy_lo ∧ zy_lo ≤ aR then [zy_lo] else [])
              ++ (if tr < zy_hi + 1 ∧ zy_hi + 1 ≤ aR then [zy_hi + 1] else [])
            let cuts := sortDedupNat rawCuts
            (List.range (cuts.length - 1)).all fun ci =>
              let ylo := cuts.getD ci 0
              let yhi := cuts.getD (ci + 1) 0 - 1
              if yhi < ylo then true
              else
                let ea := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top else a
                let eb := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top * (a - deg_top) else 0
                let cands : List (ℕ × ℕ) :=
                  [(W, 0), pY] ++
                  if zy_lo ≤ zy_hi ∧ zy_lo ≤ ylo ∧ yhi ≤ zy_hi then [excOfF fz W (ylo - 1)] else []
                cands.any fun p =>
                  checkLinearIv a ylo yhi ea eb wA p.1 p.2 lam C P_acc R_c1 mbYz extra_peel bad_tot n_max

def checkC1ModeR1 (m d lam C W P_acc delta : ℕ) (mode : Option ℕ) : Bool :=
  let ps : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    mode.elim (some (C, W, P_acc, 0, delta)) fun M0_c1 =>
      let f1 := getF m d (delta - 1) false
      if M0_c1 = m0OfF f1 W ∧ M0_c1 < W ∧ 0 < delta then
        let dp_c1 := (lam * (W - M0_c1) + delta - 1) / delta
        let dc_c1 := (2 * dp_c1 + (2 * delta - 3)) / (2 * delta - 2)
        let C_c1 := C - dc_c1
        let P_c1 := P_acc + dp_c1
        if dc_c1 < C ∧ lam * M0_c1 + P_c1 + 2000 < C_c1 then
          some (C_c1, M0_c1, P_c1, 2 * lam * (W - M0_c1), (C_c1 - lam * M0_c1 - P_c1) / 1000 + 1)
        else none
      else none
  ps.elim false fun p => checkCase1R1 m d lam p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

def verifyR1Steps (m d lam : ℕ)
    (C W P_acc : ℕ) (steps : List (Option ℕ × ℕ)) (term : Option (Option ℕ)) : Bool :=
  (steps.foldr (fun (st : Option ℕ × ℕ) (ih : ℕ → ℕ → ℕ → Bool) => fun C W P_acc =>
    let c1m := st.1
    let M_next := st.2
    if C ≤ lam * W + P_acc + 2000 then false
    else
      let delta := (C - lam * W - P_acc) / 1000 + 1
      if delta < 3 then false
      else if !checkC1ModeR1 m d lam C W P_acc delta c1m then false
      else
        let M0 := m0OfF (getF m d (delta - 2) true) W
        if M0 ≤ M_next ∧ M_next < W then
          let dp := (lam * (W - M_next) + delta - 1) / delta
          let dc := (2 * dp + (2 * m - 3)) / (2 * m - 2)
          if lam * M_next + dp < lam * W ∧ dc < C then
            ih (C - dc) M_next (P_acc + dp)
          else false
        else false)
    (fun C W P_acc =>
      if C ≤ lam * W + P_acc + 2000 then false
      else
        let delta := (C - lam * W - P_acc) / 1000 + 1
        term.elim (decide (m ≤ delta))
          (fun c1m => decide ((m + 3) / 2 ≤ delta) && checkC1ModeR1 m d lam C W P_acc delta c1m)))
    C W P_acc

def verifyR1Box (m d eC W0 : ℕ)
    (wit : Option (ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := 3 * m - 1 - d
  let yR := 3 * m - 2 - d
  let nR := aR + yR
  let E_EG := maxCFreeEG aR yR m
  wit.elim (decide (eC + E_EG + nR * W0 < target)) fun w =>
    let lam := w.1; let steps := w.2.1; let term := w.2.2
    if lam < 1000 ∨ target ≤ eC then false
    else
      let rhs := lam * (target - eC) - (lam - 1000) * E_EG
      let c1 := if 1 < rhs then (rhs - 1) / nR else 0
      let c2 := if 2 * lam * W0 + 1 < rhs then (rhs - 2 * lam * W0 - 1) / (nR - 2) else 0
      let C := max c1 c2
      0 < C && verifyR1Steps m d lam C W0 0 steps term

/- ### Kneser Window Cap (`r = 2, 3`) -/

def mkIntervals (W : ℕ) (pts : List ℕ) : List (ℕ × ℕ) :=
  let st := pts.foldl (fun (acc : ℕ × List (ℕ × ℕ)) p =>
    if acc.1 ≤ p ∧ p ≤ W then (p + 1, acc.2 ++ [(acc.1, p)]) else acc) (1, [(0, 0)])
  if st.1 ≤ W then st.2 ++ [(st.1, W)] else st.2

def kneserIntervals (m d W : ℕ) : List (ℕ × ℕ) :=
  if W = 0 then [(0, 0)]
  else if W ≤ 8 then (0, 0) :: (List.range W).map (fun j => (j + 1, j + 1))
  else
    let L := m + d
    let jumps := (List.range (W - 1)).filterMap fun j =>
      let w := j + 2
      if kappaWin m d (w - 1) (w - 1) + 3 ≤ kappaWin m d w w then some (w - 1) else none
    let base1 := [L / 4, L / 3, (2 * L) / 5, (3 * L) / 7, W - 4, W - 2, W - 1, W] ++ jumps
    let pts1 := sortDedupNat (base1.filter fun x => decide (1 ≤ x ∧ x ≤ W))
    let pts :=
      if pts1.length ≤ 7 then pts1
      else
        let base2 := [L / 4, L / 3, (2 * L) / 5, W - 3, W - 1, W] ++ jumps.take 3
        let must := (sortDedupNat (base2.filter fun x => decide (1 ≤ x ∧ x ≤ W))).take 7
        sortDedupNat (must ++ [W])
    mkIntervals W pts

def kneserWinCapR2 (m d1 d2 W0 W1 : ℕ) : ℕ × ℕ :=
  let B := m - 3
  let ivs0 := kneserIntervals m d1 W0
  let ivs1 := kneserIntervals m d2 W1
  let scan := ivs0.foldl (fun (st : ℕ × List (ℕ × ℕ × ℕ × ℕ)) p0 =>
    let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st2 : ℕ × List (ℕ × ℕ × ℕ × ℕ)) p1 =>
      let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
      if 1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1 then
        (st2.1, (p0.1, p0.2, p1.1, p1.2) :: st2.2)
      else
        (max st2.1 (p0.2 + p1.2), st2.2)) st) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.2.1 + c.2.2.2)
  let cliques : List (List (ℕ × ℕ × ℕ × ℕ)) :=
    high.foldl (fun cls c =>
      (cls.foldr (fun cl (acc : List (List (ℕ × ℕ × ℕ × ℕ)) × List (List (ℕ × ℕ × ℕ × ℕ))) =>
        if cl.all (fun c2 => decide (B < kappaWin m d1 c.1 c2.1 + kappaWin m d2 c.2.2.1 c2.2.2.1)) then
          ((c :: cl) :: acc.2, cl :: acc.2)
        else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1) []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.2.1 + c.2.2.2 - W_cap)) 0) 0
  (min (W0 + W1) W_cap, 2 * ex_side)

def kneserWinCapR3 (m d1 d2 d3 W0 W1 W2 : ℕ) : ℕ × ℕ :=
  let B := m - 3
  let ivs0 := kneserIntervals m d1 W0
  let ivs1 := kneserIntervals m d2 W1
  let ivs2 := kneserIntervals m d3 W2
  let scan := ivs0.foldl (fun (st0 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p0 =>
    let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st1 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p1 =>
      let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
      let f01 := decide (1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1)
      ivs2.foldl (fun (st2 : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) p2 =>
        let k2 := if 1 ≤ p2.1 then kappaWin m d3 p2.1 p2.1 else 0
        if f01 || decide (1 ≤ p0.1 ∧ 1 ≤ p2.1 ∧ B < k0 + k2) ||
            decide (1 ≤ p1.1 ∧ 1 ≤ p2.1 ∧ B < k1 + k2) then
          (st2.1, (p0, p1, p2) :: st2.2)
        else
          (max st2.1 (p0.2 + p1.2 + p2.2), st2.2)) st1) st0) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.1.2 + c.2.1.2 + c.2.2.2)
  let conf (c c2 : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) : Bool :=
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧
      B < kappaWin m d1 c.1.1 c2.1.1 + kappaWin m d2 c.2.1.1 c2.2.1.1) ||
    decide (1 ≤ c.1.1 ∧ 1 ≤ c2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < kappaWin m d1 c.1.1 c2.1.1 + kappaWin m d3 c.2.2.1 c2.2.2.1) ||
    decide (1 ≤ c.2.1.1 ∧ 1 ≤ c2.2.1.1 ∧ 1 ≤ c.2.2.1 ∧ 1 ≤ c2.2.2.1 ∧
      B < kappaWin m d2 c.2.1.1 c2.2.1.1 + kappaWin m d3 c.2.2.1 c2.2.2.1)
  let cliques : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) :=
    high.foldl (fun cls c =>
      (cls.foldr (fun cl (acc : List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) × List (List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)))) =>
        if cl.all (fun c2 => conf c c2) then
          ((c :: cl) :: acc.2, cl :: acc.2)
        else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1) []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.1.2 + c.2.1.2 + c.2.2.2 - W_cap)) 0) 0
  (min (W0 + W1 + W2) W_cap, 2 * ex_side)

/- ### `r = 2` Endpoint Case-I & Trace Verifier -/

def checkCase1R2 (m d1 d2 lam C W W1 W2 P_acc R_c1 delta1 : ℕ) : Bool :=
  let aR := 2 * m - 1 - d1 - d2
  let bR := 2 * m - 2 - d1 - d2
  if m ≤ delta1 ∨ bR < delta1 then true
  else
    let n_max := min (aR + bR) ((m - 1) + aR)
    let a_cap := min (m - 1) aR
    let t_auto := max delta1 ((a_cap + 3) / 2)
    let ts := (List.range (a_cap + 1 - t_auto)).map (fun j => t_auto + j)
    let pA1 := excOfF (getF m d1 (delta1 - 1) false) W1 (delta1 - 1)
    let pA2 := excOfF (getF m d2 (delta1 - 1) false) W2 (delta1 - 1)
    let M0A_K := min W (pA1.1 + pA2.1); let exA_K := pA1.2 + pA2.2
    let pY1 := excOfF (getF m d1 (delta1 - 2) false) W1 (delta1 - 1)
    let pY2 := excOfF (getF m d2 (delta1 - 2) false) W2 (delta1 - 1)
    let M0Y_K := min W (pY1.1 + pY2.1); let exY_K := pY1.2 + pY2.2
    let cA0 := if delta1 < t_auto then M0A_K else W
    let cY0 := if delta1 < t_auto then M0Y_K else W
    let wsScan := ts.foldl (fun (st : ℕ × ℕ × List (ℕ × ℕ)) t =>
      let cA := min st.1 (m0OfF (getF m d1 (t - 1) false) W1 + m0OfF (getF m d2 (t - 1) false) W2)
      let cY := min st.2.1 (m0OfF (getF m d1 (t - 2) false) W1 + m0OfF (getF m d2 (t - 2) false) W2)
      (cA, cY, st.2.2 ++ [(cA, cY)])) (cA0, cY0, [])
    let wsPairs := wsScan.2.2
    let deg0 := t_auto - 1
    let noCoreOk : Bool :=
      if delta1 < t_auto then
        let wslope := max M0A_K M0Y_K
        let wconst := exA_K + exY_K
        let p1_hi := min (2 * deg0) n_max
        let p1 := if 2 * delta1 ≤ p1_hi then
          ([2 * delta1, p1_hi].all fun n =>
            decide (1000 * ((n * n) / 4) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
          ([2 * delta1, p1_hi].all fun n =>
            decide (1000 * ((n * n) / 4) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
          else true
        let n_lo2 := max (2 * delta1) (2 * deg0)
        let p2 := if n_lo2 ≤ n_max then
          ([n_lo2, n_max].all fun n =>
            decide (1000 * (deg0 * (n - deg0)) + lam * (W * n) + P_acc * n + R_c1 < C * (n - 2))) ||
          ([n_lo2, n_max].all fun n =>
            decide (1000 * (deg0 * (n - deg0)) + lam * (wslope * n + wconst) + P_acc * n + R_c1 < C * (n - 2)))
          else true
        p1 && p2
      else true
    if !noCoreOk then false
    else
      let K_lay := ts.length - 1
      (List.range ts.length).all fun r =>
        let tr := ts.getD r 0
        if n_max < 2 * tr then true
        else
          let qA1 := excOfF (getF m d1 (tr - 1) false) W1 (tr - 1)
          let qA2 := excOfF (getF m d2 (tr - 1) false) W2 (tr - 1)
          let M0A_tr := qA1.1 + qA2.1; let exA_tr := qA1.2 + qA2.2
          let qY1 := excOfF (getF m d1 (tr - 2) false) W1 (tr - 1)
          let qY2 := excOfF (getF m d2 (tr - 2) false) W2 (tr - 1)
          let M0Y_tr := qY1.1 + qY2.1; let exY_tr := qY1.2 + qY2.2
          let deg_top := if r = K_lay then a_cap else ts.getD (r + 1) 0 - 1
          let bA0 := if delta1 < t_auto then 1000 * deg0 + lam * M0A_K else 0
          let bY0 := if delta1 < t_auto then 1000 * deg0 + lam * M0Y_K else 0
          let mbA := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).1)) bA0
          let mbY := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * (wsPairs.getD j (W, W)).2)) bY0
          let badA := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).1 else if delta1 < t_auto then W - M0A_K else 0
          let badY := if 0 < r then W - (wsPairs.getD (r - 1) (W, W)).2 else if delta1 < t_auto then W - M0Y_K else 0
          let bad_tot := 2 * (badA + badY)
          let extra_peel := (a_cap - tr) * (mbA - mbY)
          (List.range (a_cap + 1 - tr)).all fun ja =>
            let a := tr + ja
            let wA := min (W * a) (M0A_tr * a + exA_tr)
            let y_hi_a := min aR (n_max - a)
            if y_hi_a < tr then true
            else
              let rawCuts := [tr, y_hi_a, y_hi_a + 1]
                ++ (if tr < deg_top + 1 ∧ deg_top + 1 ≤ y_hi_a then [deg_top + 1] else [])
              let cuts := sortDedupNat rawCuts
              (List.range (cuts.length - 1)).all fun ci =>
                let ylo := cuts.getD ci 0
                let yhi := cuts.getD (ci + 1) 0 - 1
                if yhi < ylo then true
                else
                  let ea := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top else a
                  let eb := if deg_top < a ∧ deg_top + 1 ≤ ylo then deg_top * (a - deg_top) else 0
                  [(W, 0), (M0Y_tr, exY_tr)].any fun p =>
                    checkLinearIv a ylo yhi ea eb wA p.1 p.2 lam C P_acc R_c1 mbY extra_peel bad_tot n_max

def checkC1ModeR2 (m d1 d2 lam C M_cur W1 W2 P_acc delta : ℕ) (mode : Option ℕ) : Bool :=
  let ps : Option (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    mode.elim (some (C, M_cur, P_acc, 0, delta)) fun M_new =>
      let f1 := getF m d1 (delta - 1) false
      let f2 := getF m d2 (delta - 1) false
      let m1 := m0OfF f1 W1; let m2 := m0OfF f2 W2
      if M_new = min M_cur (m1 + m2) ∧ M_new < M_cur ∧ 0 < delta then
        let ex := coupledSideExcessR2 M_cur M_new W1 W2 m1 m2 f1 f2
        let dp := (lam * ex + delta - 1) / delta
        let dc := (2 * dp + (2 * delta - 3)) / (2 * delta - 2)
        let C1 := C - dc; let P1 := P_acc + dp
        if dc < C ∧ lam * M_new + P1 + 2000 < C1 then
          some (C1, M_new, P1, 2 * lam * ex, (C1 - lam * M_new - P1) / 1000 + 1)
        else none
      else none
  ps.elim false fun p => checkCase1R2 m d1 d2 lam p.1 p.2.1 W1 W2 p.2.2.1 p.2.2.2.1 p.2.2.2.2

def verifyR2Steps (m d1 d2 lam W1 W2 : ℕ)
    (C M_cur P_acc : ℕ) (steps : List (Option ℕ × ℕ)) (term : Option (Option ℕ)) : Bool :=
  (steps.foldr (fun (st : Option ℕ × ℕ) (ih : ℕ → ℕ → ℕ → Bool) => fun C M_cur P_acc =>
    let c1m := st.1
    let M_new := st.2
    if C ≤ lam * M_cur + P_acc + 2000 then false
    else
      let delta := (C - lam * M_cur - P_acc) / 1000 + 1
      if delta < 3 then false
      else if !checkC1ModeR2 m d1 d2 lam C M_cur W1 W2 P_acc delta c1m then false
      else
        let f1 := getF m d1 (delta - 2) true
        let f2 := getF m d2 (delta - 2) true
        let m1 := m0OfF f1 W1; let m2 := m0OfF f2 W2
        if M_new = min M_cur (m1 + m2) ∧ M_new < M_cur then
          let ex := coupledSideExcessR2 M_cur M_new W1 W2 m1 m2 f1 f2
          let dp := (lam * ex + delta - 1) / delta
          let dc := (2 * dp + (2 * m - 3)) / (2 * m - 2)
          if lam * M_new + dp < lam * M_cur ∧ dc < C then
            ih (C - dc) M_new (P_acc + dp)
          else false
        else false)
    (fun C M_cur P_acc =>
      if C ≤ lam * M_cur + P_acc + 2000 then false
      else
        let delta := (C - lam * M_cur - P_acc) / 1000 + 1
        term.elim (decide (m ≤ delta))
          (fun c1m => decide ((m + 3) / 2 ≤ delta) && checkC1ModeR2 m d1 d2 lam C M_cur W1 W2 P_acc delta c1m)))
    C M_cur P_acc

def verifyR2Box (m d1 d2 eFixed W1 W2 : ℕ)
    (wit : Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := 2 * m - 1 - d1 - d2
  let yR := 2 * m - 2 - d1 - d2
  let nR := aR + yR
  let E_EG := maxCFreeEG aR yR m
  let kn := kneserWinCapR2 m d1 d2 W1 W2
  wit.elim
    (decide (eFixed + E_EG + nR * (W1 + W2) < target) ||
     decide (eFixed + kn.2 + E_EG + nR * kn.1 < target))
    fun w =>
      let useKn := w.1; let lam := w.2.1; let steps := w.2.2.1; let term := w.2.2.2
      let Wcap := if useKn then kn.1 else W1 + W2
      let eF := if useKn then eFixed + kn.2 else eFixed
      if lam < 1000 ∨ target ≤ eF ∨ nR ≤ 2 then false
      else
        let rhs := lam * (target - eF) - (lam - 1000) * E_EG
        let c1 := if 1 < rhs then (rhs - 1) / nR else 0
        let c2 := if 2 * lam * Wcap + 1 < rhs then (rhs - 2 * lam * Wcap - 1) / (nR - 2) else 0
        let C := max c1 c2
        0 < C && verifyR2Steps m d1 d2 lam W1 W2 C Wcap 0 steps term

/- ### `r = 3` Top-1 2-Connected Core Endpoint Verifier -/

def epsAllpairsTop1 (delta u_min a_max y_max : ℕ) : ℕ :=
  ([0, 1].flatMap fun eA =>
    [0, 1].flatMap fun eY =>
      let e := eA + eY
      if e = 0 then []
      else
        let y_lo := max 1 (delta - eY); let y_hi := y_max - eY
        let a_lo := max 1 (delta - eA); let a_hi := a_max - eA
        if y_hi < y_lo ∨ a_hi < a_lo then []
        else
          [a_lo, a_hi].flatMap fun a =>
            [y_lo, y_hi].map fun y =>
              let n1 := a + y
              if n1 ≤ 1 then 0
              else
                let lhs := 1000 * (eA * y + eY * a + eA * eY)
                let base := e * u_min
                if base < lhs then (lhs - base + (n1 - 2)) / (n1 - 1) else 0).foldl max 0

def checkTcoresR3 (m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto : ℕ) : Bool :=
  let n_max := aR + yR
  let checkNoPeel (n_lo n_hi deg_lim : ℕ) : Bool :=
    if n_hi < n_lo then true
    else
      let p1_hi := min (2 * deg_lim) n_hi
      let ok1 := if n_lo ≤ p1_hi then
        [n_lo, p1_hi].all fun n =>
          decide (1000 * min (aR * yR) ((n * n) / 4) + lam * W * n < C * (n - 1))
        else true
      let p2_lo := max n_lo (2 * deg_lim)
      let ok2 := if p2_lo ≤ n_hi then
        ([p2_lo, n_hi].all fun n => decide (1000 * (deg_lim * (n - deg_lim)) + lam * W * n < C * (n - 1))) ||
        ([p2_lo, n_hi].all fun n => decide (1000 * (aR * yR) + lam * W * n < C * (n - 1)))
        else true
      ok1 && ok2
  if yR < t_auto then checkNoPeel (2 * delta) n_max yR
  else
    let ts := (List.range (yR + 1 - t_auto)).map (fun j => t_auto + j)
    let wsScan := ts.foldl (fun (st : ℕ × List ℕ) t =>
      let w1 := m0OfF (getF m d1 (t - 1) false) W1
      let w2 := m0OfF (getF m d2 (t - 1) false) W2
      let w3 := m0OfF (getF m d3 (t - 1) false) W3
      let cw := min st.1 (w1 + w2 + w3)
      (cw, st.2 ++ [cw])) (W, [])
    let ws := wsScan.2
    let deg0 := t_auto - 1
    if !checkNoPeel (2 * delta) n_max deg0 then false
    else
      let K_lay := ts.length - 1
      (List.range ts.length).all fun r =>
        let tr := ts.getD r 0
        let s_lo := 2 * tr
        if n_max < s_lo then true
        else
          let deg_top := if r = K_lay then yR else ts.getD (r + 1) 0 - 1
          let mb := (List.range r).foldl (fun acc j =>
            max acc (1000 * (ts.getD (j + 1) 0 - 1) + lam * ws.getD j W)) (1000 * deg0 + lam * W)
          let bad_below := (List.range r).foldl (fun acc j =>
            let prev := if j = 0 then W else ws.getD (j - 1) W
            acc + 6 * (prev - ws.getD j W)) 0
          let e1 := excOfF (getF m d1 (tr - 1) false) W1 (tr - 1)
          let e2 := excOfF (getF m d2 (tr - 1) false) W2 (tr - 1)
          let e3 := excOfF (getF m d3 (tr - 1) false) W3 (tr - 1)
          let tot_M0 := e1.1 + e2.1 + e3.1
          let tot_ex := 2 * (e1.2 + e2.2 + e3.2)
          let n_cap := if 0 < deg_top then deg_top + (aR * yR) / deg_top else n_max + 1
          let rawCuts := [s_lo, n_max, n_max + 1]
            ++ (if s_lo < 2 * deg_top ∧ 2 * deg_top ≤ n_max then [2 * deg_top] else [])
            ++ (if s_lo < n_cap ∧ n_cap ≤ n_max then [n_cap] else [])
          let cuts := sortDedupNat rawCuts
          (List.range (cuts.length - 1)).all fun ci =>
            let nlo := cuts.getD ci 0
            let nhi := cuts.getD (ci + 1) 0 - 1
            if nhi < nlo then true
            else
              let ePiece (n : ℕ) : ℕ :=
                if nhi ≤ 2 * deg_top then (n * n) / 4
                else if n_cap ≤ nlo then aR * yR
                else deg_top * (n - deg_top)
              let pieceOk (w_sl w_co : ℕ) : Bool :=
                [nlo, nhi].all fun n =>
                  let vh := 1000 * ePiece n + lam * (w_sl * n + w_co)
                  decide (vh < C * (n - 1)) &&
                  if n < n_max then
                    decide (vh + mb + lam * bad_below < C * n) &&
                    decide (vh + mb * (n_max - n) + lam * bad_below < C * (n_max - 1))
                  else true
              pieceOk W 0 || pieceOk tot_M0 tot_ex

def runR3Aux (m d1 d2 d3 aR yR lam fuel C W W1 W2 W3 : ℕ) : Bool :=
  (fuel.repeat (fun (ih : ℕ → ℕ → ℕ → ℕ → ℕ → Bool) => fun C W W1 W2 W3 =>
    if C ≤ lam * W + 1000 then false
    else
      let u_min := C - lam * W
      let delta := u_min / 1000 + 1
      if yR < delta then true
      else
        let t_auto := max delta ((aR + 2) / 2)
        if checkTcoresR3 m d1 d2 d3 aR yR lam C W W1 W2 W3 delta t_auto then true
        else if delta < 2 then false
        else
          let wn1 := m0OfF (getF m d1 (delta - 1) false) W1
          let wn2 := m0OfF (getF m d2 (delta - 1) false) W2
          let wn3 := m0OfF (getF m d3 (delta - 1) false) W3
          let drop1 := W1 - wn1; let drop2 := W2 - wn2; let drop3 := W3 - wn3
          let bestDrop := max drop1 (max drop2 drop3)
          if bestDrop = 0 then false
          else
            let tup :=
              if bestDrop = drop1 then (wn1, W2, W3)
              else if bestDrop = drop2 then (W1, wn2, W3)
              else (W1, W2, wn3)
            let W1' := tup.1; let W2' := tup.2.1; let W3' := tup.2.2
            let W' := min W (W1' + W2' + W3')
            let e1 := epsAllpairsTop1 delta u_min aR yR
            if C ≤ e1 then false
            else ih (C - e1) W' W1' W2' W3')
    (fun _ _ _ _ _ => false)) C W W1 W2 W3

def verifyR3Box (m d1 d2 d3 eFixed W1 W2 W3 : ℕ) (wit : Option (Bool × ℕ)) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := m - 1 - d1 - d2 - d3
  let yR := m - 2 - d1 - d2 - d3
  let nR := aR + yR
  let E_R := aR * yR
  let kn := kneserWinCapR3 m d1 d2 d3 W1 W2 W3
  wit.elim
    (decide (eFixed + E_R + nR * (W1 + W2 + W3) < target) ||
     decide (eFixed + kn.2 + E_R + nR * kn.1 < target))
    fun w =>
      let useKn := w.1; let lam := w.2
      let Wcap := if useKn then kn.1 else W1 + W2 + W3
      let eF := if useKn then eFixed + kn.2 else eFixed
      if lam < 1000 ∨ target ≤ eF ∨ aR = 0 ∨ yR = 0 then false
      else
        let rhs := lam * (target - eF) - (lam - 1000) * E_R
        let c1 := if 1 < rhs then (rhs - 1) / nR else 0
        let c2 := if lam * Wcap + 1 < rhs then (rhs - lam * Wcap - 1) / (nR - 1) else 0
        let C := max c1 c2
        0 < C && runR3Aux m d1 d2 d3 aR yR lam 20 C Wcap W1 W2 W3

/- ### Abstract Residual Specifications (`R1Data`, `R2Data`, `R3Data`) -/



set_option maxRecDepth 2000 in
def r2IsFineTbl : List (ℕ × ℕ × ℕ) :=
  [(12,1,1),
   (12,1,2),
   (12,1,3),
   (12,1,4),
   (12,2,2),
   (12,2,3),
   (13,1,1),
   (13,1,2),
   (13,1,3),
   (13,1,4),
   (13,2,2),
   (13,2,3)]

def r2IsFine (m d1 d2 : ℕ) : Bool :=
  r2IsFineTbl.any fun e => e == (m, d1, d2)

set_option maxRecDepth 2000 in
def r2CoarseTbl : List ((ℕ × ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((12,1,5),(false,1000,[(some 8, 9), (some 7, 8), (none, 7)], (some (none)))),
   ((12,1,6),(false,1000,[(none, 8)], (some (none)))),
   ((12,2,4),(false,1000,[(none, 8)], (some (none)))),
   ((13,1,5),(false,1000,[(none, 8), (none, 7)], (some (none)))),
   ((13,1,6),(false,1000,[(none, 8)], (some (none)))),
   ((13,2,4),(false,1000,[(none, 8), (none, 7)], (some (none)))),
   ((13,2,5),(false,1000,[(none, 7)], (some (none))))]

def r2CoarseWit (m d1 d2 : ℕ) : Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ)) :=
  (r2CoarseTbl.find? fun e => e.1 == (m, d1, d2)).map Prod.snd

set_option maxRecDepth 2000 in
def r2f_12_1_1 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((2,6),(false,1000,[(none, 5)], (some (none)))),
   ((3,4),(false,1000,[], (some (none)))),
   ((3,5),(false,1000,[(none, 6)], (some (none)))),
   ((3,6),(false,1000,[(none, 7), (none, 6)], (some (none)))),
   ((4,4),(false,1000,[(none, 6)], (some (none)))),
   ((4,5),(false,1000,[(some 6, 8), (none, 6)], (some (none)))),
   ((4,6),(true,1000,[(some 6, 8), (none, 6)], (some (none)))),
   ((5,5),(true,1000,[(some 6, 8), (none, 6)], (some (none)))),
   ((5,6),(true,1000,[(some 6, 8), (none, 6)], (some (none)))),
   ((6,6),(true,1000,[(some 6, 8), (none, 6)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_12_1_2 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((3,5),(false,1000,[(none, 7)], (some (none)))),
   ((4,3),(false,1000,[], (some (none)))),
   ((4,4),(false,1000,[(none, 7)], (some (none)))),
   ((4,5),(false,1000,[(none, 7)], (some (none)))),
   ((5,3),(false,1000,[(none, 6)], (some (none)))),
   ((5,4),(false,1000,[(none, 7)], (some (none)))),
   ((5,5),(false,1000,[(none, 8), (none, 7)], (some (none)))),
   ((6,2),(false,1000,[(none, 5)], (some (none)))),
   ((6,3),(false,1000,[(none, 7)], (some (none)))),
   ((6,4),(false,1000,[(none, 8), (none, 7)], (some (none)))),
   ((6,5),(false,1000,[(some 8, 9), (none, 8), (none, 7)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_12_1_3 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((3,5),(false,1000,[], (some (none)))),
   ((4,5),(false,1000,[(none, 7)], (some (none)))),
   ((5,4),(false,1000,[(none, 7)], (some (none)))),
   ((5,5),(false,1000,[(none, 8), (none, 7)], (some (none)))),
   ((6,3),(false,1000,[(none, 6)], (some (none)))),
   ((6,4),(false,1000,[(none, 8)], (some (none)))),
   ((6,5),(false,1000,[(some 8, 10), (none, 8), (none, 7)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_12_1_4 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((4,4),(false,1000,[(none, 7)], (some (none)))),
   ((5,3),(false,1000,[(none, 6)], (some (none)))),
   ((5,4),(false,1000,[(none, 8), (none, 7)], (some (none)))),
   ((6,3),(false,1000,[(none, 6)], (some (none)))),
   ((6,4),(false,1000,[(none, 8), (none, 7)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_12_2_2 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((5,5),(false,1000,[(none, 8)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_12_2_3 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((3,5),(false,1000,[], (some (none)))),
   ((4,5),(false,1000,[(none, 8)], (some (none)))),
   ((5,4),(false,1000,[(none, 8)], (some (none)))),
   ((5,5),(false,1000,[(none, 8)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_13_1_1 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((2,6),(false,1000,[(none, 5)], (some (none)))),
   ((3,5),(false,1000,[(none, 6)], (some (none)))),
   ((3,6),(false,1000,[(none, 7)], (some (none)))),
   ((4,4),(false,1000,[(none, 6)], (some (none)))),
   ((4,5),(false,1000,[(none, 8), (none, 6)], (some (none)))),
   ((4,6),(false,1000,[(none, 8), (none, 6)], (some (none)))),
   ((5,5),(false,1000,[(none, 8), (none, 6)], (some (none)))),
   ((5,6),(true,1000,[(none, 8), (none, 6)], (some (none)))),
   ((6,6),(true,1000,[(none, 8), (none, 6)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_13_1_2_c0 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((3,6),(false,1000,[(none, 7)], (some (none)))),
   ((4,3),(false,1000,[(none, 6)], (some (none)))),
   ((4,4),(false,1000,[(none, 6)], (some (none)))),
   ((4,5),(false,1000,[(none, 8), (none, 6)], (some (none)))),
   ((4,6),(false,1000,[(some 8, 9), (none, 8), (none, 6)], (some (none)))),
   ((5,3),(false,1000,[(none, 7), (none, 6)], (some (none)))),
   ((5,4),(false,1000,[(none, 8), (none, 6)], (some (none)))),
   ((5,5),(false,1000,[(some 8, 9), (none, 8), (none, 6)], (some (none)))),
   ((5,6),(true,1000,[(some 8, 9), (none, 8), (none, 6)], (some (none)))),
   ((6,2),(false,1000,[(none, 6)], (some (none)))),
   ((6,3),(false,1000,[(none, 7), (none, 6)], (some (none)))),
   ((6,4),(false,1000,[(none, 8), (none, 6)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_13_1_2_c1 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((6,5),(false,1000,[(some 9, 10), (some 8, 9), (none, 8), (none, 6)], (some (none)))),
   ((6,6),(true,1000,[(some 9, 10), (some 8, 9), (none, 8), (none, 6)], (some (none))))]
def r2f_13_1_2 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  r2f_13_1_2_c0 ++ r2f_13_1_2_c1
set_option maxRecDepth 2000 in
def r2f_13_1_3 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((4,5),(false,1000,[(none, 7)], (some (none)))),
   ((5,5),(false,1000,[(none, 8)], (some (none)))),
   ((6,4),(false,1000,[(none, 8)], (some (none)))),
   ((6,5),(false,1000,[(none, 8)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_13_1_4 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((5,4),(false,1000,[(none, 7)], (some (none)))),
   ((6,3),(false,1000,[(none, 6)], (some (none)))),
   ((6,4),(false,1000,[(none, 8)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_13_2_2 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((3,6),(false,1000,[(none, 6)], (some (none)))),
   ((4,5),(false,1000,[(none, 6)], (some (none)))),
   ((4,6),(false,1000,[(none, 8), (none, 6)], (some (none)))),
   ((5,5),(false,1000,[(none, 8)], (some (none)))),
   ((5,6),(false,1000,[(some 8, 10), (none, 8)], (some (none)))),
   ((6,6),(true,1000,[(some 8, 10), (none, 8)], (some (none))))]
set_option maxRecDepth 2000 in
def r2f_13_2_3 : List ((ℕ × ℕ) × (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) :=
  [((4,5),(false,1000,[(none, 7)], (some (none)))),
   ((5,4),(false,1000,[(none, 7)], (some (none)))),
   ((5,5),(false,1000,[(none, 8)], (some (none)))),
   ((6,4),(false,1000,[(none, 8)], (some (none)))),
   ((6,5),(false,1000,[(none, 9), (none, 7)], (some (none))))]

def r2FineWit (m d1 d2 W1 W2 : ℕ) : Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ)) :=
  if m == 12 && d1 == 1 && d2 == 1 then (r2f_12_1_1.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 12 && d1 == 1 && d2 == 2 then (r2f_12_1_2.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 12 && d1 == 1 && d2 == 3 then (r2f_12_1_3.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 12 && d1 == 1 && d2 == 4 then (r2f_12_1_4.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 12 && d1 == 2 && d2 == 2 then (r2f_12_2_2.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 12 && d1 == 2 && d2 == 3 then (r2f_12_2_3.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 13 && d1 == 1 && d2 == 1 then (r2f_13_1_1.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 13 && d1 == 1 && d2 == 2 then (r2f_13_1_2.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 13 && d1 == 1 && d2 == 3 then (r2f_13_1_3.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 13 && d1 == 1 && d2 == 4 then (r2f_13_1_4.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 13 && d1 == 2 && d2 == 2 then (r2f_13_2_2.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  if m == 13 && d1 == 2 && d2 == 3 then (r2f_13_2_3.find? fun e => e.1 == (W1, W2)).map Prod.snd
  else
  none

def insertCliqueFastR2 {α : Type} (conf : α → α → Bool) (c : α) : List (List α) → List (List α)
  | [] => [[c]]
  | cl :: rest => if cl.all (fun c2 => conf c c2) then (c :: cl) :: rest else cl :: insertCliqueFastR2 conf c rest

lemma foldr_eq_insertCliqueFastR2 {α : Type} (conf : α → α → Bool) (c : α) (cls : List (List α)) :
    cls.foldr (fun cl (acc : List (List α) × List (List α)) =>
      if cl.all (fun c2 => conf c c2) then ((c :: cl) :: acc.2, cl :: acc.2)
      else (cl :: acc.1, cl :: acc.2)) ([[c]], []) =
    (insertCliqueFastR2 conf c cls, cls) := by
  induction cls with
  | nil => rfl
  | cons cl rest ih =>
    simp only [List.foldr_cons, ih, insertCliqueFastR2]
    split_ifs <;> rfl

def kneserWinCapR2Fast (m d1 d2 W0 W1 : ℕ) : ℕ × ℕ :=
  let B := m - 3
  let ivs0 := kneserIntervals m d1 W0
  let ivs1 := kneserIntervals m d2 W1
  let scan := ivs0.foldl (fun (st : ℕ × List (ℕ × ℕ × ℕ × ℕ)) p0 =>
    let k0 := if 1 ≤ p0.1 then kappaWin m d1 p0.1 p0.1 else 0
    ivs1.foldl (fun (st2 : ℕ × List (ℕ × ℕ × ℕ × ℕ)) p1 =>
      let k1 := if 1 ≤ p1.1 then kappaWin m d2 p1.1 p1.1 else 0
      if 1 ≤ p0.1 ∧ 1 ≤ p1.1 ∧ B < k0 + k1 then
        (st2.1, (p0.1, p0.2, p1.1, p1.2) :: st2.2)
      else
        (max st2.1 (p0.2 + p1.2), st2.2)) st) (0, [])
  let W_cap := scan.1
  let high := scan.2.filter fun c => decide (W_cap < c.2.1 + c.2.2.2)
  let conf (c c2 : ℕ × ℕ × ℕ × ℕ) : Bool :=
    decide (B < kappaWin m d1 c.1 c2.1 + kappaWin m d2 c.2.2.1 c2.2.2.1)
  let cliques : List (List (ℕ × ℕ × ℕ × ℕ)) :=
    high.foldl (fun cls c => insertCliqueFastR2 conf c cls) []
  let ex_side := cliques.foldl (fun acc cl =>
    acc + cl.foldl (fun mx c => max mx (c.2.1 + c.2.2.2 - W_cap)) 0) 0
  (min (W0 + W1) W_cap, 2 * ex_side)

lemma kneserWinCapR2_eq_fast (m d1 d2 W0 W1 : ℕ) :
    kneserWinCapR2 m d1 d2 W0 W1 = kneserWinCapR2Fast m d1 d2 W0 W1 := by
  unfold kneserWinCapR2 kneserWinCapR2Fast
  dsimp only
  have hcl : ∀ (conf : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ) → Bool)
      (high : List (ℕ × ℕ × ℕ × ℕ)),
      high.foldl (fun cls c =>
        (cls.foldr (fun cl (acc : List (List (ℕ × ℕ × ℕ × ℕ)) × List (List (ℕ × ℕ × ℕ × ℕ))) =>
          if cl.all (fun c2 => conf c c2) then ((c :: cl) :: acc.2, cl :: acc.2)
          else (cl :: acc.1, cl :: acc.2)) ([[c]], [])).1) [] =
      high.foldl (fun cls c => insertCliqueFastR2 conf c cls) [] := by
    intro conf high
    congr 1; funext cls c
    exact congrArg Prod.fst (foldr_eq_insertCliqueFastR2 conf c cls)
  rw [hcl]

def verifyR2BoxLazy (m d1 d2 eFixed W1 W2 : ℕ) (wit : Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ))) : Bool :=
  let target := ((4 * m - 1) * (4 * m - 2) + 2) / 3
  let aR := 2 * m - 1 - d1 - d2
  let yR := 2 * m - 2 - d1 - d2
  let nR := aR + yR
  let E_EG := maxCFreeEG aR yR m
  match wit with
  | none =>
    if eFixed + E_EG + nR * (W1 + W2) < target then true
    else
      let kn := kneserWinCapR2Fast m d1 d2 W1 W2
      decide (eFixed + kn.2 + E_EG + nR * kn.1 < target)
  | some (false, lam, steps, term) =>
    let Wcap := W1 + W2
    let eF := eFixed
    if lam < 1000 ∨ target ≤ eF ∨ nR ≤ 2 then false
    else
      let rhs := lam * (target - eF) - (lam - 1000) * E_EG
      let c1 := if 1 < rhs then (rhs - 1) / nR else 0
      let c2 := if 2 * lam * Wcap + 1 < rhs then (rhs - 2 * lam * Wcap - 1) / (nR - 2) else 0
      let C := max c1 c2
      0 < C && verifyR2Steps m d1 d2 lam W1 W2 C Wcap 0 steps term
  | some (true, lam, steps, term) =>
    let kn := kneserWinCapR2Fast m d1 d2 W1 W2
    let Wcap := kn.1
    let eF := eFixed + kn.2
    if lam < 1000 ∨ target ≤ eF ∨ nR ≤ 2 then false
    else
      let rhs := lam * (target - eF) - (lam - 1000) * E_EG
      let c1 := if 1 < rhs then (rhs - 1) / nR else 0
      let c2 := if 2 * lam * Wcap + 1 < rhs then (rhs - 2 * lam * Wcap - 1) / (nR - 2) else 0
      let C := max c1 c2
      0 < C && verifyR2Steps m d1 d2 lam W1 W2 C Wcap 0 steps term

lemma verifyR2Box_of_lazy (m d1 d2 eFixed W1 W2 : ℕ) (wit : Option (Bool × ℕ × List (Option ℕ × ℕ) × Option (Option ℕ)))
    (h : verifyR2BoxLazy m d1 d2 eFixed W1 W2 wit = true) :
    verifyR2Box m d1 d2 eFixed W1 W2 wit = true := by
  cases wit with
  | none =>
    unfold verifyR2BoxLazy at h; unfold verifyR2Box
    rw [kneserWinCapR2_eq_fast]
    by_cases hd : eFixed + maxCFreeEG (2 * m - 1 - d1 - d2) (2 * m - 2 - d1 - d2) m +
        ((2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2)) * (W1 + W2) <
        ((4 * m - 1) * (4 * m - 2) + 2) / 3
    · simp [hd]
    · simp only [hd, ↓reduceIte] at h; simpa [hd] using h
  | some w =>
    rcases w with ⟨uk, lam, steps, term⟩
    cases uk
    · unfold verifyR2BoxLazy at h; unfold verifyR2Box; simpa using h
    · unfold verifyR2BoxLazy at h; unfold verifyR2Box
      rw [kneserWinCapR2_eq_fast]; simpa using h

def checkR2FineW1 (m d1 d2 W1 : ℕ) : Bool :=
  (List.range (dCSharp m d2 + 1)).all fun W2 =>
    if d1 = d2 ∧ W2 < W1 then true
    else verifyR2BoxLazy m d1 d2
      (eC12_13 m d1 W1 + eC12_13 m d2 W2 + e12EdgeBound e12_12_13 m d1 d2 W1 W2)
      W1 W2 (r2FineWit m d1 d2 W1 W2)

def checkR2ForMD1 (m d1 : ℕ) : Bool :=
  (List.range (2 * m - 2 - 2 * d1 + 1)).all fun off =>
    let d2 := d1 + off
    if !r2IsFine m d1 d2 then
      verifyR2BoxLazy m d1 d2 (eCSharp m d1 + eCSharp m d2 + e12_12_13 m d1 d2)
        (dCSharp m d1) (dCSharp m d2) (r2CoarseWit m d1 d2)
    else
      (List.range (dCSharp m d1 + 1)).all fun W1 => checkR2FineW1 m d1 d2 W1

lemma all_range_of_forall (n : ℕ) (p : ℕ → Bool) (h : ∀ i < n, p i = true) :
    (List.range n).all p = true := by
  rw [List.all_eq_true]; intro i hi; exact h i (List.mem_range.mp hi)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_1_0 : checkR2FineW1 12 1 1 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_1_1 : checkR2FineW1 12 1 1 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_1_2 : checkR2FineW1 12 1 1 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_1_3 : checkR2FineW1 12 1 1 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_1_4 : checkR2FineW1 12 1 1 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_1_5 : checkR2FineW1 12 1 1 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_1_6 : checkR2FineW1 12 1 1 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_2_0 : checkR2FineW1 12 1 2 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_2_1 : checkR2FineW1 12 1 2 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_2_2 : checkR2FineW1 12 1 2 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_2_3 : checkR2FineW1 12 1 2 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_2_4 : checkR2FineW1 12 1 2 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_2_5 : checkR2FineW1 12 1 2 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_2_6 : checkR2FineW1 12 1 2 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_3_0 : checkR2FineW1 12 1 3 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_3_1 : checkR2FineW1 12 1 3 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_3_2 : checkR2FineW1 12 1 3 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_3_3 : checkR2FineW1 12 1 3 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_3_4 : checkR2FineW1 12 1 3 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_3_5 : checkR2FineW1 12 1 3 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_3_6 : checkR2FineW1 12 1 3 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_4_0 : checkR2FineW1 12 1 4 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_4_1 : checkR2FineW1 12 1 4 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_4_2 : checkR2FineW1 12 1 4 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_4_3 : checkR2FineW1 12 1 4 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_4_4 : checkR2FineW1 12 1 4 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_4_5 : checkR2FineW1 12 1 4 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_1_4_6 : checkR2FineW1 12 1 4 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_5 : verifyR2BoxLazy 12 1 5 (eCSharp 12 1 + eCSharp 12 5 + e12_12_13 12 1 5) (dCSharp 12 1) (dCSharp 12 5) (r2CoarseWit 12 1 5) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_6 : verifyR2BoxLazy 12 1 6 (eCSharp 12 1 + eCSharp 12 6 + e12_12_13 12 1 6) (dCSharp 12 1) (dCSharp 12 6) (r2CoarseWit 12 1 6) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_7 : verifyR2BoxLazy 12 1 7 (eCSharp 12 1 + eCSharp 12 7 + e12_12_13 12 1 7) (dCSharp 12 1) (dCSharp 12 7) (r2CoarseWit 12 1 7) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_8 : verifyR2BoxLazy 12 1 8 (eCSharp 12 1 + eCSharp 12 8 + e12_12_13 12 1 8) (dCSharp 12 1) (dCSharp 12 8) (r2CoarseWit 12 1 8) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_9 : verifyR2BoxLazy 12 1 9 (eCSharp 12 1 + eCSharp 12 9 + e12_12_13 12 1 9) (dCSharp 12 1) (dCSharp 12 9) (r2CoarseWit 12 1 9) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_10 : verifyR2BoxLazy 12 1 10 (eCSharp 12 1 + eCSharp 12 10 + e12_12_13 12 1 10) (dCSharp 12 1) (dCSharp 12 10) (r2CoarseWit 12 1 10) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_11 : verifyR2BoxLazy 12 1 11 (eCSharp 12 1 + eCSharp 12 11 + e12_12_13 12 1 11) (dCSharp 12 1) (dCSharp 12 11) (r2CoarseWit 12 1 11) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_12 : verifyR2BoxLazy 12 1 12 (eCSharp 12 1 + eCSharp 12 12 + e12_12_13 12 1 12) (dCSharp 12 1) (dCSharp 12 12) (r2CoarseWit 12 1 12) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_13 : verifyR2BoxLazy 12 1 13 (eCSharp 12 1 + eCSharp 12 13 + e12_12_13 12 1 13) (dCSharp 12 1) (dCSharp 12 13) (r2CoarseWit 12 1 13) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_14 : verifyR2BoxLazy 12 1 14 (eCSharp 12 1 + eCSharp 12 14 + e12_12_13 12 1 14) (dCSharp 12 1) (dCSharp 12 14) (r2CoarseWit 12 1 14) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_15 : verifyR2BoxLazy 12 1 15 (eCSharp 12 1 + eCSharp 12 15 + e12_12_13 12 1 15) (dCSharp 12 1) (dCSharp 12 15) (r2CoarseWit 12 1 15) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_16 : verifyR2BoxLazy 12 1 16 (eCSharp 12 1 + eCSharp 12 16 + e12_12_13 12 1 16) (dCSharp 12 1) (dCSharp 12 16) (r2CoarseWit 12 1 16) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_17 : verifyR2BoxLazy 12 1 17 (eCSharp 12 1 + eCSharp 12 17 + e12_12_13 12 1 17) (dCSharp 12 1) (dCSharp 12 17) (r2CoarseWit 12 1 17) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_18 : verifyR2BoxLazy 12 1 18 (eCSharp 12 1 + eCSharp 12 18 + e12_12_13 12 1 18) (dCSharp 12 1) (dCSharp 12 18) (r2CoarseWit 12 1 18) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_19 : verifyR2BoxLazy 12 1 19 (eCSharp 12 1 + eCSharp 12 19 + e12_12_13 12 1 19) (dCSharp 12 1) (dCSharp 12 19) (r2CoarseWit 12 1 19) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_20 : verifyR2BoxLazy 12 1 20 (eCSharp 12 1 + eCSharp 12 20 + e12_12_13 12 1 20) (dCSharp 12 1) (dCSharp 12 20) (r2CoarseWit 12 1 20) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_1_21 : verifyR2BoxLazy 12 1 21 (eCSharp 12 1 + eCSharp 12 21 + e12_12_13 12 1 21) (dCSharp 12 1) (dCSharp 12 21) (r2CoarseWit 12 1 21) = true := by decide
lemma ok_r2_12_1 : checkR2ForMD1 12 1 = true := by
  unfold checkR2ForMD1; apply all_range_of_forall; intro off hoff; interval_cases off
  · change (if !r2IsFine 12 1 1 then _ else _) = true
    have hf : (!r2IsFine 12 1 1) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 12 1 = 6 := by decide
    have hw1' : w1 ≤ 6 := by omega
    interval_cases w1
    · exact ok_r2f_12_1_1_0
    · exact ok_r2f_12_1_1_1
    · exact ok_r2f_12_1_1_2
    · exact ok_r2f_12_1_1_3
    · exact ok_r2f_12_1_1_4
    · exact ok_r2f_12_1_1_5
    · exact ok_r2f_12_1_1_6
  · change (if !r2IsFine 12 1 2 then _ else _) = true
    have hf : (!r2IsFine 12 1 2) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 12 1 = 6 := by decide
    have hw1' : w1 ≤ 6 := by omega
    interval_cases w1
    · exact ok_r2f_12_1_2_0
    · exact ok_r2f_12_1_2_1
    · exact ok_r2f_12_1_2_2
    · exact ok_r2f_12_1_2_3
    · exact ok_r2f_12_1_2_4
    · exact ok_r2f_12_1_2_5
    · exact ok_r2f_12_1_2_6
  · change (if !r2IsFine 12 1 3 then _ else _) = true
    have hf : (!r2IsFine 12 1 3) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 12 1 = 6 := by decide
    have hw1' : w1 ≤ 6 := by omega
    interval_cases w1
    · exact ok_r2f_12_1_3_0
    · exact ok_r2f_12_1_3_1
    · exact ok_r2f_12_1_3_2
    · exact ok_r2f_12_1_3_3
    · exact ok_r2f_12_1_3_4
    · exact ok_r2f_12_1_3_5
    · exact ok_r2f_12_1_3_6
  · change (if !r2IsFine 12 1 4 then _ else _) = true
    have hf : (!r2IsFine 12 1 4) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 12 1 = 6 := by decide
    have hw1' : w1 ≤ 6 := by omega
    interval_cases w1
    · exact ok_r2f_12_1_4_0
    · exact ok_r2f_12_1_4_1
    · exact ok_r2f_12_1_4_2
    · exact ok_r2f_12_1_4_3
    · exact ok_r2f_12_1_4_4
    · exact ok_r2f_12_1_4_5
    · exact ok_r2f_12_1_4_6
  · change (if !r2IsFine 12 1 5 then _ else _) = true
    have hf : (!r2IsFine 12 1 5) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_5
  · change (if !r2IsFine 12 1 6 then _ else _) = true
    have hf : (!r2IsFine 12 1 6) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_6
  · change (if !r2IsFine 12 1 7 then _ else _) = true
    have hf : (!r2IsFine 12 1 7) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_7
  · change (if !r2IsFine 12 1 8 then _ else _) = true
    have hf : (!r2IsFine 12 1 8) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_8
  · change (if !r2IsFine 12 1 9 then _ else _) = true
    have hf : (!r2IsFine 12 1 9) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_9
  · change (if !r2IsFine 12 1 10 then _ else _) = true
    have hf : (!r2IsFine 12 1 10) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_10
  · change (if !r2IsFine 12 1 11 then _ else _) = true
    have hf : (!r2IsFine 12 1 11) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_11
  · change (if !r2IsFine 12 1 12 then _ else _) = true
    have hf : (!r2IsFine 12 1 12) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_12
  · change (if !r2IsFine 12 1 13 then _ else _) = true
    have hf : (!r2IsFine 12 1 13) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_13
  · change (if !r2IsFine 12 1 14 then _ else _) = true
    have hf : (!r2IsFine 12 1 14) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_14
  · change (if !r2IsFine 12 1 15 then _ else _) = true
    have hf : (!r2IsFine 12 1 15) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_15
  · change (if !r2IsFine 12 1 16 then _ else _) = true
    have hf : (!r2IsFine 12 1 16) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_16
  · change (if !r2IsFine 12 1 17 then _ else _) = true
    have hf : (!r2IsFine 12 1 17) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_17
  · change (if !r2IsFine 12 1 18 then _ else _) = true
    have hf : (!r2IsFine 12 1 18) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_18
  · change (if !r2IsFine 12 1 19 then _ else _) = true
    have hf : (!r2IsFine 12 1 19) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_19
  · change (if !r2IsFine 12 1 20 then _ else _) = true
    have hf : (!r2IsFine 12 1 20) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_20
  · change (if !r2IsFine 12 1 21 then _ else _) = true
    have hf : (!r2IsFine 12 1 21) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_1_21
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_2_0 : checkR2FineW1 12 2 2 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_2_1 : checkR2FineW1 12 2 2 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_2_2 : checkR2FineW1 12 2 2 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_2_3 : checkR2FineW1 12 2 2 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_2_4 : checkR2FineW1 12 2 2 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_2_5 : checkR2FineW1 12 2 2 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_3_0 : checkR2FineW1 12 2 3 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_3_1 : checkR2FineW1 12 2 3 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_3_2 : checkR2FineW1 12 2 3 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_3_3 : checkR2FineW1 12 2 3 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_3_4 : checkR2FineW1 12 2 3 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_12_2_3_5 : checkR2FineW1 12 2 3 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_4 : verifyR2BoxLazy 12 2 4 (eCSharp 12 2 + eCSharp 12 4 + e12_12_13 12 2 4) (dCSharp 12 2) (dCSharp 12 4) (r2CoarseWit 12 2 4) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_5 : verifyR2BoxLazy 12 2 5 (eCSharp 12 2 + eCSharp 12 5 + e12_12_13 12 2 5) (dCSharp 12 2) (dCSharp 12 5) (r2CoarseWit 12 2 5) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_6 : verifyR2BoxLazy 12 2 6 (eCSharp 12 2 + eCSharp 12 6 + e12_12_13 12 2 6) (dCSharp 12 2) (dCSharp 12 6) (r2CoarseWit 12 2 6) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_7 : verifyR2BoxLazy 12 2 7 (eCSharp 12 2 + eCSharp 12 7 + e12_12_13 12 2 7) (dCSharp 12 2) (dCSharp 12 7) (r2CoarseWit 12 2 7) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_8 : verifyR2BoxLazy 12 2 8 (eCSharp 12 2 + eCSharp 12 8 + e12_12_13 12 2 8) (dCSharp 12 2) (dCSharp 12 8) (r2CoarseWit 12 2 8) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_9 : verifyR2BoxLazy 12 2 9 (eCSharp 12 2 + eCSharp 12 9 + e12_12_13 12 2 9) (dCSharp 12 2) (dCSharp 12 9) (r2CoarseWit 12 2 9) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_10 : verifyR2BoxLazy 12 2 10 (eCSharp 12 2 + eCSharp 12 10 + e12_12_13 12 2 10) (dCSharp 12 2) (dCSharp 12 10) (r2CoarseWit 12 2 10) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_11 : verifyR2BoxLazy 12 2 11 (eCSharp 12 2 + eCSharp 12 11 + e12_12_13 12 2 11) (dCSharp 12 2) (dCSharp 12 11) (r2CoarseWit 12 2 11) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_12 : verifyR2BoxLazy 12 2 12 (eCSharp 12 2 + eCSharp 12 12 + e12_12_13 12 2 12) (dCSharp 12 2) (dCSharp 12 12) (r2CoarseWit 12 2 12) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_13 : verifyR2BoxLazy 12 2 13 (eCSharp 12 2 + eCSharp 12 13 + e12_12_13 12 2 13) (dCSharp 12 2) (dCSharp 12 13) (r2CoarseWit 12 2 13) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_14 : verifyR2BoxLazy 12 2 14 (eCSharp 12 2 + eCSharp 12 14 + e12_12_13 12 2 14) (dCSharp 12 2) (dCSharp 12 14) (r2CoarseWit 12 2 14) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_15 : verifyR2BoxLazy 12 2 15 (eCSharp 12 2 + eCSharp 12 15 + e12_12_13 12 2 15) (dCSharp 12 2) (dCSharp 12 15) (r2CoarseWit 12 2 15) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_16 : verifyR2BoxLazy 12 2 16 (eCSharp 12 2 + eCSharp 12 16 + e12_12_13 12 2 16) (dCSharp 12 2) (dCSharp 12 16) (r2CoarseWit 12 2 16) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_17 : verifyR2BoxLazy 12 2 17 (eCSharp 12 2 + eCSharp 12 17 + e12_12_13 12 2 17) (dCSharp 12 2) (dCSharp 12 17) (r2CoarseWit 12 2 17) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_18 : verifyR2BoxLazy 12 2 18 (eCSharp 12 2 + eCSharp 12 18 + e12_12_13 12 2 18) (dCSharp 12 2) (dCSharp 12 18) (r2CoarseWit 12 2 18) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_19 : verifyR2BoxLazy 12 2 19 (eCSharp 12 2 + eCSharp 12 19 + e12_12_13 12 2 19) (dCSharp 12 2) (dCSharp 12 19) (r2CoarseWit 12 2 19) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_12_2_20 : verifyR2BoxLazy 12 2 20 (eCSharp 12 2 + eCSharp 12 20 + e12_12_13 12 2 20) (dCSharp 12 2) (dCSharp 12 20) (r2CoarseWit 12 2 20) = true := by decide
lemma ok_r2_12_2 : checkR2ForMD1 12 2 = true := by
  unfold checkR2ForMD1; apply all_range_of_forall; intro off hoff; interval_cases off
  · change (if !r2IsFine 12 2 2 then _ else _) = true
    have hf : (!r2IsFine 12 2 2) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 12 2 = 5 := by decide
    have hw1' : w1 ≤ 5 := by omega
    interval_cases w1
    · exact ok_r2f_12_2_2_0
    · exact ok_r2f_12_2_2_1
    · exact ok_r2f_12_2_2_2
    · exact ok_r2f_12_2_2_3
    · exact ok_r2f_12_2_2_4
    · exact ok_r2f_12_2_2_5
  · change (if !r2IsFine 12 2 3 then _ else _) = true
    have hf : (!r2IsFine 12 2 3) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 12 2 = 5 := by decide
    have hw1' : w1 ≤ 5 := by omega
    interval_cases w1
    · exact ok_r2f_12_2_3_0
    · exact ok_r2f_12_2_3_1
    · exact ok_r2f_12_2_3_2
    · exact ok_r2f_12_2_3_3
    · exact ok_r2f_12_2_3_4
    · exact ok_r2f_12_2_3_5
  · change (if !r2IsFine 12 2 4 then _ else _) = true
    have hf : (!r2IsFine 12 2 4) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_4
  · change (if !r2IsFine 12 2 5 then _ else _) = true
    have hf : (!r2IsFine 12 2 5) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_5
  · change (if !r2IsFine 12 2 6 then _ else _) = true
    have hf : (!r2IsFine 12 2 6) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_6
  · change (if !r2IsFine 12 2 7 then _ else _) = true
    have hf : (!r2IsFine 12 2 7) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_7
  · change (if !r2IsFine 12 2 8 then _ else _) = true
    have hf : (!r2IsFine 12 2 8) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_8
  · change (if !r2IsFine 12 2 9 then _ else _) = true
    have hf : (!r2IsFine 12 2 9) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_9
  · change (if !r2IsFine 12 2 10 then _ else _) = true
    have hf : (!r2IsFine 12 2 10) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_10
  · change (if !r2IsFine 12 2 11 then _ else _) = true
    have hf : (!r2IsFine 12 2 11) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_11
  · change (if !r2IsFine 12 2 12 then _ else _) = true
    have hf : (!r2IsFine 12 2 12) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_12
  · change (if !r2IsFine 12 2 13 then _ else _) = true
    have hf : (!r2IsFine 12 2 13) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_13
  · change (if !r2IsFine 12 2 14 then _ else _) = true
    have hf : (!r2IsFine 12 2 14) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_14
  · change (if !r2IsFine 12 2 15 then _ else _) = true
    have hf : (!r2IsFine 12 2 15) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_15
  · change (if !r2IsFine 12 2 16 then _ else _) = true
    have hf : (!r2IsFine 12 2 16) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_16
  · change (if !r2IsFine 12 2 17 then _ else _) = true
    have hf : (!r2IsFine 12 2 17) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_17
  · change (if !r2IsFine 12 2 18 then _ else _) = true
    have hf : (!r2IsFine 12 2 18) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_18
  · change (if !r2IsFine 12 2 19 then _ else _) = true
    have hf : (!r2IsFine 12 2 19) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_19
  · change (if !r2IsFine 12 2 20 then _ else _) = true
    have hf : (!r2IsFine 12 2 20) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_12_2_20
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2_12_3 : checkR2ForMD1 12 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2_12_4 : checkR2ForMD1 12 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2_12_5 : checkR2ForMD1 12 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2_12_6 : checkR2ForMD1 12 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2_12_7 : checkR2ForMD1 12 7 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_1_0 : checkR2FineW1 13 1 1 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_1_1 : checkR2FineW1 13 1 1 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_1_2 : checkR2FineW1 13 1 1 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_1_3 : checkR2FineW1 13 1 1 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_1_4 : checkR2FineW1 13 1 1 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_1_5 : checkR2FineW1 13 1 1 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_1_6 : checkR2FineW1 13 1 1 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_2_0 : checkR2FineW1 13 1 2 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_2_1 : checkR2FineW1 13 1 2 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_2_2 : checkR2FineW1 13 1 2 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_2_3 : checkR2FineW1 13 1 2 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_2_4 : checkR2FineW1 13 1 2 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_2_5 : checkR2FineW1 13 1 2 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_2_6 : checkR2FineW1 13 1 2 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_3_0 : checkR2FineW1 13 1 3 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_3_1 : checkR2FineW1 13 1 3 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_3_2 : checkR2FineW1 13 1 3 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_3_3 : checkR2FineW1 13 1 3 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_3_4 : checkR2FineW1 13 1 3 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_3_5 : checkR2FineW1 13 1 3 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_3_6 : checkR2FineW1 13 1 3 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_4_0 : checkR2FineW1 13 1 4 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_4_1 : checkR2FineW1 13 1 4 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_4_2 : checkR2FineW1 13 1 4 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_4_3 : checkR2FineW1 13 1 4 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_4_4 : checkR2FineW1 13 1 4 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_4_5 : checkR2FineW1 13 1 4 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_1_4_6 : checkR2FineW1 13 1 4 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_5 : verifyR2BoxLazy 13 1 5 (eCSharp 13 1 + eCSharp 13 5 + e12_12_13 13 1 5) (dCSharp 13 1) (dCSharp 13 5) (r2CoarseWit 13 1 5) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_6 : verifyR2BoxLazy 13 1 6 (eCSharp 13 1 + eCSharp 13 6 + e12_12_13 13 1 6) (dCSharp 13 1) (dCSharp 13 6) (r2CoarseWit 13 1 6) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_7 : verifyR2BoxLazy 13 1 7 (eCSharp 13 1 + eCSharp 13 7 + e12_12_13 13 1 7) (dCSharp 13 1) (dCSharp 13 7) (r2CoarseWit 13 1 7) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_8 : verifyR2BoxLazy 13 1 8 (eCSharp 13 1 + eCSharp 13 8 + e12_12_13 13 1 8) (dCSharp 13 1) (dCSharp 13 8) (r2CoarseWit 13 1 8) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_9 : verifyR2BoxLazy 13 1 9 (eCSharp 13 1 + eCSharp 13 9 + e12_12_13 13 1 9) (dCSharp 13 1) (dCSharp 13 9) (r2CoarseWit 13 1 9) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_10 : verifyR2BoxLazy 13 1 10 (eCSharp 13 1 + eCSharp 13 10 + e12_12_13 13 1 10) (dCSharp 13 1) (dCSharp 13 10) (r2CoarseWit 13 1 10) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_11 : verifyR2BoxLazy 13 1 11 (eCSharp 13 1 + eCSharp 13 11 + e12_12_13 13 1 11) (dCSharp 13 1) (dCSharp 13 11) (r2CoarseWit 13 1 11) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_12 : verifyR2BoxLazy 13 1 12 (eCSharp 13 1 + eCSharp 13 12 + e12_12_13 13 1 12) (dCSharp 13 1) (dCSharp 13 12) (r2CoarseWit 13 1 12) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_13 : verifyR2BoxLazy 13 1 13 (eCSharp 13 1 + eCSharp 13 13 + e12_12_13 13 1 13) (dCSharp 13 1) (dCSharp 13 13) (r2CoarseWit 13 1 13) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_14 : verifyR2BoxLazy 13 1 14 (eCSharp 13 1 + eCSharp 13 14 + e12_12_13 13 1 14) (dCSharp 13 1) (dCSharp 13 14) (r2CoarseWit 13 1 14) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_15 : verifyR2BoxLazy 13 1 15 (eCSharp 13 1 + eCSharp 13 15 + e12_12_13 13 1 15) (dCSharp 13 1) (dCSharp 13 15) (r2CoarseWit 13 1 15) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_16 : verifyR2BoxLazy 13 1 16 (eCSharp 13 1 + eCSharp 13 16 + e12_12_13 13 1 16) (dCSharp 13 1) (dCSharp 13 16) (r2CoarseWit 13 1 16) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_17 : verifyR2BoxLazy 13 1 17 (eCSharp 13 1 + eCSharp 13 17 + e12_12_13 13 1 17) (dCSharp 13 1) (dCSharp 13 17) (r2CoarseWit 13 1 17) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_18 : verifyR2BoxLazy 13 1 18 (eCSharp 13 1 + eCSharp 13 18 + e12_12_13 13 1 18) (dCSharp 13 1) (dCSharp 13 18) (r2CoarseWit 13 1 18) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_19 : verifyR2BoxLazy 13 1 19 (eCSharp 13 1 + eCSharp 13 19 + e12_12_13 13 1 19) (dCSharp 13 1) (dCSharp 13 19) (r2CoarseWit 13 1 19) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_20 : verifyR2BoxLazy 13 1 20 (eCSharp 13 1 + eCSharp 13 20 + e12_12_13 13 1 20) (dCSharp 13 1) (dCSharp 13 20) (r2CoarseWit 13 1 20) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_21 : verifyR2BoxLazy 13 1 21 (eCSharp 13 1 + eCSharp 13 21 + e12_12_13 13 1 21) (dCSharp 13 1) (dCSharp 13 21) (r2CoarseWit 13 1 21) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_22 : verifyR2BoxLazy 13 1 22 (eCSharp 13 1 + eCSharp 13 22 + e12_12_13 13 1 22) (dCSharp 13 1) (dCSharp 13 22) (r2CoarseWit 13 1 22) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_1_23 : verifyR2BoxLazy 13 1 23 (eCSharp 13 1 + eCSharp 13 23 + e12_12_13 13 1 23) (dCSharp 13 1) (dCSharp 13 23) (r2CoarseWit 13 1 23) = true := by decide
lemma ok_r2_13_1 : checkR2ForMD1 13 1 = true := by
  unfold checkR2ForMD1; apply all_range_of_forall; intro off hoff; interval_cases off
  · change (if !r2IsFine 13 1 1 then _ else _) = true
    have hf : (!r2IsFine 13 1 1) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 13 1 = 6 := by decide
    have hw1' : w1 ≤ 6 := by omega
    interval_cases w1
    · exact ok_r2f_13_1_1_0
    · exact ok_r2f_13_1_1_1
    · exact ok_r2f_13_1_1_2
    · exact ok_r2f_13_1_1_3
    · exact ok_r2f_13_1_1_4
    · exact ok_r2f_13_1_1_5
    · exact ok_r2f_13_1_1_6
  · change (if !r2IsFine 13 1 2 then _ else _) = true
    have hf : (!r2IsFine 13 1 2) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 13 1 = 6 := by decide
    have hw1' : w1 ≤ 6 := by omega
    interval_cases w1
    · exact ok_r2f_13_1_2_0
    · exact ok_r2f_13_1_2_1
    · exact ok_r2f_13_1_2_2
    · exact ok_r2f_13_1_2_3
    · exact ok_r2f_13_1_2_4
    · exact ok_r2f_13_1_2_5
    · exact ok_r2f_13_1_2_6
  · change (if !r2IsFine 13 1 3 then _ else _) = true
    have hf : (!r2IsFine 13 1 3) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 13 1 = 6 := by decide
    have hw1' : w1 ≤ 6 := by omega
    interval_cases w1
    · exact ok_r2f_13_1_3_0
    · exact ok_r2f_13_1_3_1
    · exact ok_r2f_13_1_3_2
    · exact ok_r2f_13_1_3_3
    · exact ok_r2f_13_1_3_4
    · exact ok_r2f_13_1_3_5
    · exact ok_r2f_13_1_3_6
  · change (if !r2IsFine 13 1 4 then _ else _) = true
    have hf : (!r2IsFine 13 1 4) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 13 1 = 6 := by decide
    have hw1' : w1 ≤ 6 := by omega
    interval_cases w1
    · exact ok_r2f_13_1_4_0
    · exact ok_r2f_13_1_4_1
    · exact ok_r2f_13_1_4_2
    · exact ok_r2f_13_1_4_3
    · exact ok_r2f_13_1_4_4
    · exact ok_r2f_13_1_4_5
    · exact ok_r2f_13_1_4_6
  · change (if !r2IsFine 13 1 5 then _ else _) = true
    have hf : (!r2IsFine 13 1 5) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_5
  · change (if !r2IsFine 13 1 6 then _ else _) = true
    have hf : (!r2IsFine 13 1 6) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_6
  · change (if !r2IsFine 13 1 7 then _ else _) = true
    have hf : (!r2IsFine 13 1 7) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_7
  · change (if !r2IsFine 13 1 8 then _ else _) = true
    have hf : (!r2IsFine 13 1 8) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_8
  · change (if !r2IsFine 13 1 9 then _ else _) = true
    have hf : (!r2IsFine 13 1 9) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_9
  · change (if !r2IsFine 13 1 10 then _ else _) = true
    have hf : (!r2IsFine 13 1 10) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_10
  · change (if !r2IsFine 13 1 11 then _ else _) = true
    have hf : (!r2IsFine 13 1 11) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_11
  · change (if !r2IsFine 13 1 12 then _ else _) = true
    have hf : (!r2IsFine 13 1 12) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_12
  · change (if !r2IsFine 13 1 13 then _ else _) = true
    have hf : (!r2IsFine 13 1 13) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_13
  · change (if !r2IsFine 13 1 14 then _ else _) = true
    have hf : (!r2IsFine 13 1 14) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_14
  · change (if !r2IsFine 13 1 15 then _ else _) = true
    have hf : (!r2IsFine 13 1 15) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_15
  · change (if !r2IsFine 13 1 16 then _ else _) = true
    have hf : (!r2IsFine 13 1 16) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_16
  · change (if !r2IsFine 13 1 17 then _ else _) = true
    have hf : (!r2IsFine 13 1 17) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_17
  · change (if !r2IsFine 13 1 18 then _ else _) = true
    have hf : (!r2IsFine 13 1 18) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_18
  · change (if !r2IsFine 13 1 19 then _ else _) = true
    have hf : (!r2IsFine 13 1 19) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_19
  · change (if !r2IsFine 13 1 20 then _ else _) = true
    have hf : (!r2IsFine 13 1 20) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_20
  · change (if !r2IsFine 13 1 21 then _ else _) = true
    have hf : (!r2IsFine 13 1 21) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_21
  · change (if !r2IsFine 13 1 22 then _ else _) = true
    have hf : (!r2IsFine 13 1 22) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_22
  · change (if !r2IsFine 13 1 23 then _ else _) = true
    have hf : (!r2IsFine 13 1 23) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_1_23
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_2_0 : checkR2FineW1 13 2 2 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_2_1 : checkR2FineW1 13 2 2 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_2_2 : checkR2FineW1 13 2 2 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_2_3 : checkR2FineW1 13 2 2 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_2_4 : checkR2FineW1 13 2 2 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_2_5 : checkR2FineW1 13 2 2 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_2_6 : checkR2FineW1 13 2 2 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_3_0 : checkR2FineW1 13 2 3 0 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_3_1 : checkR2FineW1 13 2 3 1 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_3_2 : checkR2FineW1 13 2 3 2 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_3_3 : checkR2FineW1 13 2 3 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_3_4 : checkR2FineW1 13 2 3 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_3_5 : checkR2FineW1 13 2 3 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2f_13_2_3_6 : checkR2FineW1 13 2 3 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_4 : verifyR2BoxLazy 13 2 4 (eCSharp 13 2 + eCSharp 13 4 + e12_12_13 13 2 4) (dCSharp 13 2) (dCSharp 13 4) (r2CoarseWit 13 2 4) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_5 : verifyR2BoxLazy 13 2 5 (eCSharp 13 2 + eCSharp 13 5 + e12_12_13 13 2 5) (dCSharp 13 2) (dCSharp 13 5) (r2CoarseWit 13 2 5) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_6 : verifyR2BoxLazy 13 2 6 (eCSharp 13 2 + eCSharp 13 6 + e12_12_13 13 2 6) (dCSharp 13 2) (dCSharp 13 6) (r2CoarseWit 13 2 6) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_7 : verifyR2BoxLazy 13 2 7 (eCSharp 13 2 + eCSharp 13 7 + e12_12_13 13 2 7) (dCSharp 13 2) (dCSharp 13 7) (r2CoarseWit 13 2 7) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_8 : verifyR2BoxLazy 13 2 8 (eCSharp 13 2 + eCSharp 13 8 + e12_12_13 13 2 8) (dCSharp 13 2) (dCSharp 13 8) (r2CoarseWit 13 2 8) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_9 : verifyR2BoxLazy 13 2 9 (eCSharp 13 2 + eCSharp 13 9 + e12_12_13 13 2 9) (dCSharp 13 2) (dCSharp 13 9) (r2CoarseWit 13 2 9) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_10 : verifyR2BoxLazy 13 2 10 (eCSharp 13 2 + eCSharp 13 10 + e12_12_13 13 2 10) (dCSharp 13 2) (dCSharp 13 10) (r2CoarseWit 13 2 10) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_11 : verifyR2BoxLazy 13 2 11 (eCSharp 13 2 + eCSharp 13 11 + e12_12_13 13 2 11) (dCSharp 13 2) (dCSharp 13 11) (r2CoarseWit 13 2 11) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_12 : verifyR2BoxLazy 13 2 12 (eCSharp 13 2 + eCSharp 13 12 + e12_12_13 13 2 12) (dCSharp 13 2) (dCSharp 13 12) (r2CoarseWit 13 2 12) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_13 : verifyR2BoxLazy 13 2 13 (eCSharp 13 2 + eCSharp 13 13 + e12_12_13 13 2 13) (dCSharp 13 2) (dCSharp 13 13) (r2CoarseWit 13 2 13) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_14 : verifyR2BoxLazy 13 2 14 (eCSharp 13 2 + eCSharp 13 14 + e12_12_13 13 2 14) (dCSharp 13 2) (dCSharp 13 14) (r2CoarseWit 13 2 14) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_15 : verifyR2BoxLazy 13 2 15 (eCSharp 13 2 + eCSharp 13 15 + e12_12_13 13 2 15) (dCSharp 13 2) (dCSharp 13 15) (r2CoarseWit 13 2 15) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_16 : verifyR2BoxLazy 13 2 16 (eCSharp 13 2 + eCSharp 13 16 + e12_12_13 13 2 16) (dCSharp 13 2) (dCSharp 13 16) (r2CoarseWit 13 2 16) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_17 : verifyR2BoxLazy 13 2 17 (eCSharp 13 2 + eCSharp 13 17 + e12_12_13 13 2 17) (dCSharp 13 2) (dCSharp 13 17) (r2CoarseWit 13 2 17) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_18 : verifyR2BoxLazy 13 2 18 (eCSharp 13 2 + eCSharp 13 18 + e12_12_13 13 2 18) (dCSharp 13 2) (dCSharp 13 18) (r2CoarseWit 13 2 18) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_19 : verifyR2BoxLazy 13 2 19 (eCSharp 13 2 + eCSharp 13 19 + e12_12_13 13 2 19) (dCSharp 13 2) (dCSharp 13 19) (r2CoarseWit 13 2 19) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_20 : verifyR2BoxLazy 13 2 20 (eCSharp 13 2 + eCSharp 13 20 + e12_12_13 13 2 20) (dCSharp 13 2) (dCSharp 13 20) (r2CoarseWit 13 2 20) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_21 : verifyR2BoxLazy 13 2 21 (eCSharp 13 2 + eCSharp 13 21 + e12_12_13 13 2 21) (dCSharp 13 2) (dCSharp 13 21) (r2CoarseWit 13 2 21) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2c_13_2_22 : verifyR2BoxLazy 13 2 22 (eCSharp 13 2 + eCSharp 13 22 + e12_12_13 13 2 22) (dCSharp 13 2) (dCSharp 13 22) (r2CoarseWit 13 2 22) = true := by decide
lemma ok_r2_13_2 : checkR2ForMD1 13 2 = true := by
  unfold checkR2ForMD1; apply all_range_of_forall; intro off hoff; interval_cases off
  · change (if !r2IsFine 13 2 2 then _ else _) = true
    have hf : (!r2IsFine 13 2 2) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 13 2 = 6 := by decide
    have hw1' : w1 ≤ 6 := by omega
    interval_cases w1
    · exact ok_r2f_13_2_2_0
    · exact ok_r2f_13_2_2_1
    · exact ok_r2f_13_2_2_2
    · exact ok_r2f_13_2_2_3
    · exact ok_r2f_13_2_2_4
    · exact ok_r2f_13_2_2_5
    · exact ok_r2f_13_2_2_6
  · change (if !r2IsFine 13 2 3 then _ else _) = true
    have hf : (!r2IsFine 13 2 3) = false := by decide
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    apply all_range_of_forall; intro w1 hw1
    have hdm : dCSharp 13 2 = 6 := by decide
    have hw1' : w1 ≤ 6 := by omega
    interval_cases w1
    · exact ok_r2f_13_2_3_0
    · exact ok_r2f_13_2_3_1
    · exact ok_r2f_13_2_3_2
    · exact ok_r2f_13_2_3_3
    · exact ok_r2f_13_2_3_4
    · exact ok_r2f_13_2_3_5
    · exact ok_r2f_13_2_3_6
  · change (if !r2IsFine 13 2 4 then _ else _) = true
    have hf : (!r2IsFine 13 2 4) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_4
  · change (if !r2IsFine 13 2 5 then _ else _) = true
    have hf : (!r2IsFine 13 2 5) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_5
  · change (if !r2IsFine 13 2 6 then _ else _) = true
    have hf : (!r2IsFine 13 2 6) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_6
  · change (if !r2IsFine 13 2 7 then _ else _) = true
    have hf : (!r2IsFine 13 2 7) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_7
  · change (if !r2IsFine 13 2 8 then _ else _) = true
    have hf : (!r2IsFine 13 2 8) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_8
  · change (if !r2IsFine 13 2 9 then _ else _) = true
    have hf : (!r2IsFine 13 2 9) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_9
  · change (if !r2IsFine 13 2 10 then _ else _) = true
    have hf : (!r2IsFine 13 2 10) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_10
  · change (if !r2IsFine 13 2 11 then _ else _) = true
    have hf : (!r2IsFine 13 2 11) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_11
  · change (if !r2IsFine 13 2 12 then _ else _) = true
    have hf : (!r2IsFine 13 2 12) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_12
  · change (if !r2IsFine 13 2 13 then _ else _) = true
    have hf : (!r2IsFine 13 2 13) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_13
  · change (if !r2IsFine 13 2 14 then _ else _) = true
    have hf : (!r2IsFine 13 2 14) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_14
  · change (if !r2IsFine 13 2 15 then _ else _) = true
    have hf : (!r2IsFine 13 2 15) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_15
  · change (if !r2IsFine 13 2 16 then _ else _) = true
    have hf : (!r2IsFine 13 2 16) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_16
  · change (if !r2IsFine 13 2 17 then _ else _) = true
    have hf : (!r2IsFine 13 2 17) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_17
  · change (if !r2IsFine 13 2 18 then _ else _) = true
    have hf : (!r2IsFine 13 2 18) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_18
  · change (if !r2IsFine 13 2 19 then _ else _) = true
    have hf : (!r2IsFine 13 2 19) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_19
  · change (if !r2IsFine 13 2 20 then _ else _) = true
    have hf : (!r2IsFine 13 2 20) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_20
  · change (if !r2IsFine 13 2 21 then _ else _) = true
    have hf : (!r2IsFine 13 2 21) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_21
  · change (if !r2IsFine 13 2 22 then _ else _) = true
    have hf : (!r2IsFine 13 2 22) = true := by decide
    simp only [hf, ↓reduceIte]; exact ok_r2c_13_2_22
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2_13_3 : checkR2ForMD1 13 3 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2_13_4 : checkR2ForMD1 13 4 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2_13_5 : checkR2ForMD1 13 5 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2_13_6 : checkR2ForMD1 13 6 = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
lemma ok_r2_13_7 : checkR2ForMD1 13 7 = true := by decide

lemma all_r2_ok (m d1 : ℕ) (hm1 : 12 ≤ m) (hm2 : m ≤ 13) (hd1 : 1 ≤ d1) (hd7 : d1 ≤ 7) :
    checkR2ForMD1 m d1 = true := by
  interval_cases m <;> interval_cases d1
  · exact ok_r2_12_1
  · exact ok_r2_12_2
  · exact ok_r2_12_3
  · exact ok_r2_12_4
  · exact ok_r2_12_5
  · exact ok_r2_12_6
  · exact ok_r2_12_7
  · exact ok_r2_13_1
  · exact ok_r2_13_2
  · exact ok_r2_13_3
  · exact ok_r2_13_4
  · exact ok_r2_13_5
  · exact ok_r2_13_6
  · exact ok_r2_13_7

end H12R2Certs

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro m hm1 hm2 d1 d2 hd1 hd7 hd12 hdhi
  have h1 := H12R2Certs.all_r2_ok m d1 hm1 hm2 hd1 hd7
  unfold H12R2Certs.checkR2ForMD1 H12R2Certs.checkR2FineW1 at h1
  have h2 := List.all_eq_true.mp h1 (d2 - d1) (List.mem_range.mpr (by omega))
  rw [show d1 + (d2 - d1) = d2 by omega] at h2
  refine ⟨H12R2Certs.r2IsFine m d1 d2, fun W1 W2 hW1 hW2 hord => ?_⟩
  cases hf : H12R2Certs.r2IsFine m d1 d2
  · simp only [hf, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    exact ⟨H12R2Certs.r2CoarseWit m d1 d2, H12R2Certs.verifyR2Box_of_lazy _ _ _ _ _ _ _ h2⟩
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    have hW1' : W1 ≤ H12R2Certs.dCSharp m d1 := hW1
    have hW2' : W2 ≤ H12R2Certs.dCSharp m d2 := hW2
    have h3 := List.all_eq_true.mp h2 W1 (List.mem_range.mpr (by omega))
    have h4 := List.all_eq_true.mp h3 W2 (List.mem_range.mpr (by omega))
    have hno : ¬ (d1 = d2 ∧ W2 < W1) := by intro ⟨heq, hlt⟩; have := hord heq; omega
    simp only [hno, ↓reduceIte] at h4
    exact ⟨H12R2Certs.r2FineWit m d1 d2 W1 W2, H12R2Certs.verifyR2Box_of_lazy _ _ _ _ _ _ _ h4⟩
