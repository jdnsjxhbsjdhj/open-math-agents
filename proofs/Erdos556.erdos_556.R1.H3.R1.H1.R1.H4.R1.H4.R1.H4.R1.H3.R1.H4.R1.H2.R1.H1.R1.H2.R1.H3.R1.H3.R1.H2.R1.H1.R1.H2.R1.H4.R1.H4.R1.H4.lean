import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1

namespace H12R1Stg_b13_1_6_s0

open SimpleGraph Finset
open Sum (inl inr)
open scoped Classical

private def phi1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.image u).max.getD 0)

private def phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)

private noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

private def Top2CoreEngine : Prop :=
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min → 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi2 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 4 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        (∀ x y : (K : Set (Fin a ⊕ Fin b)), x ≠ y →
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
        phi2 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → 2 * D ≤ u_min →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (u : Fin a ⊕ Fin b → ℕ) (K E : Finset (Fin a ⊕ Fin b)),
        E ⊆ K → 3 ≤ (K \ E).card → (∀ v ∈ K, u_min ≤ u v) →
        (∀ v ∈ K, (E.filter (G.Adj v)).card ≤ 1) →
        phi2 K u < D * bipEdgesIn G K →
        phi2 (K \ E) (fun v => u v - D) < D * bipEdgesIn G (K \ E))

private def BipGHLM : Prop :=
  ∀ (a b : ℕ), 3 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ (x y : Fin a ⊕ Fin b), x ≠ y → ¬ G.Adj x y →
        let Gxy : SimpleGraph (Fin a ⊕ Fin b) := G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}
        (Gxy.Connected ∧ ∀ v : Fin a ⊕ Fin b, (Gxy.induce {w | w ≠ v}).Connected) →
        ∀ k : ℕ, 1 ≤ k →
          (∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
            k + 1 ≤ (Finset.univ.filter fun w : Fin a ⊕ Fin b => G.Adj v w).card) →
          ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < k →
            ∃ P : G.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j

private def JacksonVZ : Prop :=
  (∀ (m a b : ℕ), 5 ≤ m →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin a × Fin b =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if min a b ≤ m - 1 then a * b
        else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
        else (m - 1) * (a + b - (2 * m - 3))) ∧
  (∀ (m a b : ℕ), 5 ≤ m → m ≤ a → m ≤ b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (G.Connected ∧ ∀ v : Fin a ⊕ Fin b, (G.induce {w | w ≠ v}).Connected) →
      (∀ x : Fin a, (m + 3) / 2 ≤
        (Finset.univ.filter fun y : Fin b => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin b, (m + 3) / 2 ≤
        (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      ∃ k : ℕ, m ≤ k ∧ cycleGraph (2 * k) ⊑ G)

/- ### Auxiliary Computable Functions for `H1` and `H2` -/

private def dCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 ≤ d then 2
  else (2 * L) / (d + 3)

private def eCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))

private def alphaIv (u d : ℕ) : ℕ :=
  2 * (u / (d + 3)) + min 2 (u % (d + 3))

private def maxPairSumFloor (i j cap S_tot : ℕ) : ℕ :=
  if i = j then
    if i = 0 then 2 * cap else 2 * min cap (S_tot / i)
  else
    let lo := min i j
    let hi := max i j
    let v1 := min (2 * cap) ((2 * S_tot) / hi)
    let x2 := min cap (S_tot / lo)
    let y2 := min x2 ((S_tot - lo * x2) / (hi - lo))
    max v1 (x2 + y2)

private def bestPathMaxPairFloor (i1 i2 : ℕ) (rem : List ℕ) (cap S_tot : ℕ) : ℕ :=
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

private def zhCheckOk (a t y0 S_tot r_drop : ℕ) : Bool :=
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

private def missBound (q c d : ℕ) : ℕ :=
  let span := d + 3
  c * (span / q) + min c (span % q)

private def maxDfreeQR (L d q r : ℕ) : ℕ :=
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

private def minRForQ (L d q w : ℕ) : ℕ :=
  if w = 0 then 0
  else
    match (List.range q).find? (fun k => decide (w ≤ maxDfreeQR L d q (k + 1))) with
    | some k => k + 1
    | none => q

private def kappaWin (m d wa wb : ℕ) : ℕ :=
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

private def TradeoffAndZipperEngines : Prop :=
  -- (1) Cyclic Gap-Partition Sumset Theorem (powering exact Gap-DP tradeoffs on `ZMod L`)
  (∀ (L d k : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d → 1 ≤ k → k < L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ (S ×ˢ T).image (fun p => p.1 - p.2)) →
      ∃ gaps : List ℕ,
        gaps.length = S.card ∧
        gaps.sum = L ∧
        (∀ g ∈ gaps, g = 1 ∨ d + 2 ≤ g) ∧
        (∀ i : Fin gaps.length,
          gaps[i.val] = 1 → gaps[(i.val + 1) % gaps.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ≠ 1) ∧
        T.card ≤ (gaps.map fun g => alphaIv (g - k) d).sum) ∧
  -- (2) Theorem H3-4 Divisor-Kneser Window Cap (`kappaWin m d wa wb`)
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    let L := m + d
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      kappaWin m d S.card T.card ≤
        ((Finset.Icc 1 (m - 3)).filter (fun r => (r : ZMod L) ∈ D)).card) ∧
  -- (3) Unified Zipper-Hall & Dropped-Zipper-Hall Common-Neighbor Path Engine
  (∀ (a y0 t S_tot r_drop : ℕ),
    zhCheckOk a t y0 S_tot r_drop = true →
    ∀ G : SimpleGraph (Fin a ⊕ Fin y0),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin y0 => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y : Fin y0, t ≤ (Finset.univ.filter fun x : Fin a => G.Adj (Sum.inl x) (Sum.inr y)).card) →
      a * y0 ≤ (Finset.univ.filter fun p : Fin a × Fin y0 => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card + S_tot →
      ∀ (y1 y2 : Fin y0), y1 ≠ y2 →
        ∀ k : ℕ, 1 ≤ k → k ≤ a - r_drop →
          ∃ P : G.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k)

/- ### Auxiliary Computable Functions for `H3.R1.H3.R1` -/

private def minFcapD1 (L W0 : ℕ) : ℕ :=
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

private def minFcapD2 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let c1 := (4 * W0 - L + 2) / 3
    6 * c1 * c1 - 8 * c1

private def chordBound (m d W0 : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then min (eCSharp m d) (2 * L + ((m - 3) * L - minFcapD1 L W0) / 2)
  else if d = 2 then min (eCSharp m d) (2 * L + ((m - 4) * L - minFcapD2 L W0) / 2)
  else eCSharp m d

private def eC12_13 (m d W0 : ℕ) : ℕ :=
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

private def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j =>
        let t := j + 2
        ((mask >>> ((x + t) % L)) &&& 1 == 0)
    else true

private def popcntL (L mask : ℕ) : ℕ :=
  (List.range L).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0

private def exactMaxT (L d : ℕ) (forb : ℕ → Bool) (wS : ℕ) : ℕ :=
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  let sMasks := allDfree.filter fun m =>
    popcntL L m == wS && (wS == 0 || (m &&& 1 == 1))
  sMasks.foldl (fun best sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !forb ((s + L - t) % L) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    let bestT := allDfree.foldl (fun b tm =>
      if (tm &&& allowedT) == tm then max b (popcntL L tm) else b) 0
    max best bestT) 0

private def isCherry12_13 (m d W0 : ℕ) : Bool :=
  (m == 12 && d == 1 && (W0 == 5 || W0 == 6)) || (m == 13 && d == 1 && W0 == 6)

private def eDegen (a b t : ℕ) : ℕ :=
  let n := a + b
  let d0 := t - 1
  if n ≤ 2 * d0 then (n / 2) * ((n + 1) / 2) else d0 * (n - d0)

private def sideABound (s aS delta da MA MSA : ℕ) (env stA stA_in : List ℕ) (ojMY : ℕ) : ℕ :=
  let remA := s - aS
  let v_norm := (List.range (min da aS + 1)).foldl (fun acc da1 =>
    let da2 := da - da1
    if da2 ≤ remA then
      let aS2 := aS - da1
      let remA2 := remA - da2
      let v_in := if aS2 > 0 then env.getD MSA 0 + (aS2 - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0
      let v_out :=
        if (MSA = MA ∧ aS > 0) ∨ remA2 = 0 then remA2 * env.getD (min MA (stA.getD MA 0)) 0
        else env.getD MA 0 + (remA2 - 1) * env.getD (min MA (stA.getD MA 0)) 0
      max acc (v_in + v_out)
    else acc) 0
  let c_oj := env.getD (min MA ojMY) 0
  let n_hi := min (s - da) (s - delta)
  let n_lo := (s - da) - n_hi
  let v_oj := if n_hi = 0 then n_lo * c_oj else env.getD MA 0 + (n_hi - 1) * env.getD (min MA (stA.getD MA 0)) 0 + n_lo * c_oj
  min v_norm v_oj

private def sideYBoundTernary (big b1 b2 delta dy MY M1 M2 : ℕ)
    (env stY st1 st2 : List ℕ) (ojMA : ℕ) : ℕ :=
  let p1 := b1 - b2
  let p0 := big - b1
  let v_norm := (List.range (min dy b2 + 1)).foldl (fun acc1 dy2 =>
    let rem_d := dy - dy2
    (List.range (min rem_d p1 + 1)).foldl (fun acc2 dy1 =>
      let dy0 := rem_d - dy1
      if dy0 ≤ p0 then
        let n2 := b2 - dy2
        let n1 := p1 - dy1
        let n0 := p0 - dy0
        let v2 := if n2 > 0 then env.getD M2 0 + (n2 - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0
        let v1 :=
          if (M2 = M1 ∧ b2 > 0) ∨ n1 = 0 then n1 * env.getD (min M1 (st1.getD M1 0)) 0
          else env.getD M1 0 + (n1 - 1) * env.getD (min M1 (st1.getD M1 0)) 0
        let v0 :=
          if (M1 = MY ∧ b1 > 0) ∨ n0 = 0 then n0 * env.getD (min MY (stY.getD MY 0)) 0
          else env.getD MY 0 + (n0 - 1) * env.getD (min MY (stY.getD MY 0)) 0
        max acc2 (v2 + v1 + v0)
      else acc2) acc1) 0
  let c_oj := env.getD (min MY ojMA) 0
  let n_hi := min (big - dy) (big - delta)
  let n_lo := (big - dy) - n_hi
  let v_oj := if n_hi = 0 then n_lo * c_oj else env.getD MY 0 + (n_hi - 1) * env.getD (min MY (stY.getD MY 0)) 0 + n_lo * c_oj
  min v_norm v_oj

private def checkSwSplitTernaryLe (s big aS b1 b2 delta W0 req_max : ℕ) (fullS : Bool)
    (env stA stY oa oj_cap stA_in st1 st2 : List ℕ) (cap : ℕ) : Bool :=
  (List.range (W0 + 1)).all fun MA =>
    (List.range (W0 + 1)).all fun MY =>
      if req_max ≤ max MA MY ∧ MY ≤ oa.getD MA 0 ∧ MA ≤ oa.getD MY 0 then
        (List.range (min 2 s + 1)).all fun da =>
          let dy := 2 - da
          if dy ≤ big then
            let ojMY := oj_cap.getD MY W0
            let ojMA := oj_cap.getD MA W0
            (if aS = 0 then [0] else if aS = s then [MA] else List.range (MA + 1)).all fun MSA =>
              let vA := sideABound s aS delta da MA MSA env stA stA_in ojMY
              (if b1 = 0 then [0] else if b1 = big then [MY] else List.range (MY + 1)).all fun M1 =>
                (if b2 = 0 then [0] else if b2 = b1 then [M1] else List.range (M1 + 1)).all fun M2 =>
                  if !fullS || aS = 0 || b2 = 0 || (M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0) then
                    decide (vA + sideYBoundTernary big b1 b2 delta dy MY M1 M2 env stY st1 st2 ojMA ≤ cap)
                  else true
          else true
      else true

private def checkSwDualTernaryLe (s big aS b1 b2 delta W0 req_max : ℕ) (fullS : Bool)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 st2 : List ℕ) (eD rhs : ℕ) : Bool :=
  if rhs < eD then false
  else
    let rem := rhs - eD
    (decide (B1 ≤ rem) && checkSwSplitTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 stA stY oa oj_cap stA_in st1 st2 (rem - B1)) ||
    (!(B1 == B2 && env1 == env2) && decide (B2 ≤ rem) &&
      checkSwSplitTernaryLe s big aS b1 b2 delta W0 req_max fullS env2 stA stY oa oj_cap stA_in st1 st2 (rem - B2))

private def listMin (a b : List ℕ) : List ℕ :=
  (List.range (min a.length b.length)).map fun i => min (a.getD i 0) (b.getD i 0)

private def Case1PairWitEngine : Prop :=
  (∀ {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (t : ℕ) (ht : 1 ≤ t),
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (H.Adj v)).card) ∧
      (S.Nonempty → bipEdgesIn H Finset.univ ≤ bipEdgesIn H S + (t - 1) * (a + b - S.card)) ∧
      (S = ∅ → bipEdgesIn H Finset.univ ≤ eDegen a b t)) ∧
  (∀ {a b t : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ht2 : 2 ≤ t) (htb : t ≤ b) (h2t : a + 2 ≤ 2 * t)
    (hdegA : ∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin b, t ≤ (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y)).card),
    H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected) ∧
  (∀ {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (Sum.inl x) (Sum.inr y))
    {y1 y2 : Fin b} (hy1 : y1 ∈ SB) (hy2 : y2 ∈ SB) (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card) (hkB : k ≤ SB.card - 1),
    ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k) ∧
  (∀ {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (Sum.inl x) (Sum.inr y))
    {x1 x2 : Fin a} (hx1 : x1 ∈ SA) (hx2 : x2 ∈ SA) (hx12 : x1 ≠ x2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card - 1) (hkB : k ≤ SB.card),
    ∃ P : H.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * k) ∧
  (∀ {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ha6 : 6 ≤ a) (hb : 2 * a - 1 ≤ b)
    (hdegA : ∀ x : Fin a, a - 1 ≤ (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin b, a - 1 ≤ (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y)).card)
    {y1 y2 : Fin b} (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hka : k ≤ a - 1),
    ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k) ∧
  (∀ {s big delta W0 req_max cap : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {wY : Fin big → ℕ} {costA : Fin s → ℕ} {costY : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env stA stY oa oj_cap stA_in st1 st2 : List ℕ) (fullS : Bool)
    (hcostA : ∀ x, costA x ≤ env.getD (wA x) 0)
    (hcostY : ∀ y, costY y ≤ env.getD (wY y) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (hfullS : fullS = true → ∀ x ∈ SA, ∀ y ∈ S2, H.Adj (Sum.inl x) (Sum.inr y))
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (hchk : checkSwSplitTernaryLe s big SA.card S1.card S2.card delta W0 req_max fullS env stA stY oa oj_cap stA_in st1 st2 cap = true),
    (∑ x ∈ Finset.univ \ DA, costA x) + (∑ y ∈ Finset.univ \ DY, costY y) ≤ cap)

/- ### Shared Micro Core Engine (`K` decomposition, `BipGHLM`, `Zipper-Hall`, `exactMaxT` tables, `Kneser` cliques) -/
private lemma bipEdgesIn_univ_eq {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b)) :
    bipEdgesIn G Finset.univ =
      (Finset.univ.filter fun p : Fin a × Fin b => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  unfold bipEdgesIn; simp only [Finset.mem_univ, true_and]
private lemma bip_walk_parity {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {u v : Fin a ⊕ Fin b} (P : G.Walk u v) :
    (u.isLeft = v.isLeft ↔ P.length % 2 = 0) := by
  induction P with
  | nil => simp
  | @cons x y z hxy Q ih =>
    have hneq : x.isLeft ≠ y.isLeft := by
      rcases hbip x y hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> cases x <;> cases y <;> simp_all
    simp only [SimpleGraph.Walk.length_cons]
    cases hx : x.isLeft <;> cases hy : y.isLeft <;> cases hz : z.isLeft <;> simp_all <;> omega
private lemma walk_len_le_two_sides {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {u v : Fin a ⊕ Fin b} (P : G.Walk u v) (hP : P.IsPath) :
    (u.isLeft → v.isLeft → P.length ≤ 2 * (a - 1) ∧ P.length ≤ 2 * b) ∧
    (u.isRight → v.isRight → P.length ≤ 2 * a ∧ P.length ≤ 2 * (b - 1)) ∧
    (u.isLeft ≠ v.isLeft → P.length ≤ 2 * a - 1 ∧ P.length ≤ 2 * b - 1) := by
  have hnodup : P.support.Nodup := hP.support_nodup
  have hlen_s : P.support.length = P.length + 1 := SimpleGraph.Walk.length_support P
  let L_list := P.support.filter fun z => z.isLeft
  let R_list := P.support.filter fun z => z.isRight
  have hL_le : L_list.length ≤ a := by
    have hnd : L_list.Nodup := hnodup.filter _
    let f : Fin a ⊕ Fin b → Finset (Fin a) := fun z => match z with | Sum.inl x => {x} | Sum.inr _ => ∅
    have hsub : L_list.toFinset ⊆ Finset.univ.image Sum.inl := by
      intro z hz; rw [List.mem_toFinset, List.mem_filter] at hz
      cases z with
      | inl x => exact Finset.mem_image_of_mem Sum.inl (Finset.mem_univ x)
      | inr y => simp at hz
    calc L_list.length = L_list.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ.image Sum.inl : Finset (Fin a ⊕ Fin b)).card := Finset.card_le_card hsub
      _ ≤ a := Finset.card_image_le.trans (by simp)
  have hR_le : R_list.length ≤ b := by
    have hnd : R_list.Nodup := hnodup.filter _
    have hsub : R_list.toFinset ⊆ Finset.univ.image Sum.inr := by
      intro z hz; rw [List.mem_toFinset, List.mem_filter] at hz
      cases z with
      | inl x => simp at hz
      | inr y => exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ y)
    calc R_list.length = R_list.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (Finset.univ.image Sum.inr : Finset (Fin a ⊕ Fin b)).card := Finset.card_le_card hsub
      _ ≤ b := Finset.card_image_le.trans (by simp)
  have hcount : ∀ {x y : Fin a ⊕ Fin b} (Q : G.Walk x y),
      (x.isLeft → (Q.support.filter (·.isLeft)).length = Q.length / 2 + 1 ∧
                  (Q.support.filter (·.isRight)).length = (Q.length + 1) / 2) ∧
      (x.isRight → (Q.support.filter (·.isLeft)).length = (Q.length + 1) / 2 ∧
                   (Q.support.filter (·.isRight)).length = Q.length / 2 + 1) := by
    intro x y Q; induction Q with
    | @nil x0 =>
      constructor <;> intro h <;> cases x0 <;> simp [List.filter] at h ⊢
    | @cons x0 y0 z0 hxy Q ih =>
      rcases hbip x0 y0 hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hyr : y0.isRight = true := hy
        have hyl : y0.isLeft = false := by cases y0 <;> simp_all
        have hxr : x0.isRight = false := by cases x0 <;> simp_all
        have hih := ih.2 hyr
        constructor
        · intro _; simp only [SimpleGraph.Walk.support_cons, List.filter_cons, hx, hxr, ↓reduceIte,
            Bool.false_eq_true, List.length_cons, SimpleGraph.Walk.length_cons]
          omega
        · intro h; rw [hxr] at h; cases h
      · have hyl : y0.isLeft = true := hy
        have hxr : x0.isRight = true := hx
        have hxl : x0.isLeft = false := by cases x0 <;> simp_all
        have hih := ih.1 hyl
        constructor
        · intro h; rw [hxl] at h; cases h
        · intro _; simp only [SimpleGraph.Walk.support_cons, List.filter_cons, hxl, hxr, ↓reduceIte,
            Bool.false_eq_true, List.length_cons, SimpleGraph.Walk.length_cons]
          omega
  have hpar := bip_walk_parity hbip P
  refine ⟨?_, ?_, ?_⟩
  · intro hul hvl
    have hev : P.length % 2 = 0 := hpar.mp (by rw [hul, hvl])
    have hc := (hcount P).1 hul
    change L_list.length = P.length / 2 + 1 ∧ R_list.length = (P.length + 1) / 2 at hc
    omega
  · intro hur hvr
    have hul : u.isLeft = false := by cases u <;> simp_all
    have hvl : v.isLeft = false := by cases v <;> simp_all
    have hev : P.length % 2 = 0 := hpar.mp (by rw [hul, hvl])
    have hc := (hcount P).2 hur
    change L_list.length = (P.length + 1) / 2 ∧ R_list.length = P.length / 2 + 1 at hc
    omega
  · intro hneq
    have hodd : P.length % 2 = 1 := by
      have hne0 : P.length % 2 ≠ 0 := fun h0 => hneq (hpar.mpr h0)
      omega
    by_cases hul : u.isLeft = true
    · have hc := (hcount P).1 hul
      change L_list.length = P.length / 2 + 1 ∧ R_list.length = (P.length + 1) / 2 at hc
      omega
    · have hur : u.isRight = true := by cases u <;> simp_all
      have hc := (hcount P).2 hur
      change L_list.length = (P.length + 1) / 2 ∧ R_list.length = P.length / 2 + 1 at hc
      omega
/-- Extract a typed bipartite subgraph `H : SimpleGraph (Fin aK ⊕ Fin bK)` from any subset `K`. -/
private lemma extract_bip_sub {aR bR : ℕ} (R : SimpleGraph (Fin aR ⊕ Fin bR))
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (K : Finset (Fin aR ⊕ Fin bR)) :
    let KA : Finset (Fin aR) := Finset.univ.filter fun x => Sum.inl x ∈ K
    let KY : Finset (Fin bR) := Finset.univ.filter fun y => Sum.inr y ∈ K
    ∃ (H : SimpleGraph (Fin KA.card ⊕ Fin KY.card))
      (emb : (Fin KA.card ⊕ Fin KY.card) ≃ (K : Set (Fin aR ⊕ Fin bR))),
      (∀ u v, H.Adj u v ↔ R.Adj (emb u).val (emb v).val) ∧
      (∀ u, (emb u).val.isLeft ↔ u.isLeft) ∧
      (∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      K.card = KA.card + KY.card ∧
      bipEdgesIn R K = (Finset.univ.filter fun p : Fin KA.card × Fin KY.card => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ∧
      (∀ u : Fin KA.card ⊕ Fin KY.card,
        (Finset.univ.filter fun w => H.Adj u w).card = (K.filter (R.Adj (emb u).val)).card) ∧
      (∀ x : Fin KA.card,
        (Finset.univ.filter fun y : Fin KY.card => H.Adj (Sum.inl x) (Sum.inr y)).card =
        (K.filter (R.Adj (emb (Sum.inl x)).val)).card) ∧
      (∀ y : Fin KY.card,
        (Finset.univ.filter fun x : Fin KA.card => H.Adj (Sum.inl x) (Sum.inr y)).card =
        (K.filter (R.Adj (emb (Sum.inr y)).val)).card) := by
  intro KA KY
  let eA : Fin KA.card ≃ {x : Fin aR // x ∈ KA} := KA.equivFin.symm
  let eY : Fin KY.card ≃ {y : Fin bR // y ∈ KY} := KY.equivFin.symm
  let emb : (Fin KA.card ⊕ Fin KY.card) ≃ (K : Set (Fin aR ⊕ Fin bR)) :=
    { toFun := fun v => match v with
        | Sum.inl x => ⟨Sum.inl (eA x).1, (Finset.mem_filter.mp (eA x).2).2⟩
        | Sum.inr y => ⟨Sum.inr (eY y).1, (Finset.mem_filter.mp (eY y).2).2⟩
      invFun := fun ⟨z, hz⟩ => match z, hz with
        | Sum.inl x, hx => Sum.inl (eA.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        | Sum.inr y, hy => Sum.inr (eY.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩)
      left_inv := fun v => by
        cases v with
        | inl x => simp
        | inr y => simp
      right_inv := fun ⟨z, hz⟩ => by
        cases z with
        | inl x => simp
        | inr y => simp }
  let H : SimpleGraph (Fin KA.card ⊕ Fin KY.card) :=
    { Adj := fun u v => R.Adj (emb u).val (emb v).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v h; have h1 := hRb (emb u).val (emb v).val h; cases u <;> cases v <;> exact h1
  have hKcard : K.card = KA.card + KY.card := by
    have h1 := Fintype.card_congr emb
    simp only [Fintype.card_sum, Fintype.card_fin] at h1
    exact (Fintype.card_coe K).symm.trans h1.symm
  have hE : bipEdgesIn R K = (Finset.univ.filter fun p : Fin KA.card × Fin KY.card => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
    unfold bipEdgesIn; symm
    refine Finset.card_bij (fun p _ => ((eA p.1).1, (eY p.2).1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(Finset.mem_filter.mp (eA p.1).2).2, (Finset.mem_filter.mp (eY p.2).2).2, hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst h))) (eY.injective (Subtype.ext (congrArg Prod.snd h)))
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(eA.symm ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩⟩,
               eY.symm ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1⟩⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change R.Adj (Sum.inl (eA (eA.symm _)).1) (Sum.inr (eY (eY.symm _)).1)
        rw [eA.apply_symm_apply, eY.apply_symm_apply]; exact hq.2.2
      · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eY.apply_symm_apply _))
  have hdeg : ∀ u : Fin KA.card ⊕ Fin KY.card,
      (Finset.univ.filter fun w => H.Adj u w).card = (K.filter (R.Adj (emb u).val)).card := by
    intro u
    refine Finset.card_bij (fun w _ => (emb w).val) ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨(emb w).2, hw⟩
    · intro w1 _ w2 _ h; exact emb.injective (Subtype.ext h)
    · intro z hz; rw [Finset.mem_filter] at hz
      refine ⟨emb.symm ⟨z, hz.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val (emb.apply_symm_apply _)⟩
      change R.Adj (emb u).val (emb (emb.symm ⟨z, hz.1⟩)).val
      rw [emb.apply_symm_apply]; exact hz.2
  refine ⟨H, emb, fun _ _ => Iff.rfl, fun u => by cases u <;> rfl, hHb, hKcard, hE, hdeg, ?_, ?_⟩
  · intro x; rw [← hdeg (Sum.inl x)]
    refine Finset.card_bij (fun y _ => Sum.inr y) (fun y hy => by simpa using hy) (fun _ _ _ _ h => Sum.inr.inj h) ?_
    intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    cases w with
    | inl x' => exfalso; rcases hHb _ _ hw with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
    | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  · intro y; rw [← hdeg (Sum.inr y)]
    refine Finset.card_bij (fun x _ => Sum.inl x) (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.symm)
      (fun _ _ _ _ h => Sum.inl.inj h) ?_
    intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    cases w with
    | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.symm⟩, rfl⟩
    | inr y' => exfalso; rcases hHb _ _ hw with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
/-- Transport 2-connectivity across a graph isomorphism `emb : H ≃g R.induce K`. -/
private lemma two_conn_of_iso {a b aR bR : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {K : Finset (Fin aR ⊕ Fin bR)}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (emb : (Fin a ⊕ Fin b) ≃ (K : Set (Fin aR ⊕ Fin bR)))
    (hadj : ∀ u v, H.Adj u v ↔ R.Adj (emb u).val (emb v).val)
    (hc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (h2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) :
    H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected := by
  let iso : H ≃g R.induce (K : Set (Fin aR ⊕ Fin bR)) :=
    { toEquiv := emb, map_rel_iff' := fun {u v} => (hadj u v).symm }
  constructor
  · haveI : Nonempty (Fin a ⊕ Fin b) := by obtain ⟨z⟩ := hc.nonempty; exact ⟨emb.symm z⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨P⟩ := hc (emb u) (emb v)
    exact ⟨(P.map iso.symm.toHom).copy (emb.symm_apply_apply u) (emb.symm_apply_apply v)⟩
  · intro v
    haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := by
      obtain ⟨⟨z, hz⟩⟩ := (h2c (emb v)).nonempty
      exact ⟨⟨emb.symm z, fun h => hz (by rw [← h, emb.apply_symm_apply])⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ => ?_⟩
    have hu' : emb u ≠ emb v := fun h => hu (emb.injective h)
    have hw' : emb w ≠ emb v := fun h => hw (emb.injective h)
    obtain ⟨P⟩ := h2c (emb v) ⟨emb u, hu'⟩ ⟨emb w, hw'⟩
    let hom : (R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ emb v} →g H.induce {q | q ≠ v} :=
      { toFun := fun ⟨z, hz⟩ => ⟨emb.symm z, fun h => hz (by rw [← h, emb.apply_symm_apply])⟩
        map_rel' := fun {z1 z2} h => (hadj _ _).mpr (by simpa [emb.apply_symm_apply] using h) }
    exact ⟨(P.map hom).copy (Subtype.ext (emb.symm_apply_apply u)) (Subtype.ext (emb.symm_apply_apply w))⟩
/-- Apply `BipGHLM` in a 2-connected bipartite graph `H` to get `delta - 1` consecutive paths
between any distinct `x, y` (same-side, opp-side non-adj, OR opp-side adj by deleting edge `xy`!). -/
private lemma bipghlm_in_2conn {a b delta : ℕ} (hghlm : BipGHLM)
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h2c : H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected)
    (hd : 2 ≤ delta)
    (hdeg : ∀ v : Fin a ⊕ Fin b, delta ≤ (Finset.univ.filter fun w => H.Adj v w).card)
    (h3 : 3 ≤ a + b) (x y : Fin a ⊕ Fin b) (hxy : x ≠ y) :
    ∃ ℓ : ℕ, 2 ≤ ℓ ∧ ∀ j : ℕ, j < delta - 1 →
      ∃ P : H.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j := by
  let H' : SimpleGraph (Fin a ⊕ Fin b) :=
    { Adj := fun u v => H.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
      symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (by tauto)⟩⟩
      loopless := ⟨fun u ⟨h1, _⟩ => h1.ne rfl⟩ }
  have hH'b : ∀ u v, H'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) :=
    fun u v h => hHb u v h.1
  have hnotadj : ¬ H'.Adj x y := fun h => h.2 (Or.inl ⟨rfl, rfl⟩)
  have hsup_eq : H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := by
    ext u v; simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, H']
    by_cases h : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · have hne : u ≠ v := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      simp [h, hne]
    · simp [h]
  have h2c_sup : (H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Connected ∧
      ∀ v : Fin a ⊕ Fin b, ((H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {w | w ≠ v}).Connected := by
    rw [hsup_eq]
    have hle : H ≤ H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := le_sup_left
    constructor
    · haveI : Nonempty (Fin a ⊕ Fin b) := h2c.1.nonempty
      refine ⟨fun u v => ?_⟩
      obtain ⟨P⟩ := h2c.1 u v
      exact ⟨P.map (SimpleGraph.Hom.ofLE hle)⟩
    · intro v
      haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := (h2c.2 v).nonempty
      refine ⟨fun u w => ?_⟩
      obtain ⟨P⟩ := h2c.2 v u w
      let hom : H.induce {w | w ≠ v} →g (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).induce {w | w ≠ v} :=
        { toFun := id, map_rel' := fun h => hle h }
      exact ⟨P.map hom⟩
  have hdeg' : ∀ v : Fin a ⊕ Fin b, v ≠ x → v ≠ y →
      (delta - 1) + 1 ≤ (Finset.univ.filter fun w => H'.Adj v w).card := by
    intro v hvx hvy
    have heq : (Finset.univ.filter fun w => H'.Adj v w) = (Finset.univ.filter fun w => H.Adj v w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, H']
      exact ⟨fun h => h.1, fun h => ⟨h, fun hc => by rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction⟩⟩
    rw [heq]; have := hdeg v; omega
  obtain ⟨ℓ, hℓ2, hpaths⟩ := hghlm a b h3 H' hH'b x y hxy hnotadj h2c_sup (delta - 1) (by omega)
    (fun v hvx hvy => by convert hdeg' v hvx hvy)
  refine ⟨ℓ, hℓ2, fun j hj => ?_⟩
  obtain ⟨P, hPp, hPl⟩ := hpaths j hj
  let hom : H' →g H := { toFun := id, map_rel' := fun h => h.1 }
  exact ⟨P.map hom, hPp.map Function.injective_id, by rw [SimpleGraph.Walk.length_map, hPl]⟩
/-- Helper: `exactMaxT` lookup for same-side `k` consecutive even paths `2*l0 .. 2*(l0+k-1)` with `l0 ∈ [l0_min, l0_max]`. -/
private def checkSameTradeTable (m d W k l0_min l0_max : ℕ) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    (List.range (l0_max + 1 - l0_min)).all fun di =>
      let l0 := l0_min + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      decide (min W (exactMaxT L d forb wS) ≤ tbl.getD wS 0)
private lemma same_trade_of_table {a b m d W k l0_min l0_max : ℕ}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hw : ∀ v, w v ≤ W)
    (htrade : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x))
    (tbl : List ℕ) (hchk : checkSameTradeTable m d W k l0_min l0_max tbl = true)
    {x y : Fin a ⊕ Fin b} (hxy : x ≠ y) (hsame : x.isLeft = y.isLeft)
    (hwx : w x < tbl.length)
    (l0 : ℕ) (hl1 : l0_min ≤ l0) (hl2 : l0 ≤ l0_max) (_hl_pos : 1 ≤ l0)
    (hpaths : ∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j)) :
    w y ≤ tbl.getD (w x) 0 := by
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      (List.range k).any fun j =>
        let len := l0 + j
        decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
  have h1 : w y ≤ exactMaxT L d forb (w x) := by
    refine htrade x y hxy hsame forb ?_
    intro r _ hfr
    dsimp only [forb] at hfr
    rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hfr2⟩ := hfr; rw [List.mem_range] at hdh
    rw [List.any_eq_true] at hfr2; obtain ⟨j, hj, hdec⟩ := hfr2; rw [List.mem_range] at hj
    rw [decide_eq_true_eq] at hdec
    exact ⟨m + dh, by omega, by omega, l0 + j, hdec.1, hdec.2, hpaths j hj⟩
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr hwx))
    (l0 - l0_min) (List.mem_range.mpr (by omega))
  have hdi : l0_min + (l0 - l0_min) = l0 := by omega
  simp only [hdi, decide_eq_true_eq] at h2
  exact (le_min (hw y) h1).trans h2
/-- Helper: `exactMaxT` lookup for opposite-side `k` consecutive odd paths `2*l0-1 .. 2*(l0+k-1)-1`
(plus optional length-1 edge if `hasEdge = true`), symmetric in both directions (`w y ≤ tbl[w x]` AND `w x ≤ tbl[w y]`). -/
private def checkOppTradeTable (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    (List.range (l0_max + 1 - l0_min)).all fun di =>
      let l0 := l0_min + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
      decide (min W (exactMaxT L d forb wS) ≤ tbl.getD wS 0 ∧
              min W (exactMaxT L d (fun r => forb ((L - r) % L)) wS) ≤ tbl.getD wS 0)
private lemma opp_trade_of_table {a b m d W k l0_min l0_max : ℕ} {hasEdge : Bool}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hw : ∀ v, w v ≤ W)
    (htrade : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (m + d) d forb (w x) ∧
        w x ≤ exactMaxT (m + d) d (fun r => forb ((m + d - r) % (m + d))) (w y))
    (tbl : List ℕ) (hchk : checkOppTradeTable m d W k l0_min l0_max hasEdge tbl = true)
    {x y : Fin a ⊕ Fin b} (hxl : x.isLeft) (hyr : y.isRight)
    (hwx : w x < tbl.length) (hwy : w y < tbl.length)
    (hadj : hasEdge = true → R.Adj x y)
    (l0 : ℕ) (hl1 : l0_min ≤ l0) (hl2 : l0 ≤ l0_max) (_hl_pos : 1 ≤ l0)
    (hpaths : ∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1) :
    w y ≤ tbl.getD (w x) 0 ∧ w x ≤ tbl.getD (w y) 0 := by
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
      (List.range k).any fun j =>
        let len := l0 + j
        decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
  have h1 := htrade x y hxl hyr forb (by
    intro r _ hfr; dsimp only [forb] at hfr
    rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hfr2⟩ := hfr; rw [List.mem_range] at hdh
    rw [Bool.or_eq_true] at hfr2
    rcases hfr2 with hedge | hpath
    · cases hhe : hasEdge
      · rw [hhe] at hedge; simp at hedge
      · rw [hhe] at hedge; simp only [↓reduceIte, decide_eq_true_eq] at hedge
        exact ⟨m + dh, by omega, by omega, 1, le_refl 1, hedge,
          SimpleGraph.Walk.cons (hadj hhe) SimpleGraph.Walk.nil,
          by simp [SimpleGraph.Walk.isPath_def, (hadj hhe).ne], rfl⟩
    · rw [List.any_eq_true] at hpath; obtain ⟨j, hj, hdec⟩ := hpath; rw [List.mem_range] at hj
      rw [decide_eq_true_eq] at hdec
      exact ⟨m + dh, by omega, by omega, l0 + j, hdec.1, hdec.2, hpaths j hj⟩)
  have hdi : l0_min + (l0 - l0_min) = l0 := by omega
  have h2x := List.all_eq_true.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr hwx))
    (l0 - l0_min) (List.mem_range.mpr (by omega))
  have h2y := List.all_eq_true.mp (List.all_eq_true.mp hchk (w y) (List.mem_range.mpr hwy))
    (l0 - l0_min) (List.mem_range.mpr (by omega))
  simp only [hdi, decide_eq_true_eq] at h2x h2y
  exact ⟨(le_min (hw y) h1.1).trans h2x.1, (le_min (hw x) h1.2).trans h2y.2⟩
/-- Kneser clique excess verifier: checks that every `(a, b) ∈ [0..W1] × [0..W2]` with `a + b > Wkn`
lies in some clique of mutually `exactKneserFullForb`-incompatible pairs, and sums max excess per clique. -/
private lemma cycle_of_path_and_adj {V : Type*} {G : SimpleGraph V}
    {x y : V} (hxy : G.Adj x y) (k : ℕ) (hk : 2 ≤ k)
    (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length = 2 * k - 1) :
    cycleGraph (2 * k) ⊑ G := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  have hsup_len : P.support.length = 2 * k := by rw [SimpleGraph.Walk.length_support, hlen]; omega
  let f : Fin (2 * k) → V := fun i => P.getVert i.val
  have hfinj : Function.Injective f := by
    intro i j hij
    have hnd := hP.support_nodup
    have h1 : P.support[i.val]'(by omega) = P.support[j.val]'(by omega) := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega : i.val ≤ P.length),
          ← SimpleGraph.Walk.getVert_eq_support_getElem P (by omega : j.val ≤ P.length)]
      exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h1)
  have hf0 : f ⟨0, by omega⟩ = x := SimpleGraph.Walk.getVert_zero P
  have hflast : f ⟨2 * k - 1, by omega⟩ = y := by
    simp only [f, ← hlen]; exact SimpleGraph.Walk.getVert_length P
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  intro u v huv
  have h1val : (1 : Fin (2 * k)).val = 1 := by
    change 1 % (2 * k) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hstep : ∀ t : Fin (2 * k), G.Adj (f t) (f (t + 1)) := by
    intro t
    have htv : (t + 1).val = (t.val + 1) % (2 * k) := by
      rw [Fin.val_add, h1val]
    by_cases hlt : t.val + 1 < 2 * k
    · have ht1 : (t + 1).val = t.val + 1 := htv.trans (Nat.mod_eq_of_lt hlt)
      have h := SimpleGraph.Walk.adj_getVert_succ P (by omega : t.val < P.length)
      simpa only [f, ht1] using h
    · have hlast : t.val = 2 * k - 1 := by have := t.isLt; omega
      have ht0 : (t + 1).val = 0 := by rw [htv, show t.val + 1 = 2 * k by omega, Nat.mod_self]
      have ht_eq : t = ⟨2 * k - 1, by omega⟩ := Fin.ext hlast
      have ht1_eq : t + 1 = ⟨0, by omega⟩ := Fin.ext ht0
      have hft : f t = y := by rw [ht_eq]; exact hflast
      have hft1 : f (t + 1) = x := by rw [ht1_eq]; exact hf0
      rw [hft, hft1]; exact hxy.symm
  have hsub_add : ∀ a b : Fin (2 * k), (b - a).val = 1 → b = a + 1 := fun a b h => by
    have hba : b - a = 1 := Fin.ext (by rw [h, h1val])
    have : (b - a) + a = 1 + a := congrArg (· + a) hba
    simpa [sub_add_cancel, add_comm] using this
  rcases SimpleGraph.cycleGraph_adj'.mp huv with h | h
  · rw [hsub_add v u h]; exact (hstep v).symm
  · rw [hsub_add u v h]; exact hstep u
/-- Lift paths from `H : SimpleGraph (Fin aK ⊕ Fin bK)` back to `R` along `emb`. -/
private lemma lift_walk_emb {aK bK aR bR : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {K : Finset (Fin aR ⊕ Fin bR)}
    {H : SimpleGraph (Fin aK ⊕ Fin bK)}
    (emb : (Fin aK ⊕ Fin bK) ≃ (K : Set (Fin aR ⊕ Fin bR)))
    (hadj : ∀ u v, H.Adj u v ↔ R.Adj (emb u).val (emb v).val)
    {u v : Fin aK ⊕ Fin bK} (P : H.Walk u v) (hP : P.IsPath) :
    ∃ Q : R.Walk (emb u).val (emb v).val, Q.IsPath ∧ Q.length = P.length := by
  let hom : H →g R :=
    { toFun := fun z => (emb z).val
      map_rel' := fun h => (hadj _ _).mp h }
  have hinj : Function.Injective hom := fun x y h => emb.injective (Subtype.ext h)
  exact ⟨P.map hom, hP.map hinj, SimpleGraph.Walk.length_map hom P⟩
/-- Auxiliary foldl max bound over `List.range n`. -/

private def zhMaxSGo (aS t b2 r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if zhCheckOk aS t b2 mid r then zhMaxSGo aS t b2 r fuel mid hi
      else zhMaxSGo aS t b2 r fuel lo (mid - 1)
private def zhMaxS (aS t b2 s1 r : ℕ) : ℕ :=
  if zhCheckOk aS t b2 s1 r then s1
  else zhMaxSGo aS t b2 r 7 0 s1
/-- Fast breakpoint checker for a single `S`-block (`S2 ⊆ S1`, `|S2_A| = aS`, `|S2_B| = b2`, `|S1_B| = b1`, min deg `t`). -/
private def checkSBlockFast (s big aS t b1 b2 ep e_up delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 stY_base : List ℕ) (zh_tbls : List (List ℕ)) : Bool :=
  let n_eff := s + big - 2
  let rhs := n_eff * c_num
  let e_min := max (aS * t) (b2 * t)
  let e_max := min (aS * b2) e_up
  if e_max < e_min || D * (e_max + ep) ≤ n_eff * u_min then true
  else
    let fullS := (t == aS)
    let stA_u := if fullS && aS ≥ 2 then listMin stA_in (zh_tbls.getD (aS - 1) stA_in) else stA_in
    let k_q1 :=
      if fullS && b2 ≥ aS + 1 then aS
      else if aS ≥ 6 && t + 1 ≥ aS && b2 ≥ 2 * aS - 1 then aS - 1
      else 0
    let okInterval (lo_e hi_e kk : ℕ) : Bool :=
      if hi_e < lo_e || D * (hi_e + ep) ≤ n_eff * u_min then true
      else
        let st2 := if kk ≥ 1 then listMin stY_base (zh_tbls.getD kk stY_base) else stY_base
        if checkSwDualTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 (D * (hi_e + ep)) rhs then true
        else
          let s_hi := aS * b2 - lo_e
          if s_hi < b2 && b2 - s_hi ≥ 2 then
            let bf := b2 - s_hi
            let kf := min aS (bf - 1)
            let stf := listMin stY_base (zh_tbls.getD kf stY_base)
            let stAf := if aS ≥ 2 && bf ≥ aS - 1 then listMin stA_u (zh_tbls.getD (aS - 1) stA_u) else stA_u
            checkSwDualTernaryLe s big aS b1 bf delta W0 req_max true env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf (D * (hi_e + ep)) rhs
          else false
    let go (r : ℕ) (cur_hi : ℕ) : ℕ × Bool :=
      if cur_hi < e_min || D * (cur_hi + ep) ≤ n_eff * u_min then (0, true)
      else if aS - r ≤ k_q1 then (cur_hi, true)
      else
        let s1 := aS * b2 - e_min
        let S_max := zhMaxS aS t b2 s1 r
        if b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r then
          let lo_e := max e_min (aS * b2 - S_max)
          if cur_hi < lo_e then (cur_hi, true)
          else if okInterval lo_e cur_hi (aS - r) then
            (if lo_e = 0 then 0 else lo_e - 1, true)
          else (cur_hi, false)
        else (cur_hi, true)
    let (h1, ok0) := go 0 e_max
    if !ok0 then false
    else
      let (h2, ok1) := go 1 h1
      if !ok1 then false
      else
        let (h3, ok2) := go 2 h2
        if !ok2 then false
        else
          if okInterval e_min h3 k_q1 then true
          else
            let s_cut := b2 / 3
            if s_cut < b2 && aS * b2 ≥ s_cut then
              let lo_fd := max e_min (aS * b2 - s_cut)
              okInterval lo_fd h3 k_q1 && okInterval e_min (if lo_fd = 0 then 0 else lo_fd - 1) k_q1
            else false
/-- Witness-driven 2-layer Case-I checker for a single `(s, big)` pair.
`wit = (t1, sub)` where `t1 = 0` means direct kill; `t1 ≥ delta` peels at `t1`, and for each `(a1, b1)`
looks up `t2 := (sub.find? (fun p => p.1 == a1 && p.2.1 == b1)).map (·.2.2) |>.getD 0`. -/
private def checkCase1PairCell (s big delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ)) (a1 b1 : ℕ) : Bool :=
  let ep1 := (t1 - 1) * (s + big - a1 - b1)
  let stA1 := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stA (st2cA a1 t1) else stA
  let stY1_2c := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stY (st2cY a1 t1) else stY
  let t2 := match sub.find? (fun p => p.1 == a1 && p.2.1 == b1) with
    | some p => p.2.2
    | none => 0
  if t2 = 0 then
    checkSBlockFast s big a1 t1 b1 b1 ep1 (a1 * b1) delta W0 D c_num u_min req_max
      env1 B1 env2 B2 stA stY oa oj_cap stA1 stY1_2c stY1_2c zh_tbls
  else if t2 ≤ t1 || a1 < t2 then false
  else
    let k1_q1 :=
      if t1 == a1 && b1 ≥ a1 + 1 then a1
      else if a1 ≥ 6 && t1 + 1 ≥ a1 && b1 ≥ 2 * a1 - 1 then a1 - 1
      else 0
    let stY1 := if k1_q1 ≥ 1 then listMin stY1_2c (zh_tbls.getD k1_q1 stY1_2c) else stY1_2c
    let ed2 := eDegen a1 b1 t2
    let emp2_ok := checkSBlockFast s big a1 t1 b1 b1 ep1 ed2 delta W0 D c_num u_min req_max
      env1 B1 env2 B2 stA stY oa oj_cap stA1 stY1 stY1 zh_tbls
    emp2_ok &&
    (List.range (a1 + 1 - t2)).all fun ia2 =>
      let a2 := t2 + ia2
      (List.range (b1 + 1 - t2)).all fun ib2 =>
        let b2 := t2 + ib2
        let ep2 := ep1 + (t2 - 1) * (a1 + b1 - a2 - b2)
        let stA2 := if 2 * t2 ≥ a2 + 2 && t2 ≥ 2 then listMin stA1 (st2cA a2 t2) else stA1
        let stY2 := if 2 * t2 ≥ a2 + 2 && t2 ≥ 2 then listMin stY1 (st2cY a2 t2) else stY1
        checkSBlockFast s big a2 t2 b1 b2 ep2 (a2 * b2) delta W0 D c_num u_min req_max
          env1 B1 env2 B2 stA stY oa oj_cap stA2 stY1 stY2 zh_tbls
private def checkCase1PairWit (s big delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ)) : Bool :=
  let n_eff := s + big - 2
  let rhs := n_eff * c_num
  if D * (s * big) ≤ n_eff * u_min then true
  else if checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * (s * big)) rhs then true
  else if t1 < delta || s < t1 then false
  else
    let emp1_ok := (t1 == delta) ||
      (let ed1 := eDegen s big t1
       decide (D * ed1 ≤ n_eff * u_min) ||
       checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * ed1) rhs)
      if !emp1_ok then false
      else
        let aLo1 := if t1 = delta then s else t1
        let bLo1 := if t1 = delta then big else t1
        (List.range (s + 1 - aLo1)).all fun ia1 =>
          let a1 := aLo1 + ia1
          (List.range (big + 1 - bLo1)).all fun ib1 =>
            checkCase1PairCell s big delta W0 D c_num u_min req_max
              env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub a1 (bLo1 + ib1)
private lemma checkCase1PairWit_of_cells (s big delta W0 D c_num u_min req_max : ℕ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (ht1 : ¬ (t1 < delta ∨ s < t1))
    (hemp : ((t1 == delta) ||
      (let ed1 := eDegen s big t1
       decide (D * ed1 ≤ (s + big - 2) * u_min) ||
       checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * ed1) ((s + big - 2) * c_num))) = true)
    (hcells : ∀ a1 b1, (if t1 = delta then s else t1) ≤ a1 → a1 ≤ s →
      (if t1 = delta then big else t1) ≤ b1 → b1 ≤ big →
      checkCase1PairCell s big delta W0 D c_num u_min req_max
        env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub a1 b1 = true) :
    checkCase1PairWit s big delta W0 D c_num u_min req_max
      env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub = true := by
  unfold checkCase1PairWit
  dsimp only
  by_cases h1 : D * (s * big) ≤ (s + big - 2) * u_min
  · simp [h1]
  · rw [if_neg h1]
    by_cases h2 : checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * (s * big)) ((s + big - 2) * c_num) = true
    · simp [h2]
    · rw [if_neg h2]
      have h3 : ¬ ((t1 < delta || s < t1) = true) := by
        intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; exact ht1 h
      rw [if_neg h3]
      have h4 : ¬ ((!((t1 == delta) || (decide (D * eDegen s big t1 ≤ (s + big - 2) * u_min) ||
          checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * eDegen s big t1) ((s + big - 2) * c_num)))) = true) := by
        simp [hemp]
      rw [if_neg h4, List.all_eq_true]
      intro ia1 hia1
      rw [List.all_eq_true]
      intro ib1 hib1
      rw [List.mem_range] at hia1 hib1
      exact hcells _ _ (Nat.le_add_right _ _) (by omega) (Nat.le_add_right _ _) (by omega)
private lemma listMin_getD_le (a b : List ℕ) (i : ℕ) (ha : i < a.length) (hb : i < b.length) :
    (listMin a b).getD i 0 = min (a.getD i 0) (b.getD i 0) := by
  unfold listMin
  have hlt : i < min a.length b.length := lt_min ha hb
  have hlen : i < ((List.range (min a.length b.length)).map fun j => min (a.getD j 0) (b.getD j 0)).length := by
    simp [hlt]
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_map, List.getElem_range]
private lemma listMin_length (a b : List ℕ) : (listMin a b).length = min a.length b.length := by
  unfold listMin; simp
/-- Extract bipartite subgraph on `SA × SB` from `H : Fin s ⊕ Fin big` and lift paths back to `H`. -/
private lemma extract_pair_sub {s big : ℕ} (H : SimpleGraph (Fin s ⊕ Fin big))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (SA : Finset (Fin s)) (SB : Finset (Fin big)) :
    ∃ (HS : SimpleGraph (Fin SA.card ⊕ Fin SB.card))
      (eA : Fin SA.card ≃ {x : Fin s // x ∈ SA})
      (eB : Fin SB.card ≃ {y : Fin big // y ∈ SB}),
      (∀ u v, HS.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
      (∀ (x : Fin SA.card) (y : Fin SB.card), HS.Adj (Sum.inl x) (Sum.inr y) ↔ H.Adj (Sum.inl (eA x).1) (Sum.inr (eB y).1)) ∧
      ((Finset.univ.filter fun p : Fin SA.card × Fin SB.card => HS.Adj (Sum.inl p.1) (Sum.inr p.2)).card =
        ((SA ×ˢ SB).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card) ∧
      (∀ x : Fin SA.card, (Finset.univ.filter fun y : Fin SB.card => HS.Adj (Sum.inl x) (Sum.inr y)).card =
        (SB.filter fun y => H.Adj (Sum.inl (eA x).1) (Sum.inr y)).card) ∧
      (∀ y : Fin SB.card, (Finset.univ.filter fun x : Fin SA.card => HS.Adj (Sum.inl x) (Sum.inr y)).card =
        (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr (eB y).1)).card) ∧
      (∀ (x1 x2 : Fin SA.card) (P : HS.Walk (Sum.inl x1) (Sum.inl x2)), P.IsPath →
        ∃ Q : H.Walk (Sum.inl (eA x1).1) (Sum.inl (eA x2).1), Q.IsPath ∧ Q.length = P.length) ∧
      (∀ (y1 y2 : Fin SB.card) (P : HS.Walk (Sum.inr y1) (Sum.inr y2)), P.IsPath →
        ∃ Q : H.Walk (Sum.inr (eB y1).1) (Sum.inr (eB y2).1), Q.IsPath ∧ Q.length = P.length) := by
  let eA : Fin SA.card ≃ {x : Fin s // x ∈ SA} := SA.equivFin.symm
  let eB : Fin SB.card ≃ {y : Fin big // y ∈ SB} := SB.equivFin.symm
  let liftV : Fin SA.card ⊕ Fin SB.card → Fin s ⊕ Fin big := fun v => match v with
    | Sum.inl x => Sum.inl (eA x).1
    | Sum.inr y => Sum.inr (eB y).1
  have hlift_inj : Function.Injective liftV := by
    intro u v h; cases u <;> cases v <;> simp [liftV] at h
    · exact congrArg Sum.inl h
    · exact congrArg Sum.inr h
  let HS : SimpleGraph (Fin SA.card ⊕ Fin SB.card) :=
    { Adj := fun u v => H.Adj (liftV u) (liftV v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  let hom : HS →g H := { toFun := liftV, map_rel' := fun h => h }
  refine ⟨HS, eA, eB, ?_, fun _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; have := hHb (liftV u) (liftV v) h; cases u <;> cases v <;> exact this
  · refine Finset.card_bij (fun p _ => ((eA p.1).1, (eB p.2).1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
      exact ⟨⟨(eA p.1).2, (eB p.2).2⟩, hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (eA.injective (Subtype.ext (congrArg Prod.fst h))) (eB.injective (Subtype.ext (congrArg Prod.snd h)))
    · intro q hq; rw [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(eA.symm ⟨q.1, hq.1.1⟩, eB.symm ⟨q.2, hq.1.2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change H.Adj (Sum.inl (eA (eA.symm _)).1) (Sum.inr (eB (eB.symm _)).1)
        rw [eA.apply_symm_apply, eB.apply_symm_apply]; exact hq.2
      · exact Prod.ext (congrArg Subtype.val (eA.apply_symm_apply _)) (congrArg Subtype.val (eB.apply_symm_apply _))
  · intro x
    refine Finset.card_bij (fun y _ => (eB y).1) ?_ ?_ ?_
    · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨(eB y).2, hy.2⟩
    · intro y1 _ y2 _ h; exact eB.injective (Subtype.ext h)
    · intro y hy; rw [Finset.mem_filter] at hy
      refine ⟨eB.symm ⟨y, hy.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val (eB.apply_symm_apply _)⟩
      change H.Adj (Sum.inl (eA x).1) (Sum.inr (eB (eB.symm _)).1); rw [eB.apply_symm_apply]; exact hy.2
  · intro y
    refine Finset.card_bij (fun x _ => (eA x).1) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter] at hx ⊢; exact ⟨(eA x).2, hx.2⟩
    · intro x1 _ x2 _ h; exact eA.injective (Subtype.ext h)
    · intro x hx; rw [Finset.mem_filter] at hx
      refine ⟨eA.symm ⟨x, hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val (eA.apply_symm_apply _)⟩
      change H.Adj (Sum.inl (eA (eA.symm _)).1) (Sum.inr (eB y).1); rw [eA.apply_symm_apply]; exact hx.2
  · intro x1 x2 P hP; exact ⟨P.map hom, hP.map hlift_inj, SimpleGraph.Walk.length_map hom P⟩
  · intro y1 y2 P hP; exact ⟨P.map hom, hP.map hlift_inj, SimpleGraph.Walk.length_map hom P⟩
/-- Soundness of `swDualTernary`: proves contradiction if `D * eH + swDualTernary ≤ rhs`. -/
private lemma dual_kill (hWit : Case1PairWitEngine) {s big delta W0 D c_num req_max : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 st2 : List ℕ) (fullS : Bool)
    (hc1A : ∀ x, cost1A x ≤ env1.getD (wA x) 0) (hc1Y : ∀ y, cost1Y y ≤ env1.getD (wY y) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hc2A : ∀ x, cost2A x ≤ env2.getD (wA x) 0) (hc2Y : ∀ y, cost2Y y ≤ env2.getD (wY y) 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (hfullS : fullS = true → ∀ x ∈ SA, ∀ y ∈ S2, H.Adj (Sum.inl x) (Sum.inr y))
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (e_up : ℕ) (he_le : bipEdgesIn H Finset.univ ≤ e_up)
    (hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost1A x) + (∑ y ∈ Finset.univ \ DY, cost1Y y) + B1)
    (hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost2A x) + (∑ y ∈ Finset.univ \ DY, cost2Y y) + B2)
    (hkill : checkSwDualTernaryLe s big SA.card S1.card S2.card delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_in st1 st2 (D * e_up) ((s + big - 2) * c_num) = true) :
    False := by
  have heD : D * bipEdgesIn H Finset.univ ≤ D * e_up := Nat.mul_le_mul_left D he_le
  unfold checkSwDualTernaryLe at hkill
  by_cases hlt : (s + big - 2) * c_num < D * e_up
  · rw [if_pos hlt] at hkill; cases hkill
  · rw [if_neg hlt, Bool.or_eq_true] at hkill
    rcases hkill with h1 | h2
    · rw [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hs := hWit.2.2.2.2.2 hs_pos hbig_pos hdegA hdegB env1 stA stY oa oj_cap stA_in st1 st2 fullS
        hc1A hc1Y hmono1 hwA hwY hreq hsameA hsameY hopp hoj SA S1 S2 hS21 hsameSA hsame1 hsame2 hfullS DA DY hdrop2 h1.2
      omega
    · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
      have hs := hWit.2.2.2.2.2 hs_pos hbig_pos hdegA hdegB env2 stA stY oa oj_cap stA_in st1 st2 fullS
        hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj SA S1 S2 hS21 hsameSA hsame1 hsame2 hfullS DA DY hdrop2 h2.2
      omega
/-- Soundness of `checkSBlockFast`! -/
private lemma close_sblock_fast (hWit : Case1PairWitEngine) {s big t ep e_up delta W0 D c_num u_min req_max : ℕ}
    (htz : TradeoffAndZipperEngines)
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap stA_in st1 stY_base : List ℕ) (zh_tbls : List (List ℕ))
    (hc1A : ∀ x, cost1A x ≤ env1.getD (wA x) 0) (hc1Y : ∀ y, cost1Y y ≤ env1.getD (wY y) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hc2A : ∀ x, cost2A x ≤ env2.getD (wA x) 0) (hc2Y : ∀ y, cost2Y y ≤ env2.getD (wY y) 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (SA : Finset (Fin s)) (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2_base : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ stY_base.getD (wY y1) 0)
    (hstAin_len : W0 < stA_in.length) (hstYb_len : W0 < stY_base.length)
    (hzh_tbl_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_A : ∀ (kk : ℕ) (x1 x2 : Fin s), x1 ≠ x2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * j) →
      wA x2 ≤ (zh_tbls.getD kk []).getD (wA x1) 0)
    (hzh_Y : ∀ (kk : ℕ) (y1 y2 : Fin big), y1 ≠ y2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j) →
      wY y2 ≤ (zh_tbls.getD kk []).getD (wY y1) 0)
    (ht1 : 1 ≤ t)
    (ht_degA : ∀ x ∈ SA, t ≤ (S2.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (ht_degB : ∀ y ∈ S2, t ≤ (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (he_bound : bipEdgesIn H Finset.univ ≤ ((SA ×ˢ S2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ep)
    (he_up : ((SA ×ˢ S2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ e_up)
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (humin_lt : (s + big - 2) * u_min < D * bipEdgesIn H Finset.univ)
    (hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost1A x) + (∑ y ∈ Finset.univ \ DY, cost1Y y) + B1)
    (hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost2A x) + (∑ y ∈ Finset.univ \ DY, cost2Y y) + B2)
    (hchk : checkSBlockFast s big SA.card t S1.card S2.card ep e_up delta W0 D c_num u_min req_max
      env1 B1 env2 B2 stA stY oa oj_cap stA_in st1 stY_base zh_tbls = true) :
    False := by
  let aS := SA.card
  let b1 := S1.card
  let b2 := S2.card
  let eS := ((SA ×ˢ S2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card
  have haS_le_s : aS ≤ s := (Finset.card_le_univ SA).trans (by simp)
  have heS_geA : aS * t ≤ eS := by
    have h1 : eS = ∑ x ∈ SA, (S2.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := by
      dsimp only [eS]; rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ S2).symm
    rw [h1]; calc aS * t = ∑ _ ∈ SA, t := by simp [aS]
      _ ≤ ∑ x ∈ SA, (S2.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := Finset.sum_le_sum ht_degA
  have heS_geB : b2 * t ≤ eS := by
    have h1 : eS = ∑ y ∈ S2, (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := by
      dsimp only [eS]; rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => (Finset.card_filter _ SA).symm
    rw [h1]; calc b2 * t = ∑ _ ∈ S2, t := by simp [b2]
      _ ≤ ∑ y ∈ S2, (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := Finset.sum_le_sum ht_degB
  have heS_le_ab : eS ≤ aS * b2 := by
    calc eS ≤ (SA ×ˢ S2).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = aS * b2 := Finset.card_product SA S2
  have he_min_le : max (aS * t) (b2 * t) ≤ eS := max_le heS_geA heS_geB
  have he_le_max : eS ≤ min (aS * b2) e_up := le_min heS_le_ab he_up
  have hfull_adj : (t == aS) = true → ∀ x ∈ SA, ∀ y ∈ S2, H.Adj (Sum.inl x) (Sum.inr y) := by
    intro hf x hx y hy
    have hteq : t = aS := beq_iff_eq.mp hf
    have hd := ht_degB y hy; rw [hteq] at hd
    have hsub := Finset.filter_subset (fun x => H.Adj (Sum.inl x) (Sum.inr y)) SA
    have heq : SA.filter (fun x => H.Adj (Sum.inl x) (Sum.inr y)) = SA :=
      Finset.eq_of_subset_of_card_le hsub hd
    have hx' : x ∈ SA.filter (fun x => H.Adj (Sum.inl x) (Sum.inr y)) := heq.symm ▸ hx
    exact (Finset.mem_filter.mp hx').2
  have hzh_getD : ∀ (kk : ℕ) (fb : List ℕ), 1 ≤ kk → kk ≤ s → zh_tbls.getD kk fb = zh_tbls.getD kk [] := by
    intro kk fb hk1 hks
    have hlt := (hzh_tbl_len kk hk1 hks).2
    rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
  let fullS := (t == aS)
  let stA_u := if fullS && aS ≥ 2 then listMin stA_in (zh_tbls.getD (aS - 1) stA_in) else stA_in
  have hstAu_len : W0 < stA_u.length := by
    dsimp only [stA_u]; split_ifs with hc
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [listMin_length, hzh_getD (aS - 1) stA_in (by omega) (by omega)]
      exact lt_min hstAin_len (hzh_tbl_len (aS - 1) (by omega) (by omega)).1
    · exact hstAin_len
  have hsameSA_u : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_u.getD (wA x1) 0 := by
    intro x1 hx1 x2 hx2 hne; dsimp only [stA_u]; split_ifs with hc
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hcomp := hfull_adj hc.1
      have hteq : t = aS := beq_iff_eq.mp hc.1
      have hb2_ge : aS ≤ b2 := by
        have := ht_degA x1 hx1; have hle := Finset.card_le_card (Finset.filter_subset (fun y => H.Adj (Sum.inl x1) (Sum.inr y)) S2); omega
      rw [hzh_getD (aS - 1) stA_in (by omega) (by omega),
          listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
            (by have := hwA x1; have := (hzh_tbl_len (aS - 1) (by omega) (by omega)).1; omega)]
      refine le_min (hsameSA x1 hx1 x2 hx2 hne) (hzh_A (aS - 1) x1 x2 hne (by omega) (by omega) fun j hj1 hj2 => ?_)
      exact hWit.2.2.2.1 SA S2 hcomp hx1 hx2 hne hj1 (by omega) (by omega)
    · exact hsameSA x1 hx1 x2 hx2 hne
  let k_q1 :=
    if fullS && b2 ≥ aS + 1 then aS
    else if aS ≥ 6 && t + 1 ≥ aS && b2 ≥ 2 * aS - 1 then aS - 1
    else 0
  have hk_q1_le : k_q1 ≤ s := by dsimp only [k_q1]; split_ifs <;> omega
  have hk_q1_paths : k_q1 = 0 ∨ (1 ≤ k_q1 ∧ ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 →
      ∀ j, 1 ≤ j → j ≤ k_q1 → ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j) := by
    dsimp only [k_q1]; split_ifs with hc1 hc2
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hc1
      by_cases ha0 : aS = 0
      · exact Or.inl ha0
      · right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
        exact hWit.2.2.1 SA S2 (hfull_adj hc1.1) hy1 hy2 hne hj1 hj2 (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
      obtain ⟨HS, eA, eB, _, _, _, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA S2
      let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
      have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
      obtain ⟨P, hPp, hPl⟩ := hWit.2.2.2.2.1 HS hc2.1.1 (by omega)
        (fun x => by rw [hdegHS_A x]; have := ht_degA (eA x).1 (eA x).2; omega)
        (fun y => by rw [hdegHS_B y]; have := ht_degB (eB y).1 (eB y).2; omega)
        hne' hj1 hj2
      obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
      have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
      have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
      exact ⟨Q.copy (congrArg Sum.inr h1) (congrArg Sum.inr h2), by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup, by rw [SimpleGraph.Walk.length_copy, hQl, hPl]⟩
    · exact Or.inl rfl
  let okInterval (lo_e hi_e kk : ℕ) : Bool :=
    if hi_e < lo_e || D * (hi_e + ep) ≤ (s + big - 2) * u_min then true
    else
      let st2 := if kk ≥ 1 then listMin stY_base (zh_tbls.getD kk stY_base) else stY_base
      if checkSwDualTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 (D * (hi_e + ep)) ((s + big - 2) * c_num) then true
      else
        let s_hi := aS * b2 - lo_e
        if s_hi < b2 && b2 - s_hi ≥ 2 then
          let bf := b2 - s_hi
          let kf := min aS (bf - 1)
          let stf := listMin stY_base (zh_tbls.getD kf stY_base)
          let stAf := if aS ≥ 2 && bf ≥ aS - 1 then listMin stA_u (zh_tbls.getD (aS - 1) stA_u) else stA_u
          checkSwDualTernaryLe s big aS b1 bf delta W0 req_max true env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf (D * (hi_e + ep)) ((s + big - 2) * c_num)
        else false
  have hok_sound : ∀ lo_e hi_e kk : ℕ, lo_e ≤ eS → eS ≤ hi_e → kk ≤ s →
      (kk = 0 ∨ (1 ≤ kk ∧ ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 →
        ∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j)) →
      okInterval lo_e hi_e kk = true → False := by
    intro lo_e hi_e kk hlo hhi hk_le hk_p hok
    dsimp only [okInterval] at hok
    by_cases htriv : (hi_e < lo_e || D * (hi_e + ep) ≤ (s + big - 2) * u_min) = true
    · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htriv
      rcases htriv with h1 | h2
      · omega
      · have hle : D * bipEdgesIn H Finset.univ ≤ D * (hi_e + ep) := Nat.mul_le_mul_left D (by omega)
        omega
    · rw [if_neg (by simp [htriv])] at hok
      let st2 := if kk ≥ 1 then listMin stY_base (zh_tbls.getD kk stY_base) else stY_base
      have hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0 := by
        intro y1 hy1 y2 hy2 hne; dsimp only [st2]; split_ifs with hk1
        · rcases hk_p with h0 | ⟨_, hp⟩
          · omega
          · rw [hzh_getD kk stY_base hk1 hk_le,
                listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                  (by have := hwY y1; have := (hzh_tbl_len kk hk1 hk_le).1; omega)]
            exact le_min (hsame2_base y1 hy1 y2 hy2 hne) (hzh_Y kk y1 y2 hne hk1 hk_le (hp y1 hy1 y2 hy2 hne))
        · exact hsame2_base y1 hy1 y2 hy2 hne
      by_cases hsw : checkSwDualTernaryLe s big aS b1 b2 delta W0 req_max fullS env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 (D * (hi_e + ep)) ((s + big - 2) * c_num) = true
      · exact dual_kill hWit hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stA_u st1 st2 fullS
          hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj SA S1 S2 hS21 hsameSA_u hsame1 hsame2
          hfull_adj DA DY hdrop2 (hi_e + ep) (by omega) hrhs1 hrhs2 hsw
      · rw [if_neg hsw] at hok
        by_cases hfd : (aS * b2 - lo_e < b2 && b2 - (aS * b2 - lo_e) ≥ 2) = true
        · rw [if_pos hfd] at hok
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hfd
          let B_full := S2.filter fun y => ∀ x ∈ SA, H.Adj (Sum.inl x) (Sum.inr y)
          have hBf_card : b2 - (aS * b2 - lo_e) ≤ B_full.card := by
            have hmiss_sum : (S2 \ B_full).card ≤ aS * b2 - eS := by
              have heq_e : eS + ∑ y ∈ S2, (SA.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card = aS * b2 := by
                have h1 : eS = ∑ y ∈ S2, (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                  dsimp only [eS]; rw [Finset.card_filter, Finset.sum_product_right]
                  refine Finset.sum_congr rfl fun y _ => (Finset.card_filter _ SA).symm
                rw [h1, ← Finset.sum_add_distrib]
                have h2 : ∀ y ∈ S2, (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card +
                    (SA.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card = aS := fun y _ =>
                  Finset.card_filter_add_card_filter_not (s := SA) _
                rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
              have hle : (S2 \ B_full).card ≤ ∑ y ∈ S2, (SA.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card := by
                calc (S2 \ B_full).card = ∑ _ ∈ S2 \ B_full, 1 := by simp
                  _ ≤ ∑ y ∈ S2 \ B_full, (SA.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card := by
                        refine Finset.sum_le_sum fun y hy => ?_
                        rw [Finset.mem_sdiff, Finset.mem_filter] at hy
                        have hnot : ¬ ∀ x ∈ SA, H.Adj (Sum.inl x) (Sum.inr y) := fun hall => hy.2 ⟨hy.1, hall⟩
                        push_neg at hnot; obtain ⟨x, hx, hna⟩ := hnot
                        exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hna⟩⟩
                  _ ≤ ∑ y ∈ S2, (SA.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card :=
                        Finset.sum_le_sum_of_subset Finset.sdiff_subset
              omega
            have hcs := Finset.card_sdiff_of_subset (Finset.filter_subset _ S2 : B_full ⊆ S2)
            have hBf_le : B_full.card ≤ S2.card := Finset.card_le_card (Finset.filter_subset _ S2)
            dsimp only [b2, B_full] at hmiss_sum hcs hBf_le ⊢; omega
          obtain ⟨B_sub, hBsub_f, hBsub_c⟩ := Finset.exists_subset_card_eq hBf_card
          have hBsub_S2 : B_sub ⊆ S2 := hBsub_f.trans (Finset.filter_subset _ S2)
          have hBsub_S1 : B_sub ⊆ S1 := hBsub_S2.trans hS21
          have hcomp_f : ∀ x ∈ SA, ∀ y ∈ B_sub, H.Adj (Sum.inl x) (Sum.inr y) := fun x hx y hy =>
            (Finset.mem_filter.mp (hBsub_f hy)).2 x hx
          let bf := b2 - (aS * b2 - lo_e)
          let kf := min aS (bf - 1)
          let stf := listMin stY_base (zh_tbls.getD kf stY_base)
          let stAf := if aS ≥ 2 && bf ≥ aS - 1 then listMin stA_u (zh_tbls.getD (aS - 1) stA_u) else stA_u
          have hsame_Bsub : ∀ y1 ∈ B_sub, ∀ y2 ∈ B_sub, y1 ≠ y2 → wY y2 ≤ stf.getD (wY y1) 0 := by
            intro y1 hy1 y2 hy2 hne; dsimp only [stf]
            by_cases ha0 : aS = 0
            · have hkf0 : kf = 0 := by dsimp only [kf]; omega
              exfalso
              obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < B_sub.card)
              have h1 := ht_degB y0 (hBsub_S2 hy0)
              have h2 : (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y0)).card ≤ aS := Finset.card_le_card (Finset.filter_subset _ _)
              have hS_e : aS * b2 = 0 := by rw [ha0, zero_mul]
              omega
            · have hkf1 : 1 ≤ kf := by dsimp only [kf, bf]; omega
              have hkf_le : kf ≤ s := by dsimp only [kf]; omega
              rw [hzh_getD kf stY_base hkf1 hkf_le,
                  listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                    (by have := hwY y1; have := (hzh_tbl_len kf hkf1 hkf_le).1; omega)]
              refine le_min (hsame2_base y1 (hBsub_S2 hy1) y2 (hBsub_S2 hy2) hne)
                (hzh_Y kf y1 y2 hne hkf1 hkf_le fun j hj1 hj2 => ?_)
              exact hWit.2.2.1 SA B_sub hcomp_f hy1 hy2 hne hj1 (by dsimp only [kf] at hj2; omega) (by dsimp only [kf, bf] at hj2; omega)
          have hsame_SAf : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stAf.getD (wA x1) 0 := by
            intro x1 hx1 x2 hx2 hne; dsimp only [stAf]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [hzh_getD (aS - 1) stA_u (by omega) (by omega),
                  listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                    (by have := hwA x1; have := (hzh_tbl_len (aS - 1) (by omega) (by omega)).1; omega)]
              refine le_min (hsameSA_u x1 hx1 x2 hx2 hne) (hzh_A (aS - 1) x1 x2 hne (by omega) (by omega) fun j hj1 hj2 => ?_)
              exact hWit.2.2.2.1 SA B_sub hcomp_f hx1 hx2 hne hj1 hj2 (by omega)
            · exact hsameSA_u x1 hx1 x2 hx2 hne
          have hok' : checkSwDualTernaryLe s big SA.card S1.card B_sub.card delta W0 req_max true env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf (D * (hi_e + ep)) ((s + big - 2) * c_num) = true := by
            rw [hBsub_c]; exact hok
          exact dual_kill hWit hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stAf st1 stf true
            hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj SA S1 B_sub hBsub_S1 hsame_SAf hsame1 hsame_Bsub
            (fun _ => hcomp_f) DA DY hdrop2 (hi_e + ep) (by omega) hrhs1 hrhs2 hok'
        · rw [if_neg (by simp [hfd])] at hok; cases hok
  unfold checkSBlockFast at hchk
  change (if min (aS * b2) e_up < max (aS * t) (b2 * t) || D * (min (aS * b2) e_up + ep) ≤ (s + big - 2) * u_min then true else _) = true at hchk
  by_cases htriv0 : (min (aS * b2) e_up < max (aS * t) (b2 * t) || D * (min (aS * b2) e_up + ep) ≤ (s + big - 2) * u_min) = true
  · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htriv0
    rcases htriv0 with h1 | h2
    · omega
    · have hle : D * bipEdgesIn H Finset.univ ≤ D * (min (aS * b2) e_up + ep) := Nat.mul_le_mul_left D (by omega)
      omega
  · rw [if_neg htriv0] at hchk
    let go (r : ℕ) (cur_hi : ℕ) : ℕ × Bool :=
      if cur_hi < max (aS * t) (b2 * t) || D * (cur_hi + ep) ≤ (s + big - 2) * u_min then (0, true)
      else if aS - r ≤ k_q1 then (cur_hi, true)
      else
        let s1 := aS * b2 - max (aS * t) (b2 * t)
        let S_max := zhMaxS aS t b2 s1 r
        if b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r then
          let lo_e := max (max (aS * t) (b2 * t)) (aS * b2 - S_max)
          if cur_hi < lo_e then (cur_hi, true)
          else if okInterval lo_e cur_hi (aS - r) then
            (if lo_e = 0 then 0 else lo_e - 1, true)
          else (cur_hi, false)
        else (cur_hi, true)
    have hgo_sound : ∀ r cur_hi : ℕ, eS ≤ cur_hi → (go r cur_hi).2 = true → eS ≤ (go r cur_hi).1 := by
      intro r cur_hi hhi hok_g
      dsimp only [go] at hok_g ⊢
      by_cases ht1 : (cur_hi < max (aS * t) (b2 * t) || D * (cur_hi + ep) ≤ (s + big - 2) * u_min) = true
      · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ht1
        rcases ht1 with h1 | h2
        · omega
        · exfalso; have hle : D * bipEdgesIn H Finset.univ ≤ D * (cur_hi + ep) := Nat.mul_le_mul_left D (by omega); omega
      · rw [if_neg ht1] at hok_g ⊢
        by_cases hkq : aS - r ≤ k_q1
        · rw [if_pos hkq]; exact hhi
        · rw [if_neg hkq] at hok_g ⊢
          let s1 := aS * b2 - max (aS * t) (b2 * t)
          let S_max := zhMaxS aS t b2 s1 r
          by_cases hzh : (b2 ≥ 2 && t ≥ 2 && zhCheckOk aS t b2 S_max r) = true
          · rw [if_pos hzh] at hok_g ⊢
            let lo_e := max (max (aS * t) (b2 * t)) (aS * b2 - S_max)
            by_cases hlt : cur_hi < lo_e
            · rw [if_pos hlt]; exact hhi
            · rw [if_neg hlt] at hok_g ⊢
              by_cases hoki : okInterval lo_e cur_hi (aS - r) = true
              · rw [if_pos hoki]; dsimp only
                by_cases hge_lo : lo_e ≤ eS
                · exfalso
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hzh
                  refine hok_sound lo_e cur_hi (aS - r) hge_lo hhi (by omega) ?_ hoki
                  right; refine ⟨by omega, fun y1 hy1 y2 hy2 hne j hj1 hj2 => ?_⟩
                  obtain ⟨HS, eA, eB, hHSb, _, hHSe, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA S2
                  let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
                  have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
                  have hS_bound : aS * b2 ≤ (Finset.univ.filter fun p : Fin aS × Fin b2 => HS.Adj (Sum.inl p.1) (Sum.inr p.2)).card + S_max := by
                    rw [hHSe]; change aS * b2 ≤ eS + S_max; omega
                  obtain ⟨P, hPp, hPl⟩ := htz.2.2 aS b2 t S_max r hzh.2 HS hHSb
                    (fun x => by rw [hdegHS_A x]; exact ht_degA (eA x).1 (eA x).2)
                    (fun y => by rw [hdegHS_B y]; exact ht_degB (eB y).1 (eB y).2)
                    hS_bound y1' y2' hne' j hj1 hj2
                  obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
                  have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
                  have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
                  exact ⟨Q.copy (congrArg Sum.inr h1) (congrArg Sum.inr h2), by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup, by rw [SimpleGraph.Walk.length_copy, hQl, hPl]⟩
                · dsimp only [lo_e, S_max, s1] at hge_lo ⊢; split_ifs <;> omega
              · rw [if_neg hoki] at hok_g; cases hok_g
          · rw [if_neg hzh]; exact hhi
    change (let p1 := go 0 (min (aS * b2) e_up); if !p1.2 then false else
            let p2 := go 1 p1.1; if !p2.2 then false else
            let p3 := go 2 p2.1; if !p3.2 then false else
            if okInterval (max (aS * t) (b2 * t)) p3.1 k_q1 then true
            else let s_cut := b2 / 3;
              if s_cut < b2 && aS * b2 ≥ s_cut then
                let lo_fd := max (max (aS * t) (b2 * t)) (aS * b2 - s_cut)
                okInterval lo_fd p3.1 k_q1 && okInterval (max (aS * t) (b2 * t)) (if lo_fd = 0 then 0 else lo_fd - 1) k_q1
              else false) = true at hchk
    dsimp only at hchk
    have hok0 : (go 0 (min (aS * b2) e_up)).2 = true := by cases h : (go 0 (min (aS * b2) e_up)).2 <;> simp [h] at hchk ⊢
    have he1 : eS ≤ (go 0 (min (aS * b2) e_up)).1 := hgo_sound 0 _ he_le_max hok0
    simp only [hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hok1 : (go 1 (go 0 (min (aS * b2) e_up)).1).2 = true := by cases h : (go 1 _).2 <;> simp [h] at hchk ⊢
    have he2 : eS ≤ (go 1 (go 0 (min (aS * b2) e_up)).1).1 := hgo_sound 1 _ he1 hok1
    simp only [hok1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hok2 : (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).2 = true := by cases h : (go 2 _).2 <;> simp [h] at hchk ⊢
    have he3 : eS ≤ (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).1 := hgo_sound 2 _ he2 hok2
    simp only [hok2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    let h3 := (go 2 (go 1 (go 0 (min (aS * b2) e_up)).1).1).1
    by_cases hrem : okInterval (max (aS * t) (b2 * t)) h3 k_q1 = true
    · exact hok_sound _ h3 k_q1 he_min_le he3 hk_q1_le hk_q1_paths hrem
    · rw [if_neg hrem] at hchk
      by_cases hcut : (b2 / 3 < b2 && aS * b2 ≥ b2 / 3) = true
      · rw [if_pos hcut, Bool.and_eq_true] at hchk
        let lo_fd := max (max (aS * t) (b2 * t)) (aS * b2 - b2 / 3)
        by_cases hge_fd : lo_fd ≤ eS
        · exact hok_sound lo_fd h3 k_q1 hge_fd he3 hk_q1_le hk_q1_paths hchk.1
        · exact hok_sound _ (if lo_fd = 0 then 0 else lo_fd - 1) k_q1 he_min_le (by split_ifs <;> omega) hk_q1_le hk_q1_paths hchk.2
      · rw [if_neg (by simp [hcut])] at hchk; cases hchk
/-- Soundness of `checkCase1PairWit`: 2-layer Case-I peel + 2-conn `BipGHLM` + `zipper_q1` + `Zipper-Hall`! -/
private lemma close_case1_pair_wit (hWit : Case1PairWitEngine) {s big delta W0 D c_num u_min req_max : ℕ}
    (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines)
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {wA : Fin s → ℕ} {wY : Fin big → ℕ}
    {cost1A cost2A : Fin s → ℕ} {cost1Y cost2Y : Fin big → ℕ}
    (hdel2 : 2 ≤ delta) (hs_pos : 0 < s) (hbig_pos : 0 < big)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (stA stY oa oj_cap : List ℕ) (zh_tbls : List (List ℕ))
    (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hc1A : ∀ x, cost1A x ≤ env1.getD (wA x) 0) (hc1Y : ∀ y, cost1Y y ≤ env1.getD (wY y) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hc2A : ∀ x, cost2A x ≤ env2.getD (wA x) 0) (hc2Y : ∀ y, cost2Y y ≤ env2.getD (wY y) 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hwA : ∀ x, wA x ≤ W0) (hwY : ∀ y, wY y ≤ W0)
    (hreq : req_max = 0 ∨ (∃ x, req_max ≤ wA x) ∨ (∃ y, req_max ≤ wY y))
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (hopp : ∀ (x : Fin s) (y : Fin big), wY y ≤ oa.getD (wA x) 0 ∧ wA x ≤ oa.getD (wY y) 0)
    (hoj : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      wY y ≤ oj_cap.getD (wA x) W0 ∧ wA x ≤ oj_cap.getD (wY y) W0)
    (hstA_len : W0 < stA.length) (hstY_len : W0 < stY.length)
    (hst2c_len : ∀ a0 t0, t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hzh_tbl_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_A : ∀ (kk : ℕ) (x1 x2 : Fin s), x1 ≠ x2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * j) →
      wA x2 ≤ (zh_tbls.getD kk []).getD (wA x1) 0)
    (hzh_Y : ∀ (kk : ℕ) (y1 y2 : Fin big), y1 ≠ y2 → 1 ≤ kk → kk ≤ s →
      (∀ j, 1 ≤ j → j ≤ kk → ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * j) →
      wY y2 ≤ (zh_tbls.getD kk []).getD (wY y1) 0)
    (hst2c_A : ∀ (a0 t0 : ℕ) (x1 x2 : Fin s), x1 ≠ x2 → t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 + t0 - 2 ≤ a0 - 1 ∧
        ∀ j, j < t0 - 1 → ∃ P : H.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * (l0 + j)) →
      wA x2 ≤ (st2cA a0 t0).getD (wA x1) 0)
    (hst2c_Y : ∀ (a0 t0 : ℕ) (y1 y2 : Fin big), y1 ≠ y2 → t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 + t0 - 2 ≤ a0 ∧
        ∀ j, j < t0 - 1 → ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * (l0 + j)) →
      wY y2 ≤ (st2cY a0 t0).getD (wY y1) 0)
    (DA : Finset (Fin s)) (DY : Finset (Fin big)) (hdrop2 : DA.card + DY.card = 2)
    (humin_lt : (s + big - 2) * u_min < D * bipEdgesIn H Finset.univ)
    (hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost1A x) + (∑ y ∈ Finset.univ \ DY, cost1Y y) + B1)
    (hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ + (∑ x ∈ Finset.univ \ DA, cost2A x) + (∑ y ∈ Finset.univ \ DY, cost2Y y) + B2)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (hchk : checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub = true) :
    False := by
  have heH_le_sb : bipEdgesIn H Finset.univ ≤ s * big := by
    rw [bipEdgesIn_univ_eq]
    calc (Finset.univ.filter fun p : Fin s × Fin big => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card
        ≤ (Finset.univ : Finset (Fin s × Fin big)).card := Finset.card_le_univ _
      _ = s * big := by simp
  have h2c_upgrade : ∀ (SA : Finset (Fin s)) (SB : Finset (Fin big)) (t0 : ℕ),
      2 ≤ t0 → t0 ≤ SA.card → t0 ≤ SB.card → SA.card + 2 ≤ 2 * t0 →
      (∀ x ∈ SA, t0 ≤ (SB.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ y ∈ SB, t0 ≤ (SA.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card) →
      (∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ (st2cA SA.card t0).getD (wA x1) 0) ∧
      (∀ y1 ∈ SB, ∀ y2 ∈ SB, y1 ≠ y2 → wY y2 ≤ (st2cY SA.card t0).getD (wY y1) 0) := by
    intro SA SB t0 ht2 hta htb h2t hdA hdB
    have haS_le : SA.card ≤ s := (Finset.card_le_univ SA).trans (by simp)
    obtain ⟨HS, eA, eB, hHSb, _, _, hdegHS_A, hdegHS_B, hliftA, hliftB⟩ := extract_pair_sub H hHb SA SB
    have hHS2c := hWit.2.1 HS ht2 htb h2t
      (fun x => by rw [hdegHS_A x]; exact hdA (eA x).1 (eA x).2)
      (fun y => by rw [hdegHS_B y]; exact hdB (eB y).1 (eB y).2)
    have hHSdeg : ∀ v : Fin SA.card ⊕ Fin SB.card, t0 ≤ (Finset.univ.filter fun w => HS.Adj v w).card := by
      intro v; cases v with
      | inl x =>
        have heq : (Finset.univ.filter fun w => HS.Adj (Sum.inl x) w).card =
            (Finset.univ.filter fun y : Fin SB.card => HS.Adj (Sum.inl x) (Sum.inr y)).card := by
          refine Finset.card_bij (fun w _ => match w with | Sum.inr y => y | Sum.inl _ => ⟨0, by omega⟩) ?_ ?_ ?_
          · intro w hw; rw [Finset.mem_filter] at hw ⊢; cases w with
            | inl _ => exfalso; rcases hHSb _ _ hw.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y => exact ⟨Finset.mem_univ _, hw.2⟩
          · intro w1 h1 w2 h2 h; rw [Finset.mem_filter] at h1 h2; cases w1 with
            | inl _ => exfalso; rcases hHSb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y1 => cases w2 with
              | inl _ => exfalso; rcases hHSb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
              | inr y2 => exact congrArg Sum.inr h
          · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
        rw [heq, hdegHS_A x]; exact hdA (eA x).1 (eA x).2
      | inr y =>
        have heq : (Finset.univ.filter fun w => HS.Adj (Sum.inr y) w).card =
            (Finset.univ.filter fun x : Fin SA.card => HS.Adj (Sum.inl x) (Sum.inr y)).card := by
          refine Finset.card_bij (fun w _ => match w with | Sum.inl x => x | Sum.inr _ => ⟨0, by omega⟩) ?_ ?_ ?_
          · intro w hw; rw [Finset.mem_filter] at hw ⊢; cases w with
            | inr _ => exfalso; rcases hHSb _ _ hw.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x => exact ⟨Finset.mem_univ _, hw.2.symm⟩
          · intro w1 h1 w2 h2 h; rw [Finset.mem_filter] at h1 h2; cases w1 with
            | inr _ => exfalso; rcases hHSb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x1 => cases w2 with
              | inr _ => exfalso; rcases hHSb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
              | inl x2 => exact congrArg Sum.inl h
          · intro x hx; rw [Finset.mem_filter] at hx; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.symm⟩, rfl⟩
        rw [heq, hdegHS_B y]; exact hdB (eB y).1 (eB y).2
    constructor
    · intro x1 hx1 x2 hx2 hne
      let x1' := eA.symm ⟨x1, hx1⟩; let x2' := eA.symm ⟨x2, hx2⟩
      have hne' : (Sum.inl x1' : Fin SA.card ⊕ Fin SB.card) ≠ Sum.inl x2' := fun h =>
        hne (congrArg Subtype.val (eA.symm.injective (Sum.inl.inj h)))
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm HS hHSb hHS2c ht2 hHSdeg (by omega) (Sum.inl x1') (Sum.inl x2') hne'
      have hev : ℓ % 2 = 0 := by obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega); have := (bip_walk_parity hHSb P0).mp rfl; rw [hP0l] at this; omega
      have hhi : ℓ / 2 + t0 - 2 ≤ SA.card - 1 := by
        obtain ⟨Pm, hPmp, hPml⟩ := hPex (t0 - 2) (by omega)
        have hwl := (walk_len_le_two_sides hHSb Pm hPmp).1 rfl rfl; omega
      refine hst2c_A SA.card t0 x1 x2 hne hta haS_le ht2 h2t ⟨ℓ / 2, by omega, hhi, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hPex j hj
      obtain ⟨Q, hQp, hQl⟩ := hliftA x1' x2' P hPp
      have h1 : (eA x1').1 = x1 := congrArg Subtype.val (eA.apply_symm_apply ⟨x1, hx1⟩)
      have h2 : (eA x2').1 = x2 := congrArg Subtype.val (eA.apply_symm_apply ⟨x2, hx2⟩)
      exact ⟨Q.copy (congrArg Sum.inl h1) (congrArg Sum.inl h2), by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup, by rw [SimpleGraph.Walk.length_copy, hQl, hPl]; omega⟩
    · intro y1 hy1 y2 hy2 hne
      let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
      have hne' : (Sum.inr y1' : Fin SA.card ⊕ Fin SB.card) ≠ Sum.inr y2' := fun h =>
        hne (congrArg Subtype.val (eB.symm.injective (Sum.inr.inj h)))
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm HS hHSb hHS2c ht2 hHSdeg (by omega) (Sum.inr y1') (Sum.inr y2') hne'
      have hev : ℓ % 2 = 0 := by obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega); have := (bip_walk_parity hHSb P0).mp rfl; rw [hP0l] at this; omega
      have hhi : ℓ / 2 + t0 - 2 ≤ SA.card := by
        obtain ⟨Pm, hPmp, hPml⟩ := hPex (t0 - 2) (by omega)
        have hwl := (walk_len_le_two_sides hHSb Pm hPmp).2.1 rfl rfl; omega
      refine hst2c_Y SA.card t0 y1 y2 hne hta haS_le ht2 h2t ⟨ℓ / 2, by omega, hhi, fun j hj => ?_⟩
      obtain ⟨P, hPp, hPl⟩ := hPex j hj
      obtain ⟨Q, hQp, hQl⟩ := hliftB y1' y2' P hPp
      have h1 : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
      have h2 : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
      exact ⟨Q.copy (congrArg Sum.inr h1) (congrArg Sum.inr h2), by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup, by rw [SimpleGraph.Walk.length_copy, hQl, hPl]; omega⟩
  unfold checkCase1PairWit checkCase1PairCell at hchk
  by_cases htriv1 : D * (s * big) ≤ (s + big - 2) * u_min
  · have hle : D * bipEdgesIn H Finset.univ ≤ D * (s * big) := Nat.mul_le_mul_left D heH_le_sb; omega
  · rw [if_neg htriv1] at hchk
    by_cases hdir : checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * (s * big)) ((s + big - 2) * c_num) = true
    · exact dual_kill hWit hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stA stY stY false
        hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj ∅ ∅ ∅ (Finset.Subset.refl ∅)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
        DA DY hdrop2 (s * big) heH_le_sb hrhs1 hrhs2 hdir
    · rw [if_neg hdir] at hchk
      by_cases ht1_bad : (t1 < delta || s < t1) = true
      · rw [if_pos ht1_bad] at hchk; cases hchk
      · rw [if_neg ht1_bad] at hchk
        have ht1_lo : delta ≤ t1 := by simp [Bool.or_eq_true] at ht1_bad; omega
        have ht1_hi : t1 ≤ s := by simp [Bool.or_eq_true] at ht1_bad; omega
        have hex_L1 : (t1 ≠ delta ∧ bipEdgesIn H Finset.univ ≤ eDegen s big t1) ∨
            ∃ (SA1 : Finset (Fin s)) (SB1 : Finset (Fin big)),
              (t1 = delta → SA1.card = s ∧ SB1.card = big) ∧
              t1 ≤ SA1.card ∧ t1 ≤ SB1.card ∧
              (∀ x ∈ SA1, t1 ≤ (SB1.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card) ∧
              (∀ y ∈ SB1, t1 ≤ (SA1.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card) ∧
              bipEdgesIn H Finset.univ ≤ ((SA1 ×ˢ SB1).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
                (t1 - 1) * (s + big - SA1.card - SB1.card) := by
          by_cases hteq : t1 = delta
          · subst hteq; right
            refine ⟨Finset.univ, Finset.univ, fun _ => by simp, ?_, ?_, ?_, ?_, ?_⟩
            · have := hdegB ⟨0, hbig_pos⟩; have hle : (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr ⟨0, hbig_pos⟩)).card ≤ s := (Finset.card_le_univ _).trans (by simp); simp; omega
            · have := hdegA ⟨0, hs_pos⟩; have hle : (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl ⟨0, hs_pos⟩) (Sum.inr y)).card ≤ big := (Finset.card_le_univ _).trans (by simp); simp; omega
            · intro x _; exact hdegA x
            · intro y _; exact hdegB y
            · rw [bipEdgesIn_univ_eq]; simp [Finset.univ_product_univ]
          · obtain ⟨S, hSdeg, hSne, hS0⟩ := hWit.1 H hHb t1 (by omega)
            by_cases hSe : S = ∅
            · exact Or.inl ⟨hteq, hS0 hSe⟩
            · right
              have hSpos : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
              let SA1 := Finset.univ.filter fun x : Fin s => Sum.inl x ∈ S
              let SB1 := Finset.univ.filter fun y : Fin big => Sum.inr y ∈ S
              have hScard : S.card = SA1.card + SB1.card := by
                have h1 := (extract_bip_sub H hHb S)
                obtain ⟨_, _, _, _, _, hc, _, _, _, _⟩ := h1; exact hc
              have hSe_eq : bipEdgesIn H S = ((SA1 ×ˢ SB1).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
                unfold bipEdgesIn; congr 1; ext ⟨x, y⟩; simp [SA1, SB1, and_assoc]
              have hdA1 : ∀ x ∈ SA1, t1 ≤ (SB1.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                intro x hx; have hxS : Sum.inl x ∈ S := (Finset.mem_filter.mp hx).2
                have hd := hSdeg (Sum.inl x) hxS
                have heq : (S.filter (H.Adj (Sum.inl x))).card = (SB1.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                  refine Finset.card_bij (fun z _ => match z with | Sum.inr y => y | Sum.inl _ => ⟨0, hbig_pos⟩) ?_ ?_ ?_
                  · intro z hz; rw [Finset.mem_filter] at hz ⊢; cases z with
                    | inl _ => exfalso; rcases hHb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                    | inr y => exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩, hz.2⟩
                  · intro z1 h1 z2 h2 h; rw [Finset.mem_filter] at h1 h2; cases z1 with
                    | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                    | inr y1 => cases z2 with
                      | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr y2 => exact congrArg Sum.inr h
                  · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy.1).2, hy.2⟩, rfl⟩
                omega
              have hdB1 : ∀ y ∈ SB1, t1 ≤ (SA1.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                intro y hy; have hyS : Sum.inr y ∈ S := (Finset.mem_filter.mp hy).2
                have hd := hSdeg (Sum.inr y) hyS
                have heq : (S.filter (H.Adj (Sum.inr y))).card = (SA1.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                  refine Finset.card_bij (fun z _ => match z with | Sum.inl x => x | Sum.inr _ => ⟨0, hs_pos⟩) ?_ ?_ ?_
                  · intro z hz; rw [Finset.mem_filter] at hz ⊢; cases z with
                    | inr _ => exfalso; rcases hHb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                    | inl x => exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩, hz.2.symm⟩
                  · intro z1 h1 z2 h2 h; rw [Finset.mem_filter] at h1 h2; cases z1 with
                    | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                    | inl x1 => cases z2 with
                      | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl x2 => exact congrArg Sum.inl h
                  · intro x hx; rw [Finset.mem_filter] at hx; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx.1).2, hx.2.symm⟩, rfl⟩
                omega
              have hA1_ge : t1 ≤ SA1.card ∧ t1 ≤ SB1.card := by
                obtain ⟨v0, hv0⟩ := hSpos
                cases v0 with
                | inl x0 =>
                  have hx0 : x0 ∈ SA1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
                  have hB : t1 ≤ SB1.card := (hdA1 x0 hx0).trans (Finset.card_le_card (Finset.filter_subset _ _))
                  obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < SB1.card)
                  exact ⟨(hdB1 y0 hy0).trans (Finset.card_le_card (Finset.filter_subset _ _)), hB⟩
                | inr y0 =>
                  have hy0 : y0 ∈ SB1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩
                  have hA : t1 ≤ SA1.card := (hdB1 y0 hy0).trans (Finset.card_le_card (Finset.filter_subset _ _))
                  obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < SA1.card)
                  exact ⟨hA, (hdA1 x0 hx0).trans (Finset.card_le_card (Finset.filter_subset _ _))⟩
              have he1 := hSne hSpos; rw [hSe_eq, hScard, Nat.sub_add_eq] at he1
              exact ⟨SA1, SB1, fun h => False.elim (hteq h), hA1_ge.1, hA1_ge.2, hdA1, hdB1, he1⟩
        let emp1_ok := (t1 == delta) ||
          (decide (D * eDegen s big t1 ≤ (s + big - 2) * u_min) ||
           checkSwDualTernaryLe s big 0 0 0 delta W0 req_max false env1 B1 env2 B2 stA stY oa oj_cap stA stY stY (D * eDegen s big t1) ((s + big - 2) * c_num))
        have hemp1 : emp1_ok = true := by cases h : emp1_ok <;> simp [emp1_ok, h] at hchk ⊢
        rcases hex_L1 with ⟨htne, hed1⟩ | ⟨SA1, SB1, hfull_sz, hA1_ge, hB1_ge, hdA1, hdB1, he1_bnd⟩
        · dsimp only [emp1_ok] at hemp1
          have hbf : (t1 == delta) = false := beq_false_of_ne htne
          rw [hbf, Bool.false_or, Bool.or_eq_true] at hemp1
          rcases hemp1 with hu | hsw
          · rw [decide_eq_true_eq] at hu
            have hle : D * bipEdgesIn H Finset.univ ≤ D * eDegen s big t1 := Nat.mul_le_mul_left D hed1; omega
          · exact dual_kill hWit hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap stA stY stY false
              hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj ∅ ∅ ∅ (Finset.Subset.refl ∅)
              (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
              DA DY hdrop2 (eDegen s big t1) hed1 hrhs1 hrhs2 hsw
        · dsimp only [emp1_ok] at hemp1
          simp only [hemp1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          let a1 := SA1.card; let b1 := SB1.card
          have ha1_le : a1 ≤ s := (Finset.card_le_univ SA1).trans (by simp)
          have hb1_le : b1 ≤ big := (Finset.card_le_univ SB1).trans (by simp)
          let aLo1 := if t1 = delta then s else t1
          let bLo1 := if t1 = delta then big else t1
          have haLo1 : aLo1 ≤ a1 := by
            dsimp only [aLo1]; split_ifs with h
            · exact (hfull_sz h).1.ge
            · exact hA1_ge
          have hbLo1 : bLo1 ≤ b1 := by
            dsimp only [bLo1]; split_ifs with h
            · exact (hfull_sz h).2.ge
            · exact hB1_ge
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk (a1 - aLo1) (List.mem_range.mpr (by omega)))
            (b1 - bLo1) (List.mem_range.mpr (by omega))
          have ha1e : aLo1 + (a1 - aLo1) = a1 := by omega
          have hb1e : bLo1 + (b1 - bLo1) = b1 := by omega
          dsimp only [aLo1, bLo1] at ha1e hb1e h1
          simp only [ha1e, hb1e] at h1
          let ep1 := (t1 - 1) * (s + big - a1 - b1)
          let stA1 := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stA (st2cA a1 t1) else stA
          let stY1_2c := if 2 * t1 ≥ a1 + 2 && t1 ≥ 2 then listMin stY (st2cY a1 t1) else stY
          have hstA1_len : W0 < stA1.length := by
            dsimp only [stA1]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_length]; exact lt_min hstA_len (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).1
            · exact hstA_len
          have hstY1_2c_len : W0 < stY1_2c.length := by
            dsimp only [stY1_2c]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_length]; exact lt_min hstY_len (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).2
            · exact hstY_len
          have hsameA1 : ∀ x1 ∈ SA1, ∀ x2 ∈ SA1, x1 ≠ x2 → wA x2 ≤ stA1.getD (wA x1) 0 := by
            intro x1 hx1 x2 hx2 hne; dsimp only [stA1]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                    (by have := hwA x1; have := (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).1; omega)]
              exact le_min (hsameA x1 x2 hne) ((h2c_upgrade SA1 SB1 t1 hc.2 hA1_ge hB1_ge hc.1 hdA1 hdB1).1 x1 hx1 x2 hx2 hne)
            · exact hsameA x1 x2 hne
          have hsameY1_2c : ∀ y1 ∈ SB1, ∀ y2 ∈ SB1, y1 ≠ y2 → wY y2 ≤ stY1_2c.getD (wY y1) 0 := by
            intro y1 hy1 y2 hy2 hne; dsimp only [stY1_2c]; split_ifs with hc
            · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
              rw [listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                    (by have := hwY y1; have := (hst2c_len a1 t1 hA1_ge ha1_le hc.2 hc.1).2; omega)]
              exact le_min (hsameY y1 y2 hne) ((h2c_upgrade SA1 SB1 t1 hc.2 hA1_ge hB1_ge hc.1 hdA1 hdB1).2 y1 hy1 y2 hy2 hne)
            · exact hsameY y1 y2 hne
          let t2 := match sub.find? (fun p => p.1 == a1 && p.2.1 == b1) with | some p => p.2.2 | none => 0
          by_cases ht2_0 : t2 = 0
          · rw [if_pos ht2_0] at h1
            have he1_up : ((SA1 ×ˢ SB1).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ a1 * b1 :=
              (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product SA1 SB1)
            exact close_sblock_fast hWit htz hHb hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap
              stA1 stY1_2c stY1_2c zh_tbls hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj
              SA1 SB1 SB1 (Finset.Subset.refl SB1) hsameA1 hsameY1_2c hsameY1_2c hstA1_len hstY1_2c_len hzh_tbl_len hzh_A hzh_Y
              (by omega) hdA1 hdB1 he1_bnd he1_up DA DY hdrop2 humin_lt hrhs1 hrhs2 h1
          · rw [if_neg ht2_0] at h1
            by_cases ht2_bad : (t2 ≤ t1 || a1 < t2) = true
            · rw [if_pos ht2_bad] at h1; cases h1
            · rw [if_neg ht2_bad] at h1
              have ht2_gt : t1 < t2 := by simp [Bool.or_eq_true] at ht2_bad; omega
              have ht2_le : t2 ≤ a1 := by simp [Bool.or_eq_true] at ht2_bad; omega
              let k1_q1 :=
                if (t1 == a1) && b1 ≥ a1 + 1 then a1
                else if a1 ≥ 6 && t1 + 1 ≥ a1 && b1 ≥ 2 * a1 - 1 then a1 - 1
                else 0
              let stY1 := if k1_q1 ≥ 1 then listMin stY1_2c (zh_tbls.getD k1_q1 stY1_2c) else stY1_2c
              have hzh_getD : ∀ (kk : ℕ) (fb : List ℕ), 1 ≤ kk → kk ≤ s → zh_tbls.getD kk fb = zh_tbls.getD kk [] := fun kk fb h1' h2' => by
                have hlt := (hzh_tbl_len kk h1' h2').2; rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt]
              have hstY1_len : W0 < stY1.length := by
                dsimp only [stY1]; split_ifs with hk
                · have hkle : k1_q1 ≤ s := by dsimp only [k1_q1]; split_ifs <;> omega
                  rw [listMin_length, hzh_getD k1_q1 stY1_2c hk hkle]
                  exact lt_min hstY1_2c_len (hzh_tbl_len k1_q1 hk hkle).1
                · exact hstY1_2c_len
              have hsameY1 : ∀ y1 ∈ SB1, ∀ y2 ∈ SB1, y1 ≠ y2 → wY y2 ≤ stY1.getD (wY y1) 0 := by
                intro y1 hy1 y2 hy2 hne; dsimp only [stY1]; split_ifs with hk
                · have hkle : k1_q1 ≤ s := by dsimp only [k1_q1]; split_ifs <;> omega
                  rw [hzh_getD k1_q1 stY1_2c hk hkle,
                      listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                        (by have := hwY y1; have := (hzh_tbl_len k1_q1 hk hkle).1; omega)]
                  refine le_min (hsameY1_2c y1 hy1 y2 hy2 hne) (hzh_Y k1_q1 y1 y2 hne hk hkle fun j hj1 hj2 => ?_)
                  dsimp only [k1_q1] at hk hj2; split_ifs at hk hj2 with hc1 hc2
                  · rw [Bool.and_eq_true, decide_eq_true_eq] at hc1
                    have hcomp : ∀ x ∈ SA1, ∀ y ∈ SB1, H.Adj (Sum.inl x) (Sum.inr y) := fun x hx y hy => by
                      have hteq : t1 = a1 := beq_iff_eq.mp hc1.1
                      have hd := hdB1 y hy; rw [hteq] at hd
                      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ SA1) hd
                      have hx' : x ∈ SA1.filter (fun x => H.Adj (Sum.inl x) (Sum.inr y)) := heq.symm ▸ hx
                      exact (Finset.mem_filter.mp hx').2
                    exact hWit.2.2.1 SA1 SB1 hcomp hy1 hy2 hne hj1 hj2 (by omega)
                  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
                    obtain ⟨HS, eA, eB, _, _, _, hdegHS_A, hdegHS_B, _, hliftY⟩ := extract_pair_sub H hHb SA1 SB1
                    let y1' := eB.symm ⟨y1, hy1⟩; let y2' := eB.symm ⟨y2, hy2⟩
                    have hne' : y1' ≠ y2' := fun h => hne (congrArg Subtype.val (eB.symm.injective h))
                    obtain ⟨P, hPp, hPl⟩ := hWit.2.2.2.2.1 HS hc2.1.1 (by omega)
                      (fun x => by rw [hdegHS_A x]; have := hdA1 (eA x).1 (eA x).2; omega)
                      (fun y => by rw [hdegHS_B y]; have := hdB1 (eB y).1 (eB y).2; omega)
                      hne' hj1 hj2
                    obtain ⟨Q, hQp, hQl⟩ := hliftY y1' y2' P hPp
                    have ha' : (eB y1').1 = y1 := congrArg Subtype.val (eB.apply_symm_apply ⟨y1, hy1⟩)
                    have hb' : (eB y2').1 = y2 := congrArg Subtype.val (eB.apply_symm_apply ⟨y2, hy2⟩)
                    exact ⟨Q.copy (congrArg Sum.inr ha') (congrArg Sum.inr hb'), by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup, by rw [SimpleGraph.Walk.length_copy, hQl, hPl]⟩
                  · omega
                · exact hsameY1_2c y1 hy1 y2 hy2 hne
              rw [Bool.and_eq_true] at h1
              rcases h1 with ⟨hemp2_chk, hall2⟩
              obtain ⟨HS1, eA1, eB1, hHS1b, hHS1adj, hHS1e, _, _, _, _⟩ := extract_pair_sub H hHb SA1 SB1
              obtain ⟨S2_raw, hS2deg, hS2ne, hS20⟩ := hWit.1 HS1 hHS1b t2 (by omega)
              by_cases hS2e : S2_raw = ∅
              · have hed2 : ((SA1 ×ˢ SB1).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ eDegen a1 b1 t2 := by
                  rw [← hHS1e, ← bipEdgesIn_univ_eq]; exact hS20 hS2e
                exact close_sblock_fast hWit htz hHb hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap
                  stA1 stY1 stY1 zh_tbls hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj
                  SA1 SB1 SB1 (Finset.Subset.refl SB1) hsameA1 hsameY1 hsameY1 hstA1_len hstY1_len hzh_tbl_len hzh_A hzh_Y
                  (by omega) hdA1 hdB1 he1_bnd hed2 DA DY hdrop2 humin_lt hrhs1 hrhs2 hemp2_chk
              · have hS2pos : S2_raw.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS2e
                let SA2_raw := Finset.univ.filter fun x : Fin a1 => Sum.inl x ∈ S2_raw
                let SB2_raw := Finset.univ.filter fun y : Fin b1 => Sum.inr y ∈ S2_raw
                let SA2 : Finset (Fin s) := SA2_raw.image fun x => (eA1 x).1
                let SB2 : Finset (Fin big) := SB2_raw.image fun y => (eB1 y).1
                have hSA2_sub : SA2 ⊆ SA1 := fun x hx => by obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact (eA1 u).2
                have hSB2_sub : SB2 ⊆ SB1 := fun y hy => by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy; exact (eB1 v).2
                have hSA2_c : SA2.card = SA2_raw.card := Finset.card_image_of_injective _ (fun u1 u2 h => eA1.injective (Subtype.ext h))
                have hSB2_c : SB2.card = SB2_raw.card := Finset.card_image_of_injective _ (fun v1 v2 h => eB1.injective (Subtype.ext h))
                have hS2_card : S2_raw.card = SA2.card + SB2.card := by
                  obtain ⟨_, _, _, _, _, hc, _, _, _, _⟩ := extract_bip_sub HS1 hHS1b S2_raw
                  rw [hSA2_c, hSB2_c]; exact hc
                have hdA2 : ∀ x ∈ SA2, t2 ≤ (SB2.filter fun y => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                  intro x hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
                  have huS : Sum.inl u ∈ S2_raw := (Finset.mem_filter.mp hu).2
                  have hd := hS2deg (Sum.inl u) huS
                  have heq : (S2_raw.filter (HS1.Adj (Sum.inl u))).card = (SB2.filter fun y => H.Adj (Sum.inl (eA1 u).1) (Sum.inr y)).card := by
                    refine Finset.card_bij (fun z _ => match z with | Sum.inr v => (eB1 v).1 | Sum.inl _ => ⟨0, hbig_pos⟩) ?_ ?_ ?_
                    · intro z hz; rw [Finset.mem_filter] at hz ⊢; cases z with
                      | inl _ => exfalso; rcases hHS1b _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr v => exact ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩), (hHS1adj u v).mp hz.2⟩
                    · intro z1 h1' z2 h2' h; rw [Finset.mem_filter] at h1' h2'; cases z1 with
                      | inl _ => exfalso; rcases hHS1b _ _ h1'.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                      | inr v1 => cases z2 with
                        | inl _ => exfalso; rcases hHS1b _ _ h2'.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
                        | inr v2 => exact congrArg Sum.inr (eB1.injective (Subtype.ext h))
                    · intro y hy; rw [Finset.mem_filter] at hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy.1
                      exact ⟨Sum.inr v, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2, (hHS1adj u v).mpr hy.2⟩, rfl⟩
                  omega
                have hdB2 : ∀ y ∈ SB2, t2 ≤ (SA2.filter fun x => H.Adj (Sum.inl x) (Sum.inr y)).card := by
                  intro y hy; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
                  have hvS : Sum.inr v ∈ S2_raw := (Finset.mem_filter.mp hv).2
                  have hd := hS2deg (Sum.inr v) hvS
                  have heq : (S2_raw.filter (HS1.Adj (Sum.inr v))).card = (SA2.filter fun x => H.Adj (Sum.inl x) (Sum.inr (eB1 v).1)).card := by
                    refine Finset.card_bij (fun z _ => match z with | Sum.inl u => (eA1 u).1 | Sum.inr _ => ⟨0, hs_pos⟩) ?_ ?_ ?_
                    · intro z hz; rw [Finset.mem_filter] at hz ⊢; cases z with
                      | inr _ => exfalso; rcases hHS1b _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl u => exact ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩), (hHS1adj u v).mp hz.2.symm⟩
                    · intro z1 h1' z2 h2' h; rw [Finset.mem_filter] at h1' h2'; cases z1 with
                      | inr _ => exfalso; rcases hHS1b _ _ h1'.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                      | inl u1 => cases z2 with
                        | inr _ => exfalso; rcases hHS1b _ _ h2'.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
                        | inl u2 => exact congrArg Sum.inl (eA1.injective (Subtype.ext h))
                    · intro x hx; rw [Finset.mem_filter] at hx; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx.1
                      exact ⟨Sum.inl u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, ((hHS1adj u v).mpr hx.2).symm⟩, rfl⟩
                  omega
                have hA2_ge : t2 ≤ SA2.card ∧ t2 ≤ SB2.card := by
                  obtain ⟨v0, hv0⟩ := hS2pos; cases v0 with
                  | inl u0 =>
                    have hx0 : (eA1 u0).1 ∈ SA2 := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩)
                    have hB : t2 ≤ SB2.card := (hdA2 _ hx0).trans (Finset.card_le_card (Finset.filter_subset _ _))
                    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < SB2.card)
                    exact ⟨(hdB2 y0 hy0).trans (Finset.card_le_card (Finset.filter_subset _ _)), hB⟩
                  | inr v0 =>
                    have hy0 : (eB1 v0).1 ∈ SB2 := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩)
                    have hA : t2 ≤ SA2.card := (hdB2 _ hy0).trans (Finset.card_le_card (Finset.filter_subset _ _))
                    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < SA2.card)
                    exact ⟨hA, (hdA2 x0 hx0).trans (Finset.card_le_card (Finset.filter_subset _ _))⟩
                have hA2_le : SA2.card ≤ a1 := Finset.card_le_card hSA2_sub
                have hB2_le : SB2.card ≤ b1 := Finset.card_le_card hSB2_sub
                have hS2_edges : bipEdgesIn HS1 S2_raw = ((SA2 ×ˢ SB2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
                  unfold bipEdgesIn
                  refine Finset.card_bij (fun p _ => ((eA1 p.1).1, (eB1 p.2).1)) ?_ ?_ ?_
                  · intro p hp; rw [Finset.mem_filter] at hp ⊢; rw [Finset.mem_product]
                    exact ⟨⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩),
                            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.2.1⟩)⟩,
                           (hHS1adj p.1 p.2).mp hp.2.2.2⟩
                  · intro p1 _ p2 _ h
                    exact Prod.ext (eA1.injective (Subtype.ext (congrArg Prod.fst h))) (eB1.injective (Subtype.ext (congrArg Prod.snd h)))
                  · intro q hq; rw [Finset.mem_filter, Finset.mem_product] at hq
                    obtain ⟨u, hu, hqu⟩ := Finset.mem_image.mp hq.1.1
                    obtain ⟨v, hv, hqv⟩ := Finset.mem_image.mp hq.1.2
                    refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2,
                      (hHS1adj u v).mpr (by rw [hqu, hqv]; exact hq.2)⟩, Prod.ext hqu hqv⟩
                have he2_bnd : bipEdgesIn H Finset.univ ≤ ((SA2 ×ˢ SB2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card +
                    (ep1 + (t2 - 1) * (a1 + b1 - SA2.card - SB2.card)) := by
                  have hpeel := hS2ne hS2pos
                  rw [bipEdgesIn_univ_eq, hHS1e, hS2_edges, hS2_card] at hpeel
                  have hsub : a1 + b1 - (SA2.card + SB2.card) = a1 + b1 - SA2.card - SB2.card := by omega
                  rw [hsub] at hpeel
                  have h1 := Nat.add_le_add_right hpeel ep1
                  have := he1_bnd.trans h1
                  omega
                have he2_up : ((SA2 ×ˢ SB2).filter fun p => H.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ SA2.card * SB2.card :=
                  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product SA2 SB2)
                have h2_chk := List.all_eq_true.mp (List.all_eq_true.mp hall2 (SA2.card - t2) (List.mem_range.mpr (by omega)))
                  (SB2.card - t2) (List.mem_range.mpr (by omega))
                have ha2e : t2 + (SA2.card - t2) = SA2.card := by omega
                have hb2e : t2 + (SB2.card - t2) = SB2.card := by omega
                rw [ha2e, hb2e] at h2_chk
                let stA2 := if 2 * t2 ≥ SA2.card + 2 && t2 ≥ 2 then listMin stA1 (st2cA SA2.card t2) else stA1
                let stY2 := if 2 * t2 ≥ SA2.card + 2 && t2 ≥ 2 then listMin stY1 (st2cY SA2.card t2) else stY1
                have hstA2_len : W0 < stA2.length := by
                  dsimp only [stA2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_length]; exact lt_min hstA1_len (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).1
                  · exact hstA1_len
                have hstY2_len : W0 < stY2.length := by
                  dsimp only [stY2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_length]; exact lt_min hstY1_len (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).2
                  · exact hstY1_len
                have hsameA2 : ∀ x1 ∈ SA2, ∀ x2 ∈ SA2, x1 ≠ x2 → wA x2 ≤ stA2.getD (wA x1) 0 := by
                  intro x1 hx1 x2 hx2 hne; dsimp only [stA2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_getD_le _ _ (wA x1) (by have := hwA x1; omega)
                          (by have := hwA x1; have := (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).1; omega)]
                    exact le_min (hsameA1 x1 (hSA2_sub hx1) x2 (hSA2_sub hx2) hne)
                      ((h2c_upgrade SA2 SB2 t2 hc.2 hA2_ge.1 hA2_ge.2 hc.1 hdA2 hdB2).1 x1 hx1 x2 hx2 hne)
                  · exact hsameA1 x1 (hSA2_sub hx1) x2 (hSA2_sub hx2) hne
                have hsameY2 : ∀ y1 ∈ SB2, ∀ y2 ∈ SB2, y1 ≠ y2 → wY y2 ≤ stY2.getD (wY y1) 0 := by
                  intro y1 hy1 y2 hy2 hne; dsimp only [stY2]; split_ifs with hc
                  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
                    rw [listMin_getD_le _ _ (wY y1) (by have := hwY y1; omega)
                          (by have := hwY y1; have := (hst2c_len SA2.card t2 hA2_ge.1 (by omega) hc.2 hc.1).2; omega)]
                    exact le_min (hsameY1 y1 (hSB2_sub hy1) y2 (hSB2_sub hy2) hne)
                      ((h2c_upgrade SA2 SB2 t2 hc.2 hA2_ge.1 hA2_ge.2 hc.1 hdA2 hdB2).2 y1 hy1 y2 hy2 hne)
                  · exact hsameY1 y1 (hSB2_sub hy1) y2 (hSB2_sub hy2) hne
                exact close_sblock_fast hWit htz hHb hs_pos hbig_pos hdegA hdegB env1 B1 env2 B2 stA stY oa oj_cap
                  stA2 stY1 stY2 zh_tbls hc1A hc1Y hmono1 hc2A hc2Y hmono2 hwA hwY hreq hsameA hsameY hopp hoj
                  SA2 SB1 SB2 hSB2_sub hsameA2 hsameY1 hsameY2 hstA2_len hstY2_len hzh_tbl_len hzh_A hzh_Y
                  (by omega) hdA2 hdB2 he2_bnd he2_up DA DY hdrop2 humin_lt hrhs1 hrhs2 h2_chk

private def checkCherry3ConnTable (m d delta : ℕ) (tbl : List ℕ) : Bool :=
  let k := delta - 2
  let lmax := m - 2 - (k - 1)
  (List.range tbl.length).all fun wS =>
    (List.range lmax).all fun di =>
      let l0 := 1 + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      decide (exactMaxT L d forb wS ≤ tbl.getD wS 0)

private def sameList_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [(1, 6, 1, 1, 1, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 2, 1, 1, [6, 6, 6, 6, 6, 4, 4]), (1, 6, 3, 1, 1, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 1, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 5, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 6, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 7, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 10, 1, 1, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 11, 1, 1, [6, 1, 0, 0, 0, 0, 0]), (1, 6, 12, 1, 1, [6, 0, 0, 0, 0, 0, 0]), (1, 6, 1, 1, 2, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 2, 1, 2, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 2, 1, 3, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 3, 1, 2, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 3, 1, 3, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 3, 1, 4, [6, 6, 6, 5, 4, 3, 2]), (1, 6, 4, 1, 3, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 5, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 1, 4, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 5, 1, 3, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 1, 5, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 5, 1, 4, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 3, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 5, 1, 5, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 4, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 3, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 2, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 5, 1, 6, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 5, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 4, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 3, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 2, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 6, 1, 6, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 5, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 4, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 3, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 10, 1, 2, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 1, 7, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 6, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 5, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 4, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 10, 1, 3, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 11, 1, 2, [6, 1, 0, 0, 0, 0, 0]), (1, 6, 4, 1, 6, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 4, 1, 7, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 8, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 9, [6, 5, 4, 4, 4, 1, 0])]

private def oppList_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ) :=
  [(1, 6, 4, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 4, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 4, 2, 3, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 3, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 4, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 4, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 5, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 5, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 6, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 6, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 7, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 7, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 8, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 8, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 9, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 9, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 6, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 3, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 3, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 4, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 4, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 5, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 5, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 6, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 6, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 7, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 7, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 8, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 8, 2, 3, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 3, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 8, 2, 4, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 4, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 8, 2, 5, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 5, true, [6, 2, 2, 0, 0, 0, 0])]

private def ch3List_13 : List (ℕ × ℕ × List ℕ) :=
  [(1, 5, [6, 6, 6, 5, 4, 3, 2]), (1, 7, [6, 4, 2, 1, 1, 0, 0])]

private def TradeTables_13 : Prop :=
  (∀ i : ℕ, i < sameList_13.length →
    let p := sameList_13.getD i (1, 0, 0, 0, 0, [])
    checkSameTradeTable 13 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = true) ∧
  (∀ i : ℕ, i < oppList_13.length →
    let p := oppList_13.getD i (1, 0, 0, 0, 0, false, [])
    checkOppTradeTable 13 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = true) ∧
  (∀ i : ℕ, i < ch3List_13.length →
    let p := ch3List_13.getD i (1, 0, [])
    checkCherry3ConnTable 13 p.1 p.2.1 p.2.2 = true)

private def StageClose_13 (W0 delta c_num u_min : ℕ) (env : List ℕ) : Prop :=
  TradeTables_13 → Case1PairWitEngine → BipGHLM → TradeoffAndZipperEngines →
  ∀ {R : SimpleGraph (Fin 37 ⊕ Fin 36)} {w : Fin 37 ⊕ Fin 36 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ v, w v ≤ W0) →
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (14 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 14 1 forb (w x)) →
    (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (14 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 14 1 forb (w x) ∧ w x ≤ exactMaxT 14 1 (fun r => forb ((14 - r) % 14)) (w y)) →
    ∀ {K : Finset (Fin 37 ⊕ Fin 36)}, 4 ≤ K.card →
      (R.induce (K : Set _)).Connected →
      (∀ x : (K : Set (Fin 37 ⊕ Fin 36)), ((R.induce (K : Set (Fin 37 ⊕ Fin 36))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card) →
      ∀ {u : Fin 37 ⊕ Fin 36 → ℕ},
        (∀ v ∈ K, u_min ≤ u v) →
        phi2 K u < 10000 * bipEdgesIn R K →
        (∀ v ∈ K, c_num ≤ u v + env.getD (w v) 0 + 0) →
        min (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ 12 →
        False

private def StageClose_13_Band (lo hi W0 delta c_num u_min : ℕ) (env : List ℕ) : Prop :=
  TradeTables_13 → Case1PairWitEngine → BipGHLM → TradeoffAndZipperEngines →
  ∀ {R : SimpleGraph (Fin 37 ⊕ Fin 36)} {w : Fin 37 ⊕ Fin 36 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ v, w v ≤ W0) →
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (14 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 14 1 forb (w x)) →
    (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (14 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 14 1 forb (w x) ∧ w x ≤ exactMaxT 14 1 (fun r => forb ((14 - r) % 14)) (w y)) →
    ∀ {K : Finset (Fin 37 ⊕ Fin 36)}, 4 ≤ K.card →
      (R.induce (K : Set _)).Connected →
      (∀ x : (K : Set (Fin 37 ⊕ Fin 36)), ((R.induce (K : Set (Fin 37 ⊕ Fin 36))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card) →
      ∀ {u : Fin 37 ⊕ Fin 36 → ℕ},
        (∀ v ∈ K, u_min ≤ u v) →
        phi2 K u < 10000 * bipEdgesIn R K →
        (∀ v ∈ K, c_num ≤ u v + env.getD (w v) 0 + 0) →
        lo ≤ min (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card →
        min (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ hi →
        False

private def StageClose_13_Cell (slo shi blo bhi W0 delta c_num u_min : ℕ) (env : List ℕ) : Prop :=
  TradeTables_13 → Case1PairWitEngine → BipGHLM → TradeoffAndZipperEngines →
  ∀ {R : SimpleGraph (Fin 37 ⊕ Fin 36)} {w : Fin 37 ⊕ Fin 36 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ v, w v ≤ W0) →
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (14 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 14 1 forb (w x)) →
    (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 14 → forb r = true → ∃ h : ℕ, 13 ≤ h ∧ h < 14 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (14 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 14 1 forb (w x) ∧ w x ≤ exactMaxT 14 1 (fun r => forb ((14 - r) % 14)) (w y)) →
    ∀ {K : Finset (Fin 37 ⊕ Fin 36)}, 4 ≤ K.card →
      (R.induce (K : Set _)).Connected →
      (∀ x : (K : Set (Fin 37 ⊕ Fin 36)), ((R.induce (K : Set (Fin 37 ⊕ Fin 36))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card) →
      ∀ {u : Fin 37 ⊕ Fin 36 → ℕ},
        (∀ v ∈ K, u_min ≤ u v) →
        phi2 K u < 10000 * bipEdgesIn R K →
        (∀ v ∈ K, c_num ≤ u v + env.getD (w v) 0 + 0) →
        slo ≤ min (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card →
        min (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ shi →
        blo ≤ max (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card →
        max (Finset.univ.filter fun x : Fin 37 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 36 => Sum.inr y ∈ K).card ≤ bhi →
        False

private lemma bud_of_pointwise_pen {V : Type*} [DecidableEq V]
    {K : Finset V} {u w pen : V → ℕ} {c B : ℕ} {env : List ℕ}
    (hpw : ∀ v ∈ K, c ≤ u v + env.getD (w v) 0 + pen v)
    (hpen : (∑ v ∈ K, pen v) ≤ B)
    (D2 : Finset V) (hsub : D2 ⊆ K) (hc : D2.card = 2) :
    (K.card - 2) * c ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, env.getD (w v) 0) + B := by
  have hcard : (K \ D2).card = K.card - 2 := by rw [Finset.card_sdiff_of_subset hsub, hc]
  have hsum : (K.card - 2) * c ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, env.getD (w v) 0) + (∑ v ∈ K \ D2, pen v) := by
    calc (K.card - 2) * c = ∑ _ ∈ K \ D2, c := by rw [Finset.sum_const, smul_eq_mul, hcard]
      _ ≤ ∑ v ∈ K \ D2, (u v + env.getD (w v) 0 + pen v) :=
            Finset.sum_le_sum fun v hv => hpw v (Finset.mem_sdiff.mp hv).1
      _ = (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, env.getD (w v) 0) + (∑ v ∈ K \ D2, pen v) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hpen_le : (∑ v ∈ K \ D2, pen v) ≤ B :=
    (Finset.sum_le_sum_of_subset (Finset.sdiff_subset)).trans hpen
  omega
/-- Check `Lo[a] ≥ u_min` for all `a ≤ W0`. -/
private def checkMonoEnv (W0 : ℕ) (env : List ℕ) : Bool :=
  (List.range (W0 + 1)).all fun j =>
    (List.range (j + 1)).all fun i => decide (env.getD i 0 ≤ env.getD j 0)
private lemma mono_of_checkMonoEnv {W0 : ℕ} {env : List ℕ}
    (hchk : checkMonoEnv W0 env = true) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W0) :
    env.getD i 0 ≤ env.getD j 0 := by
  have h1 := List.all_eq_true.mp hchk j (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr (by omega))
  exact decide_eq_true_eq.mp h2
/-- Check cherry-step invariant transfer `(Lo, env) -> (Lo2, env2)` for all `a ≤ W0`. -/
private lemma close_case1_oriented_13 (hWit : Case1PairWitEngine) {aR bR s big d delta W0 D c_num u_min req_max : ℕ}
    (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w v ≤ W0)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 13 + d → forb r = true →
          ∃ h : ℕ, 13 ≤ h ∧ h < 13 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (13 + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (13 + d) d forb (w x))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 13 + d → forb r = true →
          ∃ h : ℕ, 13 ≤ h ∧ h < 13 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (13 + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (13 + d) d forb (w x) ∧
        w x ≤ exactMaxT (13 + d) d (fun r => forb ((13 + d - r) % (13 + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    (eo : (Fin s ⊕ Fin big) ≃ (K : Set (Fin aR ⊕ Fin bR)))
    (hadj : ∀ u v, H.Adj u v ↔ R.Adj (eo u).1 (eo v).1)
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hsideA : ∀ x1 x2 : Fin s, (eo (Sum.inl x1)).1.isLeft = (eo (Sum.inl x2)).1.isLeft)
    (hsideY : ∀ y1 y2 : Fin big, (eo (Sum.inr y1)).1.isLeft = (eo (Sum.inr y2)).1.isLeft)
    (hsideOpp : ∀ (x : Fin s) (y : Fin big),
      ((eo (Sum.inl x)).1.isLeft ∧ (eo (Sum.inr y)).1.isRight) ∨
      ((eo (Sum.inl x)).1.isRight ∧ (eo (Sum.inr y)).1.isLeft))
    (hdel2 : 2 ≤ delta) (hs_del : delta ≤ s) (hs_le8 : s ≤ 12) (hs_big : s ≤ big)
    (hH2c : H.Connected ∧ ∀ v : Fin s ⊕ Fin big, (H.induce {z | z ≠ v}).Connected)
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    {u cost1 cost2 : Fin aR ⊕ Fin bR → ℕ}
    (hu_min : ∀ v ∈ K, u_min ≤ u v)
    (hphiH : phi2 Finset.univ (fun z => u (eo z).1) < D * bipEdgesIn H Finset.univ)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (hc1 : ∀ v ∈ K, cost1 v ≤ env1.getD (w v) 0)
    (hc2 : ∀ v ∈ K, cost2 v ≤ env2.getD (w v) 0)
    (hmono1 : ∀ i j, i ≤ j → j ≤ W0 → env1.getD i 0 ≤ env1.getD j 0)
    (hmono2 : ∀ i j, i ≤ j → j ≤ W0 → env2.getD i 0 ≤ env2.getD j 0)
    (hbud1 : ∀ D2 : Finset (Fin aR ⊕ Fin bR), D2 ⊆ K → D2.card = 2 →
      (K.card - 2) * c_num ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, cost1 v) + B1)
    (hbud2 : ∀ D2 : Finset (Fin aR ⊕ Fin bR), D2 ⊆ K → D2.card = 2 →
      (K.card - 2) * c_num ≤ (∑ v ∈ K \ D2, u v) + (∑ v ∈ K \ D2, cost2 v) + B2)
    (hreq : req_max = 0 ∨ ∃ v ∈ K, req_max ≤ w v)
    (stA stY oa oj_raw oj_cap : List ℕ) (zh_tbls : List (List ℕ)) (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hstA_len : W0 < stA.length) (hstY_len : W0 < stY.length)
    (hoa_len : W0 < oa.length) (hoj_raw_len : W0 < oj_raw.length)
    (hstA_chk : checkSameTradeTable 13 d W0 (delta - 1) 1 (s - (delta - 1)) stA = true)
    (hstY_chk : checkSameTradeTable 13 d W0 (delta - 1) 1 (s - (delta - 1) + 1) stY = true)
    (hoa_chk : checkOppTradeTable 13 d W0 (delta - 1) 2 (s - (delta - 1) + 1) false oa = true)
    (hoj_raw_chk : checkOppTradeTable 13 d W0 (delta - 1) 2 (s - (delta - 1) + 1) true oj_raw = true)
    (hoj_cap_ok : ∀ (x : Fin s) (y : Fin big), H.Adj (Sum.inl x) (Sum.inr y) →
      w (eo (Sum.inr y)).1 ≤ oj_raw.getD (w (eo (Sum.inl x)).1) 0 →
      w (eo (Sum.inl x)).1 ≤ oj_raw.getD (w (eo (Sum.inr y)).1) 0 →
      w (eo (Sum.inr y)).1 ≤ oj_cap.getD (w (eo (Sum.inl x)).1) W0 ∧
      w (eo (Sum.inl x)).1 ≤ oj_cap.getD (w (eo (Sum.inr y)).1) W0)
    (hzh_len : ∀ kk, 1 ≤ kk → kk ≤ s → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_chk : ∀ kk, 1 ≤ kk → kk ≤ s → checkSameTradeTable 13 d W0 kk 1 1 (zh_tbls.getD kk []) = true)
    (hst2c_len : ∀ a0 t0, t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hst2c_chk : ∀ a0 t0, t0 ≤ a0 → a0 ≤ s → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      checkSameTradeTable 13 d W0 (t0 - 1) 1 (a0 - t0 + 1) (st2cA a0 t0) = true ∧
      checkSameTradeTable 13 d W0 (t0 - 1) 1 (a0 - t0 + 2) (st2cY a0 t0) = true)
    (t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (hchk : checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY t1 sub = true) :
    False := by
  have hKcard : K.card = s + big := by
    have := Fintype.card_congr eo; simp at this; omega
  have hdegH : ∀ v : Fin s ⊕ Fin big, delta ≤ (Finset.univ.filter fun q => H.Adj v q).card := by
    intro v; cases v with
    | inl x =>
      have heq : (Finset.univ.filter fun q => H.Adj (Sum.inl x) q).card =
          (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card := by
        refine Finset.card_bij (fun q _ => match q with | Sum.inr y => y | Sum.inl _ => ⟨0, by omega⟩) ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
          | inl _ => exfalso; rcases hHb _ _ hq.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
          | inr y => exact ⟨Finset.mem_univ _, hq.2⟩
        · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
          | inl _ => exfalso; rcases hHb _ _ h1.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
          | inr y1 => cases q2 with
            | inl _ => exfalso; rcases hHb _ _ h2.2 with ⟨_, hr⟩ | ⟨hr, _⟩ <;> cases hr
            | inr y2 => exact congrArg Sum.inr h
        · intro y hy; rw [Finset.mem_filter] at hy; exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, rfl⟩
      rw [heq]; exact hdegA x
    | inr y =>
      have heq : (Finset.univ.filter fun q => H.Adj (Sum.inr y) q).card =
          (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card := by
        refine Finset.card_bij (fun q _ => match q with | Sum.inl x => x | Sum.inr _ => ⟨0, by omega⟩) ?_ ?_ ?_
        · intro q hq; rw [Finset.mem_filter] at hq ⊢; cases q with
          | inr _ => exfalso; rcases hHb _ _ hq.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
          | inl x => exact ⟨Finset.mem_univ _, hq.2.symm⟩
        · intro q1 h1 q2 h2 h; rw [Finset.mem_filter] at h1 h2; cases q1 with
          | inr _ => exfalso; rcases hHb _ _ h1.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
          | inl x1 => cases q2 with
            | inr _ => exfalso; rcases hHb _ _ h2.2 with ⟨hl, _⟩ | ⟨_, hl⟩ <;> cases hl
            | inl x2 => exact congrArg Sum.inl h
        · intro x hx; rw [Finset.mem_filter] at hx; exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.symm⟩, rfl⟩
      rw [heq]; exact hdegB y
  let uH : Fin s ⊕ Fin big → ℕ := fun z => u (eo z).1
  have hne_od : (Finset.univ : Finset (Fin s ⊕ Fin big)).offDiag.Nonempty := by
    have h1 : 1 < (Finset.univ : Finset (Fin s ⊕ Fin big)).card := by simp; omega
    obtain ⟨z1, hz1, z2, hz2, hne⟩ := Finset.one_lt_card.mp h1
    exact ⟨(z1, z2), Finset.mem_offDiag.mpr ⟨hz1, hz2, hne⟩⟩
  obtain ⟨M, hM⟩ := Finset.max_of_nonempty (hne_od.image fun p => uH p.1 + uH p.2)
  have hmem := Finset.mem_of_max hM
  rw [Finset.mem_image] at hmem
  obtain ⟨⟨z1, z2⟩, hp, hpeq⟩ := hmem
  have hp' := Finset.mem_offDiag.mp hp
  have hz12 : z1 ≠ z2 := hp'.2.2
  let D_H : Finset (Fin s ⊕ Fin big) := {z1, z2}
  let DA : Finset (Fin s) := Finset.univ.filter fun x => Sum.inl x ∈ D_H
  let DY : Finset (Fin big) := Finset.univ.filter fun y => Sum.inr y ∈ D_H
  let D2 : Finset (Fin aR ⊕ Fin bR) := {(eo z1).1, (eo z2).1}
  have hD_H_card : D_H.card = 2 := Finset.card_pair hz12
  have hdrop2 : DA.card + DY.card = 2 := by
    have heq : D_H.card = DA.card + DY.card := by
      have hdisj : Disjoint (DA.image Sum.inl) (DY.image Sum.inr) := Finset.disjoint_left.mpr fun z h1 h2 => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y, _, h⟩ := Finset.mem_image.mp h2; cases h
      have hun : D_H = DA.image Sum.inl ∪ DY.image Sum.inr := by
        ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
      rw [hun, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
    omega
  have hD2_sub : D2 ⊆ K := by intro v hv; simp only [D2, Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl; exact (eo z1).2; exact (eo z2).2
  have hD2_card : D2.card = 2 := Finset.card_pair (fun h => hz12 (eo.injective (Subtype.ext h)))
  have hsum_sdiff_eq : ∀ f : Fin aR ⊕ Fin bR → ℕ,
      (∑ v ∈ K \ D2, f v) = (∑ x ∈ Finset.univ \ DA, f (eo (Sum.inl x)).1) + (∑ y ∈ Finset.univ \ DY, f (eo (Sum.inr y)).1) := by
    intro f
    have h1 : (∑ v ∈ K \ D2, f v) = ∑ z ∈ Finset.univ \ D_H, f (eo z).1 := by
      symm; refine Finset.sum_bij (fun z _ => (eo z).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z hz; rw [Finset.mem_sdiff] at hz ⊢
        refine ⟨(eo z).2, fun h => hz.2 ?_⟩
        simp only [D2, D_H, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h; exact Or.inl (eo.injective (Subtype.ext h)); exact Or.inr (eo.injective (Subtype.ext h))
      · intro a _ b _ h; exact eo.injective (Subtype.ext h)
      · intro v hv; rw [Finset.mem_sdiff] at hv
        refine ⟨eo.symm ⟨v, hv.1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hv.2 ?_⟩, congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv.1⟩)⟩
        simp only [D2, D_H, Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h
        · left; exact congrArg Subtype.val ((eo.apply_symm_apply ⟨v, hv.1⟩).symm.trans (congrArg eo h))
        · right; exact congrArg Subtype.val ((eo.apply_symm_apply ⟨v, hv.1⟩).symm.trans (congrArg eo h))
    rw [h1]
    have hdisj : Disjoint ((Finset.univ \ DA).image Sum.inl) ((Finset.univ \ DY).image Sum.inr) :=
      Finset.disjoint_left.mpr fun z ha hb => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, _, h⟩ := Finset.mem_image.mp hb; cases h
    have hun : Finset.univ \ D_H = (Finset.univ \ DA).image Sum.inl ∪ (Finset.univ \ DY).image Sum.inr := by
      ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
    rw [hun, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
  have hphi_eq_sdiff : phi2 Finset.univ uH = ∑ v ∈ K \ D2, u v := by
    have hsum_split : (∑ z : Fin s ⊕ Fin big, uH z) = (∑ z ∈ Finset.univ \ D_H, uH z) + (uH z1 + uH z2) := by
      rw [← Finset.sum_pair hz12, Finset.sum_sdiff (Finset.subset_univ D_H)]
    have hphi_val : phi2 Finset.univ uH = (∑ z : Fin s ⊕ Fin big, uH z) - (uH z1 + uH z2) := by
      unfold phi2; rw [hM, ← hpeq]; rfl
    have hsum_sdiff_u : (∑ z ∈ Finset.univ \ D_H, uH z) = ∑ v ∈ K \ D2, u v := by
      have h2 := hsum_sdiff_eq u
      have hdisj : Disjoint ((Finset.univ \ DA).image Sum.inl) ((Finset.univ \ DY).image Sum.inr) :=
        Finset.disjoint_left.mpr fun z ha hb => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, _, h⟩ := Finset.mem_image.mp hb; cases h
      have hun : Finset.univ \ D_H = (Finset.univ \ DA).image Sum.inl ∪ (Finset.univ \ DY).image Sum.inr := by
        ext z; cases z with | inl x => simp [DA] | inr y => simp [DY]
      rw [h2, hun, Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    omega
  have humin_lt : (s + big - 2) * u_min < D * bipEdgesIn H Finset.univ := by
    have h1 : (K.card - 2) * u_min ≤ ∑ v ∈ K \ D2, u v := by
      have hc : (K \ D2).card = K.card - 2 := by rw [Finset.card_sdiff_of_subset hD2_sub, hD2_card]
      calc (K.card - 2) * u_min = ∑ _ ∈ K \ D2, u_min := by rw [Finset.sum_const, smul_eq_mul, hc]
        _ ≤ ∑ v ∈ K \ D2, u v := Finset.sum_le_sum fun v hv => hu_min v (Finset.mem_sdiff.mp hv).1
    have hlt : ∑ v ∈ K \ D2, u v < D * bipEdgesIn H Finset.univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard] at h1; omega
  have hrhs1 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ +
      (∑ x ∈ Finset.univ \ DA, cost1 (eo (Sum.inl x)).1) + (∑ y ∈ Finset.univ \ DY, cost1 (eo (Sum.inr y)).1) + B1 := by
    have h1 := hbud1 D2 hD2_sub hD2_card
    have hlt : ∑ v ∈ K \ D2, u v < D * bipEdgesIn H Finset.univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard, hsum_sdiff_eq cost1] at h1; omega
  have hrhs2 : (s + big - 2) * c_num < D * bipEdgesIn H Finset.univ +
      (∑ x ∈ Finset.univ \ DA, cost2 (eo (Sum.inl x)).1) + (∑ y ∈ Finset.univ \ DY, cost2 (eo (Sum.inr y)).1) + B2 := by
    have h1 := hbud2 D2 hD2_sub hD2_card
    have hlt : ∑ v ∈ K \ D2, u v < D * bipEdgesIn H Finset.univ := by rw [← hphi_eq_sdiff]; exact hphiH
    rw [hKcard, hsum_sdiff_eq cost2] at h1; omega
  refine close_case1_pair_wit hWit hghlm htz hHb hdel2 (by omega) (by omega) hdegA hdegB
    env1 B1 env2 B2 stA stY oa oj_cap zh_tbls st2cA st2cY
    (fun x => hc1 _ (eo (Sum.inl x)).2) (fun y => hc1 _ (eo (Sum.inr y)).2) hmono1
    (fun x => hc2 _ (eo (Sum.inl x)).2) (fun y => hc2 _ (eo (Sum.inr y)).2) hmono2
    (fun x => hw _) (fun y => hw _)
    (by rcases hreq with rfl | ⟨v, hv, hvw⟩
        · exact Or.inl rfl
        · right; cases hz : eo.symm ⟨v, hv⟩ with
          | inl x => left; refine ⟨x, ?_⟩; have h1 : (eo (Sum.inl x)).1 = v := by rw [← hz]; exact congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv⟩)
                     rwa [h1]
          | inr y => right; refine ⟨y, ?_⟩; have h1 : (eo (Sum.inr y)).1 = v := by rw [← hz]; exact congrArg Subtype.val (eo.apply_symm_apply ⟨v, hv⟩)
                     rwa [h1])
    ?_ ?_ ?_ ?_ hstA_len hstY_len hst2c_len hzh_len ?_ ?_ ?_ ?_ DA DY hdrop2 humin_lt hrhs1 hrhs2 t1 sub hchk
  · intro x1 x2 hne
    obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (Sum.inl x1) (Sum.inl x2) (fun h => hne (Sum.inl.inj h))
    obtain ⟨P0, _, hP0l⟩ := hpaths 0 (by omega)
    have heven : ℓ % 2 = 0 := by have := bip_walk_parity hHb P0; rw [hP0l, Nat.add_zero] at this; simpa using this
    obtain ⟨Pm, hPmp, hPml⟩ := hpaths (delta - 2) (by omega)
    have hlen_le := ((walk_len_le_two_sides hHb Pm hPmp).1 rfl rfl).1
    let l0 := ℓ / 2
    refine same_trade_of_table hw htrade_same stA hstA_chk (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h))))
      (hsideA x1 x2) (by have := hw (eo (Sum.inl x1)).1; omega) l0 (by omega) (by omega) (by omega) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths j hj
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
    exact ⟨Q, hQp, by omega⟩
  · intro y1 y2 hne
    obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (Sum.inr y1) (Sum.inr y2) (fun h => hne (Sum.inr.inj h))
    obtain ⟨P0, _, hP0l⟩ := hpaths 0 (by omega)
    have heven : ℓ % 2 = 0 := by have := bip_walk_parity hHb P0; rw [hP0l, Nat.add_zero] at this; simpa using this
    obtain ⟨Pm, hPmp, hPml⟩ := hpaths (delta - 2) (by omega)
    have hlen_le := ((walk_len_le_two_sides hHb Pm hPmp).2.1 rfl rfl).1
    let l0 := ℓ / 2
    refine same_trade_of_table hw htrade_same stY hstY_chk (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h))))
      (hsideY y1 y2) (by have := hw (eo (Sum.inr y1)).1; omega) l0 (by omega) (by omega) (by omega) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths j hj
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
    exact ⟨Q, hQp, by omega⟩
  · intro x y
    obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (Sum.inl x) (Sum.inr y) (by simp)
    obtain ⟨P0, _, hP0l⟩ := hpaths 0 (by omega)
    have hodd : ℓ % 2 = 1 := by have := bip_walk_parity hHb P0; rw [hP0l, Nat.add_zero] at this; simpa using this
    obtain ⟨Pm, hPmp, hPml⟩ := hpaths (delta - 2) (by omega)
    have hlen_le := ((walk_len_le_two_sides hHb Pm hPmp).2.2 (by simp)).1
    let l0 := (ℓ + 1) / 2
    rcases hsideOpp x y with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
    · exact opp_trade_of_table hw htrade_opp oa hoa_chk hxl hyr (by have := hw (eo (Sum.inl x)).1; omega) (by have := hw (eo (Sum.inr y)).1; omega)
        (fun h => by cases h) l0 (by omega) (by omega) (by omega) (fun j hj => by
          obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
          exact ⟨Q, hQp, by omega⟩)
    · have hres := opp_trade_of_table hw htrade_opp oa hoa_chk hyl hxr (by have := hw (eo (Sum.inr y)).1; omega) (by have := hw (eo (Sum.inl x)).1; omega)
        (fun h => by cases h) l0 (by omega) (by omega) (by omega) (fun j hj => by
          obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
          exact ⟨Q.reverse, hQp.reverse, by simp [hQl]; omega⟩)
      exact ⟨hres.2, hres.1⟩
  · intro x y hxy
    obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hdegH (by omega) (Sum.inl x) (Sum.inr y) (by simp)
    obtain ⟨P0, _, hP0l⟩ := hpaths 0 (by omega)
    have hodd : ℓ % 2 = 1 := by have := bip_walk_parity hHb P0; rw [hP0l, Nat.add_zero] at this; simpa using this
    obtain ⟨Pm, hPmp, hPml⟩ := hpaths (delta - 2) (by omega)
    have hlen_le := ((walk_len_le_two_sides hHb Pm hPmp).2.2 (by simp)).1
    let l0 := (ℓ + 1) / 2
    have hraw : w (eo (Sum.inr y)).1 ≤ oj_raw.getD (w (eo (Sum.inl x)).1) 0 ∧
        w (eo (Sum.inl x)).1 ≤ oj_raw.getD (w (eo (Sum.inr y)).1) 0 := by
      rcases hsideOpp x y with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
      · exact opp_trade_of_table hw htrade_opp oj_raw hoj_raw_chk hxl hyr (by have := hw (eo (Sum.inl x)).1; omega) (by have := hw (eo (Sum.inr y)).1; omega)
          (fun _ => (hadj _ _).mp hxy) l0 (by omega) (by omega) (by omega) (fun j hj => by
            obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
            exact ⟨Q, hQp, by omega⟩)
      · have hres := opp_trade_of_table hw htrade_opp oj_raw hoj_raw_chk hyl hxr (by have := hw (eo (Sum.inr y)).1; omega) (by have := hw (eo (Sum.inl x)).1; omega)
          (fun _ => ((hadj _ _).mp hxy).symm) l0 (by omega) (by omega) (by omega) (fun j hj => by
            obtain ⟨P, hPp, hPl⟩ := hpaths j hj; obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp
            exact ⟨Q.reverse, hQp.reverse, by simp [hQl]; omega⟩)
        exact ⟨hres.2, hres.1⟩
    exact hoj_cap_ok x y hxy hraw.1 hraw.2
  · intro kk x1 x2 hne hk1 hks hpaths
    refine same_trade_of_table hw htrade_same (zh_tbls.getD kk []) (hzh_chk kk hk1 hks)
      (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h)))) (hsideA x1 x2)
      (by have := hw (eo (Sum.inl x1)).1; have := (hzh_len kk hk1 hks).1; omega) 1 (le_refl 1) (le_refl 1) (le_refl 1) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths (1 + j) (by omega) (by omega)
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro kk y1 y2 hne hk1 hks hpaths
    refine same_trade_of_table hw htrade_same (zh_tbls.getD kk []) (hzh_chk kk hk1 hks)
      (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h)))) (hsideY y1 y2)
      (by have := hw (eo (Sum.inr y1)).1; have := (hzh_len kk hk1 hks).1; omega) 1 (le_refl 1) (le_refl 1) (le_refl 1) ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths (1 + j) (by omega) (by omega)
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro a0 t0 x1 x2 hne hta has ht2 h2t hpaths
    obtain ⟨l0, hl01, hl0hi, hps⟩ := hpaths
    refine same_trade_of_table hw htrade_same (st2cA a0 t0) (hst2c_chk a0 t0 hta has ht2 h2t).1
      (fun h => hne (Sum.inl.inj (eo.injective (Subtype.ext h)))) (hsideA x1 x2)
      (by have := hw (eo (Sum.inl x1)).1; have := (hst2c_len a0 t0 hta has ht2 h2t).1; omega) l0 hl01 (by omega) hl01 ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hps j hj
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
  · intro a0 t0 y1 y2 hne hta has ht2 h2t hpaths
    obtain ⟨l0, hl01, hl0hi, hps⟩ := hpaths
    refine same_trade_of_table hw htrade_same (st2cY a0 t0) (hst2c_chk a0 t0 hta has ht2 h2t).2
      (fun h => hne (Sum.inr.inj (eo.injective (Subtype.ext h)))) (hsideY y1 y2)
      (by have := hw (eo (Sum.inr y1)).1; have := (hst2c_len a0 t0 hta has ht2 h2t).2; omega) l0 hl01 (by omega) hl01 ?_
    intro j hj; obtain ⟨P, hPp, hPl⟩ := hps j hj
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb eo hadj P hPp; exact ⟨Q, hQp, by omega⟩
/-- Unoriented Case-I closure on `K`: handles `KA.card <= KY.card` and `KY.card < KA.card` uniformly! -/
private lemma close_case1_top2_box_13 (hWit : Case1PairWitEngine) {aR bR aCap d delta W0 D c_num u_min req_max : ℕ}
    (hghlm : BipGHLM) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hw : ∀ v, w v ≤ W0)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 13 + d → forb r = true →
          ∃ h : ℕ, 13 ≤ h ∧ h < 13 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (13 + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (13 + d) d forb (w x))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 13 + d → forb r = true →
          ∃ h : ℕ, 13 ≤ h ∧ h < 13 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (13 + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (13 + d) d forb (w x) ∧
        w x ≤ exactMaxT (13 + d) d (fun r => forb ((13 + d - r) % (13 + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel2 : 2 ≤ delta) (ha_le : aR ≤ aCap) (hb_le : bR ≤ aCap)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    {u : Fin aR ⊕ Fin bR → ℕ}
    (hu_min : ∀ v ∈ K, u_min ≤ u v)
    (hphiK : phi2 K u < D * bipEdgesIn R K)
    (env1 : List ℕ) (B1 : ℕ) (env2 : List ℕ) (B2 : ℕ)
    (pen1 pen2 : Fin aR ⊕ Fin bR → ℕ)
    (hmono1 : checkMonoEnv W0 env1 = true) (hmono2 : checkMonoEnv W0 env2 = true)
    (hpw1 : ∀ v ∈ K, c_num ≤ u v + env1.getD (w v) 0 + pen1 v)
    (hpen1 : (∑ v ∈ K, pen1 v) ≤ B1)
    (hpw2 : ∀ v ∈ K, c_num ≤ u v + env2.getD (w v) 0 + pen2 v)
    (hpen2 : (∑ v ∈ K, pen2 v) ≤ B2)
    (hreq : req_max = 0 ∨ ∃ v ∈ K, req_max ≤ w v)
    (oj_ov : List ℕ) (hoj_ov_len : W0 < oj_ov.length)
    (hoj_extra : ∀ x ∈ K, ∀ y ∈ K, R.Adj x y → w y ≤ oj_ov.getD (w x) W0)
    (hs_le8 : min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card
                  (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card ≤ 12)
    (stA_fn stY_fn oa_fn oj_raw_fn : ℕ → List ℕ)
    (zh_tbls : List (List ℕ)) (st2cA st2cY : ℕ → ℕ → List ℕ)
    (hzh_len : ∀ kk, 1 ≤ kk → kk ≤ 12 → W0 < (zh_tbls.getD kk []).length ∧ kk < zh_tbls.length)
    (hzh_chk : ∀ kk, 1 ≤ kk → kk ≤ 12 → checkSameTradeTable 13 d W0 kk 1 1 (zh_tbls.getD kk []) = true)
    (hst2c_len : ∀ a0 t0, t0 ≤ a0 → a0 ≤ 12 → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      W0 < (st2cA a0 t0).length ∧ W0 < (st2cY a0 t0).length)
    (hst2c_chk : ∀ a0 t0, t0 ≤ a0 → a0 ≤ 12 → 2 ≤ t0 → a0 + 2 ≤ 2 * t0 →
      checkSameTradeTable 13 d W0 (t0 - 1) 1 (a0 - t0 + 1) (st2cA a0 t0) = true ∧
      checkSameTradeTable 13 d W0 (t0 - 1) 1 (a0 - t0 + 2) (st2cY a0 t0) = true)
    (hdwd_ok : ∀ s : ℕ, delta ≤ s → s ≤ 12 →
      W0 < (stA_fn s).length ∧ W0 < (stY_fn s).length ∧ W0 < (oa_fn s).length ∧ W0 < (oj_raw_fn s).length ∧
      checkSameTradeTable 13 d W0 (delta - 1) 1 (s - (delta - 1)) (stA_fn s) = true ∧
      checkSameTradeTable 13 d W0 (delta - 1) 1 (s - (delta - 1) + 1) (stY_fn s) = true ∧
      checkOppTradeTable 13 d W0 (delta - 1) 2 (s - (delta - 1) + 1) false (oa_fn s) = true ∧
      checkOppTradeTable 13 d W0 (delta - 1) 2 (s - (delta - 1) + 1) true (oj_raw_fn s) = true)
    (hs_lo : 12 ≤ min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card)
    (hs_hi : min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card ≤ 12)
    (hb_lo : 37 ≤ max (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card)
    (hb_hi : max (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card ≤ 37)
    (hstage_ok : ∀ s big : ℕ, 12 ≤ s → s ≤ 12 → s ≤ big → 37 ≤ big → big ≤ 37 →
      ∃ t1 sub, checkCase1PairWit s big delta W0 D c_num u_min req_max env1 B1 env2 B2
        (stA_fn s) (stY_fn s) (oa_fn s) (listMin (oj_raw_fn s) oj_ov) zh_tbls st2cA st2cY t1 sub = true) :
    False := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, hEeq, _, hdegA, hdegB⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  let KA := Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K
  let KY := Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K
  change K.card = KA.card + KY.card at hKcard
  change min KA.card KY.card ≤ 12 at hs_le8
  have hKA_le : KA.card ≤ aR := (Finset.card_le_univ _).trans (by simp)
  have hKY_le : KY.card ≤ bR := (Finset.card_le_univ _).trans (by simp)
  have hphiH : phi2 Finset.univ (fun z => u (emb z).1) = phi2 K u := by
    unfold phi2
    have hsum : (∑ z : Fin KA.card ⊕ Fin KY.card, u (emb z).1) = ∑ v ∈ K, u v := by
      refine Finset.sum_bij (fun z _ => (emb z).1) (fun z _ => (emb z).2)
        (fun _ _ _ _ h => emb.injective (Subtype.ext h))
        (fun v hv => ⟨emb.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (emb.apply_symm_apply ⟨v, hv⟩)⟩)
        (fun _ _ => rfl)
    have himg : (Finset.univ.offDiag.image fun p : (Fin KA.card ⊕ Fin KY.card) × _ => u (emb p.1).1 + u (emb p.2).1) =
        K.offDiag.image (fun p => u p.1 + u p.2) := by
      ext val; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z1, z2⟩, hne, rfl⟩
        exact ⟨((emb z1).1, (emb z2).1), ⟨(emb z1).2, (emb z2).2, fun h => hne (emb.injective (Subtype.ext h))⟩, rfl⟩
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        refine ⟨(emb.symm ⟨v1, hv1⟩, emb.symm ⟨v2, hv2⟩), fun h => hne (congrArg Subtype.val (emb.symm.injective h)), ?_⟩
        simp only [emb.apply_symm_apply]
    rw [hsum, himg]
  have hphiH_lt : phi2 Finset.univ (fun z => u (emb z).1) < D * bipEdgesIn H Finset.univ := by
    rw [hphiH, bipEdgesIn_univ_eq, ← hEeq]; exact hphiK
  have hKA_ge : delta ≤ KA.card := by
    have hKY_pos : 0 < KY.card := by
      by_contra h0; have hKY0 : KY.card = 0 := by omega
      have hKA_pos : 0 < KA.card := by omega
      have h1 := hKdeg (emb (Sum.inl ⟨0, hKA_pos⟩)).1 (emb (Sum.inl ⟨0, hKA_pos⟩)).2
      rw [← hdegA ⟨0, hKA_pos⟩] at h1
      have hle : (Finset.univ.filter fun y : Fin (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card => H.Adj (Sum.inl ⟨0, hKA_pos⟩) (Sum.inr y)).card ≤ KY.card :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      omega
    have h1 := hKdeg (emb (Sum.inr ⟨0, hKY_pos⟩)).1 (emb (Sum.inr ⟨0, hKY_pos⟩)).2
    rw [← hdegB ⟨0, hKY_pos⟩] at h1
    have hle : (Finset.univ.filter fun x : Fin (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card => H.Adj (Sum.inl x) (Sum.inr ⟨0, hKY_pos⟩)).card ≤ KA.card :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have hKY_ge : delta ≤ KY.card := by
    have hKA_pos : 0 < KA.card := by omega
    have h1 := hKdeg (emb (Sum.inl ⟨0, hKA_pos⟩)).1 (emb (Sum.inl ⟨0, hKA_pos⟩)).2
    rw [← hdegA ⟨0, hKA_pos⟩] at h1
    have hle : (Finset.univ.filter fun y : Fin (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card => H.Adj (Sum.inl ⟨0, hKA_pos⟩) (Sum.inr y)).card ≤ KY.card :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have hbud1 := fun D2 hsub hc => bud_of_pointwise_pen hpw1 hpen1 D2 hsub hc
  have hbud2 := fun D2 hsub hc => bud_of_pointwise_pen hpw2 hpen2 D2 hsub hc
  by_cases hle : KA.card ≤ KY.card
  · have hs8 : KA.card ≤ 12 := by omega
    have hs8' : (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card ≤ 12 := hs8
    obtain ⟨hl1, hl2, hl3, hl4, hc1', hc2', hc3', hc4'⟩ := hdwd_ok KA.card hKA_ge hs8
    obtain ⟨t1, sub, hchk⟩ := hstage_ok KA.card KY.card (by change _ ≤ min KA.card KY.card at hs_lo; omega) (by change min KA.card KY.card ≤ _ at hs_hi; omega) hle (by change _ ≤ max KA.card KY.card at hb_lo; omega) (by change max KA.card KY.card ≤ _ at hb_hi; omega)
    refine close_case1_oriented_13 hWit hghlm htz hw htrade_same htrade_opp emb hadj hHb
      (fun x1 x2 => by have h1 := (hisL (Sum.inl x1)).mpr rfl; have h2 := (hisL (Sum.inl x2)).mpr rfl; rw [h1, h2])
      (fun y1 y2 => by
        have h1 : (emb (Sum.inr y1)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL (Sum.inr y1)).mp h; cases this
        have h2 : (emb (Sum.inr y2)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL (Sum.inr y2)).mp h; cases this
        rw [h1, h2])
      (fun x y => Or.inl ⟨(hisL (Sum.inl x)).mpr rfl, by
        cases h : (emb (Sum.inr y)).1
        · exfalso; have := (hisL (Sum.inr y)).mp (by rw [h]; rfl); cases this
        · rfl⟩)
      hdel2 hKA_ge hs8 hle hH2c
      (fun x => by rw [hdegA x]; exact hKdeg (emb (Sum.inl x)).1 (emb (Sum.inl x)).2)
      (fun y => by rw [hdegB y]; exact hKdeg (emb (Sum.inr y)).1 (emb (Sum.inr y)).2)
      hu_min hphiH_lt env1 B1 env2 B2
      (cost1 := fun v => env1.getD (w v) 0) (cost2 := fun v => env2.getD (w v) 0)
      (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (fun _ _ h1 h2 => mono_of_checkMonoEnv hmono1 h1 h2)
      (fun _ _ h1 h2 => mono_of_checkMonoEnv hmono2 h1 h2)
      hbud1 hbud2 hreq
      (stA_fn KA.card) (stY_fn KA.card) (oa_fn KA.card) (oj_raw_fn KA.card) (listMin (oj_raw_fn KA.card) oj_ov)
      zh_tbls st2cA st2cY hl1 hl2 hl3 hl4 hc1' hc2' hc3' hc4'
      (fun x y hxy h1 h2 => by
        have hradj := (hadj (Sum.inl x) (Sum.inr y)).mp hxy
        have he1 := hoj_extra _ (emb (Sum.inl x)).2 _ (emb (Sum.inr y)).2 hradj
        have he2 := hoj_extra _ (emb (Sum.inr y)).2 _ (emb (Sum.inl x)).2 hradj.symm
        have hwx := hw (emb (Sum.inl x)).1; have hwy := hw (emb (Sum.inr y)).1
        have hlm1 := listMin_getD_le (oj_raw_fn KA.card) oj_ov (w (emb (Sum.inl x)).1) (by omega) (by omega)
        have hlm2 := listMin_getD_le (oj_raw_fn KA.card) oj_ov (w (emb (Sum.inr y)).1) (by omega) (by omega)
        have hlt1 : w (emb (Sum.inl x)).1 < (listMin (oj_raw_fn KA.card) oj_ov).length := by rw [listMin_length]; omega
        have hlt2 : w (emb (Sum.inr y)).1 < (listMin (oj_raw_fn KA.card) oj_ov).length := by rw [listMin_length]; omega
        rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2]
        rw [List.getD_eq_getElem _ _ hlt1] at hlm1; rw [List.getD_eq_getElem _ _ hlt2] at hlm2
        rw [List.getD_eq_getElem _ _ (by omega : w (emb (Sum.inl x)).1 < (oj_raw_fn KA.card).length)] at h1 hlm1
        rw [List.getD_eq_getElem _ _ (by omega : w (emb (Sum.inr y)).1 < (oj_raw_fn KA.card).length)] at h2 hlm2
        rw [List.getD_eq_getElem _ _ (by omega : w (emb (Sum.inl x)).1 < oj_ov.length)] at he1 hlm1
        rw [List.getD_eq_getElem _ _ (by omega : w (emb (Sum.inr y)).1 < oj_ov.length)] at he2 hlm2
        omega)
      (fun kk hk1 hks => hzh_len kk hk1 (by omega))
      (fun kk hk1 hks => hzh_chk kk hk1 (by omega))
      (fun a0 t0 h1 h2 h3 h4 => hst2c_len a0 t0 h1 (by omega) h3 h4)
      (fun a0 t0 h1 h2 h3 h4 => hst2c_chk a0 t0 h1 (by omega) h3 h4)
      t1 sub hchk
  · have hs8 : KY.card ≤ 12 := by omega
    have hs8' : (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card ≤ 12 := hs8
    obtain ⟨hl1, hl2, hl3, hl4, hc1', hc2', hc3', hc4'⟩ := hdwd_ok KY.card hKY_ge hs8
    obtain ⟨t1, sub, hchk⟩ := hstage_ok KY.card KA.card (by change _ ≤ min KA.card KY.card at hs_lo; omega) (by change min KA.card KY.card ≤ _ at hs_hi; omega) (by omega) (by change _ ≤ max KA.card KY.card at hb_lo; omega) (by change max KA.card KY.card ≤ _ at hb_hi; omega)
    let sw : (Fin KY.card ⊕ Fin KA.card) ≃ (Fin KA.card ⊕ Fin KY.card) := Equiv.sumComm (Fin KY.card) (Fin KA.card)
    let Hs : SimpleGraph (Fin KY.card ⊕ Fin KA.card) :=
      { Adj := fun u v => H.Adj (sw u) (sw v)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => h.ne rfl⟩ }
    let eo : (Fin KY.card ⊕ Fin KA.card) ≃ (K : Set (Fin aR ⊕ Fin bR)) := sw.trans emb
    have hHs_adj : ∀ u v, Hs.Adj u v ↔ R.Adj (eo u).1 (eo v).1 := fun u v => hadj (sw u) (sw v)
    have hHs_b : ∀ u v, Hs.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
      intro u v h; rcases hHb (sw u) (sw v) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; cases u <;> cases v <;> simp [sw] at h1 h2 ⊢
      · left; cases u <;> cases v <;> simp [sw] at h1 h2 ⊢
    have hHs2c := two_conn_of_iso eo hHs_adj hKc hK2c
    have hphiHs : phi2 Finset.univ (fun z => u (eo z).1) = phi2 Finset.univ (fun z => u (emb z).1) := by
      unfold phi2
      have hsum : (∑ z : Fin KY.card ⊕ Fin KA.card, u (eo z).1) = ∑ z : Fin KA.card ⊕ Fin KY.card, u (emb z).1 :=
        Finset.sum_bij (fun z _ => sw z) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => sw.injective h)
          (fun z _ => ⟨sw.symm z, Finset.mem_univ _, sw.apply_symm_apply z⟩) (fun _ _ => rfl)
      have himg : (Finset.univ.offDiag.image fun p : (Fin KY.card ⊕ Fin KA.card) × _ => u (eo p.1).1 + u (eo p.2).1) =
          Finset.univ.offDiag.image (fun p : (Fin KA.card ⊕ Fin KY.card) × _ => u (emb p.1).1 + u (emb p.2).1) := by
        ext val; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨z1, z2⟩, hne, rfl⟩; exact ⟨(sw z1, sw z2), fun h => hne (sw.injective h), rfl⟩
        · rintro ⟨⟨z1, z2⟩, hne, rfl⟩; exact ⟨(sw.symm z1, sw.symm z2), fun h => hne (sw.symm.injective h), by simp [eo]⟩
      rw [hsum, himg]
    have hEHs : bipEdgesIn Hs Finset.univ = bipEdgesIn H Finset.univ := by
      rw [bipEdgesIn_univ_eq, bipEdgesIn_univ_eq]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) ?_
      · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2.symm⟩
      · intro q hq; rw [Finset.mem_filter] at hq; exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.symm⟩, rfl⟩
    refine close_case1_oriented_13 hWit hghlm htz hw htrade_same htrade_opp eo hHs_adj hHs_b
      (fun y1 y2 => by
        have h1 : (eo (Sum.inl y1)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL (Sum.inr y1)).mp h; cases this
        have h2 : (eo (Sum.inl y2)).1.isLeft = false := Bool.eq_false_iff.mpr fun h => by have := (hisL (Sum.inr y2)).mp h; cases this
        rw [h1, h2])
      (fun x1 x2 => by
        have h1 := (hisL (Sum.inl x1)).mpr rfl; have h2 := (hisL (Sum.inl x2)).mpr rfl
        change (emb (Sum.inl x1)).1.isLeft = (emb (Sum.inl x2)).1.isLeft; rw [h1, h2])
      (fun y x => Or.inr ⟨by
        change (emb (Sum.inr y)).1.isRight = true
        cases h : (emb (Sum.inr y)).1
        · exfalso; have := (hisL (Sum.inr y)).mp (by rw [h]; rfl); cases this
        · rfl, (hisL (Sum.inl x)).mpr rfl⟩)
      hdel2 hKY_ge hs8 (by omega) hHs2c
      (fun y => by
        have heq : (Finset.univ.filter fun x : Fin KA.card => Hs.Adj (Sum.inl y) (Sum.inr x)).card =
            (Finset.univ.filter fun x : Fin KA.card => H.Adj (Sum.inl x) (Sum.inr y)).card := by
          congr 1; ext x; simp [Hs, sw, SimpleGraph.adj_comm]
        rw [heq, hdegB y]; exact hKdeg (emb (Sum.inr y)).1 (emb (Sum.inr y)).2)
      (fun x => by
        have heq : (Finset.univ.filter fun y : Fin KY.card => Hs.Adj (Sum.inl y) (Sum.inr x)).card =
            (Finset.univ.filter fun y : Fin KY.card => H.Adj (Sum.inl x) (Sum.inr y)).card := by
          congr 1; ext y; simp [Hs, sw, SimpleGraph.adj_comm]
        rw [heq, hdegA x]; exact hKdeg (emb (Sum.inl x)).1 (emb (Sum.inl x)).2)
      hu_min (by rw [hphiHs, hEHs]; exact hphiH_lt) env1 B1 env2 B2
      (cost1 := fun v => env1.getD (w v) 0) (cost2 := fun v => env2.getD (w v) 0)
      (fun _ _ => le_refl _) (fun _ _ => le_refl _)
      (fun _ _ h1 h2 => mono_of_checkMonoEnv hmono1 h1 h2)
      (fun _ _ h1 h2 => mono_of_checkMonoEnv hmono2 h1 h2)
      hbud1 hbud2 hreq
      (stA_fn KY.card) (stY_fn KY.card) (oa_fn KY.card) (oj_raw_fn KY.card) (listMin (oj_raw_fn KY.card) oj_ov)
      zh_tbls st2cA st2cY hl1 hl2 hl3 hl4 hc1' hc2' hc3' hc4'
      (fun x y hxy h1 h2 => by
        have hradj := (hHs_adj (Sum.inl x) (Sum.inr y)).mp hxy
        have he1 := hoj_extra _ (eo (Sum.inl x)).2 _ (eo (Sum.inr y)).2 hradj
        have he2 := hoj_extra _ (eo (Sum.inr y)).2 _ (eo (Sum.inl x)).2 hradj.symm
        have hwx := hw (eo (Sum.inl x)).1; have hwy := hw (eo (Sum.inr y)).1
        have hlm1 := listMin_getD_le (oj_raw_fn KY.card) oj_ov (w (eo (Sum.inl x)).1) (by omega) (by omega)
        have hlm2 := listMin_getD_le (oj_raw_fn KY.card) oj_ov (w (eo (Sum.inr y)).1) (by omega) (by omega)
        have hlt1 : w (eo (Sum.inl x)).1 < (listMin (oj_raw_fn KY.card) oj_ov).length := by rw [listMin_length]; omega
        have hlt2 : w (eo (Sum.inr y)).1 < (listMin (oj_raw_fn KY.card) oj_ov).length := by rw [listMin_length]; omega
        rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2]
        rw [List.getD_eq_getElem _ _ hlt1] at hlm1; rw [List.getD_eq_getElem _ _ hlt2] at hlm2
        rw [List.getD_eq_getElem _ _ (by omega : w (eo (Sum.inl x)).1 < (oj_raw_fn KY.card).length)] at h1 hlm1
        rw [List.getD_eq_getElem _ _ (by omega : w (eo (Sum.inr y)).1 < (oj_raw_fn KY.card).length)] at h2 hlm2
        rw [List.getD_eq_getElem _ _ (by omega : w (eo (Sum.inl x)).1 < oj_ov.length)] at he1 hlm1
        rw [List.getD_eq_getElem _ _ (by omega : w (eo (Sum.inr y)).1 < oj_ov.length)] at he2 hlm2
        omega)
      (fun kk hk1 hks => hzh_len kk hk1 (by omega))
      (fun kk hk1 hks => hzh_chk kk hk1 (by omega))
      (fun a0 t0 h1 h2 h3 h4 => hst2c_len a0 t0 h1 (by omega) h3 h4)
      (fun a0 t0 h1 h2 h3 h4 => hst2c_chk a0 t0 h1 (by omega) h3 h4)
      t1 sub hchk
/-- Case II closure at `delta = 6 = voss(9)` via `JacksonVZ.2`! -/

private abbrev W2 := ℕ × ℕ × List (ℕ × ℕ × ℕ)
private lemma wit_of_list_all {P : W2 → Bool} {ws : List W2} (h : ws.all P = true)
    (lo hi big : ℕ) (h1 : lo ≤ big) (h2 : big ≤ hi)
    (hcov : ((List.range (hi + 1 - lo)).all fun i => ws.any fun w => w.1 == lo + i) = true) :
    ∃ t1 sub, P (big, t1, sub) = true := by
  have hi_mem : big - lo ∈ List.range (hi + 1 - lo) := List.mem_range.mpr (by omega)
  have hany := List.all_eq_true.mp hcov (big - lo) hi_mem
  obtain ⟨⟨b, t1, sub⟩, hmem, heq⟩ := List.any_eq_true.mp hany
  have hb : b = big := by have := beq_iff_eq.mp heq; omega
  subst hb
  exact ⟨t1, sub, List.all_eq_true.mp h _ hmem⟩

private def zhTbls : List (List ℕ) := [[6, 6, 6, 6, 6, 6, 6], [6, 6, 6, 6, 6, 5, 4], [6, 6, 6, 6, 6, 4, 4], [6, 5, 4, 4, 4, 1, 0], [6, 4, 2, 1, 1, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 3, 2, 1, 0, 0, 0], [6, 2, 2, 0, 0, 0, 0], [6, 1, 0, 0, 0, 0, 0], [6, 0, 0, 0, 0, 0, 0]]
private def st2cA (a0 t0 : ℕ) : List ℕ := match a0, t0 with
  | 2, 2 => [6, 6, 6, 6, 6, 5, 4]
  | 3, 3 => [6, 6, 6, 6, 6, 4, 4]
  | 4, 3 => [6, 6, 6, 6, 6, 5, 4]
  | 4, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 5, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 5, 5 => [6, 4, 2, 1, 1, 0, 0]
  | 6, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 6, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 6, 6 => [6, 3, 2, 1, 0, 0, 0]
  | 7, 5 => [6, 5, 4, 3, 2, 1, 0]
  | 7, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 7 => [6, 3, 2, 1, 0, 0, 0]
  | 8, 5 => [6, 5, 4, 3, 2, 1, 0]
  | 8, 6 => [6, 5, 4, 3, 2, 1, 0]
  | 8, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 8 => [6, 3, 2, 1, 0, 0, 0]
  | 9, 6 => [6, 5, 4, 3, 2, 1, 0]
  | 9, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 9, 8 => [6, 4, 4, 2, 2, 0, 0]
  | 9, 9 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 6 => [6, 5, 4, 3, 2, 1, 0]
  | 10, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 10, 8 => [6, 4, 4, 2, 2, 0, 0]
  | 10, 9 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 10 => [6, 3, 2, 1, 0, 0, 0]
  | 11, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 11, 8 => [6, 4, 4, 2, 2, 0, 0]
  | 11, 9 => [6, 3, 2, 1, 0, 0, 0]
  | 11, 10 => [6, 3, 2, 1, 0, 0, 0]
  | 11, 11 => [6, 2, 2, 0, 0, 0, 0]
  | 12, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 12, 8 => [6, 4, 4, 2, 2, 0, 0]
  | 12, 9 => [6, 3, 2, 1, 0, 0, 0]
  | 12, 10 => [6, 3, 2, 1, 0, 0, 0]
  | 12, 11 => [6, 2, 2, 0, 0, 0, 0]
  | 12, 12 => [6, 1, 0, 0, 0, 0, 0]
  | _, _ => [6, 6, 6, 6, 6, 6, 6]
private def st2cY (a0 t0 : ℕ) : List ℕ := match a0, t0 with
  | 2, 2 => [6, 6, 6, 6, 6, 5, 4]
  | 3, 3 => [6, 6, 6, 6, 6, 5, 4]
  | 4, 3 => [6, 6, 6, 6, 6, 5, 4]
  | 4, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 5, 4 => [6, 5, 4, 4, 4, 1, 0]
  | 5, 5 => [6, 4, 4, 2, 2, 0, 0]
  | 6, 4 => [6, 6, 6, 5, 4, 3, 2]
  | 6, 5 => [6, 5, 4, 3, 2, 1, 0]
  | 6, 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7, 5 => [6, 5, 4, 3, 2, 1, 0]
  | 7, 6 => [6, 5, 4, 3, 2, 1, 0]
  | 7, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 5 => [6, 5, 4, 3, 2, 1, 0]
  | 8, 6 => [6, 5, 4, 3, 2, 1, 0]
  | 8, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 8, 8 => [6, 4, 4, 2, 2, 0, 0]
  | 9, 6 => [6, 5, 4, 3, 2, 1, 0]
  | 9, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 9, 8 => [6, 4, 4, 2, 2, 0, 0]
  | 9, 9 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 6 => [6, 5, 4, 3, 2, 1, 0]
  | 10, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 10, 8 => [6, 4, 4, 2, 2, 0, 0]
  | 10, 9 => [6, 3, 2, 1, 0, 0, 0]
  | 10, 10 => [6, 3, 2, 1, 0, 0, 0]
  | 11, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 11, 8 => [6, 4, 4, 2, 2, 0, 0]
  | 11, 9 => [6, 3, 2, 1, 0, 0, 0]
  | 11, 10 => [6, 3, 2, 1, 0, 0, 0]
  | 11, 11 => [6, 2, 2, 0, 0, 0, 0]
  | 12, 7 => [6, 4, 4, 2, 2, 0, 0]
  | 12, 8 => [6, 4, 4, 2, 2, 0, 0]
  | 12, 9 => [6, 3, 2, 1, 0, 0, 0]
  | 12, 10 => [6, 3, 2, 1, 0, 0, 0]
  | 12, 11 => [6, 2, 2, 0, 0, 0, 0]
  | 12, 12 => [6, 1, 0, 0, 0, 0, 0]
  | _, _ => [6, 6, 6, 6, 6, 6, 6]
private def stA_fn (s : ℕ) : List ℕ := match s with
  | 5 => [6, 4, 2, 1, 1, 0, 0]
  | 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7 => [6, 5, 4, 3, 2, 1, 0]
  | 8 => [6, 5, 4, 3, 2, 1, 0]
  | 9 => [6, 5, 4, 3, 2, 1, 0]
  | 10 => [6, 5, 4, 3, 2, 1, 0]
  | 11 => [6, 5, 4, 4, 4, 1, 0]
  | 12 => [6, 5, 4, 4, 4, 1, 0]
  | _ => [6, 6, 6, 6, 6, 6, 6]
private def stY_fn (s : ℕ) : List ℕ := match s with
  | 5 => [6, 4, 4, 2, 2, 0, 0]
  | 6 => [6, 5, 4, 3, 2, 1, 0]
  | 7 => [6, 5, 4, 3, 2, 1, 0]
  | 8 => [6, 5, 4, 3, 2, 1, 0]
  | 9 => [6, 5, 4, 3, 2, 1, 0]
  | 10 => [6, 5, 4, 4, 4, 1, 0]
  | 11 => [6, 5, 4, 4, 4, 1, 0]
  | 12 => [6, 5, 4, 4, 4, 1, 0]
  | _ => [6, 6, 6, 6, 6, 6, 6]
private def oa_fn (s : ℕ) : List ℕ := match s with
  | 5 => [6, 4, 3, 2, 1, 0, 0]
  | 6 => [6, 4, 4, 2, 2, 0, 0]
  | 7 => [6, 6, 5, 4, 4, 2, 1]
  | 8 => [6, 6, 5, 4, 4, 2, 1]
  | 9 => [6, 6, 5, 4, 4, 2, 1]
  | 10 => [6, 6, 5, 4, 4, 2, 1]
  | 11 => [6, 6, 5, 4, 4, 2, 1]
  | 12 => [6, 6, 5, 4, 4, 2, 1]
  | _ => [6, 6, 6, 6, 6, 6, 6]
private def ojRaw_fn (s : ℕ) : List ℕ := match s with
  | 5 => [6, 2, 2, 0, 0, 0, 0]
  | 6 => [6, 4, 2, 1, 1, 0, 0]
  | 7 => [6, 6, 4, 3, 2, 1, 1]
  | 8 => [6, 6, 4, 3, 2, 1, 1]
  | 9 => [6, 6, 4, 3, 2, 1, 1]
  | 10 => [6, 6, 4, 3, 2, 1, 1]
  | 11 => [6, 6, 4, 3, 2, 1, 1]
  | 12 => [6, 6, 4, 3, 2, 1, 1]
  | _ => [6, 6, 6, 6, 6, 6, 6]
private def ojOv : List ℕ := [6, 6, 6, 6, 6, 6, 6]
private def chk_stg (s : ℕ) (w : W2) : Bool :=
  checkCase1PairWit s w.1 5 6 10000 109859 49859 0
    [0, 10000, 20000, 30000, 40000, 50000, 60000] 0 [0, 10000, 20000, 30000, 40000, 50000, 60000] 0
    (stA_fn s) (stY_fn s) (oa_fn s)
    (listMin (ojRaw_fn s) ojOv) zhTbls st2cA st2cY w.2.1 w.2.2

private def chkCell_stg (s big t1 : ℕ) (sub : List (ℕ × ℕ × ℕ)) (a1 b1 : ℕ) : Bool :=
  checkCase1PairCell s big 5 6 10000 109859 49859 0
    [0, 10000, 20000, 30000, 40000, 50000, 60000] 0 [0, 10000, 20000, 30000, 40000, 50000, 60000] 0
    (stA_fn s) (stY_fn s) (oa_fn s)
    (listMin (ojRaw_fn s) ojOv) zhTbls st2cA st2cY t1 sub a1 b1

private lemma chk_stg_of_cells (s big t1 : ℕ) (sub : List (ℕ × ℕ × ℕ))
    (ht1 : ¬ (t1 < 5 ∨ s < t1))
    (hemp : ((t1 == 5) ||
      (let ed1 := eDegen s big t1
       decide (10000 * ed1 ≤ (s + big - 2) * 49859) ||
       checkSwDualTernaryLe s big 0 0 0 5 6 0 false [0, 10000, 20000, 30000, 40000, 50000, 60000] 0 [0, 10000, 20000, 30000, 40000, 50000, 60000] 0
         (stA_fn s) (stY_fn s) (oa_fn s) (listMin (ojRaw_fn s) ojOv)
         (stA_fn s) (stY_fn s) (stY_fn s) (10000 * ed1) ((s + big - 2) * 109859))) = true)
    (hcells : ∀ a1 b1, (if t1 = 5 then s else t1) ≤ a1 → a1 ≤ s →
      (if t1 = 5 then big else t1) ≤ b1 → b1 ≤ big →
      chkCell_stg s big t1 sub a1 b1 = true) :
    chk_stg s (big, t1, sub) = true :=
  checkCase1PairWit_of_cells s big 5 6 10000 109859 49859 0
    [0, 10000, 20000, 30000, 40000, 50000, 60000] 0 [0, 10000, 20000, 30000, 40000, 50000, 60000] 0
    (stA_fn s) (stY_fn s) (oa_fn s)
    (listMin (ojRaw_fn s) ojOv) zhTbls st2cA st2cY t1 sub ht1 hemp hcells

private lemma ok_zh_len (kk : ℕ) (h1 : 1 ≤ kk) (h2 : kk ≤ 12) :
    6 < (zhTbls.getD kk []).length ∧ kk < zhTbls.length := by
  interval_cases kk <;> decide

private lemma ok_zh_chk (hTT : TradeTables_13) (kk : ℕ) (h1 : 1 ≤ kk) (h2 : kk ≤ 12) :
    checkSameTradeTable 13 1 6 kk 1 1 (zhTbls.getD kk []) = true := by
  interval_cases kk
  · exact hTT.1 0 (by decide)
  · exact hTT.1 1 (by decide)
  · exact hTT.1 2 (by decide)
  · exact hTT.1 3 (by decide)
  · exact hTT.1 4 (by decide)
  · exact hTT.1 5 (by decide)
  · exact hTT.1 6 (by decide)
  · exact hTT.1 7 (by decide)
  · exact hTT.1 8 (by decide)
  · exact hTT.1 9 (by decide)
  · exact hTT.1 10 (by decide)
  · exact hTT.1 11 (by decide)

private lemma ok_st2c_len (a0 t0 : ℕ) (h1 : t0 ≤ a0) (h2 : a0 ≤ 12) (h3 : 2 ≤ t0) (h4 : a0 + 2 ≤ 2 * t0) :
    6 < (st2cA a0 t0).length ∧ 6 < (st2cY a0 t0).length := by
  interval_cases a0 <;> interval_cases t0 <;> (try omega) <;> decide

private lemma ok_st2c_chk (hTT : TradeTables_13) (a0 t0 : ℕ) (h1 : t0 ≤ a0) (h2 : a0 ≤ 12) (h3 : 2 ≤ t0) (h4 : a0 + 2 ≤ 2 * t0) :
    checkSameTradeTable 13 1 6 (t0 - 1) 1 (a0 - t0 + 1) (st2cA a0 t0) = true ∧
    checkSameTradeTable 13 1 6 (t0 - 1) 1 (a0 - t0 + 2) (st2cY a0 t0) = true := by
  interval_cases a0 <;> interval_cases t0
  · exact ⟨hTT.1 0 (by decide), hTT.1 12 (by decide)⟩
  · omega
  · exact ⟨hTT.1 1 (by decide), hTT.1 13 (by decide)⟩
  · omega
  · exact ⟨hTT.1 13 (by decide), hTT.1 14 (by decide)⟩
  · exact ⟨hTT.1 2 (by decide), hTT.1 15 (by decide)⟩
  · omega
  · omega
  · exact ⟨hTT.1 15 (by decide), hTT.1 16 (by decide)⟩
  · exact ⟨hTT.1 3 (by decide), hTT.1 17 (by decide)⟩
  · omega
  · omega
  · exact ⟨hTT.1 16 (by decide), hTT.1 18 (by decide)⟩
  · exact ⟨hTT.1 17 (by decide), hTT.1 19 (by decide)⟩
  · exact ⟨hTT.1 4 (by decide), hTT.1 20 (by decide)⟩
  · omega
  · omega
  · omega
  · exact ⟨hTT.1 19 (by decide), hTT.1 21 (by decide)⟩
  · exact ⟨hTT.1 20 (by decide), hTT.1 22 (by decide)⟩
  · exact ⟨hTT.1 5 (by decide), hTT.1 23 (by decide)⟩
  · omega
  · omega
  · omega
  · exact ⟨hTT.1 21 (by decide), hTT.1 24 (by decide)⟩
  · exact ⟨hTT.1 22 (by decide), hTT.1 25 (by decide)⟩
  · exact ⟨hTT.1 23 (by decide), hTT.1 26 (by decide)⟩
  · exact ⟨hTT.1 6 (by decide), hTT.1 27 (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · exact ⟨hTT.1 25 (by decide), hTT.1 28 (by decide)⟩
  · exact ⟨hTT.1 26 (by decide), hTT.1 29 (by decide)⟩
  · exact ⟨hTT.1 27 (by decide), hTT.1 30 (by decide)⟩
  · exact ⟨hTT.1 7 (by decide), hTT.1 31 (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · exact ⟨hTT.1 28 (by decide), hTT.1 32 (by decide)⟩
  · exact ⟨hTT.1 29 (by decide), hTT.1 33 (by decide)⟩
  · exact ⟨hTT.1 30 (by decide), hTT.1 34 (by decide)⟩
  · exact ⟨hTT.1 31 (by decide), hTT.1 35 (by decide)⟩
  · exact ⟨hTT.1 8 (by decide), hTT.1 36 (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨hTT.1 33 (by decide), hTT.1 37 (by decide)⟩
  · exact ⟨hTT.1 34 (by decide), hTT.1 38 (by decide)⟩
  · exact ⟨hTT.1 35 (by decide), hTT.1 39 (by decide)⟩
  · exact ⟨hTT.1 36 (by decide), hTT.1 40 (by decide)⟩
  · exact ⟨hTT.1 9 (by decide), hTT.1 41 (by decide)⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨hTT.1 37 (by decide), hTT.1 42 (by decide)⟩
  · exact ⟨hTT.1 38 (by decide), hTT.1 43 (by decide)⟩
  · exact ⟨hTT.1 39 (by decide), hTT.1 44 (by decide)⟩
  · exact ⟨hTT.1 40 (by decide), hTT.1 45 (by decide)⟩
  · exact ⟨hTT.1 41 (by decide), hTT.1 46 (by decide)⟩
  · exact ⟨hTT.1 10 (by decide), hTT.1 47 (by decide)⟩

private lemma ok_dwd (hTT : TradeTables_13) (s : ℕ) (hs1 : 5 ≤ s) (hs2 : s ≤ 12) :
    6 < (stA_fn s).length ∧ 6 < (stY_fn s).length ∧
    6 < (oa_fn s).length ∧ 6 < (ojRaw_fn s).length ∧
    checkSameTradeTable 13 1 6 4 1 (s - 4) (stA_fn s) = true ∧
    checkSameTradeTable 13 1 6 4 1 (s - 4 + 1) (stY_fn s) = true ∧
    checkOppTradeTable 13 1 6 4 2 (s - 4 + 1) false (oa_fn s) = true ∧
    checkOppTradeTable 13 1 6 4 2 (s - 4 + 1) true (ojRaw_fn s) = true := by
  interval_cases s
  · exact ⟨by decide, by decide, by decide, by decide, hTT.1 3 (by decide), hTT.1 17 (by decide), hTT.2.1 0 (by decide), hTT.2.1 1 (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by decide, hTT.1 17 (by decide), hTT.1 19 (by decide), hTT.2.1 2 (by decide), hTT.2.1 3 (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by decide, hTT.1 19 (by decide), hTT.1 21 (by decide), hTT.2.1 4 (by decide), hTT.2.1 5 (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by decide, hTT.1 21 (by decide), hTT.1 24 (by decide), hTT.2.1 6 (by decide), hTT.2.1 7 (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by decide, hTT.1 24 (by decide), hTT.1 48 (by decide), hTT.2.1 8 (by decide), hTT.2.1 9 (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by decide, hTT.1 48 (by decide), hTT.1 49 (by decide), hTT.2.1 10 (by decide), hTT.2.1 11 (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by decide, hTT.1 49 (by decide), hTT.1 50 (by decide), hTT.2.1 12 (by decide), hTT.2.1 13 (by decide)⟩
  · exact ⟨by decide, by decide, by decide, by decide, hTT.1 50 (by decide), hTT.1 51 (by decide), hTT.2.1 14 (by decide), hTT.2.1 15 (by decide)⟩




set_option maxHeartbeats 16000000 in
private lemma w_s12_b37 : chk_stg 12 (37, 7, []) = true := by
  refine chk_stg_of_cells 12 37 7 [] (by omega) (by decide +kernel) (fun a1 b1 ha1 ha2 hb1 hb2 => ?_)
  rw [if_neg (by decide : 7 ≠ 5)] at ha1 hb1
  have ha : a1 = 7 ∨ a1 = 8 ∨ a1 = 9 ∨ a1 = 10 ∨ a1 = 11 ∨ a1 = 12 := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases hbc_0 : b1 ≤ 9
    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 7 (7 + j)) = true) (b1 - 7) (List.mem_range.mpr (by omega)); simpa [show 7 + (b1 - 7) = b1 by omega] using h
    · by_cases hbc_1 : b1 ≤ 12
      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 7 (10 + j)) = true) (b1 - 10) (List.mem_range.mpr (by omega)); simpa [show 10 + (b1 - 10) = b1 by omega] using h
      · by_cases hbc_2 : b1 ≤ 15
        · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 7 (13 + j)) = true) (b1 - 13) (List.mem_range.mpr (by omega)); simpa [show 13 + (b1 - 13) = b1 by omega] using h
        · by_cases hbc_3 : b1 ≤ 18
          · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 7 (16 + j)) = true) (b1 - 16) (List.mem_range.mpr (by omega)); simpa [show 16 + (b1 - 16) = b1 by omega] using h
          · by_cases hbc_4 : b1 ≤ 21
            · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 7 (19 + j)) = true) (b1 - 19) (List.mem_range.mpr (by omega)); simpa [show 19 + (b1 - 19) = b1 by omega] using h
            · by_cases hbc_5 : b1 ≤ 24
              · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 7 (22 + j)) = true) (b1 - 22) (List.mem_range.mpr (by omega)); simpa [show 22 + (b1 - 22) = b1 by omega] using h
              · by_cases hbc_6 : b1 ≤ 27
                · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 7 (25 + j)) = true) (b1 - 25) (List.mem_range.mpr (by omega)); simpa [show 25 + (b1 - 25) = b1 by omega] using h
                · by_cases hbc_7 : b1 ≤ 30
                  · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 7 (28 + j)) = true) (b1 - 28) (List.mem_range.mpr (by omega)); simpa [show 28 + (b1 - 28) = b1 by omega] using h
                  · by_cases hbc_8 : b1 ≤ 33
                    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 7 (31 + j)) = true) (b1 - 31) (List.mem_range.mpr (by omega)); simpa [show 31 + (b1 - 31) = b1 by omega] using h
                    · by_cases hbc_9 : b1 ≤ 36
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 7 (34 + j)) = true) (b1 - 34) (List.mem_range.mpr (by omega)); simpa [show 34 + (b1 - 34) = b1 by omega] using h
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 1).all (fun j => chkCell_stg 12 37 7 [] 7 (37 + j)) = true) (b1 - 37) (List.mem_range.mpr (by omega)); simpa [show 37 + (b1 - 37) = b1 by omega] using h
  · by_cases hbc_0 : b1 ≤ 9
    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 8 (7 + j)) = true) (b1 - 7) (List.mem_range.mpr (by omega)); simpa [show 7 + (b1 - 7) = b1 by omega] using h
    · by_cases hbc_1 : b1 ≤ 12
      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 8 (10 + j)) = true) (b1 - 10) (List.mem_range.mpr (by omega)); simpa [show 10 + (b1 - 10) = b1 by omega] using h
      · by_cases hbc_2 : b1 ≤ 15
        · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 8 (13 + j)) = true) (b1 - 13) (List.mem_range.mpr (by omega)); simpa [show 13 + (b1 - 13) = b1 by omega] using h
        · by_cases hbc_3 : b1 ≤ 18
          · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 8 (16 + j)) = true) (b1 - 16) (List.mem_range.mpr (by omega)); simpa [show 16 + (b1 - 16) = b1 by omega] using h
          · by_cases hbc_4 : b1 ≤ 21
            · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 8 (19 + j)) = true) (b1 - 19) (List.mem_range.mpr (by omega)); simpa [show 19 + (b1 - 19) = b1 by omega] using h
            · by_cases hbc_5 : b1 ≤ 24
              · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 8 (22 + j)) = true) (b1 - 22) (List.mem_range.mpr (by omega)); simpa [show 22 + (b1 - 22) = b1 by omega] using h
              · by_cases hbc_6 : b1 ≤ 27
                · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 8 (25 + j)) = true) (b1 - 25) (List.mem_range.mpr (by omega)); simpa [show 25 + (b1 - 25) = b1 by omega] using h
                · by_cases hbc_7 : b1 ≤ 30
                  · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 8 (28 + j)) = true) (b1 - 28) (List.mem_range.mpr (by omega)); simpa [show 28 + (b1 - 28) = b1 by omega] using h
                  · by_cases hbc_8 : b1 ≤ 33
                    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 8 (31 + j)) = true) (b1 - 31) (List.mem_range.mpr (by omega)); simpa [show 31 + (b1 - 31) = b1 by omega] using h
                    · by_cases hbc_9 : b1 ≤ 36
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 8 (34 + j)) = true) (b1 - 34) (List.mem_range.mpr (by omega)); simpa [show 34 + (b1 - 34) = b1 by omega] using h
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 1).all (fun j => chkCell_stg 12 37 7 [] 8 (37 + j)) = true) (b1 - 37) (List.mem_range.mpr (by omega)); simpa [show 37 + (b1 - 37) = b1 by omega] using h
  · by_cases hbc_0 : b1 ≤ 9
    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 9 (7 + j)) = true) (b1 - 7) (List.mem_range.mpr (by omega)); simpa [show 7 + (b1 - 7) = b1 by omega] using h
    · by_cases hbc_1 : b1 ≤ 12
      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 9 (10 + j)) = true) (b1 - 10) (List.mem_range.mpr (by omega)); simpa [show 10 + (b1 - 10) = b1 by omega] using h
      · by_cases hbc_2 : b1 ≤ 15
        · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 9 (13 + j)) = true) (b1 - 13) (List.mem_range.mpr (by omega)); simpa [show 13 + (b1 - 13) = b1 by omega] using h
        · by_cases hbc_3 : b1 ≤ 18
          · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 9 (16 + j)) = true) (b1 - 16) (List.mem_range.mpr (by omega)); simpa [show 16 + (b1 - 16) = b1 by omega] using h
          · by_cases hbc_4 : b1 ≤ 21
            · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 9 (19 + j)) = true) (b1 - 19) (List.mem_range.mpr (by omega)); simpa [show 19 + (b1 - 19) = b1 by omega] using h
            · by_cases hbc_5 : b1 ≤ 24
              · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 9 (22 + j)) = true) (b1 - 22) (List.mem_range.mpr (by omega)); simpa [show 22 + (b1 - 22) = b1 by omega] using h
              · by_cases hbc_6 : b1 ≤ 27
                · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 9 (25 + j)) = true) (b1 - 25) (List.mem_range.mpr (by omega)); simpa [show 25 + (b1 - 25) = b1 by omega] using h
                · by_cases hbc_7 : b1 ≤ 30
                  · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 9 (28 + j)) = true) (b1 - 28) (List.mem_range.mpr (by omega)); simpa [show 28 + (b1 - 28) = b1 by omega] using h
                  · by_cases hbc_8 : b1 ≤ 33
                    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 9 (31 + j)) = true) (b1 - 31) (List.mem_range.mpr (by omega)); simpa [show 31 + (b1 - 31) = b1 by omega] using h
                    · by_cases hbc_9 : b1 ≤ 36
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 9 (34 + j)) = true) (b1 - 34) (List.mem_range.mpr (by omega)); simpa [show 34 + (b1 - 34) = b1 by omega] using h
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 1).all (fun j => chkCell_stg 12 37 7 [] 9 (37 + j)) = true) (b1 - 37) (List.mem_range.mpr (by omega)); simpa [show 37 + (b1 - 37) = b1 by omega] using h
  · by_cases hbc_0 : b1 ≤ 9
    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 10 (7 + j)) = true) (b1 - 7) (List.mem_range.mpr (by omega)); simpa [show 7 + (b1 - 7) = b1 by omega] using h
    · by_cases hbc_1 : b1 ≤ 12
      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 10 (10 + j)) = true) (b1 - 10) (List.mem_range.mpr (by omega)); simpa [show 10 + (b1 - 10) = b1 by omega] using h
      · by_cases hbc_2 : b1 ≤ 15
        · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 10 (13 + j)) = true) (b1 - 13) (List.mem_range.mpr (by omega)); simpa [show 13 + (b1 - 13) = b1 by omega] using h
        · by_cases hbc_3 : b1 ≤ 18
          · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 10 (16 + j)) = true) (b1 - 16) (List.mem_range.mpr (by omega)); simpa [show 16 + (b1 - 16) = b1 by omega] using h
          · by_cases hbc_4 : b1 ≤ 21
            · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 10 (19 + j)) = true) (b1 - 19) (List.mem_range.mpr (by omega)); simpa [show 19 + (b1 - 19) = b1 by omega] using h
            · by_cases hbc_5 : b1 ≤ 24
              · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 10 (22 + j)) = true) (b1 - 22) (List.mem_range.mpr (by omega)); simpa [show 22 + (b1 - 22) = b1 by omega] using h
              · by_cases hbc_6 : b1 ≤ 27
                · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 10 (25 + j)) = true) (b1 - 25) (List.mem_range.mpr (by omega)); simpa [show 25 + (b1 - 25) = b1 by omega] using h
                · by_cases hbc_7 : b1 ≤ 30
                  · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 10 (28 + j)) = true) (b1 - 28) (List.mem_range.mpr (by omega)); simpa [show 28 + (b1 - 28) = b1 by omega] using h
                  · by_cases hbc_8 : b1 ≤ 33
                    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 10 (31 + j)) = true) (b1 - 31) (List.mem_range.mpr (by omega)); simpa [show 31 + (b1 - 31) = b1 by omega] using h
                    · by_cases hbc_9 : b1 ≤ 36
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 10 (34 + j)) = true) (b1 - 34) (List.mem_range.mpr (by omega)); simpa [show 34 + (b1 - 34) = b1 by omega] using h
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 1).all (fun j => chkCell_stg 12 37 7 [] 10 (37 + j)) = true) (b1 - 37) (List.mem_range.mpr (by omega)); simpa [show 37 + (b1 - 37) = b1 by omega] using h
  · by_cases hbc_0 : b1 ≤ 9
    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 11 (7 + j)) = true) (b1 - 7) (List.mem_range.mpr (by omega)); simpa [show 7 + (b1 - 7) = b1 by omega] using h
    · by_cases hbc_1 : b1 ≤ 12
      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 11 (10 + j)) = true) (b1 - 10) (List.mem_range.mpr (by omega)); simpa [show 10 + (b1 - 10) = b1 by omega] using h
      · by_cases hbc_2 : b1 ≤ 15
        · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 11 (13 + j)) = true) (b1 - 13) (List.mem_range.mpr (by omega)); simpa [show 13 + (b1 - 13) = b1 by omega] using h
        · by_cases hbc_3 : b1 ≤ 18
          · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 11 (16 + j)) = true) (b1 - 16) (List.mem_range.mpr (by omega)); simpa [show 16 + (b1 - 16) = b1 by omega] using h
          · by_cases hbc_4 : b1 ≤ 21
            · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 11 (19 + j)) = true) (b1 - 19) (List.mem_range.mpr (by omega)); simpa [show 19 + (b1 - 19) = b1 by omega] using h
            · by_cases hbc_5 : b1 ≤ 24
              · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 11 (22 + j)) = true) (b1 - 22) (List.mem_range.mpr (by omega)); simpa [show 22 + (b1 - 22) = b1 by omega] using h
              · by_cases hbc_6 : b1 ≤ 27
                · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 11 (25 + j)) = true) (b1 - 25) (List.mem_range.mpr (by omega)); simpa [show 25 + (b1 - 25) = b1 by omega] using h
                · by_cases hbc_7 : b1 ≤ 30
                  · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 11 (28 + j)) = true) (b1 - 28) (List.mem_range.mpr (by omega)); simpa [show 28 + (b1 - 28) = b1 by omega] using h
                  · by_cases hbc_8 : b1 ≤ 33
                    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 11 (31 + j)) = true) (b1 - 31) (List.mem_range.mpr (by omega)); simpa [show 31 + (b1 - 31) = b1 by omega] using h
                    · by_cases hbc_9 : b1 ≤ 36
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 11 (34 + j)) = true) (b1 - 34) (List.mem_range.mpr (by omega)); simpa [show 34 + (b1 - 34) = b1 by omega] using h
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 1).all (fun j => chkCell_stg 12 37 7 [] 11 (37 + j)) = true) (b1 - 37) (List.mem_range.mpr (by omega)); simpa [show 37 + (b1 - 37) = b1 by omega] using h
  · by_cases hbc_0 : b1 ≤ 9
    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 12 (7 + j)) = true) (b1 - 7) (List.mem_range.mpr (by omega)); simpa [show 7 + (b1 - 7) = b1 by omega] using h
    · by_cases hbc_1 : b1 ≤ 12
      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 12 (10 + j)) = true) (b1 - 10) (List.mem_range.mpr (by omega)); simpa [show 10 + (b1 - 10) = b1 by omega] using h
      · by_cases hbc_2 : b1 ≤ 15
        · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 12 (13 + j)) = true) (b1 - 13) (List.mem_range.mpr (by omega)); simpa [show 13 + (b1 - 13) = b1 by omega] using h
        · by_cases hbc_3 : b1 ≤ 18
          · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 12 (16 + j)) = true) (b1 - 16) (List.mem_range.mpr (by omega)); simpa [show 16 + (b1 - 16) = b1 by omega] using h
          · by_cases hbc_4 : b1 ≤ 21
            · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 12 (19 + j)) = true) (b1 - 19) (List.mem_range.mpr (by omega)); simpa [show 19 + (b1 - 19) = b1 by omega] using h
            · by_cases hbc_5 : b1 ≤ 24
              · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 12 (22 + j)) = true) (b1 - 22) (List.mem_range.mpr (by omega)); simpa [show 22 + (b1 - 22) = b1 by omega] using h
              · by_cases hbc_6 : b1 ≤ 27
                · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 12 (25 + j)) = true) (b1 - 25) (List.mem_range.mpr (by omega)); simpa [show 25 + (b1 - 25) = b1 by omega] using h
                · by_cases hbc_7 : b1 ≤ 30
                  · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 12 (28 + j)) = true) (b1 - 28) (List.mem_range.mpr (by omega)); simpa [show 28 + (b1 - 28) = b1 by omega] using h
                  · by_cases hbc_8 : b1 ≤ 33
                    · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 12 (31 + j)) = true) (b1 - 31) (List.mem_range.mpr (by omega)); simpa [show 31 + (b1 - 31) = b1 by omega] using h
                    · by_cases hbc_9 : b1 ≤ 36
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 3).all (fun j => chkCell_stg 12 37 7 [] 12 (34 + j)) = true) (b1 - 34) (List.mem_range.mpr (by omega)); simpa [show 34 + (b1 - 34) = b1 by omega] using h
                      · have h := List.all_eq_true.mp (by decide +kernel : (List.range 1).all (fun j => chkCell_stg 12 37 7 [] 12 (37 + j)) = true) (b1 - 37) (List.mem_range.mpr (by omega)); simpa [show 37 + (b1 - 37) = b1 by omega] using h

private lemma ok_stage (s big : ℕ) (hs1 : 12 ≤ s) (hsm : s ≤ 12) (hsb : s ≤ big) (hbl : 37 ≤ big) (hbh : big ≤ 37) :
    ∃ t1 sub, chk_stg s (big, t1, sub) = true := by
  have hs : s = 12 := by omega
  rcases hs with rfl
  exact ⟨7, [], by obtain rfl : big = 37 := (by omega); exact w_s12_b37⟩

private lemma close_stg : StageClose_13_Cell 12 12 37 37 6 5 109859 49859 [0, 10000, 20000, 30000, 40000, 50000, 60000] := by
  intro hTT hWit hghlm htz R w hRb hw hsame hopp K hK4 hKc hK2c hdeg u hu_min hphi hpw hslo hshi hblo hbhi
  exact close_case1_top2_box_13 hWit (aCap := 37) (d := 1) (delta := 5) (W0 := 6) (D := 10000) (c_num := 109859) (u_min := 49859) (req_max := 0)
    hghlm htz hRb hw hsame hopp hK4 hKc hK2c (by omega) (by omega) (by omega) hdeg hu_min hphi
    [0, 10000, 20000, 30000, 40000, 50000, 60000] 0 [0, 10000, 20000, 30000, 40000, 50000, 60000] 0 (fun _ => 0) (fun _ => 0) (by decide) (by decide)
    hpw (by simp) hpw (by simp) (Or.inl rfl) ojOv (by decide)
    (fun x _ y _ _ => by have := hw x; have := hw y; interval_cases w x <;> simp [ojOv] <;> omega)
    (hshi.trans (by omega)) stA_fn stY_fn oa_fn ojRaw_fn zhTbls st2cA st2cY
    ok_zh_len (ok_zh_chk hTT) ok_st2c_len (ok_st2c_chk hTT) (ok_dwd hTT) hslo hshi hblo hbhi ok_stage

end H12R1Stg_b13_1_6_s0

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 :=
  H12R1Stg_b13_1_6_s0.close_stg
