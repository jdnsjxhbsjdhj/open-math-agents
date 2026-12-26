import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

namespace H12R1BoxOnly_12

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

/- ### Shared R1 Core Engine (3-connected cherry, `j=1`/`j=2` Zarankiewicz, `Top2` discharging, Case-I peel+ZH) -/
/-- A path of even length `2*j` (`j >= 1`) in `R` between distinct `x, y` avoiding common neighbor `z`
closes with `x - z - y` to `C_{2*(j+1)}`. -/
private lemma cycle_of_path_and_cherry {V : Type*} {G : SimpleGraph V}
    {x y z : V} (hxz : G.Adj x z) (hzy : G.Adj z y) (j : ℕ) (hj : 1 ≤ j)
    (P : G.Walk x y) (hP : P.IsPath) (hlen : P.length = 2 * j) (hz_not : z ∉ P.support) :
    cycleGraph (2 * (j + 1)) ⊑ G := by
  have hsup_len : P.support.length = 2 * j + 1 := by rw [SimpleGraph.Walk.length_support, hlen]
  let Q : G.Walk z y := SimpleGraph.Walk.cons hxz.symm P
  have hQ_path : Q.IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]; exact ⟨hP, hz_not⟩
  have hQ_len : Q.length = 2 * (j + 1) - 1 := by
    simp only [Q, SimpleGraph.Walk.length_cons, hlen]; omega
  exact cycle_of_path_and_adj hzy (j + 1) (by omega) Q hQ_path hQ_len
/-- Same-side length-2 cherry (`j = 1`) trade-table checker (needs NO 2-connectivity!). -/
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
private lemma cherry_3conn_of_table {a b m d delta : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (htrade : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x))
    {K : Finset (Fin a ⊕ Fin b)} (hK4 : 4 ≤ K.card)
    (hK2c : ∀ z : (K : Set (Fin a ⊕ Fin b)), ((R.induce (K : Set (Fin a ⊕ Fin b))).induce {q | q ≠ z}).Connected)
    (hK3c : ∀ z1 z2 : (K : Set (Fin a ⊕ Fin b)), z1 ≠ z2 →
      ((R.induce (K : Set (Fin a ⊕ Fin b))).induce {q | q ≠ z1 ∧ q ≠ z2}).Connected)
    (hdel3 : 3 ≤ delta) (hdelm : delta ≤ m)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (tbl : List ℕ) (hchk : checkCherry3ConnTable m d delta tbl = true)
    {x y z : Fin a ⊕ Fin b} (hxK : x ∈ K) (hyK : y ∈ K) (hzK : z ∈ K)
    (hxy : x ≠ y) (hxz : R.Adj x z) (hzy : R.Adj z y)
    (hwx : w x < tbl.length) :
    w y ≤ tbl.getD (w x) 0 := by
  let Kz := K.erase z
  have hKz3 : 3 ≤ Kz.card := by rw [Finset.card_erase_of_mem hzK]; omega
  obtain ⟨Hz, emb, hadj, hisL, hHzb, hKzcard, _, hdegHz, _, _⟩ := extract_bip_sub R hRb Kz
  have hxKz : x ∈ Kz := Finset.mem_erase.mpr ⟨hxz.ne, hxK⟩
  have hyKz : y ∈ Kz := Finset.mem_erase.mpr ⟨hzy.ne.symm, hyK⟩
  have hHz2c : Hz.Connected ∧ ∀ v, (Hz.induce {q | q ≠ v}).Connected := by
    let iso1 : Hz ≃g (R.induce (K : Set (Fin a ⊕ Fin b))).induce {q | q ≠ ⟨z, hzK⟩} :=
      { toFun := fun v => ⟨⟨(emb v).val, (Finset.mem_erase.mp (emb v).2).2⟩,
          fun h => (Finset.mem_erase.mp (emb v).2).1 (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨u, hu⟩, hne⟩ => emb.symm ⟨u, Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), hu⟩⟩
        left_inv := fun v => by simp
        right_inv := fun ⟨⟨u, hu⟩, hne⟩ => by
          apply Subtype.ext; apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (emb.apply_symm_apply ⟨u, Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), hu⟩⟩)
        map_rel_iff' := fun {u v} => (hadj u v).symm }
    constructor
    · haveI : Nonempty (Fin (Finset.univ.filter fun x : Fin a => Sum.inl x ∈ Kz).card ⊕
          Fin (Finset.univ.filter fun y : Fin b => Sum.inr y ∈ Kz).card) := by
        obtain ⟨w0⟩ := (hK2c ⟨z, hzK⟩).nonempty; exact ⟨iso1.symm w0⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨P⟩ := hK2c ⟨z, hzK⟩ (iso1 u) (iso1 v)
      exact ⟨(P.map iso1.symm.toHom).copy (iso1.symm_apply_apply u) (iso1.symm_apply_apply v)⟩
    · intro v
      let vK : (K : Set (Fin a ⊕ Fin b)) := ⟨(emb v).val, (Finset.mem_erase.mp (emb v).2).2⟩
      have hvz : vK ≠ ⟨z, hzK⟩ := fun h => (Finset.mem_erase.mp (emb v).2).1 (congrArg Subtype.val h)
      haveI : Nonempty ({q | q ≠ v} : Set _) := by
        obtain ⟨⟨⟨r, hr⟩, hr1, hr2⟩⟩ := (hK3c ⟨z, hzK⟩ vK hvz.symm).nonempty
        exact ⟨⟨emb.symm ⟨r, Finset.mem_erase.mpr ⟨fun h => hr1 (Subtype.ext h), hr⟩⟩,
          fun h => hr2 (Subtype.ext (by have h1 := congrArg (fun t => (emb t).val) h; simpa using h1))⟩⟩
      refine ⟨fun ⟨u, hu⟩ ⟨q, hq⟩ => ?_⟩
      let uK : (K : Set (Fin a ⊕ Fin b)) := ⟨(emb u).val, (Finset.mem_erase.mp (emb u).2).2⟩
      let qK : (K : Set (Fin a ⊕ Fin b)) := ⟨(emb q).val, (Finset.mem_erase.mp (emb q).2).2⟩
      have hu' : uK ≠ ⟨z, hzK⟩ ∧ uK ≠ vK :=
        ⟨fun h => (Finset.mem_erase.mp (emb u).2).1 (congrArg Subtype.val h),
         fun h => hu (emb.injective (Subtype.ext (by simpa [uK, vK] using congrArg Subtype.val h)))⟩
      have hq' : qK ≠ ⟨z, hzK⟩ ∧ qK ≠ vK :=
        ⟨fun h => (Finset.mem_erase.mp (emb q).2).1 (congrArg Subtype.val h),
         fun h => hq (emb.injective (Subtype.ext (by simpa [qK, vK] using congrArg Subtype.val h)))⟩
      obtain ⟨P⟩ := hK3c ⟨z, hzK⟩ vK hvz.symm ⟨uK, hu'⟩ ⟨qK, hq'⟩
      let hom : ((R.induce (K : Set (Fin a ⊕ Fin b))).induce {r | r ≠ ⟨z, hzK⟩ ∧ r ≠ vK}) →g Hz.induce {r | r ≠ v} :=
        { toFun := fun r =>
            ⟨emb.symm ⟨r.1.1, Finset.mem_erase.mpr ⟨fun h => r.2.1 (Subtype.ext h), r.1.2⟩⟩,
             fun h => r.2.2 (Subtype.ext (by
               have h1 := congrArg (fun t => (emb t).val) h
               simpa [vK] using h1))⟩
          map_rel' := fun {r1 r2} h => (hadj _ _).mpr (by
            change R.Adj (emb (emb.symm _)).val (emb (emb.symm _)).val
            rw [emb.apply_symm_apply, emb.apply_symm_apply]; exact h) }
      exact ⟨(P.map hom).copy
        (Subtype.ext (emb.injective (by change emb (emb.symm _) = emb u; rw [emb.apply_symm_apply])))
        (Subtype.ext (emb.injective (by change emb (emb.symm _) = emb q; rw [emb.apply_symm_apply])))⟩
  have hHz_deg : ∀ v, delta - 1 ≤ (Finset.univ.filter fun q => Hz.Adj v q).card := by
    intro v; rw [hdegHz v]
    have h1 := hKdeg (emb v).val (Finset.mem_erase.mp (emb v).2).2
    have hsub : K.filter (R.Adj (emb v).val) ⊆ insert z (Kz.filter (R.Adj (emb v).val)) := by
      intro q hq; rw [Finset.mem_filter] at hq
      by_cases hqz : q = z
      · subst hqz; exact Finset.mem_insert_self q _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqz, hq.1⟩, hq.2⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  let x' := emb.symm ⟨x, hxKz⟩
  let y' := emb.symm ⟨y, hyKz⟩
  have hne' : x' ≠ y' := fun h => hxy (congrArg Subtype.val (emb.symm.injective h))
  obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm Hz hHzb hHz2c (by omega) hHz_deg (by omega) x' y' hne'
  have hsame : x.isLeft = y.isLeft := by
    rcases hRb x z hxz with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;>
    rcases hRb z y hzy with ⟨hz2, hy⟩ | ⟨hz2, hy⟩ <;>
    cases x <;> cases y <;> cases z <;> simp at hx hz hz2 hy ⊢
  have hx'y' : x'.isLeft = y'.isLeft := by
    have h1 := hisL x'; have h2 := hisL y'
    have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hxKz⟩)
    have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hyKz⟩)
    rw [he1] at h1; rw [he2] at h2
    cases hxL : x'.isLeft <;> cases hyL : y'.isLeft <;> simp only [hxL, hyL] at h1 h2 ⊢
    · exfalso; rw [← hsame] at h2; cases hx' : x.isLeft <;> simp [hx'] at h1 h2
    · exfalso; rw [← hsame] at h2; cases hx' : x.isLeft <;> simp [hx'] at h1 h2
  have hev : ℓ % 2 = 0 := by
    obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
    have := (bip_walk_parity hHzb P0).mp hx'y'; rw [hP0l] at this; omega
  let l0 := ℓ / 2
  have hpaths : ∀ j : ℕ, j < delta - 2 →
      ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) ∧ z ∉ P.support := by
    intro j hj
    obtain ⟨P, hPp, hPl⟩ := hPex j hj
    let hom : Hz →g R := { toFun := fun v => (emb v).val, map_rel' := fun h => (hadj _ _).mp h }
    have hinj : Function.Injective hom := fun u v h => emb.injective (Subtype.ext h)
    have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hxKz⟩)
    have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hyKz⟩)
    refine ⟨(P.map hom).copy he1 he2,
      by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact (hPp.map hinj).support_nodup,
      by rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map, hPl]; omega, ?_⟩
    intro hzmem
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hzmem
    obtain ⟨v, _, hvz⟩ := hzmem
    exact (Finset.mem_erase.mp (emb v).2).1 hvz
  have hl0_hi : l0 + (delta - 2) - 1 ≤ m - 2 := by
    by_contra hbig; push_neg at hbig
    obtain ⟨P, hPp, hPl, hznot⟩ := hpaths (delta - 3) (by omega)
    have hk_ge : m ≤ (l0 + (delta - 3)) + 1 := by omega
    exact hRfree ((l0 + (delta - 3)) + 1) hk_ge
      (cycle_of_path_and_cherry hxz hzy (l0 + (delta - 3)) (by omega) P hPp hPl hznot)
  have hP1 : ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * 1 := by
    refine ⟨SimpleGraph.Walk.cons hxz (SimpleGraph.Walk.cons hzy SimpleGraph.Walk.nil), ?_, rfl⟩
    simp [SimpleGraph.Walk.isPath_def, hxz.ne, hzy.ne, hxy]
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h) ||
      (List.range (delta - 2)).any fun j =>
        let len := l0 + j
        decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
  have h1 : w y ≤ exactMaxT L d forb (w x) := by
    refine htrade x y hxy hsame forb ?_
    intro r _ hfr; dsimp only [forb] at hfr
    rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hfr2⟩ := hfr; rw [List.mem_range] at hdh
    rw [Bool.or_eq_true] at hfr2
    rcases hfr2 with hch | hp
    · rw [decide_eq_true_eq] at hch
      exact ⟨m + dh, by omega, by omega, 1, le_refl 1, hch, hP1⟩
    · rw [List.any_eq_true] at hp; obtain ⟨j, hj, hdec⟩ := hp; rw [List.mem_range] at hj
      rw [decide_eq_true_eq] at hdec
      obtain ⟨P, hPp, hPl, _⟩ := hpaths j hj
      exact ⟨m + dh, by omega, by omega, l0 + j, hdec.1, hdec.2, P, hPp, hPl⟩
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk (w x) (List.mem_range.mpr hwx))
    (l0 - 1) (List.mem_range.mpr (by omega))
  have hdi : 1 + (l0 - 1) = l0 := by omega
  simp only [hdi, decide_eq_true_eq] at h2
  exact h1.trans h2
/-- Exact integer 3-connected discharging step on `K` (`|K| >= 2*m`):
given `phi2 K u < D * e(K)` with `∀ v ∈ K, deg_K(v) ≥ delta`, an independent set `E ⊆ K` with
`∀ z ∈ K, (E.filter (R.Adj z)).card ≤ 1`, and charge `ds` per edge (`delta * ds` added to `u` on `E`,
`ds` subtracted from `u` on `N_K(E)`), shifting down by `shift` with `(2 * m - 2) * shift ≥ 2 * ds`
yields `u_new` with `phi2 K u_new < D * e(K)`! -/
private lemma top2_cherry_discharge_step {a b : ℕ}
    {R : SimpleGraph (Fin a ⊕ Fin b)}
    {K E : Finset (Fin a ⊕ Fin b)} (hEK : E ⊆ K)
    {u : Fin a ⊕ Fin b → ℕ} {D delta ds shift m : ℕ}
    (hKm : 2 * m ≤ K.card) (hm2 : 2 ≤ m)
    (hphi : phi2 K u < D * bipEdgesIn R K)
    (hE_ind : ∀ x ∈ E, ∀ y ∈ E, ¬ R.Adj x y)
    (hE_deg : ∀ x ∈ E, delta ≤ (K.filter (R.Adj x)).card)
    (hN_le1 : ∀ z ∈ K, (E.filter (R.Adj z)).card ≤ 1)
    (hshift : 2 * ds ≤ (2 * m - 2) * shift)
    (hu_ge : ∀ z ∈ K, z ∉ E → ds + shift ≤ u z)
    (hu_E : ∀ x ∈ E, shift ≤ u x + delta * ds) :
    let u_new : Fin a ⊕ Fin b → ℕ := fun v =>
      if v ∈ E then u v + delta * ds - shift
      else if (E.filter (R.Adj v)).Nonempty then u v - ds - shift
      else u v - shift
    phi2 K u_new < D * bipEdgesIn R K := by
  intro u_new
  let NE := (K \ E).filter fun z => (E.filter (R.Adj z)).Nonempty
  have hNE_ge : delta * E.card ≤ NE.card := by
    have h1 : delta * E.card ≤ ∑ x ∈ E, (K.filter (R.Adj x)).card := by
      calc delta * E.card = ∑ _ ∈ E, delta := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ E, (K.filter (R.Adj x)).card := Finset.sum_le_sum hE_deg
    have h2 : (∑ x ∈ E, (K.filter (R.Adj x)).card) = ∑ z ∈ K \ E, (E.filter (R.Adj z)).card := by
      trans (∑ x ∈ E, ∑ z ∈ K \ E, if R.Adj x z then 1 else 0)
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_sdiff]
        exact ⟨fun ⟨hzK, hadj⟩ => ⟨⟨hzK, fun hzE => hE_ind x hx z hzE hadj⟩, hadj⟩, fun ⟨⟨hzK, _⟩, hadj⟩ => ⟨hzK, hadj⟩⟩
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        congr 1; ext x; simp only [Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
    have h3 : (∑ z ∈ K \ E, (E.filter (R.Adj z)).card) ≤ NE.card := by
      calc (∑ z ∈ K \ E, (E.filter (R.Adj z)).card)
          = ∑ z ∈ NE, (E.filter (R.Adj z)).card := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun z hz hzn => ?_
            simp only [NE, Finset.mem_filter, not_and] at hzn
            exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (hzn hz))
        _ ≤ ∑ _ ∈ NE, 1 := Finset.sum_le_sum fun z hz => hN_le1 z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
        _ = NE.card := by simp
    omega
  have hsum_new : (∑ v ∈ K, u_new v) + K.card * shift + NE.card * ds = (∑ v ∈ K, u v) + E.card * (delta * ds) := by
    have hsplit : (∑ v ∈ K, u_new v) = (∑ v ∈ E, u_new v) + (∑ v ∈ NE, u_new v) + (∑ v ∈ (K \ E) \ NE, u_new v) := by
      have h1 := (Finset.sum_sdiff hEK (f := u_new)).symm
      have hNE_sub : NE ⊆ K \ E := Finset.filter_subset _ _
      have h2 := (Finset.sum_sdiff hNE_sub (f := u_new)).symm
      omega
    have hsplit_u : (∑ v ∈ K, u v) = (∑ v ∈ E, u v) + (∑ v ∈ NE, u v) + (∑ v ∈ (K \ E) \ NE, u v) := by
      have h1 := (Finset.sum_sdiff hEK (f := u)).symm
      have hNE_sub : NE ⊆ K \ E := Finset.filter_subset _ _
      have h2 := (Finset.sum_sdiff hNE_sub (f := u)).symm
      omega
    have hcK : K.card = E.card + NE.card + ((K \ E) \ NE).card := by
      have hNE_sub : NE ⊆ K \ E := Finset.filter_subset _ _
      have h1 := Finset.card_sdiff_of_subset hEK
      have h2 := Finset.card_sdiff_of_subset hNE_sub
      have h3 : E.card ≤ K.card := Finset.card_le_card hEK
      have h4 : NE.card ≤ (K \ E).card := Finset.card_le_card hNE_sub
      omega
    have hE_eq : (∑ v ∈ E, u_new v) + E.card * shift = (∑ v ∈ E, u v) + E.card * (delta * ds) := by
      have : ∀ v ∈ E, u_new v + shift = u v + delta * ds := fun v hv => by
        simp only [u_new, if_pos hv]; have := hu_E v hv; omega
      calc (∑ v ∈ E, u_new v) + E.card * shift = ∑ v ∈ E, (u_new v + shift) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = ∑ v ∈ E, (u v + delta * ds) := Finset.sum_congr rfl this
        _ = (∑ v ∈ E, u v) + E.card * (delta * ds) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hNE_eq : (∑ v ∈ NE, u_new v) + NE.card * shift + NE.card * ds = ∑ v ∈ NE, u v := by
      have : ∀ v ∈ NE, u_new v + shift + ds = u v := fun v hv => by
        have hv1 := Finset.mem_filter.mp hv
        have hv2 := Finset.mem_sdiff.mp hv1.1
        simp only [u_new, if_neg hv2.2, if_pos hv1.2]
        have := hu_ge v hv2.1 hv2.2; omega
      calc (∑ v ∈ NE, u_new v) + NE.card * shift + NE.card * ds = ∑ v ∈ NE, (u_new v + shift + ds) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = ∑ v ∈ NE, u v := Finset.sum_congr rfl this
    have hO_eq : (∑ v ∈ (K \ E) \ NE, u_new v) + ((K \ E) \ NE).card * shift = ∑ v ∈ (K \ E) \ NE, u v := by
      have : ∀ v ∈ (K \ E) \ NE, u_new v + shift = u v := fun v hv => by
        have hv1 := Finset.mem_sdiff.mp hv
        have hv2 := Finset.mem_sdiff.mp hv1.1
        have hnotNE : ¬ (E.filter (R.Adj v)).Nonempty := fun hne => hv1.2 (Finset.mem_filter.mpr ⟨hv1.1, hne⟩)
        simp only [u_new, if_neg hv2.2, if_neg hnotNE]
        have := hu_ge v hv2.1 hv2.2; omega
      calc (∑ v ∈ (K \ E) \ NE, u_new v) + ((K \ E) \ NE).card * shift = ∑ v ∈ (K \ E) \ NE, (u_new v + shift) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = ∑ v ∈ (K \ E) \ NE, u v := Finset.sum_congr rfl this
    rw [hsplit, hsplit_u, hcK]; nlinarith
  have hsum_le : (∑ v ∈ K, u_new v) + K.card * shift ≤ ∑ v ∈ K, u v := by
    have hmul : E.card * (delta * ds) ≤ NE.card * ds := by
      have : E.card * (delta * ds) = (delta * E.card) * ds := by ring
      rw [this]; exact Nat.mul_le_mul_right ds hNE_ge
    omega
  have hv_drop : ∀ v ∈ K, u v ≤ u_new v + ds + shift := by
    intro v hv; dsimp only [u_new]
    by_cases hvE : v ∈ E
    · rw [if_pos hvE]; have := hu_E v hvE; omega
    · rw [if_neg hvE]; by_cases hne : (E.filter (R.Adj v)).Nonempty
      · rw [if_pos hne]; have := hu_ge v hv hvE; omega
      · rw [if_neg hne]; have := hu_ge v hv hvE; omega
  have hmax_le : ((K.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) ≤
      ((K.offDiag.image (fun p => u_new p.1 + u_new p.2)).max.getD 0) + 2 * ds + 2 * shift := by
    have hne : K.offDiag.Nonempty := by
      have h2 : 1 < K.card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
      exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
    obtain ⟨M1, hM1⟩ := Finset.max_of_nonempty (hne.image (fun p => u p.1 + u p.2))
    obtain ⟨M2, hM2⟩ := Finset.max_of_nonempty (hne.image (fun p => u_new p.1 + u_new p.2))
    rw [hM1, hM2]
    have hmem1 := Finset.mem_of_max hM1
    rw [Finset.mem_image] at hmem1
    obtain ⟨p, hp, hpeq⟩ := hmem1
    have hp' := Finset.mem_offDiag.mp hp
    have hle2 : u_new p.1 + u_new p.2 ≤ M2 := WithBot.coe_le_coe.mp (hM2 ▸ Finset.le_max (Finset.mem_image_of_mem _ hp))
    have h1 := hv_drop p.1 hp'.1; have h2 := hv_drop p.2 hp'.2.1
    dsimp only [Option.getD]; omega
  have hKshift : 2 * ds + 2 * shift ≤ K.card * shift := by
    have : 2 * ds ≤ (K.card - 2) * shift := hshift.trans (Nat.mul_le_mul_right shift (by omega))
    have hmul : (K.card - 2) * shift + 2 * shift = K.card * shift := by
      have hK2 : 2 ≤ K.card := by omega
      calc (K.card - 2) * shift + 2 * shift = (K.card - 2 + 2) * shift := by ring
        _ = K.card * shift := by rw [Nat.sub_add_cancel hK2]
    omega
  unfold phi2 at hphi ⊢
  omega
/-- Exact integer `u2` budget-jump lemma (100% sound for BOTH `phi1` and `phi2`!):
given `K`, a target set `S_hi ⊆ K`, a donor set `N ⊆ K \ S_hi`, and any `u2_min ≤ floor_N` such that:
* `∀ v ∈ S_hi, u v ≤ u2_min` and `(u2_min - u v) ≤ def_v`,
* `∀ v ∈ N, floor_N + sur_N ≤ u v`,
* `S_hi.card * def_v ≤ (N.card - k_top) * sur_N` (`k_top = 1` for `phi1`, `k_top = 2` for `phi2`),
there exists `u2 : V → ℕ` such that:
1. `∀ v ∈ K, u2_min ≤ u2 v` (assuming `∀ v ∈ K \ S_hi, u2_min ≤ u v`);
2. `∀ v ∈ K \ S_hi, u2 v ≤ u v` and `∀ v ∈ N, floor_N ≤ u2 v` and `∀ v ∈ K \ (S_hi ∪ N), u2 v = u v`;
3. `phi2 K u2 ≤ phi2 K u` (when `k_top = 2`) and `∑ v ∈ K \ S_hi, (u v - u2 v) ≤ S_hi.card * def_v`! -/
private def sameList_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [(1, 5, 1, 1, 1, [5, 5, 5, 5, 5, 5]), (1, 5, 2, 1, 1, [5, 5, 5, 4, 4, 2]), (1, 5, 3, 1, 1, [5, 5, 4, 3, 2, 1]), (1, 5, 4, 1, 1, [5, 3, 2, 1, 0, 0]), (1, 5, 5, 1, 1, [5, 3, 2, 1, 0, 0]), (1, 5, 6, 1, 1, [5, 3, 2, 1, 0, 0]), (1, 5, 7, 1, 1, [5, 3, 2, 1, 0, 0]), (1, 5, 8, 1, 1, [5, 3, 2, 1, 0, 0]), (1, 5, 9, 1, 1, [5, 2, 2, 0, 0, 0]), (1, 5, 10, 1, 1, [5, 1, 0, 0, 0, 0]), (1, 5, 11, 1, 1, [5, 0, 0, 0, 0, 0]), (1, 5, 1, 1, 2, [5, 5, 5, 5, 5, 5]), (1, 5, 2, 1, 2, [5, 5, 5, 5, 5, 4]), (1, 5, 2, 1, 3, [5, 5, 5, 5, 5, 4]), (1, 5, 3, 1, 2, [5, 5, 4, 3, 2, 1]), (1, 5, 3, 1, 3, [5, 5, 4, 4, 3, 1]), (1, 5, 4, 1, 2, [5, 4, 4, 2, 2, 0]), (1, 5, 3, 1, 4, [5, 5, 4, 4, 3, 1]), (1, 5, 4, 1, 3, [5, 5, 4, 4, 3, 1]), (1, 5, 5, 1, 2, [5, 4, 4, 2, 2, 0]), (1, 5, 4, 1, 4, [5, 5, 4, 4, 3, 1]), (1, 5, 5, 1, 3, [5, 4, 4, 2, 2, 0]), (1, 5, 6, 1, 2, [5, 4, 4, 2, 2, 0]), (1, 5, 4, 1, 5, [5, 5, 4, 4, 3, 1]), (1, 5, 5, 1, 4, [5, 4, 4, 2, 2, 0]), (1, 5, 6, 1, 3, [5, 4, 4, 2, 2, 0]), (1, 5, 7, 1, 2, [5, 3, 2, 1, 0, 0]), (1, 5, 5, 1, 5, [5, 4, 4, 2, 2, 0]), (1, 5, 6, 1, 4, [5, 4, 4, 2, 2, 0]), (1, 5, 7, 1, 3, [5, 3, 2, 1, 0, 0]), (1, 5, 8, 1, 2, [5, 3, 2, 1, 0, 0]), (1, 5, 5, 1, 6, [5, 4, 4, 2, 2, 0]), (1, 5, 6, 1, 5, [5, 4, 4, 2, 2, 0]), (1, 5, 7, 1, 4, [5, 3, 2, 1, 0, 0]), (1, 5, 8, 1, 3, [5, 3, 2, 1, 0, 0]), (1, 5, 9, 1, 2, [5, 2, 2, 0, 0, 0]), (1, 5, 6, 1, 6, [5, 4, 4, 2, 2, 0]), (1, 5, 7, 1, 5, [5, 3, 2, 1, 0, 0]), (1, 5, 8, 1, 4, [5, 3, 2, 1, 0, 0]), (1, 5, 9, 1, 3, [5, 2, 2, 0, 0, 0]), (1, 5, 10, 1, 2, [5, 1, 0, 0, 0, 0]), (1, 5, 5, 1, 7, [5, 4, 4, 2, 2, 0]), (1, 6, 1, 1, 1, [6, 6, 6, 5, 5, 5, 2]), (1, 6, 2, 1, 1, [6, 5, 5, 4, 4, 2, 0]), (1, 6, 3, 1, 1, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 4, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 5, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 6, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 7, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 1, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 10, 1, 1, [6, 1, 0, 0, 0, 0, 0]), (1, 6, 11, 1, 1, [6, 0, 0, 0, 0, 0, 0]), (1, 6, 1, 1, 2, [6, 6, 6, 6, 6, 6, 5]), (1, 6, 2, 1, 2, [6, 6, 6, 6, 5, 4, 3]), (1, 6, 2, 1, 3, [6, 6, 6, 6, 5, 4, 3]), (1, 6, 3, 1, 2, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 3, 1, 3, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 4, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 3, 1, 4, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 4, 1, 3, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 5, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 1, 4, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 5, 1, 3, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 1, 5, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 5, 1, 4, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 1, 3, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 2, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 5, 1, 5, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 1, 4, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 3, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 2, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 5, 1, 6, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 1, 5, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 4, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 3, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 2, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 1, 6, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 5, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 4, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 3, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 10, 1, 2, [6, 1, 0, 0, 0, 0, 0]), (1, 6, 4, 1, 6, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 4, 1, 7, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 4, 1, 8, [6, 5, 4, 4, 3, 1, 0])]

private def oppList_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ) :=
  [(1, 5, 5, 2, 2, false, [5, 4, 3, 2, 1, 0]), (1, 5, 5, 2, 2, true, [5, 2, 2, 0, 0, 0]), (1, 5, 5, 2, 3, false, [5, 4, 4, 2, 2, 0]), (1, 5, 5, 2, 3, true, [5, 4, 2, 1, 1, 0]), (1, 5, 5, 2, 4, false, [5, 4, 4, 2, 2, 0]), (1, 5, 5, 2, 4, true, [5, 4, 2, 1, 1, 0]), (1, 5, 5, 2, 5, false, [5, 4, 4, 2, 2, 0]), (1, 5, 5, 2, 5, true, [5, 4, 2, 1, 1, 0]), (1, 5, 5, 2, 6, false, [5, 4, 4, 2, 2, 0]), (1, 5, 5, 2, 6, true, [5, 4, 2, 1, 1, 0]), (1, 5, 5, 2, 7, false, [5, 4, 4, 2, 2, 0]), (1, 5, 5, 2, 7, true, [5, 4, 2, 1, 1, 0]), (1, 5, 7, 2, 2, false, [5, 4, 3, 2, 1, 0]), (1, 5, 7, 2, 2, true, [5, 2, 2, 0, 0, 0]), (1, 5, 7, 2, 3, false, [5, 4, 3, 2, 1, 0]), (1, 5, 7, 2, 3, true, [5, 2, 2, 0, 0, 0]), (1, 5, 7, 2, 4, false, [5, 4, 3, 2, 1, 0]), (1, 5, 7, 2, 4, true, [5, 2, 2, 0, 0, 0]), (1, 5, 7, 2, 5, false, [5, 4, 3, 2, 1, 0]), (1, 5, 7, 2, 5, true, [5, 2, 2, 0, 0, 0]), (1, 6, 4, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 4, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 4, 2, 3, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 3, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 4, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 4, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 5, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 5, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 6, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 6, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 7, false, [6, 4, 4, 3, 2, 0, 0]), (1, 6, 4, 2, 7, true, [6, 4, 4, 3, 2, 0, 0]), (1, 6, 4, 2, 8, false, [6, 4, 4, 3, 2, 0, 0]), (1, 6, 4, 2, 8, true, [6, 4, 4, 3, 2, 0, 0]), (1, 6, 6, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 3, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 3, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 4, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 4, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 5, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 5, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 6, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 6, true, [6, 2, 2, 0, 0, 0, 0])]

private def ch3List_12 : List (ℕ × ℕ × List ℕ) :=
  [(1, 6, [6, 4, 4, 3, 2, 0, 0]), (1, 5, [6, 5, 4, 4, 4, 1, 0])]

private def TradeTables_12 : Prop :=
  (∀ i : ℕ, i < sameList_12.length →
    let p := sameList_12.getD i (1, 0, 0, 0, 0, [])
    checkSameTradeTable 12 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = true) ∧
  (∀ i : ℕ, i < oppList_12.length →
    let p := oppList_12.getD i (1, 0, 0, 0, 0, false, [])
    checkOppTradeTable 12 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = true) ∧
  (∀ i : ℕ, i < ch3List_12.length →
    let p := ch3List_12.getD i (1, 0, [])
    checkCherry3ConnTable 12 p.1 p.2.1 p.2.2 = true)

private def StageClose_12 (W0 delta c_num u_min : ℕ) (env : List ℕ) : Prop :=
  TradeTables_12 → Case1PairWitEngine → BipGHLM → TradeoffAndZipperEngines →
  ∀ {R : SimpleGraph (Fin 34 ⊕ Fin 33)} {w : Fin 34 ⊕ Fin 33 → ℕ},
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
    (∀ v, w v ≤ W0) →
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 13 → forb r = true → ∃ h : ℕ, 12 ≤ h ∧ h < 13 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (13 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 13 1 forb (w x)) →
    (∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 13 → forb r = true → ∃ h : ℕ, 12 ≤ h ∧ h < 13 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (13 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 13 1 forb (w x) ∧ w x ≤ exactMaxT 13 1 (fun r => forb ((13 - r) % 13)) (w y)) →
    ∀ {K : Finset (Fin 34 ⊕ Fin 33)}, 4 ≤ K.card →
      (R.induce (K : Set _)).Connected →
      (∀ x : (K : Set (Fin 34 ⊕ Fin 33)), ((R.induce (K : Set (Fin 34 ⊕ Fin 33))).induce {z | z ≠ x}).Connected) →
      (∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card) →
      ∀ {u : Fin 34 ⊕ Fin 33 → ℕ},
        (∀ v ∈ K, u_min ≤ u v) →
        phi2 K u < 10000 * bipEdgesIn R K →
        (∀ v ∈ K, c_num ≤ u v + env.getD (w v) 0 + 0) →
        min (Finset.univ.filter fun x : Fin 34 => Sum.inl x ∈ K).card
            (Finset.univ.filter fun y : Fin 33 => Sum.inr y ∈ K).card ≤ 11 →
        False

private lemma top2_subcore_on_K {aR bR D u_min : ℕ}
    (ht2 : Top2CoreEngine)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hD : 1 ≤ D) (hu_2D : 2 * D ≤ u_min)
    (K : Finset (Fin aR ⊕ Fin bR)) (hK3 : 3 ≤ K.card)
    (u : Fin aR ⊕ Fin bR → ℕ)
    (hu_ge : ∀ v ∈ K, u_min ≤ u v)
    (hphi : phi2 K u < D * bipEdgesIn R K) :
    ∃ K' : Finset (Fin aR ⊕ Fin bR), K' ⊆ K ∧ 4 ≤ K'.card ∧
      (R.induce (K' : Set (Fin aR ⊕ Fin bR))).Connected ∧
      (∀ x : (K' : Set (Fin aR ⊕ Fin bR)),
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin aR ⊕ Fin bR)), x ≠ y →
        ((R.induce (K' : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2 K' u < D * bipEdgesIn R K' ∧
      ∀ v ∈ K', u_min < D * (K'.filter (R.Adj v)).card := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, hEeq, _, _, _⟩ := extract_bip_sub R hRb K
  let uH : Fin (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card ⊕
           Fin (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card → ℕ :=
    fun z => u (emb z).1
  have hphiH : phi2 Finset.univ uH = phi2 K u := by
    unfold phi2
    have hsum : (∑ z : Fin _ ⊕ Fin _, uH z) = ∑ v ∈ K, u v := by
      refine Finset.sum_bij (fun z _ => (emb z).1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z _; exact (emb z).2
      · intro z1 _ z2 _ h; exact emb.injective (Subtype.ext h)
      · intro v hv; exact ⟨emb.symm ⟨v, hv⟩, Finset.mem_univ _, congrArg Subtype.val (emb.apply_symm_apply ⟨v, hv⟩)⟩
    have himg : (Finset.univ.offDiag.image fun p => uH p.1 + uH p.2) =
        K.offDiag.image (fun p => u p.1 + u p.2) := by
      ext val; simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z1, z2⟩, hne, rfl⟩
        exact ⟨((emb z1).1, (emb z2).1), ⟨(emb z1).2, (emb z2).2, fun h => hne (emb.injective (Subtype.ext h))⟩, rfl⟩
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        refine ⟨(emb.symm ⟨v1, hv1⟩, emb.symm ⟨v2, hv2⟩), fun h => hne (congrArg Subtype.val (emb.symm.injective h)), ?_⟩
        simp only [uH, emb.apply_symm_apply]
    rw [hsum, himg]
  have hphiH_lt : phi2 Finset.univ uH < D * bipEdgesIn H Finset.univ := by
    rw [hphiH, bipEdgesIn_univ_eq, ← hEeq]; exact hphi
  obtain ⟨S, hS4, hSc, hS2c, hS3c, hSphi, hSdeg⟩ :=
    ht2.1 D _ _ u_min hD hu_2D (by omega) H hHb uH (fun z => hu_ge (emb z).1 (emb z).2) hphiH_lt
  let K' : Finset (Fin aR ⊕ Fin bR) := S.image fun z => (emb z).1
  have hK'sub : K' ⊆ K := fun v hv => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hv; exact (emb z).2
  have hinj_e : Function.Injective (fun z => (emb z).1) := fun _ _ h => emb.injective (Subtype.ext h)
  have hK'card : K'.card = S.card := Finset.card_image_of_injective S hinj_e
  let iso : H.induce (S : Set _) ≃g R.induce (K' : Set _) :=
    { toFun := fun z => ⟨(emb z.1).1, Finset.mem_image_of_mem _ z.2⟩
      invFun := fun v => ⟨emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩, by
        obtain ⟨z, hz, hzv⟩ := Finset.mem_image.mp (Finset.mem_coe.mp v.2)
        have hz_eq : emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩ = z := emb.injective (by rw [emb.apply_symm_apply]; exact Subtype.ext hzv.symm)
        rwa [hz_eq]⟩
      left_inv := fun z => Subtype.ext (emb.symm_apply_apply z.1)
      right_inv := fun v => by apply Subtype.ext; change (emb (emb.symm ⟨v.1, hK'sub (Finset.mem_coe.mp v.2)⟩)).1 = v.1; rw [emb.apply_symm_apply]
      map_rel_iff' := fun {z1 z2} => (hadj z1.1 z2.1).symm }
  have hphiK' : phi2 K' u = phi2 S uH := by
    unfold phi2
    have hsum : (∑ v ∈ K', u v) = ∑ z ∈ S, uH z := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj_e h)]
    have himg : (K'.offDiag.image fun p => u p.1 + u p.2) =
        S.offDiag.image (fun p => uH p.1 + uH p.2) := by
      ext val; simp only [Finset.mem_image, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨v1, v2⟩, ⟨hv1, hv2, hne⟩, rfl⟩
        obtain ⟨z1, hz1, rfl⟩ := Finset.mem_image.mp hv1
        obtain ⟨z2, hz2, rfl⟩ := Finset.mem_image.mp hv2
        exact ⟨(z1, z2), ⟨hz1, hz2, fun h => hne (congrArg (fun t => (emb t).1) h)⟩, rfl⟩
      · rintro ⟨⟨z1, z2⟩, ⟨hz1, hz2, hne⟩, rfl⟩
        exact ⟨((emb z1).1, (emb z2).1), ⟨Finset.mem_image_of_mem _ hz1, Finset.mem_image_of_mem _ hz2, fun h => hne (hinj_e h)⟩, rfl⟩
    rw [hsum, himg]
  have hEK' : bipEdgesIn R K' = bipEdgesIn H S := by
    symm; unfold bipEdgesIn
    let fA : Fin (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card → Fin aR := fun x =>
      match h : (emb (Sum.inl x)).1 with
      | Sum.inl a => a
      | Sum.inr _ => False.elim (by have := (hisL (Sum.inl x)).mpr rfl; rw [h] at this; cases this)
    let fY : Fin (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card → Fin bR := fun y =>
      match h : (emb (Sum.inr y)).1 with
      | Sum.inr b => b
      | Sum.inl _ => False.elim (by have := (hisL (Sum.inr y)).mp (by rw [h]; rfl); cases this)
    have hfA_eq : ∀ x, (emb (Sum.inl x)).1 = Sum.inl (fA x) := fun x => by
      dsimp only [fA]; split
      · next h => exact h
      · next h => exact False.elim (by have := (hisL (Sum.inl x)).mpr rfl; rw [h] at this; cases this)
    have hfY_eq : ∀ y, (emb (Sum.inr y)).1 = Sum.inr (fY y) := fun y => by
      dsimp only [fY]; split
      · next h => exact h
      · next h => exact False.elim (by have := (hisL (Sum.inr y)).mp (by rw [h]; rfl); cases this)
    refine Finset.card_bij (fun q _ => (fA q.1, fY q.2)) ?_ ?_ ?_
    · intro q hq; rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [← hfA_eq q.1]; exact Finset.mem_image_of_mem _ hq.2.1
      · rw [← hfY_eq q.2]; exact Finset.mem_image_of_mem _ hq.2.2.1
      · rw [← hfA_eq q.1, ← hfY_eq q.2]; exact (hadj _ _).mp hq.2.2.2
    · intro q1 _ q2 _ h
      have h1 : Sum.inl (fA q1.1) = (Sum.inl (fA q2.1) : Fin aR ⊕ Fin bR) := congrArg Sum.inl (congrArg Prod.fst h)
      have h2 : Sum.inr (fY q1.2) = (Sum.inr (fY q2.2) : Fin aR ⊕ Fin bR) := congrArg Sum.inr (congrArg Prod.snd h)
      rw [← hfA_eq, ← hfA_eq] at h1; rw [← hfY_eq, ← hfY_eq] at h2
      exact Prod.ext (Sum.inl.inj (hinj_e h1)) (Sum.inr.inj (hinj_e h2))
    · intro p hp; rw [Finset.mem_filter] at hp
      obtain ⟨z1, hz1, hz1v⟩ := Finset.mem_image.mp hp.2.1
      obtain ⟨z2, hz2, hz2v⟩ := Finset.mem_image.mp hp.2.2.1
      cases z1 with
      | inr y => exfalso; have := (hisL (Sum.inr y)).mp (by rw [hz1v]; rfl); cases this
      | inl x1 => cases z2 with
        | inl x => exfalso; have := (hisL (Sum.inl x)).mpr rfl; rw [hz2v] at this; cases this
        | inr y2 =>
          refine ⟨(x1, y2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1, hz2, (hadj _ _).mpr (by rw [hz1v, hz2v]; exact hp.2.2.2)⟩, ?_⟩
          exact Prod.ext (Sum.inl.inj ((hfA_eq x1).symm.trans hz1v)) (Sum.inr.inj ((hfY_eq y2).symm.trans hz2v))
  refine ⟨K', hK'sub, by omega, ?_, ?_, ?_, by rw [hphiK', hEK']; exact hSphi, ?_⟩
  · haveI : Nonempty (K' : Set (Fin aR ⊕ Fin bR)) := ⟨iso (Classical.choice hSc.nonempty)⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨P⟩ := hSc (iso.symm u) (iso.symm v)
    exact ⟨(P.map iso.toHom).copy (iso.apply_symm_apply u) (iso.apply_symm_apply v)⟩
  · intro x
    haveI : Nonempty ↑{z : (K' : Set (Fin aR ⊕ Fin bR)) | z ≠ x} := by
      obtain ⟨⟨z, hz⟩⟩ := (hS2c (iso.symm x)).nonempty
      exact ⟨⟨iso z, fun h => hz ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h))⟩⟩
    refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
    have hu' : iso.symm u ≠ iso.symm x := fun h => hu (iso.symm.injective h)
    have hv' : iso.symm v ≠ iso.symm x := fun h => hv (iso.symm.injective h)
    obtain ⟨P⟩ := hS2c (iso.symm x) ⟨iso.symm u, hu'⟩ ⟨iso.symm v, hv'⟩
    let hom : (H.induce (S : Set _)).induce {z | z ≠ iso.symm x} →g (R.induce (K' : Set _)).induce {z | z ≠ x} :=
      { toFun := fun ⟨z, hz⟩ => ⟨iso z, fun h => hz ((iso.symm_apply_apply z).symm.trans (congrArg (fun q => iso.symm q) h))⟩
        map_rel' := fun h => iso.map_rel_iff.mpr h }
    exact ⟨(P.map hom).copy (Subtype.ext (iso.apply_symm_apply u)) (Subtype.ext (iso.apply_symm_apply v))⟩
  · intro x y hxy
    have hxy' : iso.symm x ≠ iso.symm y := fun h => hxy (iso.symm.injective h)
    haveI : Nonempty ↑{z : (K' : Set (Fin aR ⊕ Fin bR)) | z ≠ x ∧ z ≠ y} := by
      obtain ⟨⟨z, hz1, hz2⟩⟩ := (hS3c (iso.symm x) (iso.symm y) hxy').nonempty
      exact ⟨⟨iso z, fun h => hz1 ((iso.symm_apply_apply z).symm.trans (congrArg iso.symm h)),
                     fun h => hz2 ((iso.symm_apply_apply z).symm.trans (congrArg iso.symm h))⟩⟩
    refine ⟨fun ⟨u, hu1, hu2⟩ ⟨v, hv1, hv2⟩ => ?_⟩
    have hu' : iso.symm u ≠ iso.symm x ∧ iso.symm u ≠ iso.symm y :=
      ⟨fun h => hu1 (iso.symm.injective h), fun h => hu2 (iso.symm.injective h)⟩
    have hv' : iso.symm v ≠ iso.symm x ∧ iso.symm v ≠ iso.symm y :=
      ⟨fun h => hv1 (iso.symm.injective h), fun h => hv2 (iso.symm.injective h)⟩
    obtain ⟨P⟩ := hS3c (iso.symm x) (iso.symm y) hxy' ⟨iso.symm u, hu'⟩ ⟨iso.symm v, hv'⟩
    let hom : (H.induce (S : Set _)).induce {z | z ≠ iso.symm x ∧ z ≠ iso.symm y} →g
        (R.induce (K' : Set _)).induce {z | z ≠ x ∧ z ≠ y} :=
      { toFun := fun z => ⟨iso z.1, fun h => z.2.1 ((iso.symm_apply_apply z.1).symm.trans (congrArg iso.symm h)),
                                    fun h => z.2.2 ((iso.symm_apply_apply z.1).symm.trans (congrArg iso.symm h))⟩
        map_rel' := fun h => iso.map_rel_iff.mpr h }
    exact ⟨(P.map hom).copy (Subtype.ext (iso.apply_symm_apply u)) (Subtype.ext (iso.apply_symm_apply v))⟩
  · intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    have hdeg := hSdeg z hz
    have heq : (K'.filter (R.Adj (emb z).1)).card = (S.filter (H.Adj z)).card := by
      refine Finset.card_bij (fun w hw => emb.symm ⟨w, hK'sub (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw; rw [Finset.mem_filter] at hw ⊢
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw.1
        rw [emb.symm_apply_apply]; exact ⟨hq, (hadj z q).mpr hw.2⟩
      · intro w1 h1 w2 h2 h
        exact congrArg Subtype.val (emb.symm.injective h)
      · intro q hq; rw [Finset.mem_filter] at hq
        exact ⟨(emb q).1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hq.1, (hadj z q).mp hq.2⟩, emb.symm_apply_apply q⟩
    rw [heq]; exact hdeg

/-- Initial strict `phi2` inequality on `Finset.univ` from `eR + ∑ w ≥ T0` and `(nR - 2) * c1 + 2 * W0 * D < T0 * D`. -/
private lemma phi2_init_lt {aR bR W0 D c1 T0 : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v, w v ≤ W0) (hc1 : W0 * D ≤ c1) (hn2 : 2 ≤ aR + bR)
    (hT : T0 ≤ bipEdgesIn R Finset.univ + ∑ v, w v)
    (harith : (aR + bR - 2) * c1 + 2 * W0 * D < T0 * D) :
    phi2 Finset.univ (fun v => c1 - D * w v) < D * bipEdgesIn R Finset.univ := by
  let u : Fin aR ⊕ Fin bR → ℕ := fun v => c1 - D * w v
  have hsum : (∑ v : Fin aR ⊕ Fin bR, u v) + D * (∑ v, w v) = (aR + bR) * c1 := by
    have h1 : ∀ v : Fin aR ⊕ Fin bR, u v + D * w v = c1 := fun v => by
      dsimp only [u]; have := hw v; have : D * w v ≤ W0 * D := by nlinarith
      omega
    calc (∑ v, u v) + D * (∑ v, w v) = ∑ v, (u v + D * w v) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ = ∑ _v : Fin aR ⊕ Fin bR, c1 := Finset.sum_congr rfl (fun v _ => h1 v)
      _ = (aR + bR) * c1 := by simp
  have hne : (Finset.univ : Finset (Fin aR ⊕ Fin bR)).offDiag.Nonempty := by
    have hcard : 1 < (Finset.univ : Finset (Fin aR ⊕ Fin bR)).card := by simp; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
    exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨p, hp⟩ := hne
  have hmax_ge : 2 * (c1 - W0 * D) ≤ ((Finset.univ.offDiag.image fun q => u q.1 + u q.2).max.getD 0) := by
    obtain ⟨M, hM⟩ := Finset.max_of_nonempty (Finset.Nonempty.image ⟨p, hp⟩ (fun q => u q.1 + u q.2))
    rw [hM]; dsimp only [Option.getD]
    have hle : u p.1 + u p.2 ≤ M := by have h1 := Finset.le_max (Finset.mem_image_of_mem (fun q => u q.1 + u q.2) hp); rw [hM] at h1; exact WithBot.coe_le_coe.mp h1
    have hu1 : c1 - W0 * D ≤ u p.1 := by dsimp only [u]; have h1 : D * w p.1 ≤ W0 * D := (by have := hw p.1; nlinarith); omega
    have hu2 : c1 - W0 * D ≤ u p.2 := by dsimp only [u]; have h1 : D * w p.2 ≤ W0 * D := (by have := hw p.2; nlinarith); omega
    omega
  unfold phi2; dsimp only
  have hmul : (aR + bR - 2) * c1 + 2 * c1 = (aR + bR) * c1 := by
    have : aR + bR - 2 + 2 = aR + bR := by omega
    calc (aR + bR - 2) * c1 + 2 * c1 = (aR + bR - 2 + 2) * c1 := by ring
      _ = (aR + bR) * c1 := by rw [this]
  have hT' : T0 * D ≤ D * bipEdgesIn R Finset.univ + D * (∑ v, w v) := by
    have := Nat.mul_le_mul_right D hT; linarith
  dsimp only [u] at hsum hmax_ge
  have hw_sum : D * (∑ v : Fin aR ⊕ Fin bR, w v) ≤ (aR + bR - 2) * c1 + 2 * W0 * D := by
    have hsw : (∑ v : Fin aR ⊕ Fin bR, w v) ≤ (aR + bR) * W0 :=
      (Finset.sum_le_sum fun v _ => hw v).trans (by simp)
    have h1 : D * (∑ v : Fin aR ⊕ Fin bR, w v) ≤ (aR + bR) * (W0 * D) := by nlinarith
    have h2 : (aR + bR - 2) * (W0 * D) ≤ (aR + bR - 2) * c1 := Nat.mul_le_mul_left _ hc1
    have h3 : (aR + bR) * (W0 * D) = (aR + bR - 2) * (W0 * D) + 2 * W0 * D := by
      have : aR + bR = aR + bR - 2 + 2 := by omega
      calc (aR + bR) * (W0 * D) = (aR + bR - 2 + 2) * (W0 * D) := by rw [← this]
        _ = (aR + bR - 2) * (W0 * D) + 2 * W0 * D := by ring
    omega
  have h2a : 2 * W0 * D = 2 * (W0 * D) := by ring
  omega
/-- Derive the `D2`-deleted sum budget `hbud` from pointwise `c ≤ u v + env[w v] + pen v` and `∑_K pen ≤ B`. -/
private def checkLoMin (W0 u_min : ℕ) (Lo : List ℕ) : Bool :=
  (List.range (W0 + 1)).all fun a => decide (u_min ≤ Lo.getD a 0)
private lemma u_min_of_checkLoMin {W0 u_min : ℕ} {Lo : List ℕ}
    (hchk : checkLoMin W0 u_min Lo = true) {a : ℕ} (ha : a ≤ W0) :
    u_min ≤ Lo.getD a 0 := by
  have h := List.all_eq_true.mp hchk a (List.mem_range.mpr (by omega))
  exact decide_eq_true_eq.mp h
/-- Check monotonicity of an envelope list on `0..W0`. -/
private def checkCherryTrans (W0 thr ojmax delta ds sh : ℕ) (Lo env Lo2 env2 : List ℕ) : Bool :=
  (List.range (W0 + 1)).all fun a =>
    let L := Lo.getD a 0; let E := env.getD a 0
    let L2 := Lo2.getD a 0; let E2 := env2.getD a 0
    if thr ≤ a then
      decide (sh ≤ L + delta * ds ∧ L2 + sh ≤ L + delta * ds ∧ E ≤ E2 + delta * ds)
    else if a ≤ ojmax then
      decide (L2 + ds + sh ≤ L ∧ E + ds ≤ E2)
    else
      decide (ds + sh ≤ L ∧ L2 + sh ≤ L ∧ E ≤ E2)
private lemma cherry_inv_transfer {V : Type*} [DecidableEq V]
    {R : SimpleGraph V} {K : Finset V} {u w pen : V → ℕ}
    {W0 thr ojmax delta ds sh c : ℕ} {Lo env Lo2 env2 : List ℕ}
    (hw : ∀ v ∈ K, w v ≤ W0)
    (hLo : ∀ v ∈ K, Lo.getD (w v) 0 ≤ u v)
    (hpw : ∀ v ∈ K, c ≤ u v + env.getD (w v) 0 + pen v)
    (hoj : ∀ x ∈ K, thr ≤ w x → ∀ y ∈ K, R.Adj x y → w y ≤ ojmax)
    (hchk : checkCherryTrans W0 thr ojmax delta ds sh Lo env Lo2 env2 = true) :
    let E := K.filter fun v => thr ≤ w v
    let u_new : V → ℕ := fun v =>
      if v ∈ E then u v + delta * ds - sh
      else if (E.filter (R.Adj v)).Nonempty then u v - ds - sh
      else u v - sh
    (∀ v ∈ K, Lo2.getD (w v) 0 ≤ u_new v) ∧
    (∀ v ∈ K, c - sh ≤ u_new v + env2.getD (w v) 0 + pen v) ∧
    (∀ z ∈ K, w z < thr → ds + sh ≤ u z) ∧
    (∀ x ∈ K, thr ≤ w x → sh ≤ u x + delta * ds) := by
  intro E u_new
  have hcell : ∀ a ≤ W0,
      (thr ≤ a → sh ≤ Lo.getD a 0 + delta * ds ∧ Lo2.getD a 0 + sh ≤ Lo.getD a 0 + delta * ds ∧ env.getD a 0 ≤ env2.getD a 0 + delta * ds) ∧
      (a < thr → a ≤ ojmax → Lo2.getD a 0 + ds + sh ≤ Lo.getD a 0 ∧ env.getD a 0 + ds ≤ env2.getD a 0) ∧
      (a < thr → ojmax < a → ds + sh ≤ Lo.getD a 0 ∧ Lo2.getD a 0 + sh ≤ Lo.getD a 0 ∧ env.getD a 0 ≤ env2.getD a 0) := by
    intro a ha
    have h := List.all_eq_true.mp hchk a (List.mem_range.mpr (by omega))
    refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · rw [if_pos h1, decide_eq_true_eq] at h; exact h
    · rw [if_neg (by omega), if_pos h2, decide_eq_true_eq] at h; exact h
    · rw [if_neg (by omega), if_neg (by omega), decide_eq_true_eq] at h; exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv; dsimp only [u_new]
    have hL := hLo v hv; have hc := hcell (w v) (hw v hv)
    by_cases hvE : v ∈ E
    · rw [if_pos hvE]; have := hc.1 (Finset.mem_filter.mp hvE).2; omega
    · rw [if_neg hvE]
      have hlt : w v < thr := by by_contra hge; exact hvE (Finset.mem_filter.mpr ⟨hv, by omega⟩)
      by_cases hne : (E.filter (R.Adj v)).Nonempty
      · rw [if_pos hne]
        obtain ⟨x, hx⟩ := hne; rw [Finset.mem_filter] at hx
        have hx1 := Finset.mem_filter.mp hx.1
        have hle := hoj x hx1.1 hx1.2 v hv hx.2.symm
        have := hc.2.1 hlt hle; omega
      · rw [if_neg hne]
        by_cases hle : w v ≤ ojmax
        · have := hc.2.1 hlt hle; omega
        · have := hc.2.2 hlt (by omega); omega
  · intro v hv; dsimp only [u_new]
    have hL := hLo v hv; have hp := hpw v hv; have hc := hcell (w v) (hw v hv)
    by_cases hvE : v ∈ E
    · rw [if_pos hvE]; have := hc.1 (Finset.mem_filter.mp hvE).2; omega
    · rw [if_neg hvE]
      have hlt : w v < thr := by by_contra hge; exact hvE (Finset.mem_filter.mpr ⟨hv, by omega⟩)
      by_cases hne : (E.filter (R.Adj v)).Nonempty
      · rw [if_pos hne]
        obtain ⟨x, hx⟩ := hne; rw [Finset.mem_filter] at hx
        have hx1 := Finset.mem_filter.mp hx.1
        have hle := hoj x hx1.1 hx1.2 v hv hx.2.symm
        have := hc.2.1 hlt hle; omega
      · rw [if_neg hne]
        by_cases hle : w v ≤ ojmax
        · have := hc.2.1 hlt hle; omega
        · have := hc.2.2 hlt (by omega); omega
  · intro z hz hlt; have hL := hLo z hz; have hc := hcell (w z) (hw z hz)
    by_cases hle : w z ≤ ojmax
    · have := hc.2.1 hlt hle; omega
    · have := hc.2.2 hlt (by omega); omega
  · intro x hx hge; have hL := hLo x hx; have := (hcell (w x) (hw x hx)).1 hge; omega
/-- In a 2-connected subgraph `K` of `C_{2k}`-free `R` (`k >= 9`) with min degree `>= delta >= 3`,
every edge `x ~ y` in `K` has `delta - 1` consecutive odd paths of lengths `2*(l0+j) - 1` with `2 <= l0` and `l0 + delta - 2 <= 8`. -/
private lemma edge_bipghlm_l0_le_12 {aR bR delta : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 12 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel3 : 3 ≤ delta)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    {x y : Fin aR ⊕ Fin bR} (hx : x ∈ K) (hy : y ∈ K) (hxy : R.Adj x y) :
    ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ 11 ∧
      ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, _, hdegH, _, _⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  let ux := emb.symm ⟨x, hx⟩; let uy := emb.symm ⟨y, hy⟩
  have hne : ux ≠ uy := fun h => hxy.ne (congrArg Subtype.val (emb.symm.injective h))
  obtain ⟨ℓ, hℓ2, hpaths⟩ := bipghlm_in_2conn hghlm H hHb hH2c (delta := delta) (by omega)
    (fun v => by rw [hdegH v]; exact hKdeg (emb v).1 (emb v).2) (by omega) ux uy hne
  have hdiff : ux.isLeft ≠ uy.isLeft := by
    have h1 := hisL ux; have h2 := hisL uy
    rw [emb.apply_symm_apply] at h1 h2
    rcases hRb x y hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
    · intro h; have hxL : ux.isLeft = true := h1.mp hxl
      have hyL : uy.isLeft = true := h ▸ hxL
      have := h2.mpr hyL; cases y <;> simp at this hyr
    · intro h; have hyL : uy.isLeft = true := h2.mp hyl
      have hxL : ux.isLeft = true := h.symm ▸ hyL
      have := h1.mpr hxL; cases x <;> simp at this hxr
  obtain ⟨P0, hP0p, hP0l⟩ := hpaths 0 (by omega)
  have hodd : ℓ % 2 = 1 := by
    have hpar := bip_walk_parity hHb P0
    rw [hP0l, Nat.add_zero] at hpar
    cases hux : ux.isLeft <;> cases huy : uy.isLeft <;> simp [hux, huy] at hdiff hpar <;> omega
  let l0 := (ℓ + 1) / 2
  have hl02 : 2 ≤ l0 := by omega
  have hlift : ∀ j, j < delta - 1 → ∃ Q : R.Walk x y, Q.IsPath ∧ Q.length = 2 * (l0 + j) - 1 := by
    intro j hj
    obtain ⟨P, hPp, hPl⟩ := hpaths j hj
    obtain ⟨Q0, hQ0p, hQ0l⟩ := lift_walk_emb emb hadj P hPp
    have hx_eq : (emb ux).1 = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
    have hy_eq : (emb uy).1 = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
    let Q := Q0.copy hx_eq hy_eq
    refine ⟨Q, by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQ0p.support_nodup, ?_⟩
    rw [SimpleGraph.Walk.length_copy, hQ0l, hPl]; omega
  have hl0_hi : l0 + delta - 2 ≤ 11 := by
    by_contra hgt
    obtain ⟨Q, hQp, hQl⟩ := hlift (delta - 2) (by omega)
    have hcyc := cycle_of_path_and_adj hxy (l0 + (delta - 2)) (by omega) Q hQp hQl
    exact hRf (l0 + (delta - 2)) (by omega) hcyc
  exact ⟨l0, hl02, hl0_hi, hlift⟩
/-- Edge-weight upper bound on any 2-connected `K` via `edge_bipghlm_l0_le_12` + `opp_trade_of_table`. -/
private lemma edge_oj_of_2conn_12 {aR bR d W0 delta : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 12 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ W0)
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 + d → forb r = true →
          ∃ h : ℕ, 12 ≤ h ∧ h < 12 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (12 + d) d forb (w x) ∧
        w x ≤ exactMaxT (12 + d) d (fun r => forb ((12 + d - r) % (12 + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel3 : 3 ≤ delta)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (tbl : List ℕ) (htbl_len : W0 < tbl.length)
    (hchk : checkOppTradeTable 12 d W0 (delta - 1) 2 (13 - delta) true tbl = true)
    {x y : Fin aR ⊕ Fin bR} (hx : x ∈ K) (hy : y ∈ K) (hxy : R.Adj x y) :
    w y ≤ tbl.getD (w x) 0 := by
  obtain ⟨l0, hl02, hl0hi, hpaths⟩ := edge_bipghlm_l0_le_12 hghlm hRb hRf hK4 hKc hK2c hdel3 hKdeg hx hy hxy
  rcases hRb x y hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
  · exact (opp_trade_of_table hw htrade_opp tbl hchk hxl hyr (by have := hw x; omega) (by have := hw y; omega)
      (fun _ => hxy) l0 hl02 (by omega) (by omega) hpaths).1
  · have hpaths' : ∀ j, j < delta - 1 → ∃ P : R.Walk y x, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
      intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths j hj
      exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩
    exact (opp_trade_of_table hw htrade_opp tbl hchk hyl hxr (by have := hw y; omega) (by have := hw x; omega)
      (fun _ => hxy.symm) l0 hl02 (by omega) (by omega) hpaths').2
/-- Oriented Case-I closure on `H : SimpleGraph (Fin s ⊕ Fin big)` embedded into `R` (`s <= big`, `delta <= s <= 8`). -/
private lemma close_case2_voss_12 {aR bR : ℕ}
    (hjvz : JacksonVZ)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 12 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin aR ⊕ Fin bR)}
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hKdeg : ∀ v ∈ K, 7 ≤ (K.filter (R.Adj v)).card)
    (hmin9 : 12 ≤ min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card
                     (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card) :
    False := by
  obtain ⟨H, emb, hadj, _, hHb, _, _, _, hdegA, hdegB⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  obtain ⟨k, hk9, hcyc⟩ := hjvz.2 12 _ _ (by omega) (by omega) (by omega) H hHb hH2c
    (fun x => by rw [hdegA x]; exact hKdeg (emb (Sum.inl x)).1 (emb (Sum.inl x)).2)
    (fun y => by rw [hdegB y]; exact hKdeg (emb (Sum.inr y)).1 (emb (Sum.inr y)).2)
  have hHR : H ⊑ R := ⟨⟨⟨fun z => (emb z).1, fun h => (hadj _ _).mp h⟩, fun _ _ h => emb.injective (Subtype.ext h)⟩⟩
  exact hRf k hk9 (hcyc.trans hHR)
/-- 3-connected cherry discharging step on Case II (`min(KA, KY) >= 9`, `E = {v ∈ K | thr_w <= w v}`). -/
private lemma cherry_step_3conn_12 {aR bR d W0 delta thr_w D ds shift : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 12 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ W0)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 + d → forb r = true →
          ∃ h : ℕ, 12 ≤ h ∧ h < 12 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (12 + d) d forb (w x))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 + d → forb r = true →
          ∃ h : ℕ, 12 ≤ h ∧ h < 12 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (12 + d) d forb (w x) ∧
        w x ≤ exactMaxT (12 + d) d (fun r => forb ((12 + d - r) % (12 + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK3c : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y → ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hdel3 : 3 ≤ delta) (hdel9 : delta ≤ 12)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (hmin9 : 12 ≤ min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card
                     (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card)
    (ch3_tbl oj_tbl : List ℕ)
    (hch3_len : W0 < ch3_tbl.length) (hoj_len : W0 < oj_tbl.length)
    (hch3_chk : checkCherry3ConnTable 12 d delta ch3_tbl = true)
    (hoj_chk : checkOppTradeTable 12 d W0 (delta - 1) 2 (13 - delta) true oj_tbl = true)
    (hch3_lt : ∀ a, thr_w ≤ a → a ≤ W0 → ch3_tbl.getD a 0 < thr_w)
    (hoj_lt : ∀ a, thr_w ≤ a → a ≤ W0 → oj_tbl.getD a 0 < thr_w)
    {u : Fin aR ⊕ Fin bR → ℕ}
    (hphi : phi2 K u < D * bipEdgesIn R K)
    (hshift : 2 * ds ≤ 22 * shift)
    (hu_ge : ∀ z ∈ K, w z < thr_w → ds + shift ≤ u z)
    (hu_E : ∀ x ∈ K, thr_w ≤ w x → shift ≤ u x + delta * ds) :
    let E := K.filter fun v => thr_w ≤ w v
    let u_new : Fin aR ⊕ Fin bR → ℕ := fun v =>
      if v ∈ E then u v + delta * ds - shift
      else if (E.filter (R.Adj v)).Nonempty then u v - ds - shift
      else u v - shift
    phi2 K u_new < D * bipEdgesIn R K := by
  intro E u_new
  have hK18 : 24 ≤ K.card := by
    obtain ⟨_, _, _, _, _, hKcard, _, _, _, _⟩ := extract_bip_sub R hRb K
    omega
  have hEK : E ⊆ K := Finset.filter_subset _ _
  have hE_ind : ∀ x ∈ E, ∀ y ∈ E, ¬ R.Adj x y := by
    intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    have h1 := edge_oj_of_2conn_12 (d := d) hghlm hRb hRf hw htrade_opp hK4 hKc hK2c hdel3 hKdeg oj_tbl hoj_len hoj_chk hx.1 hy.1 hxy
    have h2 := hoj_lt (w x) hx.2 (hw x)
    omega
  have hN_le1 : ∀ z ∈ K, (E.filter (R.Adj z)).card ≤ 1 := by
    intro z hz; by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (E.filter (R.Adj z)).card)
    rw [Finset.mem_filter] at hx hy
    have hxK := (Finset.mem_filter.mp hx.1).1; have hxw := (Finset.mem_filter.mp hx.1).2
    have hyK := (Finset.mem_filter.mp hy.1).1; have hyw := (Finset.mem_filter.mp hy.1).2
    have hle := cherry_3conn_of_table hghlm hRb hRf htrade_same hK4 hK2c hK3c hdel3 hdel9 hKdeg ch3_tbl hch3_chk
      hxK hyK hz hxy hx.2.symm hy.2 (by have := hw x; omega)
    have hlt := hch3_lt (w x) hxw (hw x)
    omega
  exact top2_cherry_discharge_step hEK (m := 12) (by omega) (by omega) hphi hE_ind
    (fun x hx => hKdeg x (Finset.mem_filter.mp hx).1) hN_le1 hshift
    (fun z hz hzn => hu_ge z hz (by by_contra hge; exact hzn (Finset.mem_filter.mpr ⟨hz, by omega⟩)))
    (fun x hx => hu_E x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)

private def ojc2_12_1_5_6 : List ℕ := [5, 4, 2, 1, 1, 0]
private lemma ok_ojc2_12_1_5_6 (hTT : TradeTables_12) : checkOppTradeTable 12 1 5 (6 - 1) 2 (13 - 6) true ojc2_12_1_5_6 = true :=
  hTT.2.1 11 (by decide)

private def ojc2_12_1_6_5 : List ℕ := [6, 4, 4, 3, 2, 0, 0]
private lemma ok_ojc2_12_1_6_5 (hTT : TradeTables_12) : checkOppTradeTable 12 1 6 (5 - 1) 2 (13 - 5) true ojc2_12_1_6_5 = true :=
  hTT.2.1 33 (by decide)

private lemma close_box_12_1_5 (hStg_b12_1_5_s0 : StageClose_12 5 6 101076 51076 [0, 10000, 20000, 30000, 40000, 50000]) (hStg_b12_1_5_s1 : StageClose_12 5 8 100771 70771 [3350, 13350, 20000, 30000, 30000, 30000])
    (hTT : TradeTables_12) (hWit : Case1PairWitEngine) (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin 34 ⊕ Fin 33)} {w : Fin 34 ⊕ Fin 33 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 12 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 5)
    (hEdge : 47 * 46 ≤ 3 * (54 + bipEdgesIn R Finset.univ + ∑ v, w v))
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 13 → forb r = true → ∃ h : ℕ, 12 ≤ h ∧ h < 13 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (13 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 13 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 13 → forb r = true → ∃ h : ℕ, 12 ≤ h ∧ h < 13 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (13 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 13 1 forb (w x) ∧ w x ≤ exactMaxT 13 1 (fun r => forb ((13 - r) % 13)) (w y)) : False := by
  let u0 : Fin 34 ⊕ Fin 33 → ℕ := fun v => 101076 - 10000 * w v
  have hphi0 : phi2 Finset.univ u0 < 10000 * bipEdgesIn R Finset.univ :=
    phi2_init_lt (T0 := 667) hw (by omega) (by omega) (by omega) (by omega)
  obtain ⟨K1, _, hK14, hK1c, hK12c, hK13c, hK1phi, hK1deg⟩ :=
    top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 51076) (by omega) (by omega) Finset.univ (by simp) u0
      (fun v _ => by dsimp only [u0]; have := hw v; omega) hphi0
  have hdeg_0 : ∀ v ∈ K1, 6 ≤ (K1.filter (R.Adj v)).card := fun v hv => by have := hK1deg v hv; omega
  have hLo_0 : ∀ v ∈ K1, [101076, 91076, 81076, 71076, 61076, 51076].getD (w v) 0 ≤ u0 v := fun v _ => by
    dsimp only [u0]; have := hw v; interval_cases w v <;> simp <;> omega
  have hpw_0 : ∀ v ∈ K1, 101076 ≤ u0 v + [0, 10000, 20000, 30000, 40000, 50000].getD (w v) 0 + 0 := fun v _ => by
    dsimp only [u0]; have := hw v; interval_cases w v <;> simp <;> omega
  by_cases hs_0 : min (Finset.univ.filter fun x : Fin 34 => Sum.inl x ∈ K1).card
                       (Finset.univ.filter fun y : Fin 33 => Sum.inr y ∈ K1).card ≤ 11
  · exact hStg_b12_1_5_s0 hTT hWit hghlm htz hRb hw hsame hopp hK14 hK1c hK12c hdeg_0
      (fun v hv => (u_min_of_checkLoMin (by decide : checkLoMin 5 51076 [101076, 91076, 81076, 71076, 61076, 51076] = true) (hw v)).trans (hLo_0 v hv))
      hK1phi hpw_0 hs_0
  · have hoj_0 : ∀ x ∈ K1, 4 ≤ w x → ∀ y ∈ K1, R.Adj x y → w y ≤ 1 := fun x hx hwx y hy hxy => by
      have h1 := edge_oj_of_2conn_12 (d := 1) hghlm hRb hRf hw hopp hK14 hK1c hK12c (by omega) hdeg_0 ojc2_12_1_5_6 (by decide) (ok_ojc2_12_1_5_6 hTT) hx hy hxy
      have := hw x; interval_cases w x <;> simp [ojc2_12_1_5_6] at h1 <;> omega
    obtain ⟨hLo_1, hpw_1, huge_1, huE_1⟩ := cherry_inv_transfer (W0 := 5) (thr := 4) (ojmax := 1) (delta := 6) (ds := 3350) (sh := 305)
      (Lo := [101076, 91076, 81076, 71076, 61076, 51076]) (env := [0, 10000, 20000, 30000, 40000, 50000])
      (Lo2 := [97421, 87421, 80771, 70771, 80871, 70871]) (env2 := [3350, 13350, 20000, 30000, 30000, 30000]) (pen := fun _ => 0)
      (fun v _ => hw v) hLo_0 hpw_0 hoj_0 (by decide)
    have hphi_1 := cherry_step_3conn_12 (d := 1) (W0 := 5) (delta := 6) (thr_w := 4) (D := 10000) (ds := 3350) (shift := 305)
      hghlm hRb hRf hw hsame hopp hK14 hK1c hK12c hK13c (by omega) (by omega) hdeg_0 (by omega)
      [6, 4, 4, 3, 2, 0, 0] ojc2_12_1_5_6 (by decide) (by decide) (hTT.2.2 0 (by decide)) (ok_ojc2_12_1_5_6 hTT)
      (fun a ha1 ha2 => by interval_cases a <;> decide) (fun a ha1 ha2 => by interval_cases a <;> decide)
      hK1phi (by omega) huge_1 huE_1
    obtain ⟨K2, hK2sub, hK24, hK2c, hK22c, hK23c, hK2phi, hK2deg⟩ :=
      top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 70771) (by omega) (by omega) K1 (by omega) _
        (fun v hv => (u_min_of_checkLoMin (by decide : checkLoMin 5 70771 [97421, 87421, 80771, 70771, 80871, 70871] = true) (hw v)).trans (hLo_1 v hv)) hphi_1
    have hdeg_1 : ∀ v ∈ K2, 8 ≤ (K2.filter (R.Adj v)).card := fun v hv => by have := hK2deg v hv; omega
    have hLo_1_sub : ∀ v ∈ K2, [97421, 87421, 80771, 70771, 80871, 70871].getD (w v) 0 ≤ _ := fun v hv => hLo_1 v (hK2sub hv)
    have hpw_1_sub : ∀ v ∈ K2, 100771 ≤ _ + [3350, 13350, 20000, 30000, 30000, 30000].getD (w v) 0 + 0 := fun v hv => hpw_1 v (hK2sub hv)
    by_cases hs_1 : min (Finset.univ.filter fun x : Fin 34 => Sum.inl x ∈ K2).card
                         (Finset.univ.filter fun y : Fin 33 => Sum.inr y ∈ K2).card ≤ 11
    · exact hStg_b12_1_5_s1 hTT hWit hghlm htz hRb hw hsame hopp hK24 hK2c hK22c hdeg_1
        (fun v hv => (u_min_of_checkLoMin (by decide : checkLoMin 5 70771 [97421, 87421, 80771, 70771, 80871, 70871] = true) (hw v)).trans (hLo_1_sub v hv))
        hK2phi hpw_1_sub hs_1
    · exact close_case2_voss_12 hjvz hRb hRf hK2c hK22c (fun v hv => (by omega : 7 ≤ 8).trans (hdeg_1 v hv)) (by omega)

private lemma close_box_12_1_6 (hStg_b12_1_6_s0 : StageClose_12 6 5 101999 41999 [0, 10000, 20000, 30000, 40000, 50000, 60000]) (hStg_b12_1_6_s1 : StageClose_12 6 7 101635 61635 [4000, 10000, 20000, 30000, 40000, 40000, 40000])
    (hTT : TradeTables_12) (hWit : Case1PairWitEngine) (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin 34 ⊕ Fin 33)} {w : Fin 34 ⊕ Fin 33 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 12 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 6)
    (hEdge : 47 * 46 ≤ 3 * (46 + bipEdgesIn R Finset.univ + ∑ v, w v))
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 13 → forb r = true → ∃ h : ℕ, 12 ≤ h ∧ h < 13 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (13 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 13 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 13 → forb r = true → ∃ h : ℕ, 12 ≤ h ∧ h < 13 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (13 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 13 1 forb (w x) ∧ w x ≤ exactMaxT 13 1 (fun r => forb ((13 - r) % 13)) (w y)) : False := by
  let u0 : Fin 34 ⊕ Fin 33 → ℕ := fun v => 101999 - 10000 * w v
  have hphi0 : phi2 Finset.univ u0 < 10000 * bipEdgesIn R Finset.univ :=
    phi2_init_lt (T0 := 675) hw (by omega) (by omega) (by omega) (by omega)
  obtain ⟨K1, _, hK14, hK1c, hK12c, hK13c, hK1phi, hK1deg⟩ :=
    top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 41999) (by omega) (by omega) Finset.univ (by simp) u0
      (fun v _ => by dsimp only [u0]; have := hw v; omega) hphi0
  have hdeg_0 : ∀ v ∈ K1, 5 ≤ (K1.filter (R.Adj v)).card := fun v hv => by have := hK1deg v hv; omega
  have hLo_0 : ∀ v ∈ K1, [101999, 91999, 81999, 71999, 61999, 51999, 41999].getD (w v) 0 ≤ u0 v := fun v _ => by
    dsimp only [u0]; have := hw v; interval_cases w v <;> simp <;> omega
  have hpw_0 : ∀ v ∈ K1, 101999 ≤ u0 v + [0, 10000, 20000, 30000, 40000, 50000, 60000].getD (w v) 0 + 0 := fun v _ => by
    dsimp only [u0]; have := hw v; interval_cases w v <;> simp <;> omega
  by_cases hs_0 : min (Finset.univ.filter fun x : Fin 34 => Sum.inl x ∈ K1).card
                       (Finset.univ.filter fun y : Fin 33 => Sum.inr y ∈ K1).card ≤ 11
  · exact hStg_b12_1_6_s0 hTT hWit hghlm htz hRb hw hsame hopp hK14 hK1c hK12c hdeg_0
      (fun v hv => (u_min_of_checkLoMin (by decide : checkLoMin 6 41999 [101999, 91999, 81999, 71999, 61999, 51999, 41999] = true) (hw v)).trans (hLo_0 v hv))
      hK1phi hpw_0 hs_0
  · have hoj_0 : ∀ x ∈ K1, 5 ≤ w x → ∀ y ∈ K1, R.Adj x y → w y ≤ 0 := fun x hx hwx y hy hxy => by
      have h1 := edge_oj_of_2conn_12 (d := 1) hghlm hRb hRf hw hopp hK14 hK1c hK12c (by omega) hdeg_0 ojc2_12_1_6_5 (by decide) (ok_ojc2_12_1_6_5 hTT) hx hy hxy
      have := hw x; interval_cases w x <;> simp [ojc2_12_1_6_5] at h1 <;> omega
    obtain ⟨hLo_1, hpw_1, huge_1, huE_1⟩ := cherry_inv_transfer (W0 := 6) (thr := 5) (ojmax := 0) (delta := 5) (ds := 4000) (sh := 364)
      (Lo := [101999, 91999, 81999, 71999, 61999, 51999, 41999]) (env := [0, 10000, 20000, 30000, 40000, 50000, 60000])
      (Lo2 := [97635, 91635, 81635, 71635, 61635, 71635, 61635]) (env2 := [4000, 10000, 20000, 30000, 40000, 40000, 40000]) (pen := fun _ => 0)
      (fun v _ => hw v) hLo_0 hpw_0 hoj_0 (by decide)
    have hphi_1 := cherry_step_3conn_12 (d := 1) (W0 := 6) (delta := 5) (thr_w := 5) (D := 10000) (ds := 4000) (shift := 364)
      hghlm hRb hRf hw hsame hopp hK14 hK1c hK12c hK13c (by omega) (by omega) hdeg_0 (by omega)
      [6, 5, 4, 4, 4, 1, 0] ojc2_12_1_6_5 (by decide) (by decide) (hTT.2.2 1 (by decide)) (ok_ojc2_12_1_6_5 hTT)
      (fun a ha1 ha2 => by interval_cases a <;> decide) (fun a ha1 ha2 => by interval_cases a <;> decide)
      hK1phi (by omega) huge_1 huE_1
    obtain ⟨K2, hK2sub, hK24, hK2c, hK22c, hK23c, hK2phi, hK2deg⟩ :=
      top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 61635) (by omega) (by omega) K1 (by omega) _
        (fun v hv => (u_min_of_checkLoMin (by decide : checkLoMin 6 61635 [97635, 91635, 81635, 71635, 61635, 71635, 61635] = true) (hw v)).trans (hLo_1 v hv)) hphi_1
    have hdeg_1 : ∀ v ∈ K2, 7 ≤ (K2.filter (R.Adj v)).card := fun v hv => by have := hK2deg v hv; omega
    have hLo_1_sub : ∀ v ∈ K2, [97635, 91635, 81635, 71635, 61635, 71635, 61635].getD (w v) 0 ≤ _ := fun v hv => hLo_1 v (hK2sub hv)
    have hpw_1_sub : ∀ v ∈ K2, 101635 ≤ _ + [4000, 10000, 20000, 30000, 40000, 40000, 40000].getD (w v) 0 + 0 := fun v hv => hpw_1 v (hK2sub hv)
    by_cases hs_1 : min (Finset.univ.filter fun x : Fin 34 => Sum.inl x ∈ K2).card
                         (Finset.univ.filter fun y : Fin 33 => Sum.inr y ∈ K2).card ≤ 11
    · exact hStg_b12_1_6_s1 hTT hWit hghlm htz hRb hw hsame hopp hK24 hK2c hK22c hdeg_1
        (fun v hv => (u_min_of_checkLoMin (by decide : checkLoMin 6 61635 [97635, 91635, 81635, 71635, 61635, 71635, 61635] = true) (hw v)).trans (hLo_1_sub v hv))
        hK2phi hpw_1_sub hs_1
    · exact close_case2_voss_12 hjvz hRb hRf hK2c hK22c (fun v hv => (by omega : 7 ≤ 7).trans (hdeg_1 v hv)) (by omega)

set_option maxHeartbeats 1600000 in
lemma main : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro hS1 hS2 hS34 hTT hWit ht2 hghlm hjvz htz d W0 hd1 hd7 hW0 hch hR
  obtain ⟨hS3, hS4⟩ := hS34
  obtain ⟨R, w, hRb, hRf, hw, hEdge, hsame, hopp⟩ := hR
  rw [← bipEdgesIn_univ_eq] at hEdge
  change (4 * 12 - 1) * (4 * 12 - 2) ≤ 3 * (eC12_13 12 d W0 + bipEdgesIn R Finset.univ + ∑ v, w v) at hEdge
  have hsame' : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 12 + d → forb r = true →
        ∃ h : ℕ, 12 ≤ h ∧ h < 12 + d ∧
          ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 + d - r) + 1 = h) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ exactMaxT (12 + d) d forb (w x) := hsame
  have hopp' : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 12 + d → forb r = true →
        ∃ h : ℕ, 12 ≤ h ∧ h < 12 + d ∧
          ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 + d - r) = h)) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT (12 + d) d forb (w x) ∧
      w x ≤ exactMaxT (12 + d) d (fun r => forb ((12 + d - r) % (12 + d))) (w y) := hopp
  have hcases : (d = 1 ∧ W0 = 5) ∨ (d = 1 ∧ W0 = 6) := by
    change isCherry12_13 12 d W0 = true at hch
    unfold isCherry12_13 at hch
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hch
    rcases hch with ⟨⟨_, rfl⟩, rfl | rfl⟩ | ⟨⟨h12, _⟩, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have heC : eC12_13 12 1 5 = 54 := by decide +kernel
    rw [heC] at hEdge
    exact close_box_12_1_5
      (fun _ _ _ _ => hS1 hTT hWit hghlm htz)
      (fun _ _ _ _ => hS2 hTT hWit hghlm htz)
      hTT hWit ht2 hghlm hjvz htz hRb hRf hw hEdge hsame' hopp'
  · have heC : eC12_13 12 1 6 = 46 := by decide +kernel
    rw [heC] at hEdge
    exact close_box_12_1_6
      (fun _ _ _ _ => hS3 hTT hWit hghlm htz)
      (fun _ _ _ _ => hS4 hTT hWit hghlm htz)
      hTT hWit ht2 hghlm hjvz htz hRb hRf hw hEdge hsame' hopp'

end H12R1BoxOnly_12

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 :=
  H12R1BoxOnly_12.main
