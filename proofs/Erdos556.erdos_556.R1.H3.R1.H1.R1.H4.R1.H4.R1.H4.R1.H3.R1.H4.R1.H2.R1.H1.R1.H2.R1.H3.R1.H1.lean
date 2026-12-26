import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1

namespace H12R1CherryEng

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

/- ### Case-I Graph-Theoretic Primitives (`peel_degen_bip`, `two_conn_of_deg_gt_half`, `complete_bip_paths`, `zipper_q1`) -/
/-- Exact `(t - 1)`-degenerate bipartite edge bound on `a + b` vertices. -/
private def eDegen (a b t : ℕ) : ℕ :=
  let n := a + b
  let d0 := t - 1
  if n ≤ 2 * d0 then (n / 2) * ((n + 1) / 2) else d0 * (n - d0)
/-- Exact bipartite `t`-core peeling with `(t - 1)`-degenerate edge bound when `S = ∅`. -/
private lemma peel_degen_bip {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (hHb : ∀ u v, H.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ S : Finset (Fin a ⊕ Fin b),
      (∀ v ∈ S, t ≤ (S.filter (H.Adj v)).card) ∧
      (S.Nonempty → bipEdgesIn H Finset.univ ≤ bipEdgesIn H S + (t - 1) * (a + b - S.card)) ∧
      (S = ∅ → bipEdgesIn H Finset.univ ≤ eDegen a b t) := by
  have hrec : ∀ n : ℕ, ∀ U : Finset (Fin a ⊕ Fin b), U.card = n →
      ∃ S : Finset (Fin a ⊕ Fin b), S ⊆ U ∧
        (∀ v ∈ S, t ≤ (S.filter (H.Adj v)).card) ∧
        (S.Nonempty → bipEdgesIn H U ≤ bipEdgesIn H S + (t - 1) * (U.card - S.card)) ∧
        (S = ∅ → bipEdgesIn H U ≤
          let d0 := t - 1
          if U.card ≤ 2 * d0 then (U.card / 2) * ((U.card + 1) / 2) else d0 * (U.card - d0)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hUc
      have hcard_bip : bipEdgesIn H U ≤ (U.card / 2) * ((U.card + 1) / 2) := by
        let UA := Finset.univ.filter fun x : Fin a => Sum.inl x ∈ U
        let UB := Finset.univ.filter fun y : Fin b => Sum.inr y ∈ U
        have hsumU : UA.card + UB.card = U.card := by
          have h1 : (U.filter (fun v => v.isLeft = true)).card = UA.card := by
            symm
            refine Finset.card_bij (fun x _ => Sum.inl x) ?_ ?_ ?_
            · intro x hx; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, rfl⟩
            · intro x1 _ x2 _ heq; exact Sum.inl.inj heq
            · intro v hv; cases v with
              | inl x => exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩
              | inr _ => simp at hv
          have h2 : (U.filter (fun v => !v.isLeft)).card = UB.card := by
            symm
            refine Finset.card_bij (fun y _ => Sum.inr y) ?_ ?_ ?_
            · intro y hy; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, rfl⟩
            · intro y1 _ y2 _ heq; exact Sum.inr.inj heq
            · intro v hv; cases v with
              | inr y => exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).1⟩, rfl⟩
              | inl _ => simp at hv
          have hpart := Finset.card_filter_add_card_filter_not (s := U) (p := fun v => v.isLeft = true)
          have heq2 : U.filter (fun v => ¬ (v.isLeft = true)) = U.filter (fun v => !v.isLeft) := by
            ext v; cases v <;> simp
          rw [heq2] at hpart; omega
        have he_le : bipEdgesIn H U ≤ UA.card * UB.card := by
          unfold bipEdgesIn
          calc (Finset.univ.filter fun p : Fin a × Fin b =>
                Sum.inl p.1 ∈ U ∧ Sum.inr p.2 ∈ U ∧ H.Adj (Sum.inl p.1) (Sum.inr p.2)).card
              ≤ (UA ×ˢ UB).card := Finset.card_le_card (fun p hp => by
                rw [Finset.mem_filter] at hp; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
                exact ⟨⟨Finset.mem_univ _, hp.2.1⟩, ⟨Finset.mem_univ _, hp.2.2.1⟩⟩)
            _ = UA.card * UB.card := Finset.card_product UA UB
        have ham : 4 * (UA.card * UB.card) ≤ U.card * U.card := by
          zify; nlinarith [show (UA.card : ℤ) + UB.card = U.card by exact_mod_cast hsumU, sq_nonneg ((UA.card : ℤ) - UB.card)]
        have hq : U.card = (U.card / 2) + ((U.card + 1) / 2) := by omega
        have hdiff : (U.card + 1) / 2 - U.card / 2 ≤ 1 := by omega
        have hmul_eq : 4 * ((U.card / 2) * ((U.card + 1) / 2)) + ((U.card + 1) / 2 - U.card / 2) * ((U.card + 1) / 2 - U.card / 2) = U.card * U.card := by
          have h1 : (U.card / 2) ≤ (U.card + 1) / 2 := by omega
          zify [h1]; nlinarith
        have : 4 * (UA.card * UB.card) ≤ 4 * ((U.card / 2) * ((U.card + 1) / 2)) + 1 := by nlinarith
        omega
      by_cases hall : ∀ v ∈ U, t ≤ (U.filter (H.Adj v)).card
      · refine ⟨U, Finset.Subset.refl U, hall, fun _ => by simp, fun hU0 => ?_⟩
        subst hU0; unfold bipEdgesIn; simp
      · push_neg at hall
        obtain ⟨v0, hv0, hdeg0⟩ := hall
        let U' := U.erase v0
        have hU'c : U'.card = n - 1 := by rw [Finset.card_erase_of_mem hv0, hUc]
        have hn_pos : 0 < n := by rw [← hUc]; exact Finset.card_pos.mpr ⟨v0, hv0⟩
        have hstep : bipEdgesIn H U ≤ bipEdgesIn H U' + (U.filter (H.Adj v0)).card := by
          unfold bipEdgesIn
          let E1 := Finset.univ.filter fun p : Fin a × Fin b =>
            Sum.inl p.1 ∈ U ∧ Sum.inr p.2 ∈ U ∧ H.Adj (Sum.inl p.1) (Sum.inr p.2)
          let E2 := Finset.univ.filter fun p : Fin a × Fin b =>
            Sum.inl p.1 ∈ U' ∧ Sum.inr p.2 ∈ U' ∧ H.Adj (Sum.inl p.1) (Sum.inr p.2)
          let E0 := E1 \ E2
          have hE2_sub : E2 ⊆ E1 := fun p hp => by
            rw [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, (Finset.erase_subset _ _ hp.2.1), (Finset.erase_subset _ _ hp.2.2.1), hp.2.2.2⟩
          have hE0_le : E0.card ≤ (U.filter (H.Adj v0)).card := by
            cases v0 with
            | inl x0 =>
              refine Finset.card_le_card_of_injOn (fun p => Sum.inr p.2) ?_ ?_
              · intro p hp; simp only [E0, E1, E2, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hp
                have hx0 : p.1 = x0 := by
                  by_contra hne
                  apply hp.2; refine ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h), hp.1.2.1⟩, ?_, hp.1.2.2.2⟩
                  exact Finset.mem_erase.mpr ⟨(by intro h; cases h), hp.1.2.2.1⟩
                rw [hx0] at hp
                exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.2.2.1, hp.1.2.2.2⟩)
              · intro p1 h1 p2 h2 heq
                simp only [E0, E1, E2, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at h1 h2
                have hx1 : p1.1 = x0 := by
                  by_contra hne; apply h1.2
                  exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h), h1.1.2.1⟩,
                    Finset.mem_erase.mpr ⟨(by intro h; cases h), h1.1.2.2.1⟩, h1.1.2.2.2⟩
                have hx2 : p2.1 = x0 := by
                  by_contra hne; apply h2.2
                  exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨fun h => hne (Sum.inl.inj h), h2.1.2.1⟩,
                    Finset.mem_erase.mpr ⟨(by intro h; cases h), h2.1.2.2.1⟩, h2.1.2.2.2⟩
                exact Prod.ext (hx1.trans hx2.symm) (Sum.inr.inj heq)
            | inr y0 =>
              refine Finset.card_le_card_of_injOn (fun p => Sum.inl p.1) ?_ ?_
              · intro p hp; simp only [E0, E1, E2, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hp
                have hy0 : p.2 = y0 := by
                  by_contra hne; apply hp.2
                  exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(by intro h; cases h), hp.1.2.1⟩,
                    Finset.mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), hp.1.2.2.1⟩, hp.1.2.2.2⟩
                rw [hy0] at hp
                exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1.2.1, hp.1.2.2.2.symm⟩)
              · intro p1 h1 p2 h2 heq
                simp only [E0, E1, E2, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at h1 h2
                have hy1 : p1.2 = y0 := by
                  by_contra hne; apply h1.2
                  exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(by intro h; cases h), h1.1.2.1⟩,
                    Finset.mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), h1.1.2.2.1⟩, h1.1.2.2.2⟩
                have hy2 : p2.2 = y0 := by
                  by_contra hne; apply h2.2
                  exact ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(by intro h; cases h), h2.1.2.1⟩,
                    Finset.mem_erase.mpr ⟨fun h => hne (Sum.inr.inj h), h2.1.2.2.1⟩, h2.1.2.2.2⟩
                exact Prod.ext (Sum.inl.inj heq) (hy1.trans hy2.symm)
          have hc := Finset.card_sdiff_add_card_eq_card hE2_sub
          change E1.card ≤ E2.card + (U.filter (H.Adj v0)).card
          change E0.card + E2.card = E1.card at hc; omega
        obtain ⟨S, hSU', hSdeg, hSne, hS0⟩ := ih (n - 1) (by omega) U' hU'c
        refine ⟨S, hSU'.trans (Finset.erase_subset _ _), hSdeg, ?_, ?_⟩
        · intro hne
          have h1 := hSne hne
          have hSU_c : S.card ≤ U'.card := Finset.card_le_card hSU'
          have : (t - 1) * (U.card - S.card) = (t - 1) * (U'.card - S.card) + (t - 1) := by
            have : U.card - S.card = (U'.card - S.card) + 1 := by omega
            rw [this, Nat.mul_add, mul_one]
          omega
        · intro hSe
          have h1 := hS0 hSe
          dsimp only [] at h1 ⊢
          by_cases hle : U.card ≤ 2 * (t - 1)
          · rw [if_pos hle]; exact hcard_bip
          · rw [if_neg hle]
            by_cases hle' : U'.card ≤ 2 * (t - 1)
            · rw [if_pos hle'] at h1
              have hUeq : U'.card = 2 * (t - 1) := by omega
              rw [hUeq] at h1
              have hd1 : (2 * (t - 1)) / 2 = t - 1 := by omega
              have hd2 : (2 * (t - 1) + 1) / 2 = t - 1 := by omega
              rw [hd1, hd2] at h1
              have : (t - 1) * (U.card - (t - 1)) = (t - 1) * (t - 1) + (t - 1) := by
                have : U.card - (t - 1) = (t - 1) + 1 := by omega
                rw [this, Nat.mul_add, mul_one]
              omega
            · rw [if_neg hle'] at h1
              have : (t - 1) * (U.card - (t - 1)) = (t - 1) * (U'.card - (t - 1)) + (t - 1) := by
                have : U.card - (t - 1) = (U'.card - (t - 1)) + 1 := by omega
                rw [this, Nat.mul_add, mul_one]
              omega
  obtain ⟨S, _, hSdeg, hSne, hS0⟩ := hrec (a + b) Finset.univ (by simp)
  refine ⟨S, hSdeg, fun hne => by simpa using hSne hne, fun h0 => by unfold eDegen; simpa using hS0 h0⟩
/-- Automatic 2-connectivity of a bipartite graph when `2 * t ≥ a + 2` (`t ≥ 2`, `t ≤ b`, `min deg ≥ t`). -/
private lemma two_conn_of_deg_gt_half {a b t : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ht2 : 2 ≤ t) (htb : t ≤ b) (h2t : a + 2 ≤ 2 * t)
    (hdegA : ∀ x : Fin a, t ≤ (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin b, t ≤ (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y)).card) :
    H.Connected ∧ ∀ v : Fin a ⊕ Fin b, (H.induce {w | w ≠ v}).Connected := by
  have ha_pos : 0 < a := by
    have := hdegB ⟨0, by omega⟩
    have : (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr ⟨0, by omega⟩)).card ≤ a :=
      (Finset.card_le_univ _).trans (by simp)
    omega
  have hcn_avoid : ∀ (y1 y2 : Fin b) (A0 : Finset (Fin a)), a - 1 ≤ A0.card →
      ∃ x ∈ A0, H.Adj (Sum.inl x) (Sum.inr y1) ∧ H.Adj (Sum.inl x) (Sum.inr y2) := by
    intro y1 y2 A0 hA0
    let N1 := A0.filter fun x => H.Adj (Sum.inl x) (Sum.inr y1)
    let N2 := A0.filter fun x => H.Adj (Sum.inl x) (Sum.inr y2)
    have hN1 : t - 1 ≤ N1.card := by
      have h1 := hdegB y1
      have hsub : (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y1)) ⊆ N1 ∪ (Finset.univ \ A0) := by
        intro x hx; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        by_cases hxA : x ∈ A0
        · exact Or.inl ⟨hxA, (Finset.mem_filter.mp hx).2⟩
        · exact Or.inr ⟨Finset.mem_univ _, hxA⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hca : (Finset.univ \ A0).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A0), Finset.card_univ, Fintype.card_fin]; omega
      omega
    have hN2 : t - 1 ≤ N2.card := by
      have h1 := hdegB y2
      have hsub : (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y2)) ⊆ N2 ∪ (Finset.univ \ A0) := by
        intro x hx; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
        by_cases hxA : x ∈ A0
        · exact Or.inl ⟨hxA, (Finset.mem_filter.mp hx).2⟩
        · exact Or.inr ⟨Finset.mem_univ _, hxA⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hca : (Finset.univ \ A0).card ≤ 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A0), Finset.card_univ, Fintype.card_fin]; omega
      omega
    have hinter : 0 < (N1 ∩ N2).card := by
      have hu := Finset.card_union_add_card_inter N1 N2
      have hsub : N1 ∪ N2 ⊆ A0 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hleA0 : (N1 ∪ N2).card ≤ A0.card := Finset.card_le_card hsub
      by_cases hA0a : A0.card = a
      · have hA0u : A0 = Finset.univ := Finset.eq_univ_of_card A0 (by simp [hA0a])
        have hN1' : t ≤ N1.card := by simpa [N1, hA0u] using hdegB y1
        have hN2' : t ≤ N2.card := by simpa [N2, hA0u] using hdegB y2
        omega
      · have : A0.card ≤ a - 1 := by
          have : A0.card ≤ a := (Finset.card_le_univ A0).trans (by simp); omega
        omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hinter
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx
    exact ⟨x, hx.1.1, hx.1.2, hx.2.2⟩
  constructor
  · haveI : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl ⟨0, ha_pos⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreachB : ∀ y1 y2 : Fin b, H.Reachable (Sum.inr y1) (Sum.inr y2) := fun y1 y2 => by
      obtain ⟨x, _, h1, h2⟩ := hcn_avoid y1 y2 Finset.univ (by simp)
      exact ⟨SimpleGraph.Walk.cons h1.symm (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)⟩
    have htoB : ∀ w : Fin a ⊕ Fin b, ∃ y : Fin b, H.Reachable w (Sum.inr y) := fun w => by
      cases w with
      | inr y => exact ⟨y, SimpleGraph.Reachable.refl _⟩
      | inl x =>
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by have := hdegA x; omega : 0 < (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).card)
        exact ⟨y, ⟨SimpleGraph.Walk.cons (Finset.mem_filter.mp hy).2 SimpleGraph.Walk.nil⟩⟩
    obtain ⟨y1, hy1⟩ := htoB u; obtain ⟨y2, hy2⟩ := htoB v
    exact hy1.trans ((hreachB y1 y2).trans hy2.symm)
  · intro v
    haveI : Nonempty ({w : Fin a ⊕ Fin b | w ≠ v} : Set (Fin a ⊕ Fin b)) := by
      cases v with
      | inl _ => exact ⟨⟨Sum.inr ⟨0, by omega⟩, by simp⟩⟩
      | inr _ => exact ⟨⟨Sum.inl ⟨0, ha_pos⟩, by simp⟩⟩
    refine ⟨fun ⟨u1, hu1⟩ ⟨u2, hu2⟩ => ?_⟩
    let A0 : Finset (Fin a) := Finset.univ.filter fun x => Sum.inl x ≠ v
    have hA0 : a - 1 ≤ A0.card := by
      cases v with
      | inr _ => simp [A0]
      | inl x0 =>
        have : A0 = Finset.univ.erase x0 := by ext x; simp [A0]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hreachB : ∀ (y1 y2 : Fin b) (hy1 : Sum.inr y1 ≠ v) (hy2 : Sum.inr y2 ≠ v),
        (H.induce {w | w ≠ v}).Reachable ⟨Sum.inr y1, hy1⟩ ⟨Sum.inr y2, hy2⟩ := fun y1 y2 hy1 hy2 => by
      obtain ⟨x, hxA, h1, h2⟩ := hcn_avoid y1 y2 A0 hA0
      have hxne : Sum.inl x ≠ v := (Finset.mem_filter.mp hxA).2
      exact ⟨SimpleGraph.Walk.cons (G := H.induce {w | w ≠ v}) (u := ⟨Sum.inr y1, hy1⟩) (v := ⟨Sum.inl x, hxne⟩) h1.symm
        (SimpleGraph.Walk.cons (G := H.induce {w | w ≠ v}) (u := ⟨Sum.inl x, hxne⟩) (v := ⟨Sum.inr y2, hy2⟩) h2 SimpleGraph.Walk.nil)⟩
    have htoB : ∀ (w : Fin a ⊕ Fin b) (hw : w ≠ v),
        ∃ (y : Fin b) (hy : Sum.inr y ≠ v), (H.induce {q | q ≠ v}).Reachable ⟨w, hw⟩ ⟨Sum.inr y, hy⟩ := by
      intro w hw; cases w with
      | inr y => exact ⟨y, hw, SimpleGraph.Reachable.refl _⟩
      | inl x =>
        let Ny := (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).filter fun y => Sum.inr y ≠ v
        have hNy : 0 < Ny.card := by
          have h1 := hdegA x
          cases v with
          | inl _ =>
            have : Ny = Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y) := by ext y; simp [Ny]
            rw [this]; omega
          | inr y0 =>
            have : Ny = (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).erase y0 := by
              ext y; simp [Ny, and_comm]
            rw [this]
            by_cases hm : y0 ∈ Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)
            · rw [Finset.card_erase_of_mem hm]; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hNy
        rw [Finset.mem_filter, Finset.mem_filter] at hy
        exact ⟨y, hy.2, ⟨SimpleGraph.Walk.cons (G := H.induce {q | q ≠ v}) (u := ⟨Sum.inl x, hw⟩) (v := ⟨Sum.inr y, hy.2⟩) hy.1.2 SimpleGraph.Walk.nil⟩⟩
    obtain ⟨y1, hy1, hr1⟩ := htoB u1 hu1
    obtain ⟨y2, hy2, hr2⟩ := htoB u2 hu2
    exact hr1.trans ((hreachB y1 y2 hy1 hy2).trans hr2.symm)
/-- Alternating even path builder from explicit vertex lists `xs : List (Fin a)` and `zs : List (Fin b)`. -/
private lemma even_path_of_lists {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (y1 y2 : Fin b) (xs : List (Fin a)) (zs : List (Fin b))
    (hxs_ne : xs ≠ []) (hxs_nd : xs.Nodup) (hzs_nd : zs.Nodup)
    (hlen : zs.length + 1 = xs.length)
    (hy12 : y1 ≠ y2) (hy1z : y1 ∉ zs) (hy2z : y2 ∉ zs)
    (hfirst : H.Adj (Sum.inr y1) (Sum.inl (xs.head hxs_ne)))
    (hlast : H.Adj (Sum.inl (xs.getLast hxs_ne)) (Sum.inr y2))
    (hstep : ∀ i : ℕ, (hi : i < zs.length) →
      H.Adj (Sum.inl (xs[i]'(by omega))) (Sum.inr zs[i]) ∧
      H.Adj (Sum.inr zs[i]) (Sum.inl (xs[i + 1]'(by omega)))) :
    ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * xs.length := by
  have hgen : ∀ (ys : List (Fin a)) (ws : List (Fin b)) (u : Fin b),
      (hys : ys ≠ []) → ys.Nodup → ws.Nodup → (hlen' : ws.length + 1 = ys.length) →
      u ≠ y2 → u ∉ ws → y2 ∉ ws →
      H.Adj (Sum.inr u) (Sum.inl (ys.head hys)) →
      H.Adj (Sum.inl (ys.getLast hys)) (Sum.inr y2) →
      (∀ i : ℕ, (hi : i < ws.length) →
        H.Adj (Sum.inl (ys[i]'(by omega))) (Sum.inr ws[i]) ∧
        H.Adj (Sum.inr ws[i]) (Sum.inl (ys[i + 1]'(by omega)))) →
      ∃ P : H.Walk (Sum.inr u) (Sum.inr y2), P.IsPath ∧ P.length = 2 * ys.length ∧
        (∀ x, Sum.inl x ∈ P.support → x ∈ ys) ∧
        (∀ y, Sum.inr y ∈ P.support → y = u ∨ y = y2 ∨ y ∈ ws) := by
    intro ys
    induction ys with
    | nil => intro _ _ h; exact False.elim (h rfl)
    | cons x rest ih =>
      intro ws u _ hys_nd hws_nd hlen' hu2 huw hy2w hf hl hst
      cases rest with
      | nil =>
        have hws0 : ws = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil, List.length_cons] at hlen'; omega)
        subst hws0
        simp only [List.head_cons, List.getLast_singleton] at hf hl
        refine ⟨SimpleGraph.Walk.cons hf (SimpleGraph.Walk.cons hl SimpleGraph.Walk.nil), ?_, rfl, ?_, ?_⟩
        · simp [SimpleGraph.Walk.isPath_def, hu2]
        · intro x' hx'; simp at hx'; simp [hx']
        · intro y' hy'; simp at hy'; rcases hy' with rfl | rfl <;> tauto
      | cons x2 rest2 =>
        cases ws with
        | nil => simp at hlen'
        | cons z ws2 =>
          simp only [List.head_cons] at hf
          have h0 := hst 0 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
          rw [List.nodup_cons] at hys_nd hws_nd
          simp only [List.mem_cons, not_or] at huw hy2w
          have hz_ne_y2 : z ≠ y2 := Ne.symm hy2w.1
          obtain ⟨P2, hP2p, hP2l, hP2A, hP2B⟩ := ih ws2 z (by simp) hys_nd.2 hws_nd.2
            (by simp only [List.length_cons] at hlen' ⊢; omega) hz_ne_y2 hws_nd.1 hy2w.2 h0.2
            (by simpa [List.getLast_cons] using hl)
            (fun i hi => by
              have hi' := hst (i + 1) (by simp; omega)
              simpa [List.getElem_cons_succ] using hi')
          let P1 : H.Walk (Sum.inl x) (Sum.inr y2) := SimpleGraph.Walk.cons h0.1 P2
          have hP1p : P1.IsPath := by
            dsimp only [P1]; rw [SimpleGraph.Walk.cons_isPath_iff]
            exact ⟨hP2p, fun hxmem => hys_nd.1 (hP2A x hxmem)⟩
          let P : H.Walk (Sum.inr u) (Sum.inr y2) := SimpleGraph.Walk.cons hf P1
          have hPp : P.IsPath := by
            dsimp only [P]; rw [SimpleGraph.Walk.cons_isPath_iff]
            refine ⟨hP1p, fun humem => ?_⟩
            simp only [P1, SimpleGraph.Walk.support_cons, List.mem_cons] at humem
            rcases humem with hbad | humem2
            · cases hbad
            · rcases hP2B u humem2 with h1 | h2 | h3
              · exact huw.1 h1
              · exact hu2 h2
              · exact huw.2 h3
          refine ⟨P, hPp, by simp only [P, P1, SimpleGraph.Walk.length_cons, hP2l, List.length_cons]; omega, ?_, ?_⟩
          · intro x' hx'; simp only [P, P1, SimpleGraph.Walk.support_cons, List.mem_cons] at hx'
            rcases hx' with h | h | h
            · cases h
            · rw [Sum.inl.inj h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (hP2A x' h)
          · intro y' hy'; simp only [P, P1, SimpleGraph.Walk.support_cons, List.mem_cons] at hy'
            rcases hy' with h | h | h
            · exact Or.inl (Sum.inr.inj h)
            · cases h
            · rcases hP2B y' h with rfl | rfl | hm
              · exact Or.inr (Or.inr List.mem_cons_self)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (List.mem_cons_of_mem z hm))
  obtain ⟨P, hPp, hPl, _, _⟩ := hgen xs zs y1 hxs_ne hxs_nd hzs_nd hlen hy12 hy1z hy2z hfirst hlast hstep
  exact ⟨P, hPp, hPl⟩
/-- Complete bipartite subgraph `SA × SB` yields all even paths `2*1 .. 2*min(|SA|, |SB|-1)` on `SB`. -/
private lemma complete_bip_paths_right {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (Sum.inl x) (Sum.inr y))
    {y1 y2 : Fin b} (hy1 : y1 ∈ SB) (hy2 : y2 ∈ SB) (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card) (hkB : k ≤ SB.card - 1) :
    ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k := by
  let xs := SA.toList.take k
  let zs := ((SB.erase y1).erase y2).toList.take (k - 1)
  have hxs_len : xs.length = k := by simp [xs, hkA]
  have hSB_er : k - 1 ≤ ((SB.erase y1).erase y2).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12.symm, hy2⟩), Finset.card_erase_of_mem hy1]; omega
  have hzs_len : zs.length = k - 1 := by simp [zs, hSB_er]
  have hxs_ne : xs ≠ [] := fun h => by rw [h] at hxs_len; simp at hxs_len; omega
  have hxs_mem : ∀ x ∈ xs, x ∈ SA := fun x hx => Finset.mem_toList.mp (List.mem_of_mem_take hx)
  have hzs_mem : ∀ z ∈ zs, z ∈ SB ∧ z ≠ y1 ∧ z ≠ y2 := fun z hz => by
    have h1 := Finset.mem_toList.mp (List.mem_of_mem_take hz)
    rw [Finset.mem_erase, Finset.mem_erase] at h1
    exact ⟨h1.2.2, h1.2.1, h1.1⟩
  obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne
    (SA.nodup_toList.sublist (List.take_sublist _ _))
    (((SB.erase y1).erase y2).nodup_toList.sublist (List.take_sublist _ _))
    (by omega) hy12
    (fun h => (hzs_mem y1 h).2.1 rfl)
    (fun h => (hzs_mem y2 h).2.2 rfl)
    (hcomp _ (hxs_mem _ (List.head_mem hxs_ne)) y1 hy1).symm
    (hcomp _ (hxs_mem _ (List.getLast_mem hxs_ne)) y2 hy2)
    (fun i hi =>
      ⟨hcomp _ (hxs_mem _ (List.getElem_mem _)) _ (hzs_mem _ (List.getElem_mem _)).1,
       (hcomp _ (hxs_mem _ (List.getElem_mem _)) _ (hzs_mem _ (List.getElem_mem _)).1).symm⟩)
  exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
/-- Complete bipartite subgraph `SA × SB` yields all even paths `2*1 .. 2*min(|SA|-1, |SB|)` on `SA`. -/
private lemma complete_bip_paths_left {a b : ℕ}
    {H : SimpleGraph (Fin a ⊕ Fin b)}
    (SA : Finset (Fin a)) (SB : Finset (Fin b))
    (hcomp : ∀ x ∈ SA, ∀ y ∈ SB, H.Adj (Sum.inl x) (Sum.inr y))
    {x1 x2 : Fin a} (hx1 : x1 ∈ SA) (hx2 : x2 ∈ SA) (hx12 : x1 ≠ x2)
    {k : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ SA.card - 1) (hkB : k ≤ SB.card) :
    ∃ P : H.Walk (Sum.inl x1) (Sum.inl x2), P.IsPath ∧ P.length = 2 * k := by
  let H' : SimpleGraph (Fin b ⊕ Fin a) := H.comap Sum.swap
  obtain ⟨P, hPp, hPl⟩ := complete_bip_paths_right (H := H') SB SA (fun y hy x hx => (hcomp x hx y hy).symm)
    hx1 hx2 hx12 hk1 hkB hkA
  let hom : H' →g H := { toFun := Sum.swap, map_rel' := fun h => h }
  exact ⟨P.map hom, hPp.map (fun u v h => by change Sum.swap u = Sum.swap v at h; cases u <;> cases v <;> simp at h ⊢ <;> exact h),
    (SimpleGraph.Walk.length_map hom P).trans hPl⟩
/-- Theorem `zipper_q1`: Any bipartite `H : Fin a ⊕ Fin b` with `6 ≤ a`, `2 * a - 1 ≤ b`,
and `min deg(H) ≥ a - 1` has paths of EVERY even length `2 * k` (`1 ≤ k ≤ a - 1`) between ANY `y1 ≠ y2 : Fin b`! -/
private lemma zipper_q1 {a b : ℕ}
    (H : SimpleGraph (Fin a ⊕ Fin b))
    (ha6 : 6 ≤ a) (hb : 2 * a - 1 ≤ b)
    (hdegA : ∀ x : Fin a, a - 1 ≤ (Finset.univ.filter fun y : Fin b => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (hdegB : ∀ y : Fin b, a - 1 ≤ (Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y)).card)
    {y1 y2 : Fin b} (hy12 : y1 ≠ y2)
    {k : ℕ} (hk1 : 1 ≤ k) (hka : k ≤ a - 1) :
    ∃ P : H.Walk (Sum.inr y1) (Sum.inr y2), P.IsPath ∧ P.length = 2 * k := by
  let Y' : Finset (Fin b) := (Finset.univ.erase y1).erase y2
  have hY'c : Y'.card = b - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hmiss_le1 : ∀ y : Fin b, (Finset.univ.filter fun x : Fin a => ¬ H.Adj (Sum.inl x) (Sum.inr y)).card ≤ 1 := by
    intro y
    have h1 := hdegB y
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin a)))
      (p := fun x => H.Adj (Sum.inl x) (Sum.inr y))
    simp only [Finset.card_univ, Fintype.card_fin] at h2; omega
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    let N1 := Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y1)
    let N2 := Finset.univ.filter fun x : Fin a => H.Adj (Sum.inl x) (Sum.inr y2)
    have hinter : 0 < (N1 ∩ N2).card := by
      have hu := Finset.card_union_add_card_inter N1 N2
      have hle : (N1 ∪ N2).card ≤ a := (Finset.card_le_univ _).trans (by simp)
      have h1 := hdegB y1; have h2 := hdegB y2; dsimp only [N1, N2] at hu hle ⊢; omega
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hinter
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hx0
    exact ⟨SimpleGraph.Walk.cons hx0.1.2.symm (SimpleGraph.Walk.cons hx0.2.2 SimpleGraph.Walk.nil),
      by simp [SimpleGraph.Walk.isPath_def, hy12], rfl⟩
  have hk2 : 2 ≤ k := by omega
  let B : Fin a → Finset (Fin b) := fun x => Y'.filter fun z => ¬ H.Adj (Sum.inl x) (Sum.inr z)
  let bad : Fin a → ℕ := fun x => (B x).card
  have hB_disj : ∀ x1 x2 : Fin a, x1 ≠ x2 → Disjoint (B x1) (B x2) := by
    intro x1 x2 hne
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [Finset.mem_filter] at hz1 hz2
    have hsub : ({x1, x2} : Finset (Fin a)) ⊆ Finset.univ.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr z) := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz1.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2.2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    have := hmiss_le1 z; omega
  have hsum_bad : (∑ x : Fin a, bad x) ≤ b - 2 := by
    have h1 : (Finset.univ.biUnion B).card = ∑ x : Fin a, bad x :=
      Finset.card_biUnion fun x1 _ x2 _ hne => hB_disj x1 x2 hne
    have h2 : Finset.univ.biUnion B ⊆ Y' := Finset.biUnion_subset.mpr fun x _ => Finset.filter_subset _ _
    have h3 := Finset.card_le_card h2
    omega
  have hbad_cap : ∀ x : Fin a, bad x ≤ (b - 2) - (a - 3) := by
    intro x
    have h1 := hdegA x
    let Good := Y'.filter fun z => H.Adj (Sum.inl x) (Sum.inr z)
    have hG_ge : a - 3 ≤ Good.card := by
      have hsub : (Finset.univ.filter fun z : Fin b => H.Adj (Sum.inl x) (Sum.inr z)) ⊆ Good ∪ {y1, y2} := by
        intro z hz; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        by_cases h1z : z = y1
        · exact Or.inr (Or.inl h1z)
        · by_cases h2z : z = y2
          · exact Or.inr (Or.inr h2z)
          · exact Or.inl ⟨Finset.mem_erase.mpr ⟨h2z, Finset.mem_erase.mpr ⟨h1z, Finset.mem_univ _⟩⟩, (Finset.mem_filter.mp hz).2⟩
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hp : ({y1, y2} : Finset (Fin b)).card = 2 := Finset.card_pair hy12
      omega
    have hpart := Finset.card_filter_add_card_filter_not (s := Y') (p := fun z => H.Adj (Sum.inl x) (Sum.inr z))
    change Good.card + bad x = Y'.card at hpart
    omega
  have hneA : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨xm1, _, hxm1⟩ := Finset.exists_max_image Finset.univ bad hneA
  have hneA2 : (Finset.univ.erase xm1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨xm2, hxm2_mem, hxm2⟩ := Finset.exists_max_image (Finset.univ.erase xm1) bad hneA2
  have hxm12 : xm2 ≠ xm1 := (Finset.mem_erase.mp hxm2_mem).1
  have hpair_no1 : ∀ u v : Fin a, u ≠ v → u ≠ xm1 → v ≠ xm1 → 3 * (bad u + bad v) ≤ 2 * (b - 2) := by
    intro u v huv hu1 hv1
    have hsub : ({xm1, u, v} : Finset (Fin a)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum3 : bad xm1 + bad u + bad v ≤ b - 2 := by
      have hs := Finset.sum_le_sum_of_subset (f := bad) hsub
      rw [Finset.sum_insert (by simp [hu1.symm, hv1.symm]), Finset.sum_pair huv] at hs
      omega
    have h1 := hxm1 u (Finset.mem_univ u); have h2 := hxm1 v (Finset.mem_univ v)
    omega
  have hpair_no12 : ∀ u v : Fin a, u ≠ v → u ≠ xm1 → v ≠ xm1 → u ≠ xm2 → v ≠ xm2 → 2 * (bad u + bad v) ≤ b - 2 := by
    intro u v huv hu1 hv1 hu2 hv2
    have hsub : ({xm1, xm2, u, v} : Finset (Fin a)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum4 : bad xm1 + bad xm2 + bad u + bad v ≤ b - 2 := by
      have hs := Finset.sum_le_sum_of_subset (f := bad) hsub
      rw [Finset.sum_insert (by simp [hxm12.symm, hu1.symm, hv1.symm]),
          Finset.sum_insert (by simp [hu2.symm, hv2.symm]), Finset.sum_pair huv] at hs
      omega
    have h1 := hxm1 u (Finset.mem_univ u)
    have h2 := hxm2 v (Finset.mem_erase.mpr ⟨hv1, Finset.mem_univ v⟩)
    omega
  have hgreedy : ∀ (xs : List (Fin a)) (hxs_len : xs.length = k) (hxs_nd : xs.Nodup),
      (∀ i : ℕ, (hi : i + 1 < k) →
        (i = 0 ∧ (xs[0]'(by omega) = xm1) ∧ bad (xs[0]'(by omega)) + bad (xs[1]'(by omega)) < b - 2) ∨
        (xs[i]'(by omega) ≠ xm1 ∧ xs[i + 1]'(by omega) ≠ xm1)) →
      ∃ (zs : List (Fin b)) (hzs_len : zs.length = k - 1), zs.Nodup ∧
        (∀ z ∈ zs, z ∈ Y') ∧
        ∀ i : ℕ, (hi : i < zs.length) →
          H.Adj (Sum.inl (xs[i]'(by omega))) (Sum.inr zs[i]) ∧
          H.Adj (Sum.inr zs[i]) (Sum.inl (xs[i + 1]'(by omega))) := by
    intro xs hxs_len hxs_nd hcond
    let cap : Fin (k - 1) → Finset (Fin b) := fun i =>
      Y'.filter fun z => H.Adj (Sum.inl (xs[i.val]'(by omega))) (Sum.inr z) ∧
                         H.Adj (Sum.inl (xs[i.val + 1]'(by omega))) (Sum.inr z)
    have hcap_eq : ∀ i : Fin (k - 1), (b - 2) - bad (xs[i.val]'(by omega)) - bad (xs[i.val + 1]'(by omega)) ≤ (cap i).card := by
      intro i
      have hsub : Y' ⊆ cap i ∪ (B (xs[i.val]'(by omega)) ∪ B (xs[i.val + 1]'(by omega))) := by
        intro z hz; rw [Finset.mem_union, Finset.mem_union]
        by_cases h1 : H.Adj (Sum.inl (xs[i.val]'(by omega))) (Sum.inr z)
        · by_cases h2 : H.Adj (Sum.inl (xs[i.val + 1]'(by omega))) (Sum.inr z)
          · exact Or.inl (Finset.mem_filter.mpr ⟨hz, h1, h2⟩)
          · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hz, h2⟩))
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hz, h1⟩))
      have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      change Y'.card ≤ (cap i).card + (bad _ + bad _) at hc; omega
    let tier : Fin (k - 1) → ℕ := fun i =>
      if xs[i.val]'(by omega) = xm1 then 0
      else if xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2 then 1
      else 2
    let S0 := Finset.univ.filter fun i : Fin (k - 1) => tier i = 0
    let S1 := Finset.univ.filter fun i : Fin (k - 1) => tier i = 1
    have hS0_le : S0.card ≤ 1 := by
      have hsub : S0 ⊆ {⟨0, by omega⟩} := fun i hi => by
        rw [Finset.mem_filter] at hi; rw [Finset.mem_singleton]
        rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rcases hcond i.val (by omega) with ⟨h0, _, _⟩ | ⟨hne1, _⟩
          · exact Fin.ext h0
          · exact False.elim (hne1 h1)
        · rw [if_neg h1] at hi; split_ifs at hi <;> omega
      exact (Finset.card_le_card hsub).trans (by simp)
    have hS1_le : S1.card ≤ 2 := by
      by_cases hex : ∃ j : Fin k, xs[j.val]'(by omega) = xm2
      · obtain ⟨j, hj⟩ := hex
        have hsub : S1 ⊆ (Finset.univ.filter fun i : Fin (k - 1) => i.val = j.val ∨ i.val + 1 = j.val) := by
          intro i hi; rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
          by_cases h1 : xs[i.val]'(by omega) = xm1
          · rw [if_pos h1] at hi; omega
          · rw [if_neg h1] at hi
            by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
            · rcases h2 with h2a | h2b
              · exact Or.inl ((List.Nodup.getElem_inj_iff hxs_nd).mp (h2a.trans hj.symm))
              · exact Or.inr ((List.Nodup.getElem_inj_iff hxs_nd).mp (h2b.trans hj.symm))
            · rw [if_neg h2] at hi; omega
        have hcard2 : (Finset.univ.filter fun i : Fin (k - 1) => i.val = j.val ∨ i.val + 1 = j.val).card ≤ 2 := by
          have hsub2 : (Finset.univ.filter fun i : Fin (k - 1) => i.val = j.val ∨ i.val + 1 = j.val).image Fin.val ⊆ {j.val, j.val - 1} := by
            intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, hi, rfl⟩ := hx
            rw [Finset.mem_filter] at hi; rw [Finset.mem_insert, Finset.mem_singleton]
            rcases hi.2 with h | h
            · exact Or.inl h
            · exact Or.inr (by omega)
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact (Finset.card_le_card hsub2).trans Finset.card_le_two
        exact (Finset.card_le_card hsub).trans hcard2
      · push_neg at hex
        have h0 : S1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
          rw [Finset.mem_filter] at hi; rcases hi with ⟨_, hi⟩; dsimp only [tier] at hi
          by_cases h1 : xs[i.val]'(by omega) = xm1
          · rw [if_pos h1] at hi; omega
          · rw [if_neg h1] at hi
            by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
            · rcases h2 with h2a | h2b
              · exact hex ⟨i.val, by omega⟩ h2a
              · exact hex ⟨i.val + 1, by omega⟩ h2b
            · rw [if_neg h2] at hi; omega
        rw [h0]; simp
    have hcap_tier : ∀ i : Fin (k - 1),
        (tier i = 0 → 1 ≤ (cap i).card) ∧
        (tier i = 1 → 3 ≤ (cap i).card) ∧
        (tier i = 2 → k - 1 ≤ (cap i).card) := by
      intro i
      have hne_pair : xs[i.val]'(by omega) ≠ xs[i.val + 1]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hxs_nd).mp h; omega
      have hc := hcap_eq i
      refine ⟨fun ht0 => ?_, fun ht1 => ?_, fun ht2 => ?_⟩
      · dsimp only [tier] at ht0
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rcases hcond i.val (by omega) with ⟨h0, _, hlt⟩ | ⟨hne1, _⟩
          · have he0 : xs[i.val]'(by omega) = xs[0]'(by omega) := by congr 1
            have he1 : xs[i.val + 1]'(by omega) = xs[1]'(by omega) := by congr 1; omega
            rw [he0, he1] at hc; omega
          · exact False.elim (hne1 h1)
        · rw [if_neg h1] at ht0; split_ifs at ht0 <;> omega
      · dsimp only [tier] at ht1
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rw [if_pos h1] at ht1; omega
        · rw [if_neg h1] at ht1
          by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
          · rcases hcond i.val (by omega) with ⟨h0, h1eq, _⟩ | ⟨hne1, hne2⟩
            · exfalso; apply h1; simpa [h0] using h1eq
            · have hp := hpair_no1 _ _ hne_pair hne1 hne2; omega
          · rw [if_neg h2] at ht1; omega
      · dsimp only [tier] at ht2
        by_cases h1 : xs[i.val]'(by omega) = xm1
        · rw [if_pos h1] at ht2; omega
        · rw [if_neg h1] at ht2
          by_cases h2 : xs[i.val]'(by omega) = xm2 ∨ xs[i.val + 1]'(by omega) = xm2
          · rw [if_pos h2] at ht2; omega
          · push_neg at h2
            rcases hcond i.val (by omega) with ⟨h0, h1eq, _⟩ | ⟨hne1, hne2⟩
            · exfalso; apply h1; simpa [h0] using h1eq
            · have hp := hpair_no12 _ _ hne_pair hne1 hne2 h2.1 h2.2; omega
    let S2 := Finset.univ.filter fun i : Fin (k - 1) => tier i = 2
    let ord : List (Fin (k - 1)) := S0.toList ++ S1.toList ++ S2.toList
    have hord_nd : ord.Nodup := by
      have hd01 : Disjoint S0 S1 := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
      have hd02 : Disjoint S0 S2 := Finset.disjoint_filter.mpr fun _ _ h0 h2 => by omega
      have hd12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨S0.nodup_toList, S1.nodup_toList, fun x hx y hy h =>
        Finset.disjoint_left.mp hd01 (Finset.mem_toList.mp hx) (h ▸ Finset.mem_toList.mp hy)⟩,
        S2.nodup_toList, fun x hx y hy h => ?_⟩
      rw [List.mem_append] at hx
      rcases hx with hx0 | hx1
      · exact Finset.disjoint_left.mp hd02 (Finset.mem_toList.mp hx0) (h ▸ Finset.mem_toList.mp hy)
      · exact Finset.disjoint_left.mp hd12 (Finset.mem_toList.mp hx1) (h ▸ Finset.mem_toList.mp hy)
    have hord_all : ∀ i : Fin (k - 1), i ∈ ord := by
      intro i; dsimp only [ord]; rw [List.mem_append, List.mem_append]
      have ht : tier i = 0 ∨ tier i = 1 ∨ tier i = 2 := by dsimp only [tier]; split_ifs <;> omega
      rcases ht with h | h | h
      · exact Or.inl (Or.inl (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      · exact Or.inl (Or.inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hord_len : ord.length = k - 1 := by
      have h1 : ord.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => List.mem_toFinset.mpr (hord_all i)
      have h2 := List.toFinset_card_of_nodup hord_nd
      rw [h1, Finset.card_univ, Fintype.card_fin] at h2; exact h2.symm
    have hord_cap : ∀ p : ℕ, (hp : p < ord.length) → p < (cap ord[p]).card := by
      intro p hp
      have hlen_ord : (S0.toList ++ S1.toList ++ S2.toList).length = k - 1 := hord_len
      dsimp only [ord] at hp ⊢
      by_cases h0 : p < S0.toList.length
      · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S0 := by
          rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left h0]
          exact Finset.mem_toList.mp (List.getElem_mem _)
        have ht0 := (Finset.mem_filter.mp hm).2
        have hlen0 : S0.toList.length = S0.card := Finset.length_toList S0
        have := (hcap_tier _).1 ht0; omega
      · by_cases h1 : p < S0.toList.length + S1.toList.length
        · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S1 := by
            rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
            exact Finset.mem_toList.mp (List.getElem_mem _)
          have ht1 := (Finset.mem_filter.mp hm).2
          have hlen0 : S0.toList.length = S0.card := Finset.length_toList S0
          have hlen1 : S1.toList.length = S1.card := Finset.length_toList S1
          have := (hcap_tier _).2.1 ht1; omega
        · have hm : (S0.toList ++ S1.toList ++ S2.toList)[p] ∈ S2 := by
            rw [List.getElem_append_right (by rw [List.length_append]; omega)]
            exact Finset.mem_toList.mp (List.getElem_mem _)
          have ht2 := (Finset.mem_filter.mp hm).2
          have := (hcap_tier _).2.2 ht2; omega
    have hsdr : ∀ m : ℕ, (hm : m ≤ ord.length) →
        ∃ f : Fin m → Fin b, Function.Injective f ∧ ∀ p : Fin m, f p ∈ cap (ord[p.val]'(by omega)) := by
      intro m; induction m with
      | zero => intro _; exact ⟨fun p => Fin.elim0 p, fun p => Fin.elim0 p, fun p => Fin.elim0 p⟩
      | succ m ih =>
        intro hm
        obtain ⟨f0, hf0_inj, hf0_mem⟩ := ih (by omega)
        let used : Finset (Fin b) := Finset.univ.image f0
        have hused_le : used.card ≤ m := Finset.card_image_le.trans (by simp)
        have hpos : 0 < (cap (ord[m]'(by omega)) \ used).card := by
          have h1 := hord_cap m (by omega)
          have h2 := Finset.card_sdiff_add_card_inter (cap (ord[m]'(by omega))) used
          have h3 : (cap (ord[m]'(by omega)) ∩ used).card ≤ used.card := Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨z_new, hz_new⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_sdiff] at hz_new
        refine ⟨fun p => if h : p.val < m then f0 ⟨p.val, h⟩ else z_new, ?_, ?_⟩
        · intro p1 p2 heq
          by_cases h1 : p1.val < m <;> by_cases h2 : p2.val < m
          · simp only [dif_pos h1, dif_pos h2] at heq
            exact Fin.ext (by simpa using congrArg Fin.val (hf0_inj heq))
          · simp only [dif_pos h1, dif_neg h2] at heq
            exact False.elim (hz_new.2 (Finset.mem_image.mpr ⟨⟨p1.val, h1⟩, Finset.mem_univ _, heq⟩))
          · simp only [dif_neg h1, dif_pos h2] at heq
            exact False.elim (hz_new.2 (Finset.mem_image.mpr ⟨⟨p2.val, h2⟩, Finset.mem_univ _, heq.symm⟩))
          · exact Fin.ext (by omega)
        · intro p; by_cases h : p.val < m
          · simp only [dif_pos h]; exact hf0_mem ⟨p.val, h⟩
          · have hpm : p.val = m := by omega
            have hord_eq : ord[p.val]'(by omega) = ord[m]'(by omega) := by congr 1
            simp only [dif_neg h, hord_eq]; exact hz_new.1
    obtain ⟨f, hf_inj, hf_mem⟩ := hsdr ord.length (le_refl _)
    let posOf : Fin (k - 1) → Fin ord.length := fun i =>
      ⟨ord.idxOf i, List.idxOf_lt_length_iff.mpr (hord_all i)⟩
    have hpos_eq : ∀ i : Fin (k - 1), ord[(posOf i).val] = i := fun i => List.getElem_idxOf _
    have hpos_inj : Function.Injective posOf := fun i1 i2 h => by
      have := congrArg (fun p : Fin ord.length => ord[p.val]) h
      simpa only [hpos_eq] using this
    let zs : List (Fin b) := List.ofFn (fun i : Fin (k - 1) => f (posOf i))
    refine ⟨zs, by simp [zs], ?_, ?_, ?_⟩
    · rw [List.nodup_ofFn]; exact hf_inj.comp hpos_inj
    · intro z hz; rw [List.mem_ofFn] at hz; obtain ⟨i, rfl⟩ := hz
      exact (Finset.mem_filter.mp (hf_mem (posOf i))).1
    · intro i hi
      have hik : i < k - 1 := by simp [zs] at hi; exact hi
      have hget : zs[i] = f (posOf ⟨i, hik⟩) := by simp [zs]
      rw [hget]
      have hm := hf_mem (posOf ⟨i, hik⟩)
      rw [hpos_eq] at hm
      have hmf := (Finset.mem_filter.mp hm).2
      exact ⟨hmf.1, hmf.2.symm⟩
  let A_no1 : Finset (Fin a) := Finset.univ.erase xm1
  have hAno1_c : A_no1.card = a - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  by_cases hboth_miss : ∃ u ∈ A_no1, ¬ H.Adj (Sum.inl u) (Sum.inr y1) ∧ ¬ H.Adj (Sum.inl u) (Sum.inr y2)
  · obtain ⟨u, huA, hu1, hu2⟩ := hboth_miss
    have hxm1_y1 : H.Adj (Sum.inl xm1) (Sum.inr y1) := by
      by_contra hno
      have hsub : ({u, xm1} : Finset (Fin a)) ⊆ Finset.univ.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y1) := by
        intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair (Finset.mem_erase.mp huA).1] at this
      have := hmiss_le1 y1; omega
    have hS_adj : ∀ x ∈ A_no1.erase u, H.Adj (Sum.inl x) (Sum.inr y1) ∧ H.Adj (Sum.inl x) (Sum.inr y2) := by
      intro x hx; rw [Finset.mem_erase] at hx
      constructor
      · by_contra hno
        have hsub : ({u, x} : Finset (Fin a)) ⊆ Finset.univ.filter fun q => ¬ H.Adj (Sum.inl q) (Sum.inr y1) := by
          intro q hq; rw [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hx.1.symm] at this; have := hmiss_le1 y1; omega
      · by_contra hno
        have hsub : ({u, x} : Finset (Fin a)) ⊆ Finset.univ.filter fun q => ¬ H.Adj (Sum.inl q) (Sum.inr y2) := by
          intro q hq; rw [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hx.1.symm] at this; have := hmiss_le1 y2; omega
    let S := A_no1.erase u
    have hSc : S.card = a - 2 := by rw [Finset.card_erase_of_mem huA, hAno1_c]; omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x_min, hx_min_mem, hx_min⟩ := Finset.exists_min_image S bad hSne
    have hx_min_ne1 : x_min ≠ xm1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_min_mem).2).1
    have hbad_pair0 : bad xm1 + bad x_min < b - 2 := by
      have h1 : S.card * bad x_min ≤ ∑ x ∈ S, bad x := by
        calc S.card * bad x_min = ∑ _ ∈ S, bad x_min := by simp
          _ ≤ ∑ x ∈ S, bad x := Finset.sum_le_sum hx_min
      have h2 : bad xm1 + ∑ x ∈ S, bad x ≤ b - 2 := by
        have hnot : xm1 ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hs := Finset.sum_le_sum_of_subset (f := bad) (Finset.subset_univ (insert xm1 S))
        rw [Finset.sum_insert hnot] at hs; omega
      have h3 := hbad_cap xm1
      have hSc4 : 4 ≤ S.card := by omega
      have h4x : 4 * bad x_min ≤ S.card * bad x_min := Nat.mul_le_mul_right _ hSc4
      omega
    let rest := (S.erase x_min).toList.take (k - 2)
    have hrest_len : rest.length = k - 2 := by
      have : k - 2 ≤ (S.erase x_min).card := by rw [Finset.card_erase_of_mem hx_min_mem, hSc]; omega
      simp [rest, this]
    let xs : List (Fin a) := xm1 :: x_min :: rest
    have hxs_len : xs.length = k := by simp [xs, hrest_len]; omega
    have hxs_nd : xs.Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨fun h => ?_, fun h => ?_, (S.erase x_min).nodup_toList.sublist (List.take_sublist _ _)⟩
      · rw [List.mem_cons] at h
        rcases h with heq | hmem
        · exact hx_min_ne1 heq.symm
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_of_mem_take hmem))).2).2).1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_of_mem_take h))).1 rfl
    have hxs_memS : ∀ i : ℕ, (hi : 1 ≤ i) → (hi2 : i < k) → xs[i]'(by omega) ∈ S := by
      intro i hi hi2
      cases i with
      | zero => omega
      | succ j =>
        cases j with
        | zero => simp [xs, hx_min_mem]
        | succ j2 =>
          simp only [xs, List.getElem_cons_succ]
          exact (Finset.mem_erase.mp (Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _)))).2
    obtain ⟨zs, hzs_len, hzs_nd, hzs_Y', hzs_step⟩ := hgreedy xs hxs_len hxs_nd (fun i hi => by
      by_cases hi0 : i = 0
      · subst hi0; exact Or.inl ⟨rfl, by simp [xs], by simpa [xs] using hbad_pair0⟩
      · exact Or.inr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hxs_memS i (by omega) (by omega))).2).1 h,
                      fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hxs_memS (i + 1) (by omega) (by omega))).2).1 h⟩)
    have hxs_ne : xs ≠ [] := by simp [xs]
    have hlast_in_S : xs.getLast hxs_ne ∈ S := by
      rw [List.getLast_eq_getElem]
      exact hxs_memS (xs.length - 1) (by omega) (by omega)
    obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne hxs_nd hzs_nd (by omega) hy12
      (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hzs_Y' y1 h)).2).1 rfl)
      (fun h => (Finset.mem_erase.mp (hzs_Y' y2 h)).1 rfl)
      (by simpa [xs] using hxm1_y1.symm)
      (hS_adj _ hlast_in_S).2
      (fun i hi => hzs_step i (by omega))
    exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
  · push_neg at hboth_miss
    have hex_pair : ∃ x0 xlast : Fin a, x0 ∈ A_no1 ∧ xlast ∈ A_no1 ∧ x0 ≠ xlast ∧
        H.Adj (Sum.inl x0) (Sum.inr y1) ∧ H.Adj (Sum.inl xlast) (Sum.inr y2) := by
      let G1 := A_no1.filter fun x => H.Adj (Sum.inl x) (Sum.inr y1)
      let G2 := A_no1.filter fun x => H.Adj (Sum.inl x) (Sum.inr y2)
      have hG1 : a - 2 ≤ G1.card := by
        have hsub : A_no1 \ G1 ⊆ Finset.univ.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y1) := by
          intro x hx; rw [Finset.mem_sdiff, Finset.mem_filter] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hx.2 ⟨hx.1, h⟩⟩
        have hc := (Finset.card_le_card hsub).trans (hmiss_le1 y1)
        have hcs := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A_no1 : G1 ⊆ A_no1)
        dsimp only [G1] at hc hcs ⊢; omega
      have hG2 : a - 2 ≤ G2.card := by
        have hsub : A_no1 \ G2 ⊆ Finset.univ.filter fun x => ¬ H.Adj (Sum.inl x) (Sum.inr y2) := by
          intro x hx; rw [Finset.mem_sdiff, Finset.mem_filter] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hx.2 ⟨hx.1, h⟩⟩
        have hc := (Finset.card_le_card hsub).trans (hmiss_le1 y2)
        have hcs := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A_no1 : G2 ⊆ A_no1)
        dsimp only [G2] at hc hcs ⊢; omega
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < G1.card)
      have hG2e : 0 < (G2.erase x0).card := by
        by_cases hm : x0 ∈ G2
        · rw [Finset.card_erase_of_mem hm]; omega
        · rw [Finset.erase_eq_of_notMem hm]; omega
      obtain ⟨xl, hxl⟩ := Finset.card_pos.mp hG2e
      rw [Finset.mem_erase, Finset.mem_filter] at hxl
      rw [Finset.mem_filter] at hx0
      exact ⟨x0, xl, hx0.1, hxl.2.1, hxl.1.symm, hx0.2, hxl.2.2⟩
    obtain ⟨x0, xl, hx0A, hxlA, hx0l, hx0_y1, hxl_y2⟩ := hex_pair
    let mid := ((A_no1.erase x0).erase xl).toList.take (k - 2)
    have hmid_len : mid.length = k - 2 := by
      have : k - 2 ≤ ((A_no1.erase x0).erase xl).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0l.symm, hxlA⟩), Finset.card_erase_of_mem hx0A, hAno1_c]; omega
      simp [mid, this]
    let xs : List (Fin a) := x0 :: (mid ++ [xl])
    have hxs_len : xs.length = k := by simp [xs, hmid_len]; omega
    have hmid_mem : ∀ x ∈ mid, x ∈ A_no1 ∧ x ≠ x0 ∧ x ≠ xl := fun x hx => by
      have h := Finset.mem_toList.mp (List.mem_of_mem_take hx)
      rw [Finset.mem_erase, Finset.mem_erase] at h
      exact ⟨h.2.2, h.2.1, h.1⟩
    have hxs_nd : xs.Nodup := by
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun h => ?_, ((A_no1.erase x0).erase xl).nodup_toList.sublist (List.take_sublist _ _),
        List.nodup_singleton _, fun x hx y hy h => ?_⟩
      · rw [List.mem_append, List.mem_singleton] at h
        rcases h with hm | heq
        · exact (hmid_mem x0 hm).2.1 rfl
        · exact hx0l heq
      · rw [List.mem_singleton] at hy; subst hy; exact (hmid_mem x hx).2.2 h
    have hxs_no1 : ∀ x ∈ xs, x ≠ xm1 := fun x hx => by
      simp only [xs, List.mem_cons, List.mem_append, List.mem_singleton] at hx
      rcases hx with h | hm
      · rw [h]; exact (Finset.mem_erase.mp hx0A).1
      · rcases hm with hm | h
        · exact (Finset.mem_erase.mp (hmid_mem x hm).1).1
        · simp at h; rw [h]; exact (Finset.mem_erase.mp hxlA).1
    obtain ⟨zs, hzs_len, hzs_nd, hzs_Y', hzs_step⟩ := hgreedy xs hxs_len hxs_nd (fun i hi =>
      Or.inr ⟨hxs_no1 _ (List.getElem_mem _), hxs_no1 _ (List.getElem_mem _)⟩)
    have hxs_ne : xs ≠ [] := by simp [xs]
    have hlast_eq : xs.getLast hxs_ne = xl := by
      simp [xs, List.getLast_cons, List.getLast_append_singleton]
    obtain ⟨P, hPp, hPl⟩ := even_path_of_lists y1 y2 xs zs hxs_ne hxs_nd hzs_nd (by omega) hy12
      (fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hzs_Y' y1 h)).2).1 rfl)
      (fun h => (Finset.mem_erase.mp (hzs_Y' y2 h)).1 rfl)
      (by simpa [xs] using hx0_y1.symm)
      (by rw [hlast_eq]; exact hxl_y2)
      (fun i hi => hzs_step i (by omega))
    exact ⟨P, hPp, by rw [hPl, hxs_len]⟩
/- ### Fast Witness-Verified 2-Layer Case-I Engine (`close_case1_wit`) -/
private lemma foldMaxMono {α : Type*} (l : List α) (g : ℕ → α → ℕ)
    (hg : ∀ a x, a ≤ g a x) (a : ℕ) : a ≤ l.foldl g a := by
  induction l generalizing a with
  | nil => exact le_refl a
  | cons x xs ih => simp only [List.foldl_cons]; exact (hg a x).trans (ih (g a x))
private lemma foldMaxMem {α : Type*} (l : List α) (g : ℕ → α → ℕ) (h : α → ℕ)
    (hg : ∀ a x, a ≤ g a x) (hh : ∀ a x, h x ≤ g a x) (a : ℕ) {x : α} (hx : x ∈ l) :
    h x ≤ l.foldl g a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hys
    · exact (hh a x).trans (foldMaxMono ys g hg _)
    · exact ih (g a y) hys
/-- Upper bound on the sum of `(s - da)` vertices of side A with inner subset `SA` (`|SA| = aS`)
obeying `stA_in`, outer vertices obeying `stA`, monotone cost list `env`, and `oj_cap` on `delta` neighbors of `y0`. -/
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
/-- Ternary upper bound on side Y with nested subsets `S2 ⊆ S1 ⊆ univ` (`|S2| = b2`, `|S1| = b1`, `b2 ≤ b1 ≤ big`). -/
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
/-- Constant-stack-depth Case-I weight checker (`vA + vY ≤ cap`) for `phi2` (`da + dy = 2`) with ternary `S2 ⊆ S1 ⊆ Y`. -/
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
/-- Generic 1-subset sum bound on `T \ D` with max `M` on `T` and same-side trade table `st`. -/
private lemma sum_subset_diff_le {ι : Type*} [DecidableEq ι] {W0 : ℕ}
    {w : ι → ℕ} {cost : ι → ℕ} {env st : List ℕ}
    (hcost : ∀ x, cost x ≤ env.getD (w x) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hw : ∀ x, w x ≤ W0)
    (T P : Finset ι) (hPT : P ⊆ T)
    (hsame : ∀ x1 ∈ T, ∀ x2 ∈ T, x1 ≠ x2 → w x2 ≤ st.getD (w x1) 0)
    (M : ℕ) (hM_le : M ≤ W0)
    (hTmax : ∀ x ∈ T, w x ≤ M)
    (hMex : T.Nonempty → ∃ x0 ∈ T, w x0 = M) :
    (∑ x ∈ P, cost x) ≤ if P.card > 0 then env.getD M 0 + (P.card - 1) * env.getD (min M (st.getD M 0)) 0 else 0 := by
  by_cases hne : P.Nonempty
  · have hPpos : P.card > 0 := Finset.card_pos.mpr hne
    rw [if_pos hPpos]
    obtain ⟨x0, hx0T, hx0M⟩ := hMex (hne.mono hPT)
    have hrest_bnd : ∀ x ∈ P, x ≠ x0 → cost x ≤ env.getD (min M (st.getD M 0)) 0 := fun x hx hne0 =>
      (hcost x).trans (hmono _ _ (le_min (hTmax x (hPT hx)) (hx0M ▸ hsame x0 hx0T x (hPT hx) hne0.symm)) (le_trans (min_le_left _ _) hM_le))
    by_cases hm : x0 ∈ P
    · rw [← Finset.add_sum_erase _ _ hm]
      have h1 : cost x0 ≤ env.getD M 0 := hx0M ▸ hcost x0
      have h2 : (∑ x ∈ P.erase x0, cost x) ≤ (P.erase x0).card * env.getD (min M (st.getD M 0)) 0 := by
        calc (∑ x ∈ P.erase x0, cost x) ≤ ∑ _ ∈ P.erase x0, env.getD (min M (st.getD M 0)) 0 :=
              Finset.sum_le_sum fun x hx => hrest_bnd x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
          _ = (P.erase x0).card * env.getD (min M (st.getD M 0)) 0 := by simp
      rw [Finset.card_erase_of_mem hm] at h2; omega
    · have hall : (∑ x ∈ P, cost x) ≤ P.card * env.getD (min M (st.getD M 0)) 0 := by
        calc (∑ x ∈ P, cost x) ≤ ∑ _ ∈ P, env.getD (min M (st.getD M 0)) 0 :=
              Finset.sum_le_sum fun x hx => hrest_bnd x hx (fun h => hm (h ▸ hx))
          _ = P.card * env.getD (min M (st.getD M 0)) 0 := by simp
      have htop : env.getD (min M (st.getD M 0)) 0 ≤ env.getD M 0 := hmono _ _ (min_le_left _ _) hM_le
      have hmul : P.card * env.getD (min M (st.getD M 0)) 0 =
          env.getD (min M (st.getD M 0)) 0 + (P.card - 1) * env.getD (min M (st.getD M 0)) 0 := by
        cases hc : P.card with
        | zero => omega
        | succ n => simp [Nat.succ_mul, add_comm]
      omega
  · have h0 : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst h0; simp
/-- Generic `oj_cap` neighbor bound on `Fin n \ D`: if `N_lo` has `|N_lo| ≥ delta` and every `x ∈ N_lo` has `w x ≤ ojC`. -/
private lemma sum_oj_cap_le {ι : Type*} [Fintype ι] [DecidableEq ι] {delta W0 : ℕ}
    {w : ι → ℕ} {cost : ι → ℕ} {env st : List ℕ}
    (hcost : ∀ x, cost x ≤ env.getD (w x) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hw : ∀ x, w x ≤ W0)
    (hsame : ∀ x1 x2 : ι, x1 ≠ x2 → w x2 ≤ st.getD (w x1) 0)
    (x0 : ι) (hx0 : ∀ x, w x ≤ w x0)
    (Nlo : Finset ι) (hNlo_ge : delta ≤ Nlo.card) (ojC : ℕ) (hNlo_w : ∀ x ∈ Nlo, w x ≤ ojC)
    (D : Finset ι) :
    let n := Fintype.card ι
    let c_oj := env.getD (min (w x0) ojC) 0
    let n_hi := min (n - D.card) (n - delta)
    let n_lo := (n - D.card) - n_hi
    (∑ x ∈ Finset.univ \ D, cost x) ≤
      if n_hi = 0 then n_lo * c_oj
      else env.getD (w x0) 0 + (n_hi - 1) * env.getD (min (w x0) (st.getD (w x0) 0)) 0 + n_lo * c_oj := by
  intro n c_oj n_hi n_lo
  have hPcard : (Finset.univ \ D).card = n - D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ]
  let Plo := (Finset.univ \ D) ∩ Nlo
  let Phi := (Finset.univ \ D) \ Nlo
  have hdisj : Disjoint Phi Plo := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hunion : Phi ∪ Plo = Finset.univ \ D := by ext x; simp [Phi, Plo]; tauto
  have hsum_sp : (∑ x ∈ Finset.univ \ D, cost x) = (∑ x ∈ Phi, cost x) + (∑ x ∈ Plo, cost x) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hcard_sp : Phi.card + Plo.card = n - D.card := by
    rw [← hPcard, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hPhi_le : Phi.card ≤ n_hi := by
    refine le_min (by omega) ?_
    have h1 : Phi ⊆ Finset.univ \ Nlo := fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Nlo), Finset.card_univ] at h2; omega
  have hPlo_bnd : (∑ x ∈ Plo, cost x) ≤ Plo.card * c_oj := by
    calc (∑ x ∈ Plo, cost x) ≤ ∑ _ ∈ Plo, c_oj := Finset.sum_le_sum fun x hx =>
          (hcost x).trans (hmono _ _ (le_min (hx0 x) (hNlo_w x (Finset.mem_inter.mp hx).2)) (le_trans (min_le_left _ _) (hw x0)))
      _ = Plo.card * c_oj := by simp
  have hPhi_bnd : (∑ x ∈ Phi, cost x) ≤
      if Phi.card > 0 then env.getD (w x0) 0 + (Phi.card - 1) * env.getD (min (w x0) (st.getD (w x0) 0)) 0 else 0 :=
    sum_subset_diff_le hcost hmono hw Finset.univ Phi (Finset.subset_univ _) (fun x1 _ x2 _ h => hsame x1 x2 h)
      (w x0) (hw x0) (fun x _ => hx0 x) (fun _ => ⟨x0, Finset.mem_univ _, rfl⟩)
  have hcoj_le_top : c_oj ≤ env.getD (w x0) 0 := hmono _ _ (min_le_left _ _) (hw x0)
  let c_st := env.getD (min (w x0) (st.getD (w x0) 0)) 0
  have hPlo_sharp : (∑ x ∈ Plo, cost x) ≤
      (if x0 ∈ Plo then c_oj + (Plo.card - 1) * min c_oj c_st else Plo.card * min c_oj c_st) := by
    have hother : ∀ x ∈ Plo, x ≠ x0 → cost x ≤ min c_oj c_st := fun x hx hne =>
      le_min ((hcost x).trans (hmono _ _ (le_min (hx0 x) (hNlo_w x (Finset.mem_inter.mp hx).2)) (le_trans (min_le_left _ _) (hw x0))))
             ((hcost x).trans (hmono _ _ (le_min (hx0 x) (hsame x0 x hne.symm)) (le_trans (min_le_left _ _) (hw x0))))
    by_cases hm : x0 ∈ Plo
    · rw [if_pos hm, ← Finset.add_sum_erase _ _ hm]
      have h1 : cost x0 ≤ c_oj := (hcost x0).trans (hmono _ _ (le_min (le_refl _) (hNlo_w x0 (Finset.mem_inter.mp hm).2)) (le_trans (min_le_left _ _) (hw x0)))
      have h2 : (∑ x ∈ Plo.erase x0, cost x) ≤ (Plo.erase x0).card * min c_oj c_st := by
        calc (∑ x ∈ Plo.erase x0, cost x) ≤ ∑ _ ∈ Plo.erase x0, min c_oj c_st :=
              Finset.sum_le_sum fun x hx => hother x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
          _ = (Plo.erase x0).card * min c_oj c_st := by simp
      rw [Finset.card_erase_of_mem hm] at h2; omega
    · rw [if_neg hm]
      calc (∑ x ∈ Plo, cost x) ≤ ∑ _ ∈ Plo, min c_oj c_st :=
            Finset.sum_le_sum fun x hx => hother x hx (fun h => hm (h ▸ hx))
        _ = Plo.card * min c_oj c_st := by simp
  have hcst_le_top : c_st ≤ env.getD (w x0) 0 := hmono _ _ (min_le_left _ _) (hw x0)
  have hm_le_oj : min c_oj c_st ≤ c_oj := min_le_left _ _
  have hm_le_st : min c_oj c_st ≤ c_st := min_le_right _ _
  change (∑ x ∈ Phi, cost x) ≤ if Phi.card > 0 then env.getD (w x0) 0 + (Phi.card - 1) * c_st else 0 at hPhi_bnd
  change (∑ x ∈ Finset.univ \ D, cost x) ≤ if n_hi = 0 then n_lo * c_oj else env.getD (w x0) 0 + (n_hi - 1) * c_st + n_lo * c_oj
  by_cases hnhi0 : n_hi = 0
  · rw [if_pos hnhi0]
    have hPhi0 : Phi.card = 0 := by omega
    have hPlo_eq : Plo.card = n_lo := by omega
    rw [if_neg (by omega)] at hPhi_bnd
    rw [hsum_sp]; rw [hPlo_eq] at hPlo_bnd; omega
  · rw [if_neg hnhi0]
    by_cases hPhipos : Phi.card > 0
    · rw [if_pos hPhipos] at hPhi_bnd
      have hmul_st : (n_hi - 1) * c_st = (Phi.card - 1) * c_st + (n_hi - Phi.card) * c_st := by
        rw [← Nat.add_mul]; congr 1; omega
      have hmul_lo : Plo.card * min c_oj c_st = (n_hi - Phi.card) * min c_oj c_st + n_lo * min c_oj c_st := by
        rw [← Nat.add_mul]; congr 1; omega
      by_cases hm : x0 ∈ Plo
      · -- Wait: `x0 ∈ Plo`, so `x0 ∉ Phi`! Therefore EVERY `x ∈ Phi` has `cost x ≤ c_st`!
        have hPhi_all_st : (∑ x ∈ Phi, cost x) ≤ Phi.card * c_st := by
          calc (∑ x ∈ Phi, cost x) ≤ ∑ _ ∈ Phi, c_st := Finset.sum_le_sum fun x hx =>
                (hcost x).trans (hmono _ _ (le_min (hx0 x) (hsame x0 x (fun h => Finset.disjoint_left.mp hdisj hx (h ▸ hm)))) (le_trans (min_le_left _ _) (hw x0)))
            _ = Phi.card * c_st := by simp
        rw [if_pos hm] at hPlo_sharp
        have hPlo_pos : 1 ≤ Plo.card := Finset.card_pos.mpr ⟨x0, hm⟩
        by_cases hPhieq : Phi.card = n_hi
        · have hPlo_eq : Plo.card = n_lo := by omega
          have h1 : Phi.card * c_st ≤ env.getD (w x0) 0 + (n_hi - 1) * c_st := by
            have : n_hi * c_st = c_st + (n_hi - 1) * c_st := by
              cases hn : n_hi with | zero => omega | succ k => simp [Nat.succ_mul, add_comm]
            rw [hPhieq, this]; omega
          have h2 : c_oj + (Plo.card - 1) * min c_oj c_st ≤ n_lo * c_oj := by
            have : (Plo.card - 1) * min c_oj c_st ≤ (Plo.card - 1) * c_oj := Nat.mul_le_mul_left _ hm_le_oj
            have h3 : c_oj + (Plo.card - 1) * c_oj = Plo.card * c_oj := by
              cases hp : Plo.card with | zero => omega | succ k => simp [Nat.succ_mul, add_comm]
            rw [hPlo_eq] at this h3 ⊢; omega
          omega
        · have hmul_lo2 : (Plo.card - 1) * min c_oj c_st = (n_hi - 1 - Phi.card) * min c_oj c_st + n_lo * min c_oj c_st := by
            rw [← Nat.add_mul]; congr 1; omega
          have hstep1 : Phi.card * c_st + (n_hi - 1 - Phi.card) * min c_oj c_st ≤ (n_hi - 1) * c_st := by
            have : (n_hi - 1 - Phi.card) * min c_oj c_st ≤ (n_hi - 1 - Phi.card) * c_st := Nat.mul_le_mul_left _ hm_le_st
            have hadd : Phi.card * c_st + (n_hi - 1 - Phi.card) * c_st = (n_hi - 1) * c_st := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
          have hstep2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
          omega
      · rw [if_neg hm] at hPlo_sharp
        have h1 : (n_hi - Phi.card) * min c_oj c_st ≤ (n_hi - Phi.card) * c_st := Nat.mul_le_mul_left _ hm_le_st
        have h2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
        omega
    · -- `Phi.card = 0`, so `Plo.card = n_hi + n_lo`!
      rw [if_neg hPhipos] at hPhi_bnd
      have hPhi0 : Phi.card = 0 := by omega
      have hPlo_eq : Plo.card = n_hi + n_lo := by omega
      by_cases hm : x0 ∈ Plo
      · rw [if_pos hm] at hPlo_sharp
        have hmul : (Plo.card - 1) * min c_oj c_st = (n_hi - 1) * min c_oj c_st + n_lo * min c_oj c_st := by
          rw [← Nat.add_mul]; congr 1; omega
        have h1 : (n_hi - 1) * min c_oj c_st ≤ (n_hi - 1) * c_st := Nat.mul_le_mul_left _ hm_le_st
        have h2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
        omega
      · rw [if_neg hm] at hPlo_sharp
        have hmul : Plo.card * min c_oj c_st = min c_oj c_st + (n_hi - 1) * min c_oj c_st + n_lo * min c_oj c_st := by
          have : Plo.card = 1 + (n_hi - 1) + n_lo := by omega
          rw [this, Nat.add_mul, Nat.add_mul, one_mul]
        have h1 : (n_hi - 1) * min c_oj c_st ≤ (n_hi - 1) * c_st := Nat.mul_le_mul_left _ hm_le_st
        have h2 : n_lo * min c_oj c_st ≤ n_lo * c_oj := Nat.mul_le_mul_left _ hm_le_oj
        have h0 : min c_oj c_st ≤ env.getD (w x0) 0 := le_trans hm_le_oj hcoj_le_top
        omega
/-- Soundness of `sideABound`! -/
private lemma sum_sideA_le_sideABound {s big delta W0 : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wA : Fin s → ℕ} {costA : Fin s → ℕ}
    (hdegB : ∀ y : Fin big, delta ≤ (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env stA stA_in : List ℕ)
    (hcost : ∀ x : Fin s, costA x ≤ env.getD (wA x) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwA : ∀ x, wA x ≤ W0)
    (hsameA : ∀ x1 x2 : Fin s, x1 ≠ x2 → wA x2 ≤ stA.getD (wA x1) 0)
    (SA : Finset (Fin s))
    (hsameSA : ∀ x1 ∈ SA, ∀ x2 ∈ SA, x1 ≠ x2 → wA x2 ≤ stA_in.getD (wA x1) 0)
    (x0 : Fin s) (hx0 : ∀ x, wA x ≤ wA x0)
    (y0 : Fin big) (ojMY : ℕ)
    (hoj : ∀ x : Fin s, H.Adj (Sum.inl x) (Sum.inr y0) → wA x ≤ ojMY)
    (DA : Finset (Fin s)) :
    let MSA := if hne : SA.Nonempty then wA (Classical.choose (Finset.exists_max_image SA wA hne)) else 0
    (∑ x ∈ Finset.univ \ DA, costA x) ≤
      sideABound s SA.card delta DA.card (wA x0) MSA env stA stA_in ojMY := by
  intro MSA
  unfold sideABound; dsimp only []
  refine le_min ?_ ?_
  · let DA1 := SA ∩ DA
    let DA2 := (Finset.univ \ SA) ∩ DA
    have hDA_sum : DA1.card + DA2.card = DA.card := by
      have h1 : DA1 ∪ DA2 = DA := by ext x; simp [DA1, DA2]; tauto
      have h2 : Disjoint DA1 DA2 := Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      rw [← Finset.card_union_of_disjoint h2, h1]
    have hDA1_le : DA1.card ≤ min DA.card SA.card := le_min (Finset.card_le_card Finset.inter_subset_right) (Finset.card_le_card Finset.inter_subset_left)
    have hDA2_le : DA2.card ≤ s - SA.card := by
      have h2 := Finset.card_le_card (Finset.inter_subset_left : DA2 ⊆ Finset.univ \ SA)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ SA), Finset.card_univ, Fintype.card_fin] at h2; exact h2
    have hsplit : (∑ x ∈ Finset.univ \ DA, costA x) =
        (∑ x ∈ SA \ DA, costA x) + (∑ x ∈ (Finset.univ \ SA) \ DA, costA x) := by
      have hdisj : Disjoint (SA \ DA) ((Finset.univ \ SA) \ DA) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
      rw [← Finset.sum_union hdisj]; congr 1; ext x; simp; tauto
    have hcard_in : (SA \ DA).card = SA.card - DA1.card := by
      have : SA \ DA = SA \ DA1 := by ext x; simp [DA1]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hcard_out : ((Finset.univ \ SA) \ DA).card = (s - SA.card) - DA2.card := by
      have : (Finset.univ \ SA) \ DA = (Finset.univ \ SA) \ DA2 := by ext x; simp [DA2]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.card_sdiff_of_subset (Finset.subset_univ SA), Finset.card_univ, Fintype.card_fin]
    have hMSA_le : MSA ≤ wA x0 := by
      dsimp only [MSA]; split_ifs with hne
      · exact hx0 _
      · omega
    have hin : (∑ x ∈ SA \ DA, costA x) ≤
        if SA.card - DA1.card > 0 then env.getD MSA 0 + (SA.card - DA1.card - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0 := by
      rw [← hcard_in]
      refine sum_subset_diff_le hcost hmono hwA SA (SA \ DA) Finset.sdiff_subset hsameSA MSA (hMSA_le.trans (hwA x0)) ?_ ?_
      · intro x hx; have hne : SA.Nonempty := ⟨x, hx⟩
        simp only [MSA, dif_pos hne]; exact (Classical.choose_spec (Finset.exists_max_image SA wA hne)).2 x hx
      · intro hne; exact ⟨Classical.choose (Finset.exists_max_image SA wA hne),
          (Classical.choose_spec (Finset.exists_max_image SA wA hne)).1, by simp [MSA, dif_pos hne]⟩
    have hout : (∑ x ∈ (Finset.univ \ SA) \ DA, costA x) ≤
        if (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - DA2.card = 0 then
          ((s - SA.card) - DA2.card) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
        else env.getD (wA x0) 0 + ((s - SA.card) - DA2.card - 1) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 := by
      by_cases hc : (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - DA2.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hSApos⟩ | hrem0
        · have hSAne : SA.Nonempty := Finset.card_pos.mp hSApos
          let xs0 := Classical.choose (Finset.exists_max_image SA wA hSAne)
          have hxs0 := Classical.choose_spec (Finset.exists_max_image SA wA hSAne)
          have hxs0M : wA xs0 = wA x0 := by simpa [MSA, dif_pos hSAne, xs0] using hMeq
          calc (∑ x ∈ (Finset.univ \ SA) \ DA, costA x)
              ≤ ∑ _ ∈ (Finset.univ \ SA) \ DA, env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 :=
                Finset.sum_le_sum fun x hx => (hcost x).trans (hmono _ _
                  (le_min (hx0 x) (hxs0M ▸ hsameA xs0 x (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 (h ▸ hxs0.1))))
                  (le_trans (min_le_left _ _) (hwA x0)))
            _ = ((s - SA.card) - DA2.card) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0 := by simp [hcard_out]
        · have h0 : (Finset.univ \ SA) \ DA = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hpos : ((Finset.univ \ SA) \ DA).card > 0 := by omega
        have h1 := sum_subset_diff_le hcost hmono hwA Finset.univ ((Finset.univ \ SA) \ DA) (Finset.subset_univ _)
          (fun x1 _ x2 _ h => hsameA x1 x2 h) (wA x0) (hwA x0) (fun x _ => hx0 x) (fun _ => ⟨x0, Finset.mem_univ _, rfl⟩)
        rw [if_pos hpos, hcard_out] at h1; exact h1
    have hmem := foldMaxMem (List.range (min DA.card SA.card + 1))
      (fun acc da1 =>
        let da2 := DA.card - da1
        if da2 ≤ s - SA.card then
          let aS2 := SA.card - da1
          let remA2 := (s - SA.card) - da2
          let v_in := if aS2 > 0 then env.getD MSA 0 + (aS2 - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0
          let v_out :=
            if (MSA = wA x0 ∧ SA.card > 0) ∨ remA2 = 0 then remA2 * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
            else env.getD (wA x0) 0 + (remA2 - 1) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
          max acc (v_in + v_out)
        else acc)
      (fun da1 => if DA.card - da1 ≤ s - SA.card then
        (if SA.card - da1 > 0 then env.getD MSA 0 + (SA.card - da1 - 1) * env.getD (min MSA (stA_in.getD MSA 0)) 0 else 0) +
        (if (MSA = wA x0 ∧ SA.card > 0) ∨ (s - SA.card) - (DA.card - da1) = 0 then
          ((s - SA.card) - (DA.card - da1)) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0
         else env.getD (wA x0) 0 + ((s - SA.card) - (DA.card - da1) - 1) * env.getD (min (wA x0) (stA.getD (wA x0) 0)) 0)
        else 0)
      (fun a x => by
        dsimp only []
        by_cases h : DA.card - x ≤ s - SA.card
        · simp only [if_pos h]; exact le_max_left _ _
        · simp only [if_neg h]; exact le_refl a)
      (fun a x => by
        dsimp only []
        by_cases h : DA.card - x ≤ s - SA.card
        · simp only [if_pos h]; exact le_max_right _ _
        · simp only [if_neg h]; exact Nat.zero_le a)
      0 (List.mem_range.mpr (by omega : DA1.card < min DA.card SA.card + 1))
    have hda2_eq : DA.card - DA1.card = DA2.card := by omega
    simp only [hda2_eq, if_pos hDA2_le] at hmem
    omega
  · -- Part 2: `v_oj` bound!
    have h := sum_oj_cap_le hcost hmono hwA hsameA x0 hx0
      (Finset.univ.filter fun x : Fin s => H.Adj (Sum.inl x) (Sum.inr y0)) (hdegB y0) ojMY
      (fun x hx => hoj x (Finset.mem_filter.mp hx).2) DA
    simpa [Fintype.card_fin] using h
/-- Soundness of `sideYBoundTernary` for `S2 ⊆ S1 ⊆ Finset.univ` on side Y! -/
private lemma sum_sideY_le_sideYBoundTernary {s big delta W0 : ℕ}
    {H : SimpleGraph (Fin s ⊕ Fin big)}
    {wY : Fin big → ℕ} {costY : Fin big → ℕ}
    (hdegA : ∀ x : Fin s, delta ≤ (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x) (Sum.inr y)).card)
    (env stY st1 st2 : List ℕ)
    (hcost : ∀ y : Fin big, costY y ≤ env.getD (wY y) 0)
    (hmono : ∀ i j, i ≤ j → j ≤ W0 → env.getD i 0 ≤ env.getD j 0)
    (hwY : ∀ y, wY y ≤ W0)
    (hsameY : ∀ y1 y2 : Fin big, y1 ≠ y2 → wY y2 ≤ stY.getD (wY y1) 0)
    (S1 S2 : Finset (Fin big)) (hS21 : S2 ⊆ S1)
    (hsame1 : ∀ y1 ∈ S1, ∀ y2 ∈ S1, y1 ≠ y2 → wY y2 ≤ st1.getD (wY y1) 0)
    (hsame2 : ∀ y1 ∈ S2, ∀ y2 ∈ S2, y1 ≠ y2 → wY y2 ≤ st2.getD (wY y1) 0)
    (y0 : Fin big) (hy0 : ∀ y, wY y ≤ wY y0)
    (x0 : Fin s) (ojMA : ℕ)
    (hoj : ∀ y : Fin big, H.Adj (Sum.inl x0) (Sum.inr y) → wY y ≤ ojMA)
    (DY : Finset (Fin big)) :
    let M1 := if hne : S1.Nonempty then wY (Classical.choose (Finset.exists_max_image S1 wY hne)) else 0
    let M2 := if hne : S2.Nonempty then wY (Classical.choose (Finset.exists_max_image S2 wY hne)) else 0
    (∑ y ∈ Finset.univ \ DY, costY y) ≤
      sideYBoundTernary big S1.card S2.card delta DY.card (wY y0) M1 M2 env stY st1 st2 ojMA := by
  intro M1 M2
  unfold sideYBoundTernary; dsimp only []
  refine le_min ?_ ?_
  · let P2 := S2 \ DY
    let P1 := (S1 \ S2) \ DY
    let P0 := (Finset.univ \ S1) \ DY
    let DY2 := S2 ∩ DY
    let DY1 := (S1 \ S2) ∩ DY
    let DY0 := (Finset.univ \ S1) ∩ DY
    have hd21 : Disjoint P2 P1 := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
    have hd20 : Disjoint P2 P0 := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (hS21 (Finset.mem_sdiff.mp h1).1)
    have hd10 : Disjoint P1 P0 := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1
    have hsplit : (∑ y ∈ Finset.univ \ DY, costY y) = (∑ y ∈ P2, costY y) + (∑ y ∈ P1, costY y) + (∑ y ∈ P0, costY y) := by
      have hu : (P2 ∪ P1) ∪ P0 = Finset.univ \ DY := by
        ext y; simp only [P2, P1, P0, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases h1 : y ∈ S1 <;> by_cases h2 : y ∈ S2 <;> by_cases hd : y ∈ DY <;> simp [h1, h2, hd] <;> try exact absurd (hS21 h2) h1
      rw [← hu, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd20, hd10⟩), Finset.sum_union hd21]
    have hDY_sum : DY2.card + DY1.card + DY0.card = DY.card := by
      have hdA : Disjoint DY2 DY1 := Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
      have hdB : Disjoint (DY2 ∪ DY1) DY0 := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (hS21 (Finset.mem_inter.mp h1).1),
         Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).1⟩
      have hu : (DY2 ∪ DY1) ∪ DY0 = DY := by
        ext y; simp only [DY2, DY1, DY0, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases h1 : y ∈ S1 <;> by_cases h2 : y ∈ S2 <;> by_cases hd : y ∈ DY <;> simp [h1, h2, hd] <;> try exact absurd (hS21 h2) h1
      rw [← hu, Finset.card_union_of_disjoint hdB, Finset.card_union_of_disjoint hdA]
    have hc2 : P2.card = S2.card - DY2.card := by
      have : P2 = S2 \ DY2 := by ext y; simp [P2, DY2]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left]
    have hc1 : P1.card = (S1.card - S2.card) - DY1.card := by
      have : P1 = (S1 \ S2) \ DY1 := by ext y; simp [P1, DY1]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.card_sdiff_of_subset hS21]
    have hc0 : P0.card = (big - S1.card) - DY0.card := by
      have : P0 = (Finset.univ \ S1) \ DY0 := by ext y; simp [P0, DY0]
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.card_sdiff_of_subset (Finset.subset_univ S1), Finset.card_univ, Fintype.card_fin]
    have hM1_le : M1 ≤ wY y0 := by
      dsimp only [M1]; split_ifs with hne
      · exact hy0 _
      · omega
    have hM2_le : M2 ≤ M1 := by
      dsimp only [M2, M1]; split_ifs with h2 h1
      · exact (Classical.choose_spec (Finset.exists_max_image S1 wY h1)).2 _ (hS21 (Classical.choose_spec (Finset.exists_max_image S2 wY h2)).1)
      · exact False.elim (h1 (h2.mono hS21))
      · omega
      · omega
    have hb2 : (∑ y ∈ P2, costY y) ≤ if S2.card - DY2.card > 0 then env.getD M2 0 + (S2.card - DY2.card - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0 := by
      rw [← hc2]
      refine sum_subset_diff_le hcost hmono hwY S2 P2 Finset.sdiff_subset hsame2 M2 (hM2_le.trans (hM1_le.trans (hwY y0))) ?_ ?_
      · intro y hy; have hne : S2.Nonempty := ⟨y, hy⟩
        simp only [M2, dif_pos hne]; exact (Classical.choose_spec (Finset.exists_max_image S2 wY hne)).2 y hy
      · intro hne; exact ⟨Classical.choose (Finset.exists_max_image S2 wY hne),
          (Classical.choose_spec (Finset.exists_max_image S2 wY hne)).1, by simp [M2, dif_pos hne]⟩
    have hb1 : (∑ y ∈ P1, costY y) ≤
        if (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0 then
          ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0
        else env.getD M1 0 + ((S1.card - S2.card) - DY1.card - 1) * env.getD (min M1 (st1.getD M1 0)) 0 := by
      by_cases hc : (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hS2pos⟩ | hrem0
        · have hS2ne : S2.Nonempty := Finset.card_pos.mp hS2pos
          have hS1ne : S1.Nonempty := hS2ne.mono hS21
          let ys2 := Classical.choose (Finset.exists_max_image S2 wY hS2ne)
          have hys2 := Classical.choose_spec (Finset.exists_max_image S2 wY hS2ne)
          have hys2M : wY ys2 = M1 := by simpa [M2, dif_pos hS2ne, ys2] using hMeq
          calc (∑ y ∈ P1, costY y)
              ≤ ∑ _ ∈ P1, env.getD (min M1 (st1.getD M1 0)) 0 :=
                Finset.sum_le_sum fun y hy => (hcost y).trans (hmono _ _
                  (le_min (by simp only [M1, dif_pos hS1ne]; exact (Classical.choose_spec (Finset.exists_max_image S1 wY hS1ne)).2 y (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1)
                          (hys2M ▸ hsame1 ys2 (hS21 hys2.1) y (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
                            (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (h ▸ hys2.1))))
                  (le_trans (min_le_left _ _) (hM1_le.trans (hwY y0))))
            _ = ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0 := by simp [hc1]
        · have h0 : P1 = ∅ := Finset.card_eq_zero.mp (by omega); rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hP1pos : P1.card > 0 := by omega
        have hP1sub : P1 ⊆ S1 := Finset.sdiff_subset.trans Finset.sdiff_subset
        have h := sum_subset_diff_le hcost hmono hwY S1 P1 hP1sub hsame1 M1 (hM1_le.trans (hwY y0))
          (fun y hy => by have hne : S1.Nonempty := ⟨y, hy⟩; simp only [M1, dif_pos hne]; exact (Classical.choose_spec (Finset.exists_max_image S1 wY hne)).2 y hy)
          (fun hne => ⟨Classical.choose (Finset.exists_max_image S1 wY hne), (Classical.choose_spec (Finset.exists_max_image S1 wY hne)).1, by simp [M1, dif_pos hne]⟩)
        rw [if_pos hP1pos, hc1] at h; exact h
    have hb0 : (∑ y ∈ P0, costY y) ≤
        if (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0 then
          ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0
        else env.getD (wY y0) 0 + ((big - S1.card) - DY0.card - 1) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 := by
      by_cases hc : (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0
      · rw [if_pos hc]
        rcases hc with ⟨hMeq, hS1pos⟩ | hrem0
        · have hS1ne : S1.Nonempty := Finset.card_pos.mp hS1pos
          let ys1 := Classical.choose (Finset.exists_max_image S1 wY hS1ne)
          have hys1 := Classical.choose_spec (Finset.exists_max_image S1 wY hS1ne)
          have hys1M : wY ys1 = wY y0 := by simpa [M1, dif_pos hS1ne, ys1] using hMeq
          calc (∑ y ∈ P0, costY y)
              ≤ ∑ _ ∈ P0, env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 :=
                Finset.sum_le_sum fun y hy => (hcost y).trans (hmono _ _
                  (le_min (hy0 y) (hys1M ▸ hsameY ys1 y (fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (h ▸ hys1.1))))
                  (le_trans (min_le_left _ _) (hwY y0)))
            _ = ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0 := by simp [hc0]
        · have h0 : P0 = ∅ := Finset.card_eq_zero.mp (by omega); rw [h0]; simp [hrem0]
      · rw [if_neg hc]
        have hP0pos : P0.card > 0 := by omega
        have h := sum_subset_diff_le hcost hmono hwY Finset.univ P0 (Finset.subset_univ _)
          (fun y1 _ y2 _ h => hsameY y1 y2 h) (wY y0) (hwY y0) (fun y _ => hy0 y) (fun _ => ⟨y0, Finset.mem_univ _, rfl⟩)
        rw [if_pos hP0pos, hc0] at h; exact h
    have hDY2_le : DY2.card ≤ min DY.card S2.card := le_min (Finset.card_le_card Finset.inter_subset_right) (Finset.card_le_card Finset.inter_subset_left)
    have hDY1_le : DY1.card ≤ min (DY.card - DY2.card) (S1.card - S2.card) := by
      refine le_min (by omega) ?_
      have h1 := Finset.card_le_card (Finset.inter_subset_left : DY1 ⊆ S1 \ S2)
      rw [Finset.card_sdiff_of_subset hS21] at h1; exact h1
    have hDY0_le : DY0.card ≤ big - S1.card := by
      have h1 := Finset.card_le_card (Finset.inter_subset_left : DY0 ⊆ Finset.univ \ S1)
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S1), Finset.card_univ, Fintype.card_fin] at h1; exact h1
    let body : ℕ → ℕ → ℕ := fun dy2 dy1 =>
      let dy0 := (DY.card - dy2) - dy1
      let n2 := S2.card - dy2
      let n1 := (S1.card - S2.card) - dy1
      let n0 := (big - S1.card) - dy0
      (if n2 > 0 then env.getD M2 0 + (n2 - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0) +
      (if (M2 = M1 ∧ S2.card > 0) ∨ n1 = 0 then n1 * env.getD (min M1 (st1.getD M1 0)) 0
       else env.getD M1 0 + (n1 - 1) * env.getD (min M1 (st1.getD M1 0)) 0) +
      (if (M1 = wY y0 ∧ S1.card > 0) ∨ n0 = 0 then n0 * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0
       else env.getD (wY y0) 0 + (n0 - 1) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0)
    have hinner_mono : ∀ dy2 acc dy1, acc ≤ if (DY.card - dy2) - dy1 ≤ big - S1.card then max acc (body dy2 dy1) else acc := by
      intro dy2 acc dy1; dsimp only [body]
      by_cases h : (DY.card - dy2) - dy1 ≤ big - S1.card
      · simp only [if_pos h]; exact le_max_left _ _
      · simp only [if_neg h]; exact le_refl acc
    have houter_mono : ∀ acc dy2, acc ≤ (List.range (min (DY.card - dy2) (S1.card - S2.card) + 1)).foldl
        (fun acc2 dy1 => if (DY.card - dy2) - dy1 ≤ big - S1.card then max acc2 (body dy2 dy1) else acc2) acc :=
      fun acc dy2 => foldMaxMono _ _ (hinner_mono dy2) acc
    have h2 : ∀ acc, body DY2.card DY1.card ≤ (List.range (min (DY.card - DY2.card) (S1.card - S2.card) + 1)).foldl
        (fun acc2 dy1 => if (DY.card - DY2.card) - dy1 ≤ big - S1.card then max acc2 (body DY2.card dy1) else acc2) acc := by
      intro acc
      have := foldMaxMem (List.range (min (DY.card - DY2.card) (S1.card - S2.card) + 1))
        (fun acc2 dy1 => if (DY.card - DY2.card) - dy1 ≤ big - S1.card then max acc2 (body DY2.card dy1) else acc2)
        (fun dy1 => if dy1 = DY1.card then body DY2.card DY1.card else 0)
        (hinner_mono DY2.card)
        (fun a dy1 => by
          by_cases h : dy1 = DY1.card
          · subst h; have hd0 : (DY.card - DY2.card) - DY1.card = DY0.card := by omega
            simp only [hd0, if_pos hDY0_le, if_pos rfl]; exact le_max_right _ _
          · simp [h])
        acc (List.mem_range.mpr (by omega : DY1.card < min (DY.card - DY2.card) (S1.card - S2.card) + 1))
      simpa using this
    have h1 := foldMaxMem (List.range (min DY.card S2.card + 1))
      (fun acc1 dy2 => (List.range (min (DY.card - dy2) (S1.card - S2.card) + 1)).foldl
        (fun acc2 dy1 => if (DY.card - dy2) - dy1 ≤ big - S1.card then max acc2 (body dy2 dy1) else acc2) acc1)
      (fun dy2 => if dy2 = DY2.card then body DY2.card DY1.card else 0)
      houter_mono
      (fun a dy2 => by
        by_cases h : dy2 = DY2.card
        · subst h; simp only [if_pos rfl]; exact h2 a
        · simp [h])
      0 (List.mem_range.mpr (by omega : DY2.card < min DY.card S2.card + 1))
    have hd0 : (DY.card - DY2.card) - DY1.card = DY0.card := by omega
    have hbody_eq : body DY2.card DY1.card =
        (if S2.card - DY2.card > 0 then env.getD M2 0 + (S2.card - DY2.card - 1) * env.getD (min M2 (st2.getD M2 0)) 0 else 0) +
        (if (M2 = M1 ∧ S2.card > 0) ∨ (S1.card - S2.card) - DY1.card = 0 then ((S1.card - S2.card) - DY1.card) * env.getD (min M1 (st1.getD M1 0)) 0
         else env.getD M1 0 + ((S1.card - S2.card) - DY1.card - 1) * env.getD (min M1 (st1.getD M1 0)) 0) +
        (if (M1 = wY y0 ∧ S1.card > 0) ∨ (big - S1.card) - DY0.card = 0 then ((big - S1.card) - DY0.card) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0
         else env.getD (wY y0) 0 + ((big - S1.card) - DY0.card - 1) * env.getD (min (wY y0) (stY.getD (wY y0) 0)) 0) := by
      dsimp only [body]; simp only [hd0]
    rw [if_pos rfl] at h1
    have hsum_le : (∑ y ∈ Finset.univ \ DY, costY y) ≤ body DY2.card DY1.card := by rw [hbody_eq]; omega
    exact hsum_le.trans h1
  · have h := sum_oj_cap_le hcost hmono hwY hsameY y0 hy0
      (Finset.univ.filter fun y : Fin big => H.Adj (Sum.inl x0) (Sum.inr y)) (hdegA x0) ojMA
      (fun y hy => hoj y (Finset.mem_filter.mp hy).2) DY
    simpa [Fintype.card_fin] using h
/-- Soundness of `checkSwSplitTernaryLe`! -/
private lemma sum_cost_le_of_checkSwSplitTernary {s big delta W0 req_max cap : ℕ}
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
    (hchk : checkSwSplitTernaryLe s big SA.card S1.card S2.card delta W0 req_max fullS env stA stY oa oj_cap stA_in st1 st2 cap = true) :
    (∑ x ∈ Finset.univ \ DA, costA x) + (∑ y ∈ Finset.univ \ DY, costY y) ≤ cap := by
  have hneA : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
  have hneY : (Finset.univ : Finset (Fin big)).Nonempty := ⟨⟨0, hbig_pos⟩, Finset.mem_univ _⟩
  obtain ⟨x0, _, hx0⟩ := Finset.exists_max_image Finset.univ wA hneA
  obtain ⟨y0, _, hy0⟩ := Finset.exists_max_image Finset.univ wY hneY
  have hreqM : req_max ≤ max (wA x0) (wY y0) := by
    rcases hreq with rfl | ⟨x, hx⟩ | ⟨y, hy⟩
    · omega
    · exact le_trans hx (le_trans (hx0 x (Finset.mem_univ _)) (le_max_left _ _))
    · exact le_trans hy (le_trans (hy0 y (Finset.mem_univ _)) (le_max_right _ _))
  have hopp0 := hopp x0 y0
  let MSA := if hne : SA.Nonempty then wA (Classical.choose (Finset.exists_max_image SA wA hne)) else 0
  let M1 := if hne : S1.Nonempty then wY (Classical.choose (Finset.exists_max_image S1 wY hne)) else 0
  let M2 := if hne : S2.Nonempty then wY (Classical.choose (Finset.exists_max_image S2 wY hne)) else 0
  have hMSA_le : MSA ≤ wA x0 := by
    dsimp only [MSA]; split_ifs
    · exact hx0 _ (Finset.mem_univ _)
    · omega
  have hM1_le : M1 ≤ wY y0 := by
    dsimp only [M1]; split_ifs
    · exact hy0 _ (Finset.mem_univ _)
    · omega
  have hM2_le : M2 ≤ M1 := by
    dsimp only [M2, M1]; split_ifs with h2 h1
    · exact (Classical.choose_spec (Finset.exists_max_image S1 wY h1)).2 _ (hS21 (Classical.choose_spec (Finset.exists_max_image S2 wY h2)).1)
    · exact False.elim (h1 (h2.mono hS21))
    · omega
    · omega
  have hsumA := sum_sideA_le_sideABound hdegB env stA stA_in hcostA hmono hwA hsameA SA hsameSA x0 (fun x => hx0 x (Finset.mem_univ _))
    y0 (oj_cap.getD (wY y0) W0) (fun x hadj => (hoj x y0 hadj).2) DA
  have hsumY := sum_sideY_le_sideYBoundTernary hdegA env stY st1 st2 hcostY hmono hwY hsameY S1 S2 hS21 hsame1 hsame2
    y0 (fun y => hy0 y (Finset.mem_univ _)) x0 (oj_cap.getD (wA x0) W0) (fun y hadj => (hoj x0 y hadj).1) DY
  have hDA_le : DA.card ≤ min 2 s := le_min (by omega) ((Finset.card_le_univ DA).trans (by simp))
  have hDY_le : DY.card ≤ big := (Finset.card_le_univ DY).trans (by simp)
  have hDY_eq : 2 - DA.card = DY.card := by omega
  unfold checkSwSplitTernaryLe at hchk
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk (wA x0) (List.mem_range.mpr (by have := hwA x0; omega)))
    (wY y0) (List.mem_range.mpr (by have := hwY y0; omega))
  rw [if_pos ⟨hreqM, hopp0.1, hopp0.2⟩] at h1
  have h2 := List.all_eq_true.mp h1 DA.card (List.mem_range.mpr (by omega))
  rw [if_pos (by omega)] at h2
  have hMSA_mem : MSA ∈ (if SA.card = 0 then [0] else if SA.card = s then [wA x0] else List.range (wA x0 + 1)) := by
    by_cases h0 : SA.card = 0
    · rw [if_pos h0]; simp [MSA, Finset.card_eq_zero.mp h0]
    · rw [if_neg h0]
      by_cases hu : SA.card = s
      · rw [if_pos hu]; simp only [List.mem_singleton]
        have hSAu : SA = Finset.univ := Finset.eq_univ_of_card SA (by simp; omega)
        have hSAne : SA.Nonempty := Finset.card_pos.mp (by omega)
        have hge : wA x0 ≤ MSA := by
          dsimp only [MSA]; rw [dif_pos hSAne]
          exact (Classical.choose_spec (Finset.exists_max_image SA wA hSAne)).2 x0 (hSAu ▸ Finset.mem_univ x0)
        omega
      · rw [if_neg hu]; exact List.mem_range.mpr (by omega)
  have hM1_mem : M1 ∈ (if S1.card = 0 then [0] else if S1.card = big then [wY y0] else List.range (wY y0 + 1)) := by
    by_cases h0 : S1.card = 0
    · rw [if_pos h0]; simp [M1, Finset.card_eq_zero.mp h0]
    · rw [if_neg h0]
      by_cases hu : S1.card = big
      · rw [if_pos hu]; simp only [List.mem_singleton]
        have hS1u : S1 = Finset.univ := Finset.eq_univ_of_card S1 (by simp; omega)
        have hS1ne : S1.Nonempty := Finset.card_pos.mp (by omega)
        have hge : wY y0 ≤ M1 := by
          dsimp only [M1]; rw [dif_pos hS1ne]
          exact (Classical.choose_spec (Finset.exists_max_image S1 wY hS1ne)).2 y0 (hS1u ▸ Finset.mem_univ y0)
        omega
      · rw [if_neg hu]; exact List.mem_range.mpr (by omega)
  have hM2_mem : M2 ∈ (if S2.card = 0 then [0] else if S2.card = S1.card then [M1] else List.range (M1 + 1)) := by
    by_cases h0 : S2.card = 0
    · rw [if_pos h0]; simp [M2, Finset.card_eq_zero.mp h0]
    · rw [if_neg h0]
      by_cases heq : S2.card = S1.card
      · rw [if_pos heq]; simp only [List.mem_singleton]
        have hS2eq : S2 = S1 := Finset.eq_of_subset_of_card_le hS21 (by omega)
        subst hS2eq; rfl
      · rw [if_neg heq]; exact List.mem_range.mpr (by omega)
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 MSA hMSA_mem) M1 hM1_mem) M2 hM2_mem
  have hcond : (!fullS || SA.card = 0 || S2.card = 0 || (M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0)) = true := by
    by_cases hnf : (!fullS || SA.card = 0 || S2.card = 0) = true
    · rw [hnf]; rfl
    · have hfull_t : fullS = true := by cases fullS <;> simp at hnf ⊢
      simp only [hfull_t, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, not_or] at hnf
      have hSA_pos : 0 < SA.card := by omega
      have hS2_pos : 0 < S2.card := by omega
      have hSAne : SA.Nonempty := Finset.card_pos.mp hSA_pos
      have hS2ne : S2.Nonempty := Finset.card_pos.mp hS2_pos
      have hfull_oj : M2 ≤ oj_cap.getD MSA W0 ∧ MSA ≤ oj_cap.getD M2 W0 := by
        let xs0 := Classical.choose (Finset.exists_max_image SA wA hSAne)
        let ys2 := Classical.choose (Finset.exists_max_image S2 wY hS2ne)
        have hxs0 := (Classical.choose_spec (Finset.exists_max_image SA wA hSAne)).1
        have hys2 := (Classical.choose_spec (Finset.exists_max_image S2 wY hS2ne)).1
        have hadj := hfullS hfull_t xs0 hxs0 ys2 hys2
        simpa [MSA, M2, dif_pos hSAne, dif_pos hS2ne, xs0, ys2] using hoj xs0 ys2 hadj
      rw [Bool.or_eq_true]; exact Or.inr (decide_eq_true hfull_oj)
  rw [if_pos hcond, decide_eq_true_eq, hDY_eq] at h3
  exact (Nat.add_le_add hsumA hsumY).trans h3

end H12R1CherryEng

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 :=
  ⟨@H12R1CherryEng.peel_degen_bip,
   @H12R1CherryEng.two_conn_of_deg_gt_half,
   @H12R1CherryEng.complete_bip_paths_right,
   @H12R1CherryEng.complete_bip_paths_left,
   @H12R1CherryEng.zipper_q1,
   @H12R1CherryEng.sum_cost_le_of_checkSwSplitTernary⟩
