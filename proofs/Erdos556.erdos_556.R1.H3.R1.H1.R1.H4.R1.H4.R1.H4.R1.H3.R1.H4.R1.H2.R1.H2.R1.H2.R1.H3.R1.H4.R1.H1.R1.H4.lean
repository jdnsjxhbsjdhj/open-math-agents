import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1

namespace H10R1Ch_H4_H1_H4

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

private def eC10_11 (m d W0 : ℕ) : ℕ :=
  if m = 10 ∧ d = 1 ∧ W0 = 3 then 49
  else if m = 10 ∧ d = 1 ∧ W0 = 4 then 43
  else if m = 10 ∧ d = 1 ∧ W0 = 5 then 39
  else if m = 10 ∧ d = 2 ∧ W0 = 3 then 40
  else if m = 10 ∧ d = 2 ∧ W0 = 4 then 36
  else if m = 11 ∧ d = 1 ∧ W0 = 2 then 71
  else if m = 11 ∧ d = 1 ∧ W0 = 3 then 60
  else if m = 11 ∧ d = 1 ∧ W0 = 4 then 52
  else if m = 11 ∧ d = 1 ∧ W0 = 5 then 44
  else if m = 11 ∧ d = 1 ∧ W0 = 6 then 42
  else if m = 11 ∧ d = 2 ∧ W0 = 3 then 50
  else if m = 11 ∧ d = 2 ∧ W0 = 4 then 43
  else if m = 11 ∧ d = 2 ∧ W0 = 5 then 26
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

private def isCherry10_11 (m d W0 : ℕ) : Bool :=
  (m == 10 && ((d == 1 && (W0 == 2 || W0 == 3 || W0 == 4 || W0 == 5)) ||
               (d == 2 && W0 == 4) || (d == 3 && W0 == 4))) ||
  (m == 11 && ((d == 1 && (W0 == 2 || W0 == 4 || W0 == 5 || W0 == 6)) ||
               (d == 3 && W0 == 4)))

private def pred11b1 (d W0 : ℕ) : Bool := d == 1 && W0 == 6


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
private def checkDfreeTree (L d : ℕ) (dfC : List (List ℕ)) : ℕ → ℕ → Bool
  | 0, hi => if isDfreeMask L d hi then dfC.any (fun c => c.contains hi) else true
  | k + 1, hi =>
    checkDfreeTree L d dfC k (2 * hi) &&
    (if (List.range d).all (fun j => if k + (j + 2) < L then (((2 * hi + 1) >>> (j + 2)) &&& 1) == 0 else true)
     then checkDfreeTree L d dfC k (2 * hi + 1)
     else true)
private lemma shiftRight_succ_eq_div2 (mk k : ℕ) : mk >>> (k + 1) = (mk >>> k) / 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
private lemma shiftRight_add_eq (mk k t : ℕ) : (mk >>> k) >>> t = mk >>> (k + t) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]
private lemma checkDfreeTree_sound (L d : ℕ) (dfC : List (List ℕ)) :
    ∀ (k hi : ℕ), k ≤ L → checkDfreeTree L d dfC k hi = true →
      ∀ mk : ℕ, mk >>> k = hi → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c := by
  intro k; induction k with
  | zero =>
    intro hi _ hchk mk hmk hdf
    simp only [Nat.shiftRight_zero] at hmk
    subst hmk
    unfold checkDfreeTree at hchk
    rw [if_pos hdf, List.any_eq_true] at hchk
    obtain ⟨c, hc, hmc⟩ := hchk
    exact ⟨c, hc, List.contains_iff_mem.mp hmc⟩
  | succ k ih =>
    intro hi hk hchk mk hmk hdf
    unfold checkDfreeTree at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨h0, h1⟩
    have hdiv : (mk >>> k) / 2 = hi := by rw [← shiftRight_succ_eq_div2, hmk]
    rcases Nat.mod_two_eq_zero_or_one (mk >>> k) with hm0 | hm1
    · have hq : mk >>> k = 2 * hi := by omega
      exact ih (2 * hi) (by omega) h0 mk hq hdf
    · have hq : mk >>> k = 2 * hi + 1 := by omega
      have hcan : (List.range d).all (fun j =>
          if k + (j + 2) < L then (((2 * hi + 1) >>> (j + 2)) &&& 1) == 0 else true) = true := by
        rw [List.all_eq_true]
        intro j hj; rw [List.mem_range] at hj
        split_ifs with hlt
        · unfold isDfreeMask at hdf
          have hx := List.all_eq_true.mp hdf k (List.mem_range.mpr (by omega))
          have hbit : ((mk >>> k) &&& 1 == 1) = true := by
            rw [Nat.and_one_is_mod, hm1]; rfl
          rw [if_pos hbit] at hx
          have hjx := List.all_eq_true.mp hx j (List.mem_range.mpr hj)
          dsimp only at hjx
          rw [Nat.mod_eq_of_lt hlt] at hjx
          rw [← hq, shiftRight_add_eq]
          exact hjx
        · rfl
      rw [if_pos hcan] at h1
      exact ih (2 * hi + 1) (by omega) h1 mk hq hdf
private lemma dfree_cover_of_tree (L d : ℕ) (dfC : List (List ℕ))
    (hchk : checkDfreeTree L d dfC L 0 = true) :
    ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c := by
  intro mk hlt hdf
  have hsh : mk >>> L = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.shiftLeft_eq, one_mul] at hlt
    exact Nat.div_eq_of_lt hlt
  exact checkDfreeTree_sound L d dfC L 0 (le_refl L) hchk mk hsh hdf
/-- Constant-stack-depth kernel checker for `exactMaxT L d forb wS ≤ bound` using chunked `dfC`! -/
private lemma map_range_getD_eq (L : ℕ) (f : ℕ → Bool) (r : ℕ) (hr : r < L) :
    ((List.range L).map f).getD r false = f r := by
  simp [List.getD_eq_getElem?_getD, hr]
private def checkExactMaxTLe (L : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfC : List (List ℕ)) : Bool :=
  if L == 0 then true else
  let fb := (List.range L).map forb
  let sMasks := dfC.flatMap (fun cs => cs.filter (fun sm => popcntL L sm == wS && (wS == 0 || (sm &&& 1 == 1))))
  let tMasks := dfC.flatMap (fun ct => ct.filter (fun tm => Nat.blt bound (popcntL L tm)))
  sMasks.all fun sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    tMasks.all fun tm => (tm &&& allowedT) != tm
private lemma foldl_le_const {α : Type*} (l : List α) (f : ℕ → α → ℕ) (C : ℕ)
    (hf : ∀ acc x, x ∈ l → acc ≤ C → f acc x ≤ C) :
    ∀ init, init ≤ C → l.foldl f init ≤ C := by
  induction l with
  | nil => intro init h; exact h
  | cons hd tl ih =>
    intro init h
    exact ih (fun acc x hx => hf acc x (List.mem_cons_of_mem hd hx)) (f init hd) (hf init hd (List.mem_cons_self ..) h)
private lemma exactMaxT_le_of_check (L d : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfC : List (List ℕ))
    (hcov : ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hchk : checkExactMaxTLe L forb wS bound dfC = true) :
    exactMaxT L d forb wS ≤ bound := by
  unfold exactMaxT
  by_cases hL0 : L = 0
  · subst hL0
    have h0 : ∀ m : ℕ, popcntL 0 m = 0 := fun _ => rfl
    refine foldl_le_const _ _ bound (fun best sm _ hbest => ?_) 0 (Nat.zero_le bound)
    refine max_le hbest (foldl_le_const _ _ bound (fun b tm _ hb => ?_) 0 (Nat.zero_le bound))
    split_ifs
    · rw [h0]; exact max_le hb (Nat.zero_le bound)
    · exact hb
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    unfold checkExactMaxTLe at hchk
    have hbeq : (L == 0) = false := beq_false_of_ne hL0
    rw [hbeq] at hchk
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hchk
    let fb := (List.range L).map forb
    let sMasks := dfC.flatMap (fun cs => cs.filter (fun sm => popcntL L sm == wS && (wS == 0 || (sm &&& 1 == 1))))
    let tMasks := dfC.flatMap (fun ct => ct.filter (fun tm => Nat.blt bound (popcntL L tm)))
    let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
    have hall_sub : ∀ mk ∈ allDfree, ∃ c ∈ dfC, mk ∈ c := by
      intro mk hmk; rw [List.mem_filter, List.mem_range] at hmk
      exact hcov mk hmk.1 hmk.2
    have hfb_eq : ∀ s t : ℕ, fb.getD ((s + L - t) % L) false = forb ((s + L - t) % L) :=
      fun s t => map_range_getD_eq L forb _ (Nat.mod_lt _ hLpos)
    refine foldl_le_const _ _ bound (fun best sm hsm hbest => ?_) 0 (Nat.zero_le bound)
    rw [List.mem_filter] at hsm
    obtain ⟨cs, hcs, hsm_c⟩ := hall_sub sm hsm.1
    have hsm_in : sm ∈ sMasks := List.mem_flatMap.mpr ⟨cs, hcs, List.mem_filter.mpr ⟨hsm_c, hsm.2⟩⟩
    have h1 := List.all_eq_true.mp hchk sm hsm_in
    have hallow_eq :
        (List.range L).foldl (fun acc t =>
          let ok := (List.range L).all fun s =>
            if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true
          if ok then acc ||| (1 <<< t) else acc) 0 =
        (List.range L).foldl (fun acc t =>
          let ok := (List.range L).all fun s =>
            if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
          if ok then acc ||| (1 <<< t) else acc) 0 := by
      congr 1; funext acc t
      have hok_eq : ((List.range L).all fun s => if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true) =
          ((List.range L).all fun s => if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true) := by
        congr 1; funext s; simp only [hfb_eq]
      dsimp only; rw [hok_eq]
    rw [hallow_eq] at h1
    refine max_le hbest ?_
    refine foldl_le_const allDfree _ bound (fun b tm htm hb => ?_) 0 (Nat.zero_le bound)
    split_ifs with hok
    · by_cases hle : popcntL L tm ≤ bound
      · exact max_le hb hle
      · obtain ⟨ct, hct, htm_c⟩ := hall_sub tm htm
        have htm_in : tm ∈ tMasks :=
          List.mem_flatMap.mpr ⟨ct, hct, List.mem_filter.mpr ⟨htm_c, Nat.blt_eq.mpr (by omega)⟩⟩
        have h2 := List.all_eq_true.mp h1 tm htm_in
        exact absurd (beq_iff_eq.mp hok) (bne_iff_ne.mp h2)
    · exact hb
private def checkDfByW (L : ℕ) (dfC dfByW dfSByW : List (List ℕ)) : Bool :=
  dfC.all fun c => c.all fun mk =>
    let w := popcntL L mk
    (dfByW.getD w []).contains mk &&
    (if w == 0 || (mk &&& 1 == 1) then (dfSByW.getD w []).contains mk else true)
private lemma covByW_of_cov (L d : ℕ) (dfC dfByW dfSByW : List (List ℕ))
    (hcov : ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hchk : checkDfByW L dfC dfByW dfSByW = true) :
    ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true →
      mk ∈ dfByW.getD (popcntL L mk) [] ∧
      ((popcntL L mk == 0 || (mk &&& 1 == 1)) = true → mk ∈ dfSByW.getD (popcntL L mk) []) := by
  intro mk hlt hdf
  obtain ⟨c, hc, hmk⟩ := hcov mk hlt hdf
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk c hc) mk hmk
  rw [Bool.and_eq_true] at h1
  refine ⟨List.contains_iff_mem.mp h1.1, fun hcond => ?_⟩
  rw [if_pos hcond] at h1
  exact List.contains_iff_mem.mp h1.2
private lemma mem_flatten_drop_of_mem_getD {l : List (List ℕ)} {wt bound x : ℕ}
    (hgt : bound < wt) (hmem : x ∈ l.getD wt []) :
    x ∈ (l.drop (bound + 1)).flatten := by
  by_cases hlt : wt < l.length
  · have hget : l.getD wt [] = l[wt] := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget] at hmem
    refine List.mem_flatten.mpr ⟨l[wt], ?_, hmem⟩
    have hidx : wt - (bound + 1) < (l.drop (bound + 1)).length := by simp; omega
    have heq : (l.drop (bound + 1))[wt - (bound + 1)] = l[wt] := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← heq]
    exact List.getElem_mem hidx
  · have hget : l.getD wt [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ wt)]
    rw [hget] at hmem
    cases hmem
private def checkExactMaxTLeByW (L : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfByW dfSByW : List (List ℕ)) : Bool :=
  if L == 0 then true else
  let fb := (List.range L).map forb
  let sMasks := dfSByW.getD wS []
  let tMasks := (dfByW.drop (bound + 1)).flatten
  sMasks.all fun sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    tMasks.all fun tm => (tm &&& allowedT) != tm
private lemma exactMaxT_le_of_checkByW (L d : ℕ) (forb : ℕ → Bool) (wS bound : ℕ) (dfByW dfSByW : List (List ℕ))
    (hcovW : ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true →
      mk ∈ dfByW.getD (popcntL L mk) [] ∧
      ((popcntL L mk == 0 || (mk &&& 1 == 1)) = true → mk ∈ dfSByW.getD (popcntL L mk) []))
    (hchk : checkExactMaxTLeByW L forb wS bound dfByW dfSByW = true) :
    exactMaxT L d forb wS ≤ bound := by
  unfold exactMaxT
  by_cases hL0 : L = 0
  · subst hL0
    have h0 : ∀ m : ℕ, popcntL 0 m = 0 := fun _ => rfl
    refine foldl_le_const _ _ bound (fun best sm _ hbest => ?_) 0 (Nat.zero_le bound)
    refine max_le hbest (foldl_le_const _ _ bound (fun b tm _ hb => ?_) 0 (Nat.zero_le bound))
    split_ifs
    · rw [h0]; exact max_le hb (Nat.zero_le bound)
    · exact hb
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    unfold checkExactMaxTLeByW at hchk
    have hbeq : (L == 0) = false := beq_false_of_ne hL0
    rw [hbeq] at hchk
    dsimp only [Bool.false_eq_true, ↓reduceIte] at hchk
    let fb := (List.range L).map forb
    let sMasks := dfSByW.getD wS []
    let tMasks := (dfByW.drop (bound + 1)).flatten
    let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
    have hfb_eq : ∀ s t : ℕ, fb.getD ((s + L - t) % L) false = forb ((s + L - t) % L) :=
      fun s t => map_range_getD_eq L forb _ (Nat.mod_lt _ hLpos)
    refine foldl_le_const _ _ bound (fun best sm hsm hbest => ?_) 0 (Nat.zero_le bound)
    rw [List.mem_filter] at hsm
    rcases List.mem_filter.mp hsm.1 with ⟨hsm_r, hsm_df⟩
    have hsm_lt : sm < 1 <<< L := List.mem_range.mp hsm_r
    rcases Bool.and_eq_true _ _ |>.mp hsm.2 with ⟨hp_eq, hcond⟩
    have hp_val : popcntL L sm = wS := beq_iff_eq.mp hp_eq
    have hsm_in : sm ∈ sMasks := by
      have h2 := (hcovW sm hsm_lt hsm_df).2 (by rw [hp_val]; exact hcond)
      rw [hp_val] at h2; exact h2
    have h1 := List.all_eq_true.mp hchk sm hsm_in
    have hallow_eq :
        (List.range L).foldl (fun acc t =>
          let ok := (List.range L).all fun s =>
            if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true
          if ok then acc ||| (1 <<< t) else acc) 0 =
        (List.range L).foldl (fun acc t =>
          let ok := (List.range L).all fun s =>
            if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
          if ok then acc ||| (1 <<< t) else acc) 0 := by
      congr 1; funext acc t
      have hok_eq : ((List.range L).all fun s => if (sm >>> s) &&& 1 == 1 then !(fb.getD ((s + L - t) % L) false) else true) =
          ((List.range L).all fun s => if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true) := by
        congr 1; funext s; simp only [hfb_eq]
      dsimp only; rw [hok_eq]
    rw [hallow_eq] at h1
    refine max_le hbest ?_
    refine foldl_le_const allDfree _ bound (fun b tm htm hb => ?_) 0 (Nat.zero_le bound)
    split_ifs with hok
    · by_cases hle : popcntL L tm ≤ bound
      · exact max_le hb hle
      · rcases List.mem_filter.mp htm with ⟨htm_r, htm_df⟩
        have htm_in : tm ∈ tMasks :=
          mem_flatten_drop_of_mem_getD (by omega) (hcovW tm (List.mem_range.mp htm_r) htm_df).1
        have h2 := List.all_eq_true.mp h1 tm htm_in
        exact absurd (beq_iff_eq.mp hok) (bne_iff_ne.mp h2)
    · exact hb
private def checkSameTradeTableFastByW (m d W k l0_min l0_max : ℕ) (dfByW dfSByW : List (List ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    if W ≤ tbl.getD wS 0 then true
    else
      (List.range (l0_max + 1 - l0_min)).all fun di =>
        let l0 := l0_min + di
        let L := m + d
        let forb : ℕ → Bool := fun r =>
          (List.range d).any fun dh =>
            let h := m + dh
            (List.range k).any fun j =>
              let len := l0 + j
              decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
        checkExactMaxTLeByW L forb wS (tbl.getD wS 0) dfByW dfSByW
private lemma checkSameTradeTable_of_fastByW (m d W k l0_min l0_max : ℕ) (dfByW dfSByW : List (List ℕ)) (tbl : List ℕ)
    (hcovW : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true →
      mk ∈ dfByW.getD (popcntL (m + d) mk) [] ∧
      ((popcntL (m + d) mk == 0 || (mk &&& 1 == 1)) = true → mk ∈ dfSByW.getD (popcntL (m + d) mk) []))
    (hfast : checkSameTradeTableFastByW m d W k l0_min l0_max dfByW dfSByW tbl = true) :
    checkSameTradeTable m d W k l0_min l0_max tbl = true := by
  unfold checkSameTradeTable
  rw [List.all_eq_true]; intro wS hwS
  rw [List.all_eq_true]; intro di hdi
  rw [decide_eq_true_eq]
  have hf := List.all_eq_true.mp hfast wS hwS
  by_cases hW : W ≤ tbl.getD wS 0
  · exact (min_le_left _ _).trans hW
  · rw [if_neg hW] at hf
    have h1 := List.all_eq_true.mp hf di hdi
    exact (min_le_right _ _).trans (exactMaxT_le_of_checkByW (m + d) d _ wS (tbl.getD wS 0) dfByW dfSByW hcovW h1)
private def checkOppTradeTableFastByW (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfByW dfSByW : List (List ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    if W ≤ tbl.getD wS 0 then true
    else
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
        checkExactMaxTLeByW L forb wS (tbl.getD wS 0) dfByW dfSByW &&
        checkExactMaxTLeByW L (fun r => forb ((L - r) % L)) wS (tbl.getD wS 0) dfByW dfSByW
private lemma checkOppTradeTable_of_fastByW (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfByW dfSByW : List (List ℕ)) (tbl : List ℕ)
    (hcovW : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true →
      mk ∈ dfByW.getD (popcntL (m + d) mk) [] ∧
      ((popcntL (m + d) mk == 0 || (mk &&& 1 == 1)) = true → mk ∈ dfSByW.getD (popcntL (m + d) mk) []))
    (hfast : checkOppTradeTableFastByW m d W k l0_min l0_max hasEdge dfByW dfSByW tbl = true) :
    checkOppTradeTable m d W k l0_min l0_max hasEdge tbl = true := by
  unfold checkOppTradeTable
  rw [List.all_eq_true]; intro wS hwS
  rw [List.all_eq_true]; intro di hdi
  rw [decide_eq_true_eq]
  have hf := List.all_eq_true.mp hfast wS hwS
  by_cases hW : W ≤ tbl.getD wS 0
  · exact ⟨(min_le_left _ _).trans hW, (min_le_left _ _).trans hW⟩
  · rw [if_neg hW] at hf
    have h1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hf di hdi)
    exact ⟨(min_le_right _ _).trans (exactMaxT_le_of_checkByW (m + d) d _ wS (tbl.getD wS 0) dfByW dfSByW hcovW h1.1),
           (min_le_right _ _).trans (exactMaxT_le_of_checkByW (m + d) d _ wS (tbl.getD wS 0) dfByW dfSByW hcovW h1.2)⟩
private def checkSameTradeTableFast (m d W k l0_min l0_max : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    if W ≤ tbl.getD wS 0 then true
    else
      (List.range (l0_max + 1 - l0_min)).all fun di =>
        let l0 := l0_min + di
        let L := m + d
        let forb : ℕ → Bool := fun r =>
          (List.range d).any fun dh =>
            let h := m + dh
            (List.range k).any fun j =>
              let len := l0 + j
              decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
        checkExactMaxTLe L forb wS (tbl.getD wS 0) dfC
private lemma checkSameTradeTable_of_fast (m d W k l0_min l0_max : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ)
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkSameTradeTableFast m d W k l0_min l0_max dfC tbl = true) :
    checkSameTradeTable m d W k l0_min l0_max tbl = true := by
  unfold checkSameTradeTable
  rw [List.all_eq_true]; intro wS hwS
  rw [List.all_eq_true]; intro di hdi
  rw [decide_eq_true_eq]
  have hf := List.all_eq_true.mp hfast wS hwS
  by_cases hW : W ≤ tbl.getD wS 0
  · exact (min_le_left _ _).trans hW
  · rw [if_neg hW] at hf
    have h1 := List.all_eq_true.mp hf di hdi
    exact (min_le_right _ _).trans (exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov h1)
private def checkOppTradeTableFast (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    if W ≤ tbl.getD wS 0 then true
    else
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
        checkExactMaxTLe L forb wS (tbl.getD wS 0) dfC &&
        checkExactMaxTLe L (fun r => forb ((L - r) % L)) wS (tbl.getD wS 0) dfC
private lemma checkOppTradeTable_of_fast (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (dfC : List (List ℕ)) (tbl : List ℕ)
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkOppTradeTableFast m d W k l0_min l0_max hasEdge dfC tbl = true) :
    checkOppTradeTable m d W k l0_min l0_max hasEdge tbl = true := by
  unfold checkOppTradeTable
  rw [List.all_eq_true]; intro wS hwS
  rw [List.all_eq_true]; intro di hdi
  rw [decide_eq_true_eq]
  have hf := List.all_eq_true.mp hfast wS hwS
  by_cases hW : W ≤ tbl.getD wS 0
  · exact ⟨(min_le_left _ _).trans hW, (min_le_left _ _).trans hW⟩
  · rw [if_neg hW] at hf
    have h1 := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hf di hdi)
    exact ⟨(min_le_right _ _).trans (exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov h1.1),
           (min_le_right _ _).trans (exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov h1.2)⟩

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
private def checkK23Forb (m d w0 : ℕ) : Bool :=
  let L := m + d
  let forb : ℕ → Bool := fun r =>
    (List.range d).any fun dh =>
      let h := m + dh
      decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
  decide (exactMaxT L d forb w0 < w0)
private def checkK23ForbFast (m d w0 : ℕ) (dfC : List (List ℕ)) : Bool :=
  if w0 = 0 then false
  else
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
    checkExactMaxTLe L forb w0 (w0 - 1) dfC
private lemma checkK23Forb_of_fast (m d w0 : ℕ) (dfC : List (List ℕ))
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkK23ForbFast m d w0 dfC = true) :
    checkK23Forb m d w0 = true := by
  unfold checkK23ForbFast at hfast
  by_cases h0 : w0 = 0
  · rw [if_pos h0] at hfast; cases hfast
  · rw [if_neg h0] at hfast
    unfold checkK23Forb; rw [decide_eq_true_eq]
    have hle := exactMaxT_le_of_check (m + d) d _ w0 (w0 - 1) dfC hcov hfast
    omega
/-- Zarankiewicz `K_{2, 3}` double-counting lemma: if `checkK23Forb m d w0 = true`, then for any
subset `S` on one side of `K` with `∀ x ∈ S, w x = w0 ∧ delta ≤ deg_K(x)` and `N = N_K(S)`,
we have `delta * (delta - 1) * S.card ≤ 2 * N.card * (N.card - 1)` (for `delta = 4`: `6 * S.card ≤ N.card * (N.card - 1)`!). -/
private lemma zarankiewicz_k23_bound {a b m d w0 delta : ℕ}
    {R : SimpleGraph (Fin a ⊕ Fin b)} {w : Fin a ⊕ Fin b → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (htrade : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (m + d) d forb (w x))
    (hchk : checkK23Forb m d w0 = true)
    (S N : Finset (Fin a ⊕ Fin b))
    (hSside : ∀ x ∈ S, ∀ y ∈ S, x.isLeft = y.isLeft)
    (hSw : ∀ x ∈ S, w x = w0)
    (hSdeg : ∀ x ∈ S, delta ≤ (N.filter (R.Adj x)).card) :
    delta * (delta - 1) * S.card ≤ 2 * N.card * (N.card - 1) := by
  have hno3 : ∀ z1 ∈ N, ∀ z2 ∈ N, z1 ≠ z2 →
      (S.filter fun x => R.Adj x z1 ∧ R.Adj x z2).card ≤ 2 := by
    intro z1 _ z2 _ hz12
    by_contra hgt; push_neg at hgt
    obtain ⟨x1, hx1, x2, hx2, x3, hx3, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
    rw [Finset.mem_filter] at hx1 hx2 hx3
    have hneq_z : ∀ x ∈ S, x ≠ z1 ∧ x ≠ z2 := fun x hx => by
      have hsame := hSside x hx x1 hx1.1
      constructor
      · intro h; subst h; rcases hRb x1 x hx1.2.1 with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> cases x1 <;> cases x <;> simp at hl hr hsame
      · intro h; subst h; rcases hRb x1 x hx1.2.2 with ⟨hl, hr⟩ | ⟨hr, hl⟩ <;> cases x1 <;> cases x <;> simp at hl hr hsame
    have hP1 : ∃ P : R.Walk x1 x2, P.IsPath ∧ P.length = 2 * 1 := by
      refine ⟨SimpleGraph.Walk.cons hx1.2.1 (SimpleGraph.Walk.cons hx2.2.1.symm SimpleGraph.Walk.nil), ?_, rfl⟩
      simp [SimpleGraph.Walk.isPath_def, hx1.2.1.ne, hx2.2.1.ne.symm, h12]
    have hP2 : ∃ P : R.Walk x1 x2, P.IsPath ∧ P.length = 2 * 2 := by
      refine ⟨SimpleGraph.Walk.cons hx1.2.1 (SimpleGraph.Walk.cons hx3.2.1.symm
        (SimpleGraph.Walk.cons hx3.2.2 (SimpleGraph.Walk.cons hx2.2.2.symm SimpleGraph.Walk.nil))), ?_, rfl⟩
      have h1z1 := (hneq_z x1 hx1.1).1; have h1z2 := (hneq_z x1 hx1.1).2
      have h2z1 := (hneq_z x2 hx2.1).1; have h2z2 := (hneq_z x2 hx2.1).2
      have h3z1 := (hneq_z x3 hx3.1).1; have h3z2 := (hneq_z x3 hx3.1).2
      simp [SimpleGraph.Walk.isPath_def, h12, h13, h23, h12.symm, h13.symm, h23.symm, hz12, h1z1, h1z2, h2z1, h2z2, h3z1, h3z2,
        h1z1.symm, h1z2.symm, h2z1.symm, h2z2.symm, h3z1.symm, h3z2.symm, hz12.symm]
    let L := m + d
    let forb : ℕ → Bool := fun r =>
      (List.range d).any fun dh =>
        let h := m + dh
        decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h ∨ 2 + r + 1 = h ∨ 2 + (L - r) + 1 = h)
    have hle : w x2 ≤ exactMaxT L d forb (w x1) := by
      refine htrade x1 x2 h12 (hSside x1 hx1.1 x2 hx2.1) forb ?_
      intro r _ hfr; dsimp only [forb] at hfr
      rw [List.any_eq_true] at hfr; obtain ⟨dh, hdh, hdec⟩ := hfr; rw [List.mem_range] at hdh
      rw [decide_eq_true_eq] at hdec
      rcases hdec with h1 | h1 | h2 | h2
      · exact ⟨m + dh, by omega, by omega, 1, le_refl 1, Or.inl h1, hP1⟩
      · exact ⟨m + dh, by omega, by omega, 1, le_refl 1, Or.inr h1, hP1⟩
      · exact ⟨m + dh, by omega, by omega, 2, by omega, Or.inl h2, hP2⟩
      · exact ⟨m + dh, by omega, by omega, 2, by omega, Or.inr h2, hP2⟩
    rw [hSw x1 hx1.1, hSw x2 hx2.1] at hle
    have hlt := decide_eq_true_eq.mp hchk
    dsimp only [L, forb] at hle hlt; omega
  let T := (S ×ˢ N.offDiag).filter fun t => R.Adj t.1 t.2.1 ∧ R.Adj t.1 t.2.2
  have hlower : delta * (delta - 1) * S.card ≤ T.card := by
    have h1 : T.card = ∑ x ∈ S, ((N.filter (R.Adj x)).offDiag).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
    rw [h1]
    calc delta * (delta - 1) * S.card = ∑ _ ∈ S, delta * (delta - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S, ((N.filter (R.Adj x)).offDiag).card := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [Finset.offDiag_card]
        have hd := hSdeg x hx
        have h1' : delta * (delta - 1) ≤ (N.filter (R.Adj x)).card * ((N.filter (R.Adj x)).card - 1) :=
          Nat.mul_le_mul hd (Nat.sub_le_sub_right hd 1)
        have h2' : (N.filter (R.Adj x)).card * (N.filter (R.Adj x)).card - (N.filter (R.Adj x)).card =
            (N.filter (R.Adj x)).card * ((N.filter (R.Adj x)).card - 1) := by
          cases hn : (N.filter (R.Adj x)).card with
          | zero => simp
          | succ n => simp [Nat.mul_succ, Nat.add_sub_cancel]
        omega
  have hupper : T.card ≤ 2 * (N.card * (N.card - 1)) := by
    have h1 : T.card = ∑ p ∈ N.offDiag, (S.filter fun x => R.Adj x p.1 ∧ R.Adj x p.2).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_filter]
    rw [h1]
    calc (∑ p ∈ N.offDiag, (S.filter fun x => R.Adj x p.1 ∧ R.Adj x p.2).card)
        ≤ ∑ _ ∈ N.offDiag, 2 := Finset.sum_le_sum fun p hp =>
          hno3 p.1 (Finset.mem_offDiag.mp hp).1 p.2 (Finset.mem_offDiag.mp hp).2.1 (Finset.mem_offDiag.mp hp).2.2
      _ = N.offDiag.card * 2 := by simp
      _ = 2 * (N.card * (N.card - 1)) := by
        rw [Finset.offDiag_card, mul_comm]
        have : N.card * N.card - N.card = N.card * (N.card - 1) := by
          cases hn : N.card with
          | zero => simp
          | succ n => simp [Nat.mul_succ, Nat.add_sub_cancel]
        rw [this]
  exact (hlower.trans hupper).trans_eq (mul_assoc 2 N.card (N.card - 1)).symm
/-- 3-connected cherry trade-table checker: `delta - 2` consecutive even paths in `[1..m-2]` PLUS `j = 1` cherry! -/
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
private def checkCherry3ConnTableFast (m d delta : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ) : Bool :=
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
      checkExactMaxTLe L forb wS (tbl.getD wS 0) dfC
private lemma checkCherry3ConnTable_of_fast (m d delta : ℕ) (dfC : List (List ℕ)) (tbl : List ℕ)
    (hcov : ∀ mk : ℕ, mk < 1 <<< (m + d) → isDfreeMask (m + d) d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hfast : checkCherry3ConnTableFast m d delta dfC tbl = true) :
    checkCherry3ConnTable m d delta tbl = true := by
  unfold checkCherry3ConnTable; rw [List.all_eq_true]; intro wS hwS
  rw [List.all_eq_true]; intro di hdi; rw [decide_eq_true_eq]
  exact exactMaxT_le_of_check (m + d) d _ wS (tbl.getD wS 0) dfC hcov
    (List.all_eq_true.mp (List.all_eq_true.mp hfast wS hwS) di hdi)
/-- In a 3-connected core `K` with `delta >= 3`, any two distinct neighbors `x, y ∈ K` of `z ∈ K`
satisfy `w y ≤ tbl[w x]` (100% sound in Case II because `P` in `K - z` + cherry `x - z - y` is a closed cycle!). -/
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
private lemma exists_u2_budget_jump_top2 {a b : ℕ}
    (K S_hi N : Finset (Fin a ⊕ Fin b)) (hSK : S_hi ⊆ K) (hNK : N ⊆ K) (hdisj : Disjoint S_hi N)
    (u : Fin a ⊕ Fin b → ℕ) (u2_min floor_N def_v sur_N : ℕ)
    (huf : u2_min ≤ floor_N)
    (hS_def : ∀ v ∈ S_hi, u2_min - u v ≤ def_v)
    (hN_sur : ∀ v ∈ N, floor_N + sur_N ≤ u v)
    (hO_ge : ∀ v ∈ K, v ∉ S_hi → u2_min ≤ u v)
    (hbud : S_hi.card * def_v ≤ (N.card - 2) * sur_N)
    (hK2 : 2 ≤ K.card) :
    ∃ u2 : Fin a ⊕ Fin b → ℕ,
      (∀ v ∈ K, u2_min ≤ u2 v) ∧
      (∀ v ∈ K, v ∉ S_hi → u2 v ≤ u v) ∧
      (∀ v ∈ K, v ∈ N → u v - sur_N ≤ u2 v ∧ floor_N ≤ u2 v) ∧
      (∀ v ∈ K, v ∉ S_hi → v ∉ N → u2 v = u v) ∧
      (∑ v ∈ K, (u v - u2 v)) ≤ S_hi.card * def_v ∧
      phi2 K u2 ≤ phi2 K u := by
  have hne : K.offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨M1, hM1⟩ := Finset.max_of_nonempty (hne.image (fun p => u p.1 + u p.2))
  have hmem1 := Finset.mem_of_max hM1
  rw [Finset.mem_image] at hmem1
  obtain ⟨⟨x1, x2⟩, hp, hpeq⟩ := hmem1
  have hp' := Finset.mem_offDiag.mp hp
  let Nfree := (N.erase x1).erase x2
  have hNfree_card : N.card - 2 ≤ Nfree.card := by
    have h1 := Finset.card_erase_le (s := N) (a := x1)
    have h2 : N.card - 1 ≤ (N.erase x1).card := Finset.pred_card_le_card_erase
    have h3 : (N.erase x1).card - 1 ≤ ((N.erase x1).erase x2).card := Finset.pred_card_le_card_erase
    dsimp only [Nfree]; omega
  let need := ∑ v ∈ S_hi, (u2_min - u v)
  have hneed_le : need ≤ Nfree.card * sur_N := by
    have h1 : need ≤ S_hi.card * def_v := by
      calc need ≤ ∑ _ ∈ S_hi, def_v := Finset.sum_le_sum hS_def
        _ = S_hi.card * def_v := by simp
    exact h1.trans (hbud.trans (Nat.mul_le_mul_right sur_N hNfree_card))
  have hex_drop : ∀ (T : Finset (Fin a ⊕ Fin b)) (B : ℕ), B ≤ T.card * sur_N →
      ∃ d : Fin a ⊕ Fin b → ℕ, (∀ v, v ∉ T → d v = 0) ∧ (∀ v ∈ T, d v ≤ sur_N) ∧ (∑ v ∈ T, d v) = B := by
    intro T; induction T using Finset.induction with
    | empty =>
      intro B hB; simp at hB; subst hB
      exact ⟨fun _ => 0, fun _ _ => rfl, (fun _ h => by cases h), by simp⟩
    | @insert a s ha ih =>
      intro B hB
      rw [Finset.card_insert_of_notMem ha] at hB
      let da := min B sur_N
      have hrem : B - da ≤ s.card * sur_N := by
        dsimp only [da]; by_cases h : B ≤ sur_N
        · rw [min_eq_left h]; omega
        · rw [min_eq_right (by omega)]; have : sur_N ≤ B := by omega
          have hadd : (B - sur_N) + sur_N = B := Nat.sub_add_cancel this
          nlinarith
      obtain ⟨d0, h0out, h0le, h0sum⟩ := ih (B - da) hrem
      refine ⟨fun v => if v = a then da else d0 v, ?_, ?_, ?_⟩
      · intro v hv; rw [Finset.mem_insert, not_or] at hv
        dsimp only; rw [if_neg hv.1]; exact h0out v hv.2
      · intro v hv; rw [Finset.mem_insert] at hv
        dsimp only; rcases hv with rfl | hvs
        · rw [if_pos rfl]; exact min_le_right _ _
        · rw [if_neg (fun h => ha (by rwa [← h]))]; exact h0le v hvs
      · rw [Finset.sum_insert ha, if_pos rfl]
        have hseq : (∑ v ∈ s, if v = a then da else d0 v) = ∑ v ∈ s, d0 v :=
          Finset.sum_congr rfl fun v hv => if_neg (fun h => ha (by rwa [← h]))
        rw [hseq, h0sum]; dsimp only [da]; omega
  obtain ⟨drop, hdrop_out, hdrop_le, hdrop_sum⟩ := hex_drop Nfree need hneed_le
  let u2 : Fin a ⊕ Fin b → ℕ := fun v => if v ∈ S_hi then max (u v) u2_min else u v - drop v
  have hNfree_sub : Nfree ⊆ N := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hNfree_K : Nfree ⊆ K := hNfree_sub.trans hNK
  have hdisj_SNf : Disjoint S_hi Nfree := Disjoint.mono_right hNfree_sub hdisj
  refine ⟨u2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; dsimp only [u2]
    by_cases hvS : v ∈ S_hi
    · rw [if_pos hvS]; exact le_max_right _ _
    · rw [if_neg hvS]
      by_cases hvNf : v ∈ Nfree
      · have h1 := hN_sur v (hNfree_sub hvNf); have h2 := hdrop_le v hvNf; omega
      · rw [hdrop_out v hvNf]; simp; exact hO_ge v hv hvS
  · intro v _ hvS; dsimp only [u2]; rw [if_neg hvS]; exact Nat.sub_le _ _
  · intro v _ hvN; dsimp only [u2]
    have hvS : v ∉ S_hi := Finset.disjoint_right.mp hdisj hvN
    rw [if_neg hvS]
    by_cases hvNf : v ∈ Nfree
    · have h1 := hN_sur v hvN; have h2 := hdrop_le v hvNf; exact ⟨by omega, by omega⟩
    · rw [hdrop_out v hvNf]; simp; have := hN_sur v hvN; omega
  · intro v _ hvS hvN; dsimp only [u2]; rw [if_neg hvS, hdrop_out v (fun h => hvN (hNfree_sub h))]; simp
  · calc (∑ v ∈ K, (u v - u2 v))
        = (∑ v ∈ Nfree, (u v - u2 v)) + (∑ v ∈ K \ Nfree, (u v - u2 v)) := (Finset.sum_sdiff hNfree_K).symm.trans (add_comm _ _)
      _ ≤ (∑ v ∈ Nfree, drop v) + 0 := by
          refine Nat.add_le_add (Finset.sum_le_sum fun v hv => ?_) ?_
          · have hvS : v ∉ S_hi := Finset.disjoint_right.mp hdisj_SNf hv
            dsimp only [u2]; rw [if_neg hvS]; omega
          · rw [Finset.sum_eq_zero]; intro v hv
            have hv1 := Finset.mem_sdiff.mp hv; dsimp only [u2]
            by_cases hvS : v ∈ S_hi
            · rw [if_pos hvS]; omega
            · rw [if_neg hvS, hdrop_out v hv1.2]; omega
      _ = need := by rw [add_zero, hdrop_sum]
      _ ≤ S_hi.card * def_v := by
          calc need ≤ ∑ _ ∈ S_hi, def_v := Finset.sum_le_sum hS_def
            _ = S_hi.card * def_v := by simp
  · -- Prove `phi2 K u2 ≤ phi2 K u`: `∑ K u2 = ∑ K u`, AND `u2 x1 + u2 x2 ≥ u x1 + u x2`!
    have hsum_eq : (∑ v ∈ K, u2 v) = ∑ v ∈ K, u v := by
      have hSN_sub : S_hi ∪ Nfree ⊆ K := Finset.union_subset hSK hNfree_K
      have hsp2 : (∑ v ∈ K, u2 v) = (∑ v ∈ S_hi, u2 v) + (∑ v ∈ Nfree, u2 v) + (∑ v ∈ K \ (S_hi ∪ Nfree), u2 v) := by
        rw [← Finset.sum_sdiff hSN_sub, Finset.sum_union hdisj_SNf]; ring
      have hsp1 : (∑ v ∈ K, u v) = (∑ v ∈ S_hi, u v) + (∑ v ∈ Nfree, u v) + (∑ v ∈ K \ (S_hi ∪ Nfree), u v) := by
        rw [← Finset.sum_sdiff hSN_sub, Finset.sum_union hdisj_SNf]; ring
      have hS_eq : (∑ v ∈ S_hi, u2 v) = (∑ v ∈ S_hi, u v) + need := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => by dsimp only [u2]; rw [if_pos hv]; omega
      have hN_eq : (∑ v ∈ Nfree, u2 v) + need = ∑ v ∈ Nfree, u v := by
        rw [← hdrop_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => by
          have hvS : v ∉ S_hi := Finset.disjoint_right.mp hdisj_SNf hv
          dsimp only [u2]; rw [if_neg hvS]
          have h1 := hN_sur v (hNfree_sub hv); have h2 := hdrop_le v hv; omega
      have hO_eq : (∑ v ∈ K \ (S_hi ∪ Nfree), u2 v) = ∑ v ∈ K \ (S_hi ∪ Nfree), u v := by
        refine Finset.sum_congr rfl fun v hv => by
          rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hv
          dsimp only [u2]; rw [if_neg hv.2.1, hdrop_out v hv.2.2]; simp
      omega
    have hx1_ge : u x1 ≤ u2 x1 := by
      dsimp only [u2]; by_cases h : x1 ∈ S_hi
      · rw [if_pos h]; exact le_max_left _ _
      · rw [if_neg h, hdrop_out x1 (fun hm => (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 rfl)]; simp
    have hx2_ge : u x2 ≤ u2 x2 := by
      dsimp only [u2]; by_cases h : x2 ∈ S_hi
      · rw [if_pos h]; exact le_max_left _ _
      · rw [if_neg h, hdrop_out x2 (fun hm => (Finset.mem_erase.mp hm).1 rfl)]; simp
    have hmax_ge : ((K.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0) ≤
        ((K.offDiag.image (fun p => u2 p.1 + u2 p.2)).max.getD 0) := by
      obtain ⟨M2, hM2⟩ := Finset.max_of_nonempty (hne.image (fun p => u2 p.1 + u2 p.2))
      rw [hM1, hM2]
      have hle2 : u2 x1 + u2 x2 ≤ M2 := WithBot.coe_le_coe.mp (hM2 ▸ Finset.le_max (Finset.mem_image_of_mem _ hp))
      dsimp only at hpeq; dsimp only [Option.getD]; omega
    unfold phi2; omega

/- ### Case-I Graph-Theoretic Primitives (`peel_degen_bip`, `two_conn_of_deg_gt_half`, `complete_bip_paths`, `zipper_q1`) -/
/-- Exact `(t - 1)`-degenerate bipartite edge bound on `a + b` vertices. -/
private def df_11_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 33, 34, 35, 36, 38, 48, 49, 50, 51], [64, 65, 66, 67, 68, 70, 72, 73, 76, 96, 97, 98, 99, 100, 102, 128, 129, 130, 131, 132, 134, 136, 137, 140, 144], [145, 146, 147, 152, 153, 192, 193, 194, 195, 196, 198, 200, 201, 204, 256, 257, 258, 259, 260, 262, 264, 265, 268, 272, 273], [274, 275, 280, 281, 288, 289, 290, 291, 292, 294, 304, 305, 306, 307, 384, 385, 386, 387, 388, 390, 392, 393, 396, 400, 401], [402, 403, 408, 409, 512, 513, 514, 515, 516, 518, 520, 521, 524, 528, 529, 530, 531, 536, 537, 544, 545, 546, 547, 548, 550], [560, 561, 562, 563, 576, 577, 578, 579, 580, 582, 584, 585, 588, 608, 609, 610, 611, 612, 614, 768, 769, 770, 771, 772, 774], [776, 777, 780, 784, 785, 786, 787, 792, 793, 800, 801, 802, 803, 804, 806, 816, 817, 818, 819, 1024, 1026, 1028, 1030, 1032, 1036], [1040, 1042, 1048, 1056, 1058, 1060, 1062, 1072, 1074, 1088, 1090, 1092, 1094, 1096, 1100, 1120, 1122, 1124, 1126, 1152, 1154, 1156, 1158, 1160, 1164], [1168, 1170, 1176, 1216, 1218, 1220, 1222, 1224, 1228, 1536, 1538, 1540, 1542, 1544, 1548, 1552, 1554, 1560, 1568, 1570, 1572, 1574, 1584, 1586, 1600], [1602, 1604, 1606, 1608, 1612, 1632, 1634, 1636, 1638, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2072, 2073, 2080, 2081, 2084, 2096, 2097, 2112], [2113, 2116, 2120, 2121, 2124, 2144, 2145, 2148, 2176, 2177, 2180, 2184, 2185, 2188, 2192, 2193, 2200, 2201, 2240, 2241, 2244, 2248, 2249, 2252, 2304], [2305, 2308, 2312, 2313, 2316, 2320, 2321, 2328, 2329, 2336, 2337, 2340, 2352, 2353, 2432, 2433, 2436, 2440, 2441, 2444, 2448, 2449, 2456, 2457, 3072], [3076, 3080, 3084, 3088, 3096, 3104, 3108, 3120, 3136, 3140, 3144, 3148, 3168, 3172, 3200, 3204, 3208, 3212, 3216, 3224, 3264, 3268, 3272, 3276]]
private def dfByW_11_1 : List (List ℕ) := [[0], [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048], [3, 6, 9, 12, 17, 18, 24, 33, 34, 36, 48, 65, 66, 68, 72, 96, 129, 130, 132, 136, 144, 192, 257, 258, 260, 264, 272, 288, 384, 513, 514, 516, 520, 528, 544, 576, 768, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1536, 2049, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 3072], [19, 25, 35, 38, 49, 50, 67, 70, 73, 76, 97, 98, 100, 131, 134, 137, 140, 145, 146, 152, 193, 194, 196, 200, 259, 262, 265, 268, 273, 274, 280, 289, 290, 292, 304, 385, 386, 388, 392, 400, 515, 518, 521, 524, 529, 530, 536, 545, 546, 548, 560, 577, 578, 580, 584, 608, 769, 770, 772, 776, 784, 800, 1030, 1036, 1042, 1048, 1058, 1060, 1072, 1090, 1092, 1096, 1120, 1154, 1156, 1160, 1168, 1216, 1538, 1540, 1544, 1552, 1568, 1600, 2057, 2060, 2065, 2072, 2081, 2084, 2096, 2113, 2116, 2120, 2144, 2177, 2180, 2184, 2192, 2240, 2305, 2308, 2312, 2320, 2336, 2432, 3076, 3080, 3088, 3104, 3136, 3200], [51, 99, 102, 147, 153, 195, 198, 201, 204, 275, 281, 291, 294, 305, 306, 387, 390, 393, 396, 401, 402, 408, 531, 537, 547, 550, 561, 562, 579, 582, 585, 588, 609, 610, 612, 771, 774, 777, 780, 785, 786, 792, 801, 802, 804, 816, 1062, 1074, 1094, 1100, 1122, 1124, 1158, 1164, 1170, 1176, 1218, 1220, 1224, 1542, 1548, 1554, 1560, 1570, 1572, 1584, 1602, 1604, 1608, 1632, 2073, 2097, 2121, 2124, 2145, 2148, 2185, 2188, 2193, 2200, 2241, 2244, 2248, 2313, 2316, 2321, 2328, 2337, 2340, 2352, 2433, 2436, 2440, 2448, 3084, 3096, 3108, 3120, 3140, 3144, 3168, 3204, 3208, 3216, 3264], [307, 403, 409, 563, 611, 614, 787, 793, 803, 806, 817, 818, 1126, 1222, 1228, 1574, 1586, 1606, 1612, 1634, 1636, 2201, 2249, 2252, 2329, 2353, 2441, 2444, 2449, 2456, 3148, 3172, 3212, 3224, 3268, 3272], [819, 1638, 2457, 3276]]
private def dfSByW_11_1 : List (List ℕ) := [[0], [1], [3, 9, 17, 33, 65, 129, 257, 513, 2049], [19, 25, 35, 49, 67, 73, 97, 131, 137, 145, 193, 259, 265, 273, 289, 385, 515, 521, 529, 545, 577, 769, 2057, 2065, 2081, 2113, 2177, 2305], [51, 99, 147, 153, 195, 201, 275, 281, 291, 305, 387, 393, 401, 531, 537, 547, 561, 579, 585, 609, 771, 777, 785, 801, 2073, 2097, 2121, 2145, 2185, 2193, 2241, 2313, 2321, 2337, 2433], [307, 403, 409, 563, 611, 787, 793, 803, 817, 2201, 2249, 2329, 2353, 2441, 2449], [819, 2457]]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
private lemma cov_11_1 : ∀ mk : ℕ, mk < 1 <<< 12 → isDfreeMask 12 1 mk = true → ∃ c ∈ df_11_1, mk ∈ c :=
  dfree_cover_of_tree 12 1 df_11_1 (by decide +kernel)
private lemma covW_11_1 : ∀ mk : ℕ, mk < 1 <<< 12 → isDfreeMask 12 1 mk = true →
    mk ∈ dfByW_11_1.getD (popcntL 12 mk) [] ∧
    ((popcntL 12 mk == 0 || (mk &&& 1 == 1)) = true → mk ∈ dfSByW_11_1.getD (popcntL 12 mk) []) :=
  covByW_of_cov 12 1 df_11_1 dfByW_11_1 dfSByW_11_1 cov_11_1 (by decide +kernel)

private abbrev sTT := checkSameTradeTable
private abbrev oTT := checkOppTradeTable
private abbrev cST := @checkSameTradeTable_of_fastByW
private abbrev cOT := @checkOppTradeTable_of_fastByW

private lemma ok_ch3_11_1_4 : checkCherry3ConnTable 11 1 4 [6, 5, 5, 4, 4, 2, 0] = true :=
  checkCherry3ConnTable_of_fast 11 1 4 df_11_1 [6, 5, 5, 4, 4, 2, 0] cov_11_1 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ok_ch3_11_1_5 : checkCherry3ConnTable 11 1 5 [6, 4, 4, 4, 4, 0, 0] = true :=
  checkCherry3ConnTable_of_fast 11 1 5 df_11_1 [6, 4, 4, 4, 4, 0, 0] cov_11_1 (by decide +kernel)

set_option maxHeartbeats 2000000 in
private lemma ok_ch3_11_1_6 : checkCherry3ConnTable 11 1 6 [6, 3, 2, 1, 0, 0, 0] = true :=
  checkCherry3ConnTable_of_fast 11 1 6 df_11_1 [6, 3, 2, 1, 0, 0, 0] cov_11_1 (by decide +kernel)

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
private def checkLoMin (W0 u_min : ℕ) (Lo : List ℕ) : Bool :=
  (List.range (W0 + 1)).all fun a => decide (u_min ≤ Lo.getD a 0)
private lemma u_min_of_checkLoMin {W0 u_min : ℕ} {Lo : List ℕ}
    (hchk : checkLoMin W0 u_min Lo = true) {a : ℕ} (ha : a ≤ W0) :
    u_min ≤ Lo.getD a 0 := by
  have h := List.all_eq_true.mp hchk a (List.mem_range.mpr (by omega))
  exact decide_eq_true_eq.mp h
/-- Check monotonicity of an envelope list on `0..W0`. -/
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

private lemma edge_bipghlm_l0_le_11 {aR bR delta : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel3 : 3 ≤ delta)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    {x y : Fin aR ⊕ Fin bR} (hx : x ∈ K) (hy : y ∈ K) (hxy : R.Adj x y) :
    ∃ l0 : ℕ, 2 ≤ l0 ∧ l0 + delta - 2 ≤ 10 ∧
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
  have hl0_hi : l0 + delta - 2 ≤ 10 := by
    by_contra hgt
    obtain ⟨Q, hQp, hQl⟩ := hlift (delta - 2) (by omega)
    have hcyc := cycle_of_path_and_adj hxy (l0 + (delta - 2)) (by omega) Q hQp hQl
    exact hRf (l0 + (delta - 2)) (by omega) hcyc
  exact ⟨l0, hl02, hl0_hi, hlift⟩
/-- Edge-weight upper bound on any 2-connected `K` via `edge_bipghlm_l0_le_11` + `opp_trade_of_table`. -/
private lemma edge_oj_of_2conn_11 {aR bR d W0 delta : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ W0)
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 11 + d → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (11 + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (11 + d) d forb (w x) ∧
        w x ≤ exactMaxT (11 + d) d (fun r => forb ((11 + d - r) % (11 + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hdel3 : 3 ≤ delta)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (tbl : List ℕ) (htbl_len : W0 < tbl.length)
    (hchk : checkOppTradeTable 11 d W0 (delta - 1) 2 (12 - delta) true tbl = true)
    {x y : Fin aR ⊕ Fin bR} (hx : x ∈ K) (hy : y ∈ K) (hxy : R.Adj x y) :
    w y ≤ tbl.getD (w x) 0 := by
  obtain ⟨l0, hl02, hl0hi, hpaths⟩ := edge_bipghlm_l0_le_11 hghlm hRb hRf hK4 hKc hK2c hdel3 hKdeg hx hy hxy
  rcases hRb x y hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
  · exact (opp_trade_of_table hw htrade_opp tbl hchk hxl hyr (by have := hw x; omega) (by have := hw y; omega)
      (fun _ => hxy) l0 hl02 (by omega) (by omega) hpaths).1
  · have hpaths' : ∀ j, j < delta - 1 → ∃ P : R.Walk y x, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
      intro j hj; obtain ⟨P, hPp, hPl⟩ := hpaths j hj
      exact ⟨P.reverse, hPp.reverse, by simp [hPl]⟩
    exact (opp_trade_of_table hw htrade_opp tbl hchk hyl hxr (by have := hw y; omega) (by have := hw x; omega)
      (fun _ => hxy.symm) l0 hl02 (by omega) (by omega) hpaths').2
/-- Oriented Case-I closure on `H : SimpleGraph (Fin s ⊕ Fin big)` embedded into `R` (`s <= big`, `delta <= s <= 8`). -/
private lemma close_case2_voss_11 {aR bR : ℕ}
    (hjvz : JacksonVZ)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin aR ⊕ Fin bR)}
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hKdeg : ∀ v ∈ K, 7 ≤ (K.filter (R.Adj v)).card)
    (hmin11 : 11 ≤ min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card
                     (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card) :
    False := by
  obtain ⟨H, emb, hadj, _, hHb, _, _, _, hdegA, hdegB⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  obtain ⟨k, hk11, hcyc⟩ := hjvz.2 11 _ _ (by omega) (by omega) (by omega) H hHb hH2c
    (fun x => by rw [hdegA x]; exact hKdeg (emb (Sum.inl x)).1 (emb (Sum.inl x)).2)
    (fun y => by rw [hdegB y]; exact hKdeg (emb (Sum.inr y)).1 (emb (Sum.inr y)).2)
  have hHR : H ⊑ R := ⟨⟨⟨fun z => (emb z).1, fun h => (hadj _ _).mp h⟩, fun _ _ h => emb.injective (Subtype.ext h)⟩⟩
  exact hRf k hk11 (hcyc.trans hHR)
/-- 3-connected cherry discharging step on Case II (`min(KA, KY) >= 9`, `E = {v ∈ K | thr_w <= w v}`). -/
private lemma cherry_step_3conn_11 {aR bR d W0 delta thr_w D ds shift : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ W0)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 11 + d → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (11 + d - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w y ≤ exactMaxT (11 + d) d forb (w x))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      ∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 11 + d → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (11 + d - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w y ≤ exactMaxT (11 + d) d forb (w x) ∧
        w x ≤ exactMaxT (11 + d) d (fun r => forb ((11 + d - r) % (11 + d))) (w y))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set _)).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hK3c : ∀ x y : (K : Set (Fin aR ⊕ Fin bR)), x ≠ y → ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hdel3 : 3 ≤ delta) (hdel11 : delta ≤ 11)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (hmin11 : 11 ≤ min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card
                     (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card)
    (ch3_tbl oj_tbl : List ℕ)
    (hch3_len : W0 < ch3_tbl.length) (hoj_len : W0 < oj_tbl.length)
    (hch3_chk : checkCherry3ConnTable 11 d delta ch3_tbl = true)
    (hoj_chk : checkOppTradeTable 11 d W0 (delta - 1) 2 (12 - delta) true oj_tbl = true)
    (hch3_lt : ∀ a, thr_w ≤ a → a ≤ W0 → ch3_tbl.getD a 0 < thr_w)
    (hoj_lt : ∀ a, thr_w ≤ a → a ≤ W0 → oj_tbl.getD a 0 < thr_w)
    {u : Fin aR ⊕ Fin bR → ℕ}
    (hphi : phi2 K u < D * bipEdgesIn R K)
    (hshift : 2 * ds ≤ 20 * shift)
    (hu_ge : ∀ z ∈ K, w z < thr_w → ds + shift ≤ u z)
    (hu_E : ∀ x ∈ K, thr_w ≤ w x → shift ≤ u x + delta * ds) :
    let E := K.filter fun v => thr_w ≤ w v
    let u_new : Fin aR ⊕ Fin bR → ℕ := fun v =>
      if v ∈ E then u v + delta * ds - shift
      else if (E.filter (R.Adj v)).Nonempty then u v - ds - shift
      else u v - shift
    phi2 K u_new < D * bipEdgesIn R K := by
  intro E u_new
  have hK2m : 22 ≤ K.card := by
    obtain ⟨_, _, _, _, _, hKcard, _, _, _, _⟩ := extract_bip_sub R hRb K
    omega
  have hEK : E ⊆ K := Finset.filter_subset _ _
  have hE_ind : ∀ x ∈ E, ∀ y ∈ E, ¬ R.Adj x y := by
    intro x hx y hy hxy
    rw [Finset.mem_filter] at hx hy
    have h1 := edge_oj_of_2conn_11 hghlm hRb hRf hw htrade_opp hK4 hKc hK2c hdel3 hKdeg oj_tbl hoj_len hoj_chk hx.1 hy.1 hxy
    have h2 := hoj_lt (w x) hx.2 (hw x)
    omega
  have hN_le1 : ∀ z ∈ K, (E.filter (R.Adj z)).card ≤ 1 := by
    intro z hz; by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (E.filter (R.Adj z)).card)
    rw [Finset.mem_filter] at hx hy
    have hxK := (Finset.mem_filter.mp hx.1).1; have hxw := (Finset.mem_filter.mp hx.1).2
    have hyK := (Finset.mem_filter.mp hy.1).1; have hyw := (Finset.mem_filter.mp hy.1).2
    have hle := cherry_3conn_of_table hghlm hRb hRf htrade_same hK4 hK2c hK3c hdel3 hdel11 hKdeg ch3_tbl hch3_chk
      hxK hyK hz hxy hx.2.symm hy.2 (by have := hw x; omega)
    have hlt := hch3_lt (w x) hxw (hw x)
    omega
  exact top2_cherry_discharge_step hEK (m := 11) (by omega) (by omega) hphi hE_ind
    (fun x hx => hKdeg x (Finset.mem_filter.mp hx).1) hN_le1 hshift
    (fun z hz hzn => hu_ge z hz (by by_contra hge; exact hzn (Finset.mem_filter.mpr ⟨hz, by omega⟩)))
    (fun x hx => hu_E x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)

private def ojc2_11_1_6_4 : List ℕ := [6, 4, 4, 3, 2, 0, 0]
set_option maxHeartbeats 2000000 in
private lemma ok_ojc2_11_1_6_4 : checkOppTradeTable 11 1 6 (4 - 1) 2 (12 - 4) true ojc2_11_1_6_4 = true :=
  checkOppTradeTable_of_fastByW 11 1 6 (4 - 1) 2 (12 - 4) true dfByW_11_1 dfSByW_11_1 ojc2_11_1_6_4 covW_11_1 (by decide +kernel)

private def ojc2_11_1_6_5 : List ℕ := [6, 4, 4, 2, 2, 0, 0]
set_option maxHeartbeats 2000000 in
private lemma ok_ojc2_11_1_6_5 : checkOppTradeTable 11 1 6 (5 - 1) 2 (12 - 5) true ojc2_11_1_6_5 = true :=
  checkOppTradeTable_of_fastByW 11 1 6 (5 - 1) 2 (12 - 5) true dfByW_11_1 dfSByW_11_1 ojc2_11_1_6_5 covW_11_1 (by decide +kernel)

private def ojc2_11_1_6_6 : List ℕ := [6, 2, 2, 0, 0, 0, 0]
set_option maxHeartbeats 2000000 in
private lemma ok_ojc2_11_1_6_6 : checkOppTradeTable 11 1 6 (6 - 1) 2 (12 - 6) true ojc2_11_1_6_6 = true :=
  checkOppTradeTable_of_fastByW 11 1 6 (6 - 1) 2 (12 - 6) true dfByW_11_1 dfSByW_11_1 ojc2_11_1_6_6 covW_11_1 (by decide +kernel)


private lemma close_box_11_1_6
    (hs0 : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1) (hs1 : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2) (hs23 : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3)
    (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ) (htz : TradeoffAndZipperEngines)
    {R : SimpleGraph (Fin 31 ⊕ Fin 30)} {w : Fin 31 ⊕ Fin 30 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w v ≤ 6)
    (hEdge : 43 * 42 ≤ 3 * (42 + bipEdgesIn R Finset.univ + ∑ v, w v))
    (hsame : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) → w y ≤ exactMaxT 12 1 forb (w x))
    (hopp : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧ ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
        ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT 12 1 forb (w x) ∧ w x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w y)) : False := by
  let u0 : Fin 31 ⊕ Fin 30 → ℕ := fun v => 92881 - 10000 * w v
  have hphi0 : phi2 Finset.univ u0 < 10000 * bipEdgesIn R Finset.univ :=
    phi2_init_lt (T0 := 560) hw (by omega) (by omega) (by omega) (by omega)
  obtain ⟨K1, _, hK14, hK1c, hK12c, hK13c, hK1phi, hK1deg⟩ :=
    top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 32881) (by omega) (by omega) Finset.univ (by simp) u0
      (fun v _ => by dsimp only [u0]; have := hw v; omega) hphi0
  have hdeg_0 : ∀ v ∈ K1, 4 ≤ (K1.filter (R.Adj v)).card := fun v hv => by have := hK1deg v hv; omega
  have hLo_0 : ∀ v ∈ K1, [92881, 82881, 72881, 62881, 52881, 42881, 32881].getD (w v) 0 ≤ u0 v := fun v _ => by
    dsimp only [u0]; have := hw v; interval_cases w v <;> simp <;> omega
  have hpw_0 : ∀ v ∈ K1, 92881 ≤ u0 v + [0, 10000, 20000, 30000, 40000, 50000, 60000].getD (w v) 0 + 0 := fun v _ => by
    dsimp only [u0]; have := hw v; interval_cases w v <;> simp <;> omega
  by_cases hs_0 : min (Finset.univ.filter fun x : Fin 31 => Sum.inl x ∈ K1).card
                       (Finset.univ.filter fun y : Fin 30 => Sum.inr y ∈ K1).card ≤ 10
  · exact hs0 hghlm htz hRb hw hsame hopp hK14 hK1c hK12c hdeg_0
      (fun v hv => (u_min_of_checkLoMin (by decide +kernel : checkLoMin 6 32881 [92881, 82881, 72881, 62881, 52881, 42881, 32881] = true) (hw v)).trans (hLo_0 v hv))
      hK1phi hpw_0 hs_0
  · have hoj_0 : ∀ x ∈ K1, 6 ≤ w x → ∀ y ∈ K1, R.Adj x y → w y ≤ 0 := fun x hx hwx y hy hxy => by
      have h1 := edge_oj_of_2conn_11 hghlm hRb hRf hw hopp hK14 hK1c hK12c (by omega) hdeg_0 ojc2_11_1_6_4 (by decide +kernel) ok_ojc2_11_1_6_4 hx hy hxy
      have := hw x; interval_cases w x <;> simp [ojc2_11_1_6_4] at h1 <;> omega
    obtain ⟨hLo_1, hpw_1, huge_1, huE_1⟩ := cherry_inv_transfer (W0 := 6) (thr := 6) (ojmax := 0) (delta := 4) (ds := 1829) (sh := 183)
      (Lo := [92881, 82881, 72881, 62881, 52881, 42881, 32881]) (env := [0, 10000, 20000, 30000, 40000, 50000, 60000])
      (Lo2 := [90869, 82698, 72698, 62698, 52698, 42698, 40014]) (env2 := [1829, 10000, 20000, 30000, 40000, 50000, 52684]) (pen := fun _ => 0)
      (fun v _ => hw v) hLo_0 hpw_0 hoj_0 (by decide +kernel)
    have hphi_1 := cherry_step_3conn_11 (d := 1) (W0 := 6) (delta := 4) (thr_w := 6) (D := 10000) (ds := 1829) (shift := 183)
      hghlm hRb hRf hw hsame hopp hK14 hK1c hK12c hK13c (by omega) (by omega) hdeg_0 (by omega)
      [6, 5, 5, 4, 4, 2, 0] ojc2_11_1_6_4 (by decide +kernel) (by decide +kernel) ok_ch3_11_1_4 ok_ojc2_11_1_6_4
      (fun a ha1 ha2 => by interval_cases a <;> decide) (fun a ha1 ha2 => by interval_cases a <;> decide)
      hK1phi (by omega) huge_1 huE_1
    obtain ⟨K2, hK2sub, hK24, hK2c, hK22c, hK23c, hK2phi, hK2deg⟩ :=
      top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 40014) (by omega) (by omega) K1 (by omega) _
        (fun v hv => (u_min_of_checkLoMin (by decide +kernel : checkLoMin 6 40014 [90869, 82698, 72698, 62698, 52698, 42698, 40014] = true) (hw v)).trans (hLo_1 v hv)) hphi_1
    have hdeg_1 : ∀ v ∈ K2, 5 ≤ (K2.filter (R.Adj v)).card := fun v hv => by have := hK2deg v hv; omega
    have hLo_1_sub : ∀ v ∈ K2, [90869, 82698, 72698, 62698, 52698, 42698, 40014].getD (w v) 0 ≤ _ := fun v hv => hLo_1 v (hK2sub hv)
    have hpw_1_sub : ∀ v ∈ K2, 92698 ≤ _ + [1829, 10000, 20000, 30000, 40000, 50000, 52684].getD (w v) 0 + 0 := fun v hv => hpw_1 v (hK2sub hv)
    by_cases hs_1 : min (Finset.univ.filter fun x : Fin 31 => Sum.inl x ∈ K2).card
                         (Finset.univ.filter fun y : Fin 30 => Sum.inr y ∈ K2).card ≤ 10
    · exact hs1 hghlm htz hRb hw hsame hopp hK24 hK2c hK22c hdeg_1
        (fun v hv => (u_min_of_checkLoMin (by decide +kernel : checkLoMin 6 40014 [90869, 82698, 72698, 62698, 52698, 42698, 40014] = true) (hw v)).trans (hLo_1_sub v hv))
        hK2phi hpw_1_sub hs_1
    · have hoj_1 : ∀ x ∈ K2, 5 ≤ w x → ∀ y ∈ K2, R.Adj x y → w y ≤ 0 := fun x hx hwx y hy hxy => by
        have h1 := edge_oj_of_2conn_11 hghlm hRb hRf hw hopp hK24 hK2c hK22c (by omega) hdeg_1 ojc2_11_1_6_5 (by decide +kernel) ok_ojc2_11_1_6_5 hx hy hxy
        have := hw x; interval_cases w x <;> simp [ojc2_11_1_6_5] at h1 <;> omega
      obtain ⟨hLo_2, hpw_2, huge_2, huE_2⟩ := cherry_inv_transfer (W0 := 6) (thr := 5) (ojmax := 0) (delta := 5) (ds := 2047) (sh := 205)
        (Lo := [90869, 82698, 72698, 62698, 52698, 42698, 40014]) (env := [1829, 10000, 20000, 30000, 40000, 50000, 52684])
        (Lo2 := [88617, 82493, 72493, 62493, 52493, 52728, 50044]) (env2 := [3876, 10000, 20000, 30000, 40000, 40000, 42449]) (pen := fun _ => 0)
        (fun v _ => hw v) hLo_1_sub hpw_1_sub hoj_1 (by decide +kernel)
      have hphi_2 := cherry_step_3conn_11 (d := 1) (W0 := 6) (delta := 5) (thr_w := 5) (D := 10000) (ds := 2047) (shift := 205)
        hghlm hRb hRf hw hsame hopp hK24 hK2c hK22c hK23c (by omega) (by omega) hdeg_1 (by omega)
        [6, 4, 4, 4, 4, 0, 0] ojc2_11_1_6_5 (by decide +kernel) (by decide +kernel) ok_ch3_11_1_5 ok_ojc2_11_1_6_5
        (fun a ha1 ha2 => by interval_cases a <;> decide) (fun a ha1 ha2 => by interval_cases a <;> decide)
        hK2phi (by omega) huge_2 huE_2
      obtain ⟨K3, hK3sub, hK34, hK3c, hK32c, hK33c, hK3phi, hK3deg⟩ :=
        top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 50044) (by omega) (by omega) K2 (by omega) _
          (fun v hv => (u_min_of_checkLoMin (by decide +kernel : checkLoMin 6 50044 [88617, 82493, 72493, 62493, 52493, 52728, 50044] = true) (hw v)).trans (hLo_2 v hv)) hphi_2
      have hdeg_2 : ∀ v ∈ K3, 6 ≤ (K3.filter (R.Adj v)).card := fun v hv => by have := hK3deg v hv; omega
      have hLo_2_sub : ∀ v ∈ K3, [88617, 82493, 72493, 62493, 52493, 52728, 50044].getD (w v) 0 ≤ _ := fun v hv => hLo_2 v (hK3sub hv)
      have hpw_2_sub : ∀ v ∈ K3, 92493 ≤ _ + [3876, 10000, 20000, 30000, 40000, 40000, 42449].getD (w v) 0 + 0 := fun v hv => hpw_2 v (hK3sub hv)
      by_cases hs_2 : min (Finset.univ.filter fun x : Fin 31 => Sum.inl x ∈ K3).card
                           (Finset.univ.filter fun y : Fin 30 => Sum.inr y ∈ K3).card ≤ 10
      · exact hs23.1 hghlm htz hRb hw hsame hopp hK34 hK3c hK32c hdeg_2
          (fun v hv => (u_min_of_checkLoMin (by decide +kernel : checkLoMin 6 50044 [88617, 82493, 72493, 62493, 52493, 52728, 50044] = true) (hw v)).trans (hLo_2_sub v hv))
          hK3phi hpw_2_sub hs_2
      · have hoj_2 : ∀ x ∈ K3, 4 ≤ w x → ∀ y ∈ K3, R.Adj x y → w y ≤ 0 := fun x hx hwx y hy hxy => by
          have h1 := edge_oj_of_2conn_11 hghlm hRb hRf hw hopp hK34 hK3c hK32c (by omega) hdeg_2 ojc2_11_1_6_6 (by decide +kernel) ok_ojc2_11_1_6_6 hx hy hxy
          have := hw x; interval_cases w x <;> simp [ojc2_11_1_6_6] at h1 <;> omega
        obtain ⟨hLo_3, hpw_3, huge_3, huE_3⟩ := cherry_inv_transfer (W0 := 6) (thr := 4) (ojmax := 0) (delta := 6) (ds := 1726) (sh := 173)
          (Lo := [88617, 82493, 72493, 62493, 52493, 52728, 50044]) (env := [3876, 10000, 20000, 30000, 40000, 40000, 42449])
          (Lo2 := [86718, 82320, 72320, 62320, 62676, 62911, 60227]) (env2 := [5602, 10000, 20000, 30000, 30000, 30000, 32093]) (pen := fun _ => 0)
          (fun v _ => hw v) hLo_2_sub hpw_2_sub hoj_2 (by decide +kernel)
        have hphi_3 := cherry_step_3conn_11 (d := 1) (W0 := 6) (delta := 6) (thr_w := 4) (D := 10000) (ds := 1726) (shift := 173)
          hghlm hRb hRf hw hsame hopp hK34 hK3c hK32c hK33c (by omega) (by omega) hdeg_2 (by omega)
          [6, 3, 2, 1, 0, 0, 0] ojc2_11_1_6_6 (by decide +kernel) (by decide +kernel) ok_ch3_11_1_6 ok_ojc2_11_1_6_6
          (fun a ha1 ha2 => by interval_cases a <;> decide) (fun a ha1 ha2 => by interval_cases a <;> decide)
          hK3phi (by omega) huge_3 huE_3
        obtain ⟨K4, hK4sub, hK44, hK4c, hK42c, hK43c, hK4phi, hK4deg⟩ :=
          top2_subcore_on_K ht2 hRb (D := 10000) (u_min := 60227) (by omega) (by omega) K3 (by omega) _
            (fun v hv => (u_min_of_checkLoMin (by decide +kernel : checkLoMin 6 60227 [86718, 82320, 72320, 62320, 62676, 62911, 60227] = true) (hw v)).trans (hLo_3 v hv)) hphi_3
        have hdeg_3 : ∀ v ∈ K4, 7 ≤ (K4.filter (R.Adj v)).card := fun v hv => by have := hK4deg v hv; omega
        have hLo_3_sub : ∀ v ∈ K4, [86718, 82320, 72320, 62320, 62676, 62911, 60227].getD (w v) 0 ≤ _ := fun v hv => hLo_3 v (hK4sub hv)
        have hpw_3_sub : ∀ v ∈ K4, 92320 ≤ _ + [5602, 10000, 20000, 30000, 30000, 30000, 32093].getD (w v) 0 + 0 := fun v hv => hpw_3 v (hK4sub hv)
        by_cases hs_3 : min (Finset.univ.filter fun x : Fin 31 => Sum.inl x ∈ K4).card
                             (Finset.univ.filter fun y : Fin 30 => Sum.inr y ∈ K4).card ≤ 10
        · exact hs23.2 hghlm htz hRb hw hsame hopp hK44 hK4c hK42c hdeg_3
            (fun v hv => (u_min_of_checkLoMin (by decide +kernel : checkLoMin 6 60227 [86718, 82320, 72320, 62320, 62676, 62911, 60227] = true) (hw v)).trans (hLo_3_sub v hv))
            hK4phi hpw_3_sub hs_3
        · exact close_case2_voss_11 hjvz hRb hRf hK4c hK42c (fun v hv => (by omega : 7 ≤ 7).trans (hdeg_3 v hv)) (by omega)

lemma main : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro hs0 hs1 hs23 ht2 hghlm hjvz htz d W0 hd1 hd7 hW0 hch hR
  obtain ⟨R, w, hRb, hRf, hw, hEdge, hsame, hopp⟩ := hR
  rw [← bipEdgesIn_univ_eq] at hEdge
  change (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC10_11 11 d W0 + bipEdgesIn R Finset.univ + ∑ v, w v) at hEdge
  have hsame' : ∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 11 + d → forb r = true →
        ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d ∧
          ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (11 + d - r) + 1 = h) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ exactMaxT (11 + d) d forb (w x) := hsame
  have hopp' : ∀ x y, x.isLeft → y.isRight → ∀ forb : ℕ → Bool,
      (∀ r : ℕ, r < 11 + d → forb r = true →
        ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d ∧
          ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (11 + d - r) = h)) ∧
            ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
      w y ≤ exactMaxT (11 + d) d forb (w x) ∧
      w x ≤ exactMaxT (11 + d) d (fun r => forb ((11 + d - r) % (11 + d))) (w y) := hopp
  change pred11b1 d W0 = true at hch
  unfold pred11b1 at hch
  simp only [Bool.and_eq_true, beq_iff_eq] at hch
  rcases hch with ⟨rfl, rfl⟩
  have heC : eC10_11 11 1 6 = 42 := by decide +kernel
  rw [heC] at hEdge
  exact close_box_11_1_6 hs0 hs1 hs23 ht2 hghlm hjvz htz hRb hRf hw hEdge hsame' hopp'

end H10R1Ch_H4_H1_H4

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 :=
  H10R1Ch_H4_H1_H4.main
