import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H1` (`R2Micro_11`)

Closes all micro `r = 2` configurations on `m = 11` via exact bitmask Kneser,
`Top2CoreEngine`, strict Case I (`BipGHLM` + `Zipper`), and strict Case II (`Voss-Zuluaga` / `B2` / 3-conn cherry).
-/

namespace Erdos556R2Micro_11_H1_H3

open SimpleGraph Finset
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

private def eC1C2EqualGen (m d : ℕ) : ℕ :=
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

private def h41cPrimeCaseA (L : ℕ) : ℕ :=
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

private def eC1C2EqualW (m d W1 W2 : ℕ) : ℕ :=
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

private def eC1C2Base (m d1 d2 : ℕ) : ℕ :=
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

private def e12EdgeBound (e12B : ℕ → ℕ → ℕ → ℕ) (m d1 d2 W1 W2 : ℕ) : ℕ :=
  let L1 := m + d1
  let L2 := m + d2
  let b0 := min (e12B m d1 d2) (2 * L2 * W1)
  if d1 = d2 then min b0 (min (2 * L1 * W2) (eC1C2EqualW m d1 W1 W2)) else b0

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

private def e12_10_11 (m d1 d2 : ℕ) : ℕ :=
  if m = 10 ∧ d1 = 1 ∧ d2 = 2 then 56
  else if m = 10 ∧ d1 = 1 ∧ d2 = 3 then 60
  else if m = 10 ∧ d1 = 1 ∧ d2 = 4 then 72
  else if m = 10 ∧ d1 = 2 ∧ d2 = 2 then 46
  else if m = 10 ∧ d1 = 2 ∧ d2 = 3 then 54
  else if m = 10 ∧ d1 = 3 ∧ d2 = 3 then 34
  else if m = 11 ∧ d1 = 1 ∧ d2 = 1 then 60
  else if m = 11 ∧ d1 = 1 ∧ d2 = 2 then 60
  else if m = 11 ∧ d1 = 1 ∧ d2 = 3 then 66
  else if m = 11 ∧ d1 = 1 ∧ d2 = 4 then 72
  else if m = 11 ∧ d1 = 1 ∧ d2 = 5 then 96
  else if m = 11 ∧ d1 = 2 ∧ d2 = 2 then 52
  else if m = 11 ∧ d1 = 2 ∧ d2 = 3 then 58
  else if m = 11 ∧ d1 = 3 ∧ d2 = 3 then 34
  else eC1C2Base m d1 d2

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

private def diffFullWinMask (L maxA sm tm : ℕ) : ℕ :=
  (List.range maxA).foldl (fun acc r =>
    if r < L then
      let hit := (List.range L).any fun s =>
        ((sm >>> s) &&& 1 == 1) &&
        (((tm >>> ((s + L - r) % L)) &&& 1 == 1) || ((tm >>> ((s + r) % L)) &&& 1 == 1))
      if hit then acc ||| (1 <<< r) else acc
    else acc) 0

private def exactKneserFullForb (m d1 d2 p1 q1 p2 q2 : ℕ) : Bool :=
  if p1 = 0 ∨ q1 = 0 ∨ p2 = 0 ∨ q2 = 0 then false
  else
    let L1 := m + d1
    let L2 := m + d2
    let maxA := m + d1 - 1
    let df1 := (List.range (1 <<< L1)).filter (fun mk => isDfreeMask L1 d1 mk)
    let df2 := (List.range (1 <<< L2)).filter (fun mk => isDfreeMask L2 d2 mk)
    let s1s := df1.filter fun mk => popcntL L1 mk == p1 && (mk &&& 1 == 1)
    let t1s := df1.filter fun mk => popcntL L1 mk == q1
    let s2s := df2.filter fun mk => popcntL L2 mk == p2 && (mk &&& 1 == 1)
    let t2s := df2.filter fun mk => popcntL L2 mk == q2
    let w1s := (s1s.flatMap fun sm => t1s.map fun tm => diffFullWinMask L1 maxA sm tm).eraseDups
    let w2s := (s2s.flatMap fun sm => t2s.map fun tm => diffFullWinMask L2 maxA sm tm).eraseDups
    w1s.all fun m1 =>
      w2s.all fun m2 =>
        (List.range d1).any fun dh =>
          let h := m + dh
          (List.range (h - 1)).any fun r1 =>
            let r2 := h - r1 - 2
            (((m1 >>> r1) &&& 1) == 1) && (((m2 >>> r2) &&& 1) == 1)

private def isMicroR2_10_11 (m d1 d2 : ℕ) : Bool :=
  (m == 10 && ((d1 == 1 && (d2 == 1 || d2 == 2 || d2 == 3 || d2 == 4)) ||
               (d1 == 2 && (d2 == 2 || d2 == 3)))) ||
  (m == 11 && ((d1 == 1 && (d2 == 1 || d2 == 2 || d2 == 3 || d2 == 4)) ||
               (d1 == 2 && d2 == 2)))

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
private def cliqueExCap (Wkn : ℕ) (cls : List (List (ℕ × ℕ))) : ℕ :=
  (cls.map fun cl => cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0).sum
private def checkKneserCliques (m d1 d2 W1 W2 Wkn : ℕ) (cls : List (List (ℕ × ℕ))) : Bool :=
  (List.range (W1 + 1)).all (fun a =>
    (List.range (W2 + 1)).all fun b =>
      if a + b ≤ Wkn then true
      else cls.any fun cl => cl.contains (a, b)) &&
  cls.all (fun cl =>
    cl.all fun p => cl.all fun q => exactKneserFullForb m d1 d2 p.1 q.1 p.2 q.2)
private lemma sum_w_le_kneser_cliques {a b m d1 d2 W1 W2 Wkn : ℕ}
    {w1 w2 : Fin a ⊕ Fin b → ℕ}
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb m d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (cls : List (List (ℕ × ℕ)))
    (hchk : checkKneserCliques m d1 d2 W1 W2 Wkn cls = true)
    (S : Finset (Fin a ⊕ Fin b)) :
    (∑ v ∈ S, (w1 v + w2 v)) ≤ (∑ v ∈ S, min (w1 v + w2 v) Wkn) + 2 * cliqueExCap Wkn cls := by
  unfold checkKneserCliques at hchk; rw [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hcov, hcl_ok⟩
  have hside : ∀ (T : Finset (Fin a ⊕ Fin b)), (∀ x ∈ T, ∀ y ∈ T, x.isLeft = y.isLeft) →
      (∑ v ∈ T, (w1 v + w2 v - Wkn)) ≤ cliqueExCap Wkn cls := by
    intro T hTside
    have hcl_card : ∀ cl ∈ cls, (T.filter fun v => cl.contains (w1 v, w2 v)).card ≤ 1 := by
      intro cl hclm
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      rw [Finset.mem_filter] at hx hy
      by_contra hne
      have hbad := hkn x y hne (hTside x hx.1 y hy.1)
      have hpx := List.contains_iff_mem.mp hx.2
      have hpy := List.contains_iff_mem.mp hy.2
      have htr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcl_ok cl hclm) _ hpx) _ hpy
      rw [hbad] at htr; cases htr
    have hcl_sum : ∀ cl ∈ cls,
        (∑ v ∈ T.filter (fun v => cl.contains (w1 v, w2 v)), (w1 v + w2 v - Wkn)) ≤
          cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0 := by
      intro cl hclm
      have hle1 := hcl_card cl hclm
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]; simp
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        rw [hv, Finset.sum_singleton]
        have hvm : v ∈ T.filter (fun v => cl.contains (w1 v, w2 v)) := by rw [hv]; exact Finset.mem_singleton_self v
        have hmem : (w1 v, w2 v) ∈ cl := List.contains_iff_mem.mp (Finset.mem_filter.mp hvm).2
        have hfold : ∀ (l : List (ℕ × ℕ)) (init : ℕ),
            init ≤ l.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) init ∧
            ∀ p ∈ l, p.1 + p.2 - Wkn ≤ l.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) init := by
          intro l; induction l with
          | nil => intro init; simp
          | cons q qs ih =>
            intro init; simp only [List.foldl_cons]
            have hih := ih (max init (q.1 + q.2 - Wkn))
            refine ⟨(le_max_left _ _).trans hih.1, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hps
            · exact (le_max_right _ _).trans hih.1
            · exact hih.2 p hps
        exact (hfold cl 0).2 (w1 v, w2 v) hmem
    have haux : ∀ (l : List (List (ℕ × ℕ))) (U : Finset (Fin a ⊕ Fin b)),
        (∀ v ∈ U, w1 v + w2 v > Wkn → l.any (fun cl => cl.contains (w1 v, w2 v)) = true) →
        (∀ cl ∈ l, (∑ v ∈ U.filter (fun v => cl.contains (w1 v, w2 v)), (w1 v + w2 v - Wkn)) ≤
          cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0) →
        (∑ v ∈ U, (w1 v + w2 v - Wkn)) ≤ (l.map fun cl => cl.foldl (fun acc p => max acc (p.1 + p.2 - Wkn)) 0).sum := by
      intro l; induction l with
      | nil =>
        intro U hc _
        have hz : ∀ v ∈ U, w1 v + w2 v - Wkn = 0 := fun v hv => by
          by_contra hne; have hgt : w1 v + w2 v > Wkn := by omega
          have := hc v hv hgt; simp at this
        simp [Finset.sum_eq_zero hz]
      | cons cl rest ih =>
        intro U hc hsum
        rw [List.map_cons, List.sum_cons]
        let U1 := U.filter fun v => cl.contains (w1 v, w2 v)
        let U2 := U.filter fun v => !(cl.contains (w1 v, w2 v))
        have hsp : (∑ v ∈ U, (w1 v + w2 v - Wkn)) = (∑ v ∈ U1, (w1 v + w2 v - Wkn)) + (∑ v ∈ U2, (w1 v + w2 v - Wkn)) := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
            rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; simp at h2)]
          congr 1; ext v; simp only [U1, U2, Finset.mem_union, Finset.mem_filter]; cases cl.contains (w1 v, w2 v) <;> simp
        rw [hsp]
        refine Nat.add_le_add (hsum cl List.mem_cons_self) (ih U2 ?_ ?_)
        · intro v hv hgt; rw [Finset.mem_filter] at hv
          have ha := hc v hv.1 hgt; rw [List.any_cons, Bool.or_eq_true] at ha
          rcases ha with h1 | h2
          · rw [h1] at hv; simp at hv
          · exact h2
        · intro c hc'; refine le_trans ?_ (hsum c (List.mem_cons_of_mem _ hc'))
          refine Finset.sum_le_sum_of_subset fun v hv => ?_
          rw [Finset.mem_filter] at hv ⊢; exact ⟨(Finset.mem_filter.mp hv.1).1, hv.2⟩
    refine haux cls T (fun v _ hgt => ?_) hcl_sum
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcov (w1 v) (List.mem_range.mpr (by have := (hw v).1; omega)))
      (w2 v) (List.mem_range.mpr (by have := (hw v).2; omega))
    rw [if_neg (by omega)] at h1; exact h1
  let SL := S.filter fun v => v.isLeft
  let SR := S.filter fun v => v.isRight
  have hS_eq : (∑ v ∈ S, (w1 v + w2 v)) = (∑ v ∈ S, min (w1 v + w2 v) Wkn) + (∑ v ∈ S, (w1 v + w2 v - Wkn)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ => by omega
  have hS_sp : (∑ v ∈ S, (w1 v + w2 v - Wkn)) = (∑ v ∈ SL, (w1 v + w2 v - Wkn)) + (∑ v ∈ SR, (w1 v + w2 v - Wkn)) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [Finset.mem_filter] at h1 h2; cases v <;> simp at h1 h2)]
    congr 1; ext v; simp only [SL, SR, Finset.mem_union, Finset.mem_filter]; cases v <;> simp
  have hL := hside SL (fun x hx y hy => by
    rw [Finset.mem_filter] at hx hy; rw [hx.2, hy.2])
  have hR := hside SR (fun x hx y hy => by
    rw [Finset.mem_filter] at hx hy; cases x <;> cases y <;> simp_all)
  omega
/-- A path of odd length `2*k - 1` (`k >= 2`) between adjacent vertices closes to `C_{2k}`. -/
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
private lemma le_foldl_max_range (n : ℕ) (f : ℕ → ℕ) (init : ℕ) :
    init ≤ (List.range n).foldl (fun acc x => max acc (f x)) init ∧
    ∀ x, x < n → f x ≤ (List.range n).foldl (fun acc x => max acc (f x)) init := by
  have hgen : ∀ (l : List ℕ) (a : ℕ),
      a ≤ l.foldl (fun acc x => max acc (f x)) a ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) a := by
    intro l; induction l with
    | nil => intro a; simp
    | cons y ys ih =>
      intro a; simp only [List.foldl_cons]
      have h := ih (max a (f y))
      refine ⟨(le_max_left _ _).trans h.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hys
      · exact (le_max_right _ _).trans h.1
      · exact h.2 x hys
  have h := hgen (List.range n) init
  exact ⟨h.1, fun x hx => h.2 x (List.mem_range.mpr hx)⟩
/-- Constant-stack-depth Case-I single-cycle witness bound: returns `MA, MY ≤ W` satisfying `oa` with `sum_K w ≤ formula`. -/
private lemma exists_case1_weight_bound {aR bR W : ℕ}
    {K : Finset (Fin aR ⊕ Fin bR)} {w : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v ∈ K, w v ≤ W) (st oa : List ℕ)
    (hsame : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft → w y ≤ st.getD (w x) 0)
    (hopp : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → w y ≤ oa.getD (w x) 0 ∧ w x ≤ oa.getD (w y) 0)
    (hKA : (K.filter (·.isLeft)).Nonempty) (hKY : (K.filter (·.isRight)).Nonempty) :
    ∃ MA MY : ℕ, MA ≤ W ∧ MY ≤ W ∧ MY ≤ oa.getD MA 0 ∧ MA ≤ oa.getD MY 0 ∧
      (∑ v ∈ K, w v) ≤ MA + ((K.filter (·.isLeft)).card - 1) * min MA (st.getD MA 0) +
                        MY + ((K.filter (·.isRight)).card - 1) * min MY (st.getD MY 0) := by
  let KL := K.filter (·.isLeft)
  let KR := K.filter (·.isRight)
  obtain ⟨x0, hx0m, hx0max⟩ := Finset.exists_max_image KL w hKA
  obtain ⟨y0, hy0m, hy0max⟩ := Finset.exists_max_image KR w hKY
  have hx0K : x0 ∈ K := (Finset.mem_filter.mp hx0m).1
  have hx0L : x0.isLeft = true := (Finset.mem_filter.mp hx0m).2
  have hy0K : y0 ∈ K := (Finset.mem_filter.mp hy0m).1
  have hy0R : y0.isRight = true := (Finset.mem_filter.mp hy0m).2
  have hox := hopp x0 hx0K y0 hy0K hx0L hy0R
  have hsumL : (∑ x ∈ KL, w x) ≤ w x0 + (KL.card - 1) * min (w x0) (st.getD (w x0) 0) := by
    rw [← Finset.add_sum_erase KL w hx0m]
    have hrest : (∑ x ∈ KL.erase x0, w x) ≤ (KL.erase x0).card * min (w x0) (st.getD (w x0) 0) := by
      calc (∑ x ∈ KL.erase x0, w x)
          ≤ ∑ _ ∈ KL.erase x0, min (w x0) (st.getD (w x0) 0) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx1 := Finset.mem_erase.mp hx
            have hx2 := Finset.mem_filter.mp hx1.2
            exact le_min (hx0max x hx1.2) (hsame x0 hx0K x hx2.1 hx1.1.symm (by rw [hx0L, hx2.2]))
        _ = (KL.erase x0).card * min (w x0) (st.getD (w x0) 0) := by simp
    rw [Finset.card_erase_of_mem hx0m] at hrest; omega
  have hsumR : (∑ y ∈ KR, w y) ≤ w y0 + (KR.card - 1) * min (w y0) (st.getD (w y0) 0) := by
    rw [← Finset.add_sum_erase KR w hy0m]
    have hrest : (∑ y ∈ KR.erase y0, w y) ≤ (KR.erase y0).card * min (w y0) (st.getD (w y0) 0) := by
      calc (∑ y ∈ KR.erase y0, w y)
          ≤ ∑ _ ∈ KR.erase y0, min (w y0) (st.getD (w y0) 0) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hy1 := Finset.mem_erase.mp hy
            have hy2 := Finset.mem_filter.mp hy1.2
            have hy0L : y0.isLeft = false := by cases y0 <;> simp at hy0R ⊢
            have hyL : y.isLeft = false := by have h := hy2.2; cases y <;> simp at h ⊢
            exact le_min (hy0max y hy1.2) (hsame y0 hy0K y hy2.1 hy1.1.symm (by rw [hy0L, hyL]))
        _ = (KR.erase y0).card * min (w y0) (st.getD (w y0) 0) := by simp
    rw [Finset.card_erase_of_mem hy0m] at hrest; omega
  have hsplit : (∑ v ∈ K, w v) = (∑ x ∈ KL, w x) + (∑ y ∈ KR, w y) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [Finset.mem_filter] at h1 h2; cases v <;> simp at h1 h2)]
    congr 1; ext v; simp only [KL, KR, Finset.mem_union, Finset.mem_filter]; cases v <;> simp
  exact ⟨w x0, w y0, hw x0 hx0K, hw y0 hy0K, hox.1, hox.2, by
    rw [hsplit]; dsimp only [KL, KR] at hsumL hsumR ⊢
    have hadd := add_le_add hsumL hsumR; omega⟩
/-- Constant-stack-depth 2-cycle Case-I arithmetic checker (`den * (eK + sw1 + sw2) < rhs`). -/
private lemma exists_b2_joint_bound {aR bR delta W1 W2 Wkn : ℕ}
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    {K : Finset (Fin aR ⊕ Fin bR)} {w1 w2 : Fin aR ⊕ Fin bR → ℕ}
    (hw : ∀ v ∈ K, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (_hdelta : 1 ≤ delta)
    (oj1 oj2 : List ℕ)
    (hopp1 : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
      w1 y ≤ oj1.getD (w1 x) 0 ∧ w1 x ≤ oj1.getD (w1 y) 0)
    (hopp2 : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
      w2 y ≤ oj2.getD (w2 x) 0 ∧ w2 x ≤ oj2.getD (w2 y) 0)
    (hKA : (K.filter (·.isLeft)).Nonempty) (hKY : (K.filter (·.isRight)).Nonempty) :
    ∃ a1 a2 y1 y2 : ℕ, a1 ≤ W1 ∧ a2 ≤ W2 ∧ y1 ≤ W1 ∧ y2 ≤ W2 ∧
      let wcA := min (a1 + a2) Wkn
      let capY := min (min W1 (oj1.getD a1 0) + min W2 (oj2.getD a2 0)) Wkn
      let wcY := min (y1 + y2) Wkn
      let capA := min (min W1 (oj1.getD y1 0) + min W2 (oj2.getD y2 0)) Wkn
      (∑ v ∈ K, min (w1 v + w2 v) Wkn) ≤
        delta * min wcA capA + ((K.filter (·.isLeft)).card - delta) * wcA +
        delta * min wcY capY + ((K.filter (·.isRight)).card - delta) * wcY := by
  let KL := K.filter (·.isLeft)
  let KR := K.filter (·.isRight)
  let wc : Fin aR ⊕ Fin bR → ℕ := fun v => min (w1 v + w2 v) Wkn
  obtain ⟨x0, hx0m, hx0max⟩ := Finset.exists_max_image KL wc hKA
  obtain ⟨y0, hy0m, hy0max⟩ := Finset.exists_max_image KR wc hKY
  have hx0K : x0 ∈ K := (Finset.mem_filter.mp hx0m).1
  have hx0L : x0.isLeft = true := (Finset.mem_filter.mp hx0m).2
  have hy0K : y0 ∈ K := (Finset.mem_filter.mp hy0m).1
  have hy0R : y0.isRight = true := (Finset.mem_filter.mp hy0m).2
  let NY := K.filter (R.Adj x0)
  let NA := K.filter (R.Adj y0)
  have hNY_sub : NY ⊆ KR := by
    intro z hz; rw [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rcases hRb x0 z hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩
    · exact hr
    · cases x0 <;> simp at hx0L hr
  have hNA_sub : NA ⊆ KL := by
    intro z hz; rw [Finset.mem_filter] at hz ⊢
    refine ⟨hz.1, ?_⟩
    rcases hRb y0 z hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩
    · cases y0 <;> simp at hy0R hl
    · exact hl
  have hNY_card : delta ≤ NY.card := hdeg x0 hx0K
  have hNA_card : delta ≤ NA.card := hdeg y0 hy0K
  have hNY_le : NY.card ≤ KR.card := Finset.card_le_card hNY_sub
  have hNA_le : NA.card ≤ KL.card := Finset.card_le_card hNA_sub
  let capY := min (min W1 (oj1.getD (w1 x0) 0) + min W2 (oj2.getD (w2 x0) 0)) Wkn
  let capA := min (min W1 (oj1.getD (w1 y0) 0) + min W2 (oj2.getD (w2 y0) 0)) Wkn
  have hsumL : (∑ x ∈ KL, wc x) ≤ delta * min (wc x0) capA + (KL.card - delta) * wc x0 := by
    have hsp : (∑ x ∈ KL, wc x) = (∑ x ∈ NA, wc x) + (∑ x ∈ KL \ NA, wc x) :=
      (Finset.sum_sdiff hNA_sub).symm.trans (add_comm _ _)
    have h1 : (∑ x ∈ NA, wc x) ≤ NA.card * min (wc x0) capA := by
      calc (∑ x ∈ NA, wc x) ≤ ∑ _ ∈ NA, min (wc x0) capA := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxL := hNA_sub hx
            have hxK := (Finset.mem_filter.mp hx).1
            have hxadj : R.Adj x y0 := (Finset.mem_filter.mp hx).2.symm
            have h1x := (hopp1 x hxK y0 hy0K (Finset.mem_filter.mp hxL).2 hy0R hxadj).2
            have h2x := (hopp2 x hxK y0 hy0K (Finset.mem_filter.mp hxL).2 hy0R hxadj).2
            have hwx := hw x hxK
            exact le_min (hx0max x hxL) (by dsimp only [wc, capA]; omega)
        _ = NA.card * min (wc x0) capA := by simp
    have h2 : (∑ x ∈ KL \ NA, wc x) ≤ (KL.card - NA.card) * wc x0 := by
      calc (∑ x ∈ KL \ NA, wc x) ≤ ∑ _ ∈ KL \ NA, wc x0 :=
            Finset.sum_le_sum fun x hx => hx0max x (Finset.mem_sdiff.mp hx).1
        _ = (KL \ NA).card * wc x0 := by simp
        _ = (KL.card - NA.card) * wc x0 := by rw [Finset.card_sdiff_of_subset hNA_sub]
    have hmon : NA.card * min (wc x0) capA + (KL.card - NA.card) * wc x0 ≤
        delta * min (wc x0) capA + (KL.card - delta) * wc x0 := by
      have hm : min (wc x0) capA ≤ wc x0 := min_le_left _ _
      have ha1 : NA.card * min (wc x0) capA = delta * min (wc x0) capA + (NA.card - delta) * min (wc x0) capA := by
        rw [← Nat.add_mul]; congr 1; omega
      have ha2 : (KL.card - delta) * wc x0 = (NA.card - delta) * wc x0 + (KL.card - NA.card) * wc x0 := by
        rw [← Nat.add_mul]; congr 1; omega
      have hmul : (NA.card - delta) * min (wc x0) capA ≤ (NA.card - delta) * wc x0 := Nat.mul_le_mul_left _ hm
      omega
    omega
  have hsumR : (∑ y ∈ KR, wc y) ≤ delta * min (wc y0) capY + (KR.card - delta) * wc y0 := by
    have hsp : (∑ y ∈ KR, wc y) = (∑ y ∈ NY, wc y) + (∑ y ∈ KR \ NY, wc y) :=
      (Finset.sum_sdiff hNY_sub).symm.trans (add_comm _ _)
    have h1 : (∑ y ∈ NY, wc y) ≤ NY.card * min (wc y0) capY := by
      calc (∑ y ∈ NY, wc y) ≤ ∑ _ ∈ NY, min (wc y0) capY := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyR := hNY_sub hy
            have hyK := (Finset.mem_filter.mp hy).1
            have hyadj : R.Adj x0 y := (Finset.mem_filter.mp hy).2
            have h1y := (hopp1 x0 hx0K y hyK hx0L (Finset.mem_filter.mp hyR).2 hyadj).1
            have h2y := (hopp2 x0 hx0K y hyK hx0L (Finset.mem_filter.mp hyR).2 hyadj).1
            have hwy := hw y hyK
            exact le_min (hy0max y hyR) (by dsimp only [wc, capY]; omega)
        _ = NY.card * min (wc y0) capY := by simp
    have h2 : (∑ y ∈ KR \ NY, wc y) ≤ (KR.card - NY.card) * wc y0 := by
      calc (∑ y ∈ KR \ NY, wc y) ≤ ∑ _ ∈ KR \ NY, wc y0 :=
            Finset.sum_le_sum fun y hy => hy0max y (Finset.mem_sdiff.mp hy).1
        _ = (KR \ NY).card * wc y0 := by simp
        _ = (KR.card - NY.card) * wc y0 := by rw [Finset.card_sdiff_of_subset hNY_sub]
    have hmon : NY.card * min (wc y0) capY + (KR.card - NY.card) * wc y0 ≤
        delta * min (wc y0) capY + (KR.card - delta) * wc y0 := by
      have hm : min (wc y0) capY ≤ wc y0 := min_le_left _ _
      have ha1 : NY.card * min (wc y0) capY = delta * min (wc y0) capY + (NY.card - delta) * min (wc y0) capY := by
        rw [← Nat.add_mul]; congr 1; omega
      have ha2 : (KR.card - delta) * wc y0 = (NY.card - delta) * wc y0 + (KR.card - NY.card) * wc y0 := by
        rw [← Nat.add_mul]; congr 1; omega
      have hmul : (NY.card - delta) * min (wc y0) capY ≤ (NY.card - delta) * wc y0 := Nat.mul_le_mul_left _ hm
      omega
    omega
  have hsplit : (∑ v ∈ K, wc v) = (∑ x ∈ KL, wc x) + (∑ y ∈ KR, wc y) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 => by
      rw [Finset.mem_filter] at h1 h2; cases v <;> simp at h1 h2)]
    congr 1; ext v; simp only [KL, KR, Finset.mem_union, Finset.mem_filter]; cases v <;> simp
  exact ⟨w1 x0, w2 x0, w1 y0, w2 y0, (hw x0 hx0K).1, (hw x0 hx0K).2, (hw y0 hy0K).1, (hw y0 hy0K).2,
    by rw [hsplit]; dsimp only [KL, KR, wc, capA, capY] at hsumL hsumR ⊢; omega⟩
/- ### Fast `{2..d+1}`-Free Cover Tree & Fast Kernel-Safe `exactMaxT` / `exactKneserFullForb` -/
/-- Binary-tree verifier of recursion depth `<= L` checking that chunked `dfC` contains every `{2..d+1}`-free mask `< 2^L`. -/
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
      congr 1; funext acc t; simp only [hfb_eq]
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
      congr 1; funext acc t; simp only [hfb_eq]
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
private def checkWsetCover (L maxA p q : ℕ) (dfC : List (List ℕ)) (ws : List ℕ) : Bool :=
  dfC.all fun cs => cs.all fun sm =>
    if popcntL L sm == p && (sm &&& 1 == 1) then
      dfC.all fun ct => ct.all fun tm =>
        if popcntL L tm == q then ws.contains (diffFullWinMask L maxA sm tm) else true
    else true
private def checkKneserWsets (m d1 : ℕ) (ws1 ws2 : List ℕ) : Bool :=
  ws1.all fun m1 =>
    ws2.all fun m2 =>
      (List.range d1).any fun dh =>
        let h := m + dh
        (List.range (h - 1)).any fun r1 =>
          let r2 := h - r1 - 2
          ((m1 >>> r1) &&& 1 == 1) && ((m2 >>> r2) &&& 1 == 1)
private lemma exactKneserFullForb_of_wsets (m d1 d2 p1 q1 p2 q2 : ℕ)
    (hp1 : p1 ≠ 0) (hq1 : q1 ≠ 0) (hp2 : p2 ≠ 0) (hq2 : q2 ≠ 0)
    (df1 df2 : List (List ℕ)) (ws1 ws2 : List ℕ)
    (hcov1 : ∀ mk : ℕ, mk < 1 <<< (m + d1) → isDfreeMask (m + d1) d1 mk = true → ∃ c ∈ df1, mk ∈ c)
    (hcov2 : ∀ mk : ℕ, mk < 1 <<< (m + d2) → isDfreeMask (m + d2) d2 mk = true → ∃ c ∈ df2, mk ∈ c)
    (hw1 : checkWsetCover (m + d1) (m + d1 - 1) p1 q1 df1 ws1 = true)
    (hw2 : checkWsetCover (m + d2) (m + d1 - 1) p2 q2 df2 ws2 = true)
    (hk : checkKneserWsets m d1 ws1 ws2 = true) :
    exactKneserFullForb m d1 d2 p1 q1 p2 q2 = true := by
  unfold exactKneserFullForb
  have hnz : ¬ (p1 = 0 ∨ q1 = 0 ∨ p2 = 0 ∨ q2 = 0) := by tauto
  rw [if_neg hnz]
  rw [List.all_eq_true]; intro m1 hm1
  rw [List.all_eq_true]; intro m2 hm2
  rw [List.mem_eraseDups, List.mem_flatMap] at hm1 hm2
  obtain ⟨sm1, hsm1, htm1⟩ := hm1
  rw [List.mem_map] at htm1; obtain ⟨tm1, htm1, rfl⟩ := htm1
  rw [List.mem_filter, List.mem_filter, List.mem_range] at hsm1 htm1
  have hm1_ws : diffFullWinMask (m + d1) (m + d1 - 1) sm1 tm1 ∈ ws1 := by
    obtain ⟨cs, hcs, hsmc⟩ := hcov1 sm1 hsm1.1.1 hsm1.1.2
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hw1 cs hcs) sm1 hsmc
    rw [if_pos hsm1.2] at h1
    obtain ⟨ct, hct, htmc⟩ := hcov1 tm1 htm1.1.1 htm1.1.2
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 ct hct) tm1 htmc
    rw [if_pos htm1.2] at h2
    exact List.contains_iff_mem.mp h2
  obtain ⟨sm2, hsm2, htm2⟩ := hm2
  rw [List.mem_map] at htm2; obtain ⟨tm2, htm2, rfl⟩ := htm2
  rw [List.mem_filter, List.mem_filter, List.mem_range] at hsm2 htm2
  have hm2_ws : diffFullWinMask (m + d2) (m + d1 - 1) sm2 tm2 ∈ ws2 := by
    obtain ⟨cs, hcs, hsmc⟩ := hcov2 sm2 hsm2.1.1 hsm2.1.2
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hw2 cs hcs) sm2 hsmc
    rw [if_pos hsm2.2] at h1
    obtain ⟨ct, hct, htmc⟩ := hcov2 tm2 htm2.1.1 htm2.1.2
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 ct hct) tm2 htmc
    rw [if_pos htm2.2] at h2
    exact List.contains_iff_mem.mp h2
  exact List.all_eq_true.mp (List.all_eq_true.mp hk _ hm1_ws) _ hm2_ws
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
private lemma checkKneserCliques_of_pairs (m d1 d2 W1 W2 Wkn : ℕ)
    (cls : List (List (ℕ × ℕ)))
    (hcov : ((List.range (W1 + 1)).all fun a =>
      (List.range (W2 + 1)).all fun b =>
        if a + b ≤ Wkn then true else cls.any fun cl => cl.contains (a, b)) = true)
    (hpairs : ∀ cl ∈ cls, ∀ p ∈ cl, ∀ q ∈ cl, exactKneserFullForb m d1 d2 p.1 q.1 p.2 q.2 = true) :
    checkKneserCliques m d1 d2 W1 W2 Wkn cls = true := by
  unfold checkKneserCliques; rw [Bool.and_eq_true]
  refine ⟨hcov, ?_⟩
  rw [List.all_eq_true]; intro cl hcl
  rw [List.all_eq_true]; intro p hp
  rw [List.all_eq_true]; intro q hq
  exact hpairs cl hcl p hp q hq

private def jacksonBound (m a b : ℕ) : ℕ :=
  if min a b ≤ m - 1 then a * b
  else if min a b ≤ 2 * m - 2 then (m - 1) * max a b + min a b - (m - 1)
  else (m - 1) * (a + b - (2 * m - 3))
private lemma eR_le_jackson {a b m : ℕ} (hm : 5 ≤ m) (hjvz : JacksonVZ)
    {R : SimpleGraph (Fin a ⊕ Fin b)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) :
    bipEdgesIn R Finset.univ ≤ jacksonBound m a b := by
  rw [bipEdgesIn_univ_eq]; exact hjvz.1 m a b hm R hRb hRf
private def checkCase1PairLamLt (aK bK W1 W2 D lam eK rhs : ℕ)
    (st1 oa1 st2 oa2 : List ℕ) : Bool :=
  (List.range (W1 + 1)).all fun MA1 =>
    (List.range (W1 + 1)).all fun MY1 =>
      if MY1 ≤ oa1.getD MA1 0 ∧ MA1 ≤ oa1.getD MY1 0 then
        let s1 := MA1 + (aK - 1) * min MA1 (st1.getD MA1 0) + MY1 + (bK - 1) * min MY1 (st1.getD MY1 0)
        (List.range (W2 + 1)).all fun MA2 =>
          (List.range (W2 + 1)).all fun MY2 =>
            if MY2 ≤ oa2.getD MA2 0 ∧ MA2 ≤ oa2.getD MY2 0 then
              let s2 := MA2 + (aK - 1) * min MA2 (st2.getD MA2 0) + MY2 + (bK - 1) * min MY2 (st2.getD MY2 0)
              decide (D * eK + lam * (s1 + s2) < rhs)
            else true
      else true
private def checkB2JointLamLt (aK bK delta W1 W2 Wkn D lam eK rhs : ℕ)
    (oj1 oj2 : List ℕ) : Bool :=
  (List.range (W1 + 1)).all fun a1 =>
    (List.range (W2 + 1)).all fun a2 =>
      let wcA := min (a1 + a2) Wkn
      let capY := min (min W1 (oj1.getD a1 0) + min W2 (oj2.getD a2 0)) Wkn
      (List.range (W1 + 1)).all fun y1 =>
        (List.range (W2 + 1)).all fun y2 =>
          let wcY := min (y1 + y2) Wkn
          let capA := min (min W1 (oj1.getD y1 0) + min W2 (oj2.getD y2 0)) Wkn
          decide (D * eK + lam * (delta * min wcA capA + (aK - delta) * wcA +
            delta * min wcY capY + (bK - delta) * wcY) < rhs)
private def checkC1GridOk (m aR bR W1 W2 Wkn D lam C delta : ℕ)
    (st1 st2 oa1 oa2 oj1 oj2 : List ℕ) : Bool :=
  (List.range (aR + 1 - delta)).all fun ia =>
    let aK := delta + ia
    (List.range (bR + 1 - delta)).all fun ib =>
      let bK := delta + ib
      if min aK bK ≤ m - 1 then
        let eK := jacksonBound m aK bK
        let rhs := (aK + bK - 2) * C
        decide (D * eK + lam * ((aK + bK) * Wkn) < rhs) ||
        checkCase1PairLamLt aK bK W1 W2 D lam eK rhs st1 oa1 st2 oa2 ||
        checkB2JointLamLt aK bK delta W1 W2 Wkn D lam eK rhs oj1 oj2
      else true
private def checkR2Top2Ok (m d1 d2 W1 W2 T0 Wkn ex lam C delta : ℕ)
    (st1 st2 oa1 oa2 oj1 oj2 : List ℕ) : Bool :=
  let aR := 2 * m - 1 - d1 - d2
  let bR := 2 * m - 2 - d1 - d2
  let nR := aR + bR
  let E_EG := jacksonBound m aR bR
  let voss := (m + 3) / 2
  let rhsTot := lam * (T0 - 2 * ex) - (lam - 1000) * E_EG
  if ¬ (1000 ≤ lam ∧ 3 ≤ delta ∧ delta ≤ aR ∧ delta ≤ bR ∧
        2 * ex < T0 ∧ (lam - 1000) * E_EG < lam * (T0 - 2 * ex) ∧
        (nR * C < rhsTot ∨ (nR - 2) * C + 2 * lam * Wkn < rhsTot) ∧
        lam * Wkn + 1000 * (delta - 1) < C ∧ lam * Wkn + 2000 ≤ C) then false
  else
    (List.range (aR + 1 - delta)).all fun ia =>
      let aK := delta + ia
      (List.range (bR + 1 - delta)).all fun ib =>
        let bK := delta + ib
        let eK := jacksonBound m aK bK
        let rhs := (aK + bK - 2) * C
        if min aK bK ≤ m - 1 then
          decide (1000 * eK + lam * ((aK + bK) * Wkn) < rhs) ||
          checkCase1PairLamLt aK bK W1 W2 1000 lam eK rhs st1 oa1 st2 oa2 ||
          checkB2JointLamLt aK bK delta W1 W2 Wkn 1000 lam eK rhs oj1 oj2
        else
          decide (voss ≤ delta) ||
          decide (1000 * eK + lam * ((aK + bK) * Wkn) < rhs) ||
          checkB2JointLamLt aK bK delta W1 W2 Wkn 1000 lam eK rhs oj1 oj2
private lemma low_of_phi2_linear {a b : ℕ}
    {K : Finset (Fin a ⊕ Fin b)} {u wc : Fin a ⊕ Fin b → ℕ} {C D lam eK : ℕ}
    (hK2 : 2 ≤ K.card)
    (hEnv : ∀ v ∈ K, C ≤ u v + lam * wc v)
    (hphi : phi2 K u < D * eK) :
    (K.card - 2) * C < D * eK + lam * (∑ v ∈ K, wc v) := by
  have hne : K.offDiag.Nonempty := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    exact ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩
  obtain ⟨M, hM⟩ := Finset.max_of_nonempty (hne.image fun p => u p.1 + u p.2)
  have hmem := Finset.mem_of_max hM
  rw [Finset.mem_image] at hmem
  obtain ⟨⟨v1, v2⟩, hp, hpeq⟩ := hmem
  have hp' := Finset.mem_offDiag.mp hp
  let D2 : Finset (Fin a ⊕ Fin b) := {v1, v2}
  have hD2sub : D2 ⊆ K := by
    intro z hz; simp [D2] at hz; rcases hz with rfl | rfl; exact hp'.1; exact hp'.2.1
  have hD2card : D2.card = 2 := Finset.card_pair hp'.2.2
  have hsum_split : (∑ v ∈ K \ D2, u v) + (u v1 + u v2) = ∑ v ∈ K, u v := by
    have h1 := Finset.sum_sdiff hD2sub (f := u)
    rw [Finset.sum_pair hp'.2.2] at h1; exact h1
  have hphi_eq : phi2 K u = ∑ v ∈ K \ D2, u v := by
    dsimp only at hpeq; unfold phi2; rw [hM]; change (∑ v ∈ K, u v) - M = _; omega
  have hcard_sdiff : (K \ D2).card = K.card - 2 := by rw [Finset.card_sdiff_of_subset hD2sub, hD2card]
  have hsum_C : (K.card - 2) * C ≤ (∑ v ∈ K \ D2, u v) + lam * (∑ v ∈ K \ D2, wc v) := by
    calc (K.card - 2) * C = ∑ _ ∈ K \ D2, C := by rw [Finset.sum_const, smul_eq_mul, hcard_sdiff]
      _ ≤ ∑ v ∈ K \ D2, (u v + lam * wc v) := Finset.sum_le_sum fun v hv => hEnv v (Finset.mem_sdiff.mp hv).1
      _ = (∑ v ∈ K \ D2, u v) + lam * (∑ v ∈ K \ D2, wc v) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hwc_sub : ∑ v ∈ K \ D2, wc v ≤ ∑ v ∈ K, wc v := Finset.sum_le_sum_of_subset Finset.sdiff_subset
  have hmul_sub : lam * (∑ v ∈ K \ D2, wc v) ≤ lam * (∑ v ∈ K, wc v) := Nat.mul_le_mul_left lam hwc_sub
  omega
private lemma close_r2_direct_eg (hjvz : JacksonVZ)
    {m d1 d2 W1 W2 T0 : ℕ} (hm : 5 ≤ m)
    {R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    {w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hT0 : T0 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v))
    (hdead : jacksonBound m (2 * m - 1 - d1 - d2) (2 * m - 2 - d1 - d2) +
      ((2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2)) * (W1 + W2) < T0) : False := by
  have he := eR_le_jackson hm hjvz hRb hRf
  have hsum : (∑ v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2), (w1 v + w2 v)) ≤
      ((2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2)) * (W1 + W2) := by
    calc (∑ v, (w1 v + w2 v))
        ≤ ∑ _v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2), (W1 + W2) :=
          Finset.sum_le_sum fun v _ => Nat.add_le_add (hw v).1 (hw v).2
      _ = ((2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2)) * (W1 + W2) := by simp
  omega
private lemma close_r2_direct_kn (hjvz : JacksonVZ)
    {m d1 d2 W1 W2 T0 Wkn : ℕ} (hm : 5 ≤ m)
    {R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2))}
    {w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hT0 : T0 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb m d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (cls : List (List (ℕ × ℕ)))
    (hkn_chk : checkKneserCliques m d1 d2 W1 W2 Wkn cls = true)
    (hdead : jacksonBound m (2 * m - 1 - d1 - d2) (2 * m - 2 - d1 - d2) +
      ((2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2)) * Wkn + 2 * cliqueExCap Wkn cls < T0) : False := by
  have he := eR_le_jackson hm hjvz hRb hRf
  have hks := sum_w_le_kneser_cliques hw hkn cls hkn_chk Finset.univ
  have hwc : (∑ v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2), min (w1 v + w2 v) Wkn) ≤
      ((2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2)) * Wkn := by
    calc _ ≤ ∑ _v : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2), Wkn :=
            Finset.sum_le_sum fun v _ => min_le_right _ _
      _ = ((2 * m - 1 - d1 - d2) + (2 * m - 2 - d1 - d2)) * Wkn := by simp
  omega
private lemma core_sides_and_props {aR bR m delta : ℕ} (hm : 5 ≤ m) (hdel2 : 2 ≤ delta)
    (hjvz : JacksonVZ)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card) :
    let KA := Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K
    let KY := Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K
    delta ≤ KA.card ∧ KA.card ≤ aR ∧ delta ≤ KY.card ∧ KY.card ≤ bR ∧
    K.card = KA.card + KY.card ∧
    (K.filter (·.isLeft)).card = KA.card ∧ (K.filter (·.isRight)).card = KY.card ∧
    bipEdgesIn R K ≤ jacksonBound m KA.card KY.card := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, hEeq, hdegH, hdegA, hdegY⟩ := extract_bip_sub R hRb K
  let KA := Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K
  let KY := Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K
  change K.card = KA.card + KY.card at hKcard
  have hKL_eq : (K.filter (·.isLeft)).card = KA.card := by
    have hKA_le : KA.card ≤ aR := (Finset.card_le_univ KA).trans (by simp)
    refine Finset.card_bij (fun z _ => match z with | Sum.inl x => x | Sum.inr _ => ⟨0, by
      by_contra ha0; push_neg at ha0
      have ha_eq : aR = 0 := by omega
      have hKY_le : KY.card ≤ bR := (Finset.card_le_univ KY).trans (by simp)
      obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < KY.card)
      have hdy := hKdeg (Sum.inr y0) (Finset.mem_filter.mp hy0).2
      obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < (K.filter (R.Adj (Sum.inr y0))).card)
      rcases hRb _ _ (Finset.mem_filter.mp hw0).2 with ⟨hl, _⟩ | ⟨_, hl⟩
      · cases hl
      · cases w0 with
        | inl x => exact absurd x.isLt (by omega)
        | inr _ => cases hl⟩) ?_ ?_ ?_
    · intro z hz; rw [Finset.mem_filter] at hz; cases z with
      | inl x => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩
      | inr _ => simp at hz
    · intro z1 h1 z2 h2 heq; rw [Finset.mem_filter] at h1 h2
      cases z1 with
      | inl x1 => cases z2 with
        | inl x2 => exact congrArg Sum.inl heq
        | inr _ => simp at h2
      | inr _ => simp at h1
    · intro x hx; rw [Finset.mem_filter] at hx
      exact ⟨Sum.inl x, Finset.mem_filter.mpr ⟨hx.2, rfl⟩, rfl⟩
  have hKR_eq : (K.filter (·.isRight)).card = KY.card := by
    refine Finset.card_bij (fun z _ => match z with | Sum.inr y => y | Sum.inl _ => ⟨0, by
      by_contra hb0; push_neg at hb0
      have hb_eq : bR = 0 := by omega
      have hKA_le : KA.card ≤ aR := (Finset.card_le_univ KA).trans (by simp)
      have hKY0 : KY.card = 0 := by
        have := (Finset.card_le_univ KY).trans_eq (Fintype.card_fin bR); omega
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by omega : 0 < KA.card)
      have hdx := hKdeg (Sum.inl x0) (Finset.mem_filter.mp hx0).2
      obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < (K.filter (R.Adj (Sum.inl x0))).card)
      rcases hRb _ _ (Finset.mem_filter.mp hw0).2 with ⟨_, hr⟩ | ⟨hr, _⟩
      · cases w0 with
        | inl _ => cases hr
        | inr y => exact absurd y.isLt (by omega)
      · cases hr⟩) ?_ ?_ ?_
    · intro z hz; rw [Finset.mem_filter] at hz; cases z with
      | inl _ => simp at hz
      | inr y => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.1⟩
    · intro z1 h1 z2 h2 heq; rw [Finset.mem_filter] at h1 h2
      cases z1 with
      | inl _ => simp at h1
      | inr y1 => cases z2 with
        | inl _ => simp at h2
        | inr y2 => exact congrArg Sum.inr heq
    · intro y hy; rw [Finset.mem_filter] at hy
      exact ⟨Sum.inr y, Finset.mem_filter.mpr ⟨hy.2, rfl⟩, rfl⟩
  have hKA_le : KA.card ≤ aR := (Finset.card_le_univ KA).trans (by simp)
  have hKY_le : KY.card ≤ bR := (Finset.card_le_univ KY).trans (by simp)
  have hKA_pos : 0 < KA.card := by
    by_contra h0; push_neg at h0
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp (by omega : 0 < KY.card)
    have hdy := hKdeg (Sum.inr y0) (Finset.mem_filter.mp hy0).2
    have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (·.isLeft) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩
      rcases hRb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩
      · cases hl
      · exact hl
    have := (Finset.card_le_card hsub).trans_eq hKL_eq; omega
  have hKY_pos : 0 < KY.card := by
    by_contra h0; push_neg at h0
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hKA_pos
    have hdx := hKdeg (Sum.inl x0) (Finset.mem_filter.mp hx0).2
    have hsub : K.filter (R.Adj (Sum.inl x0)) ⊆ K.filter (·.isRight) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩
      rcases hRb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩
      · exact hr
      · cases hr
    have := (Finset.card_le_card hsub).trans_eq hKR_eq; omega
  have hKA_ge : delta ≤ KA.card := by
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hKY_pos
    have hdy := hKdeg (Sum.inr y0) (Finset.mem_filter.mp hy0).2
    have hsub : K.filter (R.Adj (Sum.inr y0)) ⊆ K.filter (·.isLeft) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩
      rcases hRb _ _ hz.2 with ⟨hl, _⟩ | ⟨_, hl⟩
      · cases hl
      · exact hl
    exact hdy.trans ((Finset.card_le_card hsub).trans_eq hKL_eq)
  have hKY_ge : delta ≤ KY.card := by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hKA_pos
    have hdx := hKdeg (Sum.inl x0) (Finset.mem_filter.mp hx0).2
    have hsub : K.filter (R.Adj (Sum.inl x0)) ⊆ K.filter (·.isRight) := fun z hz => by
      rw [Finset.mem_filter] at hz ⊢; refine ⟨hz.1, ?_⟩
      rcases hRb _ _ hz.2 with ⟨_, hr⟩ | ⟨hr, _⟩
      · exact hr
      · cases hr
    exact hdx.trans ((Finset.card_le_card hsub).trans_eq hKR_eq)
  have hHfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ H) := fun k hk ⟨embC⟩ => by
    let hom : H →g R := { toFun := fun z => (emb z).val, map_rel' := fun h => (hadj _ _).mp h }
    have hinj : Function.Injective hom := fun x y h => emb.injective (Subtype.ext h)
    exact hRfree k hk ⟨⟨⟨hom ∘ embC.toHom, fun h => hom.map_rel (embC.toHom.map_rel h)⟩, hinj.comp embC.injective⟩⟩
  have heK_le : bipEdgesIn R K ≤ jacksonBound m KA.card KY.card := by
    rw [hEeq]; exact hjvz.1 m KA.card KY.card hm H hHb hHfree
  exact ⟨hKA_ge, hKA_le, hKY_ge, hKY_le, hKcard, hKL_eq, hKR_eq, heK_le⟩
private lemma opp_adj_trade_in_core {aR bR m d1 d2 W1 W2 delta : ℕ}
    (hghlm : BipGHLM) (hdel2 : 2 ≤ delta)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w1 w2 : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d1 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x) ∧
        w1 x ≤ exactMaxT (m + d1) d1 (fun r => forb ((m + d1 - r) % (m + d1))) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d2 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x) ∧
        w2 x ≤ exactMaxT (m + d2) d2 (fun r => forb ((m + d2 - r) % (m + d2))) (w2 y)))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (oj1 oj2 : List ℕ) (h1len : W1 < oj1.length) (h2len : W2 < oj2.length)
    (h1chk : checkOppTradeTable m d1 W1 (delta - 1) 2 (m - delta + 1) true oj1 = true)
    (h2chk : checkOppTradeTable m d2 W2 (delta - 1) 2 (m - delta + 1) true oj2 = true) :
    ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight → R.Adj x y →
      (w1 y ≤ oj1.getD (w1 x) 0 ∧ w1 x ≤ oj1.getD (w1 y) 0) ∧
      (w2 y ≤ oj2.getD (w2 x) 0 ∧ w2 x ≤ oj2.getD (w2 y) 0) := by
  obtain ⟨H, emb, hadj, hisL, hHb, hKcard, _, hdegH, _, _⟩ := extract_bip_sub R hRb K
  have hH2c := two_conn_of_iso emb hadj hKc hK2c
  have hHdeg : ∀ v, delta ≤ (Finset.univ.filter fun w => H.Adj v w).card := fun v => by
    rw [hdegH v]; exact hKdeg (emb v).val (emb v).2
  intro x hx y hy hxL hyR hxy
  let x' := emb.symm ⟨x, hx⟩
  let y' := emb.symm ⟨y, hy⟩
  have hne' : x' ≠ y' := fun h => by
    have h1 : x = y := congrArg Subtype.val (emb.symm.injective h)
    subst h1; cases x <;> simp at hxL hyR
  obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hHdeg (by omega) x' y' hne'
  have hodd : ℓ % 2 = 1 := by
    obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
    have hpar := bip_walk_parity hHb P0
    have hx'L : x'.isLeft = true := (hisL x').mp (by simp [x', hxL])
    have hy'L : y'.isLeft = false := by
      have hyL : y.isLeft = false := by cases y <;> simp at hyR ⊢
      cases hyc : y'.isLeft
      · rfl
      · exfalso; have := (hisL y').mpr hyc; simp [y', hyL] at this
    have hne_par : ℓ % 2 ≠ 0 := by
      intro h0; have := hpar.mpr (by rw [hP0l]; omega); rw [hx'L, hy'L] at this; cases this
    omega
  let l0 := (ℓ + 1) / 2
  have hl0_ge : 2 ≤ l0 := by omega
  have hpaths : ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
    intro j hj
    obtain ⟨P, hPp, hPl⟩ := hPex j hj
    obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
    have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
    have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
    exact ⟨Q.copy he1 he2,
      by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup,
      by rw [SimpleGraph.Walk.length_copy, hQl, hPl]; omega⟩
  have hl0_hi : l0 ≤ m - delta + 1 := by
    by_contra hbig; push_neg at hbig
    obtain ⟨P, hPp, hPl⟩ := hpaths (delta - 2) (by omega)
    have hk_ge : m ≤ l0 + (delta - 2) := by omega
    exact hRfree (l0 + (delta - 2)) hk_ge (cycle_of_path_and_adj hxy (l0 + (delta - 2)) (by omega) P hPp hPl)
  have hP1 : ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * 1 - 1 :=
    ⟨SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, by simp [SimpleGraph.Walk.isPath_def, hxy.ne], rfl⟩
  exact ⟨opp_trade_of_table (fun v => (hw v).1) (fun u v hu hv => (htrade_opp u v hu hv).1) oj1 h1chk hxL hyR
        (by have := (hw x).1; omega) (by have := (hw y).1; omega) (fun _ => hxy) l0 hl0_ge hl0_hi (by omega) hpaths,
    opp_trade_of_table (fun v => (hw v).2) (fun u v hu hv => (htrade_opp u v hu hv).2) oj2 h2chk hxL hyR
      (by have := (hw x).2; omega) (by have := (hw y).2; omega) (fun _ => hxy) l0 hl0_ge hl0_hi (by omega) hpaths⟩

private lemma kill_case1_core_linear {aR bR m d1 d2 W1 W2 Wkn D lam C delta : ℕ}
    (hghlm : BipGHLM) (hjvz : JacksonVZ) (hm : 5 ≤ m) (hdel2 : 2 ≤ delta)
    {R : SimpleGraph (Fin aR ⊕ Fin bR)} {w1 w2 : Fin aR ⊕ Fin bR → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d1 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (m + d2 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d1 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d1 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d1 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT (m + d1) d1 forb (w1 x) ∧
        w1 x ≤ exactMaxT (m + d1) d1 (fun r => forb ((m + d1 - r) % (m + d1))) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < m + d2 → forb r = true →
          ∃ h : ℕ, m ≤ h ∧ h < m + d2 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (m + d2 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT (m + d2) d2 forb (w2 x) ∧
        w2 x ≤ exactMaxT (m + d2) d2 (fun r => forb ((m + d2 - r) % (m + d2))) (w2 y)))
    {K : Finset (Fin aR ⊕ Fin bR)} (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set (Fin aR ⊕ Fin bR))).Connected)
    (hK2c : ∀ x : (K : Set (Fin aR ⊕ Fin bR)), ((R.induce (K : Set (Fin aR ⊕ Fin bR))).induce {z | z ≠ x}).Connected)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (hC1 : min (Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K).card
               (Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K).card ≤ m - 1)
    (hlow : (K.card - 2) * C < D * bipEdgesIn R K + lam * (∑ v ∈ K, min (w1 v + w2 v) Wkn))
    (st1 st2 oa1 oa2 oj1 oj2 : List ℕ)
    (hst1_len : W1 < st1.length) (hst2_len : W2 < st2.length)
    (hoa1_len : W1 < oa1.length) (hoa2_len : W2 < oa2.length)
    (hoj1_len : W1 < oj1.length) (hoj2_len : W2 < oj2.length)
    (hst1_chk : checkSameTradeTable m d1 W1 (delta - 1) 1 (m - delta + 1) st1 = true)
    (hst2_chk : checkSameTradeTable m d2 W2 (delta - 1) 1 (m - delta + 1) st2 = true)
    (hoa1_chk : checkOppTradeTable m d1 W1 (delta - 1) 2 (m - delta + 1) false oa1 = true)
    (hoa2_chk : checkOppTradeTable m d2 W2 (delta - 1) 2 (m - delta + 1) false oa2 = true)
    (hoj1_chk : checkOppTradeTable m d1 W1 (delta - 1) 2 (m - delta + 1) true oj1 = true)
    (hoj2_chk : checkOppTradeTable m d2 W2 (delta - 1) 2 (m - delta + 1) true oj2 = true)
    (hcell : let KA := Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K
             let KY := Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K
             let eK := jacksonBound m KA.card KY.card
             let rhs := (KA.card + KY.card - 2) * C
             (decide (D * eK + lam * ((KA.card + KY.card) * Wkn) < rhs) ||
              checkCase1PairLamLt KA.card KY.card W1 W2 D lam eK rhs st1 oa1 st2 oa2 ||
              checkB2JointLamLt KA.card KY.card delta W1 W2 Wkn D lam eK rhs oj1 oj2) = true) :
    False := by
  let KA := Finset.univ.filter fun x : Fin aR => Sum.inl x ∈ K
  let KY := Finset.univ.filter fun y : Fin bR => Sum.inr y ∈ K
  let wc : Fin aR ⊕ Fin bR → ℕ := fun v => min (w1 v + w2 v) Wkn
  obtain ⟨hKA_ge, hKA_le, hKY_ge, hKY_le, hKcard, hKL_eq, hKR_eq, heK_le⟩ :=
    core_sides_and_props hm hdel2 hjvz hRb hRfree hK4 hKc hK2c hKdeg
  change delta ≤ KA.card at hKA_ge; change KA.card ≤ aR at hKA_le
  change delta ≤ KY.card at hKY_ge; change KY.card ≤ bR at hKY_le
  change K.card = KA.card + KY.card at hKcard
  change (K.filter (·.isLeft)).card = KA.card at hKL_eq
  change (K.filter (·.isRight)).card = KY.card at hKR_eq
  change bipEdgesIn R K ≤ jacksonBound m KA.card KY.card at heK_le
  change min KA.card KY.card ≤ m - 1 at hC1
  change (K.card - 2) * C < D * bipEdgesIn R K + lam * (∑ v ∈ K, wc v) at hlow
  have hKA_ne : (K.filter (·.isLeft)).Nonempty := Finset.card_pos.mp (by rw [hKL_eq]; omega)
  have hKY_ne : (K.filter (·.isRight)).Nonempty := Finset.card_pos.mp (by rw [hKR_eq]; omega)
  change (decide (D * jacksonBound m KA.card KY.card + lam * ((KA.card + KY.card) * Wkn) < (KA.card + KY.card - 2) * C) ||
          checkCase1PairLamLt KA.card KY.card W1 W2 D lam (jacksonBound m KA.card KY.card) ((KA.card + KY.card - 2) * C) st1 oa1 st2 oa2 ||
          checkB2JointLamLt KA.card KY.card delta W1 W2 Wkn D lam (jacksonBound m KA.card KY.card) ((KA.card + KY.card - 2) * C) oj1 oj2) = true at hcell
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with (hWkn_win | hC1_win) | hB2_win
  · have hsw : (∑ v ∈ K, wc v) ≤ (KA.card + KY.card) * Wkn := by
      calc (∑ v ∈ K, wc v) ≤ ∑ _ ∈ K, Wkn := Finset.sum_le_sum fun v _ => min_le_right _ _
        _ = (KA.card + KY.card) * Wkn := by rw [Finset.sum_const, smul_eq_mul, hKcard]
    have h1 := Nat.mul_le_mul_left D heK_le
    have h2 := Nat.mul_le_mul_left lam hsw
    rw [hKcard] at hlow; omega
  · obtain ⟨H, emb, hadj, hisL, hHb, _, _, hdegH, _, _⟩ := extract_bip_sub R hRb K
    have hH2c := two_conn_of_iso emb hadj hKc hK2c
    have hHdeg : ∀ v, delta ≤ (Finset.univ.filter fun w => H.Adj v w).card := fun v => by
      rw [hdegH v]; exact hKdeg (emb v).val (emb v).2
    have hsame_K : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → x.isLeft = y.isLeft →
        w1 y ≤ st1.getD (w1 x) 0 ∧ w2 y ≤ st2.getD (w2 x) 0 := by
      intro x hx y hy hxy hsame
      let x' := emb.symm ⟨x, hx⟩
      let y' := emb.symm ⟨y, hy⟩
      have hne' : x' ≠ y' := fun h => hxy (congrArg Subtype.val (emb.symm.injective h))
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hHdeg (by omega) x' y' hne'
      have hx'y' : x'.isLeft = y'.isLeft := by
        have h1 := hisL x'; have h2 := hisL y'
        have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
        have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
        rw [he1] at h1; rw [he2] at h2
        cases hxL : x'.isLeft <;> cases hyL : y'.isLeft <;> simp only [hxL, hyL] at h1 h2 ⊢
        · exfalso; rw [← hsame] at h2; cases hx' : x.isLeft <;> simp [hx'] at h1 h2
        · exfalso; rw [← hsame] at h2; cases hx' : x.isLeft <;> simp [hx'] at h1 h2
      have hev : ℓ % 2 = 0 := by
        obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
        have := (bip_walk_parity hHb P0).mp hx'y'; rw [hP0l] at this; omega
      let l0 := ℓ / 2
      have hl0_hi : l0 ≤ m - delta + 1 := by
        obtain ⟨Pmax, hPp, hPl⟩ := hPex (delta - 2) (by omega)
        have hwl := walk_len_le_two_sides hHb Pmax hPp
        cases hxL : x'.isLeft
        · have hxr : x'.isRight = true := by cases hx' : x' <;> simp [hx'] at hxL ⊢
          have hyL : y'.isLeft = false := by rw [← hx'y', hxL]
          have hyr : y'.isRight = true := by cases hy' : y' <;> simp [hy'] at hyL ⊢
          have hlen_le : Pmax.length ≤ 2 * min KA.card KY.card := by
            have ⟨h1, h2⟩ := hwl.2.1 hxr hyr
            by_cases hle : KA.card ≤ KY.card
            · rw [min_eq_left hle]; exact h1
            · rw [min_eq_right (by omega)]; exact h2.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
          dsimp only [l0]; omega
        · have hyL : y'.isLeft = true := by rw [← hx'y', hxL]
          have hlen_le : Pmax.length ≤ 2 * min KA.card KY.card := by
            have ⟨h1, h2⟩ := hwl.1 hxL hyL
            by_cases hle : KA.card ≤ KY.card
            · rw [min_eq_left hle]; exact h1.trans (Nat.mul_le_mul_left 2 (Nat.sub_le _ _))
            · rw [min_eq_right (by omega)]; exact h2
          dsimp only [l0]; omega
      have hpaths : ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) := by
        intro j hj
        obtain ⟨P, hPp, hPl⟩ := hPex j hj
        obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
        have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
        have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
        exact ⟨Q.copy he1 he2,
          by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup,
          by rw [SimpleGraph.Walk.length_copy, hQl, hPl]; omega⟩
      exact ⟨same_trade_of_table (fun v => (hw v).1) (fun u v huv hs => (htrade_same u v huv hs).1) st1 hst1_chk hxy hsame
              (by have := (hw x).1; omega) l0 (by omega) hl0_hi (by omega) hpaths,
             same_trade_of_table (fun v => (hw v).2) (fun u v huv hs => (htrade_same u v huv hs).2) st2 hst2_chk hxy hsame
              (by have := (hw x).2; omega) l0 (by omega) hl0_hi (by omega) hpaths⟩
    have hopp_all_K : ∀ x ∈ K, ∀ y ∈ K, x.isLeft → y.isRight →
        (w1 y ≤ oa1.getD (w1 x) 0 ∧ w1 x ≤ oa1.getD (w1 y) 0) ∧
        (w2 y ≤ oa2.getD (w2 x) 0 ∧ w2 x ≤ oa2.getD (w2 y) 0) := by
      intro x hx y hy hxL hyR
      let x' := emb.symm ⟨x, hx⟩
      let y' := emb.symm ⟨y, hy⟩
      have hne' : x' ≠ y' := fun h => by
        have h1 : x = y := congrArg Subtype.val (emb.symm.injective h)
        subst h1; cases x <;> simp at hxL hyR
      obtain ⟨ℓ, hℓ2, hPex⟩ := bipghlm_in_2conn hghlm H hHb hH2c hdel2 hHdeg (by omega) x' y' hne'
      have hx'L : x'.isLeft = true := (hisL x').mp (by simp [x', hxL])
      have hy'L : y'.isLeft = false := by
        have hyL : y.isLeft = false := by cases y <;> simp at hyR ⊢
        cases hyc : y'.isLeft
        · rfl
        · exfalso; have := (hisL y').mpr hyc; simp [y', hyL] at this
      have hodd : ℓ % 2 = 1 := by
        obtain ⟨P0, _, hP0l⟩ := hPex 0 (by omega)
        have hpar := bip_walk_parity hHb P0
        have hne0 : ℓ % 2 ≠ 0 := by
          intro h0; have := hpar.mpr (by rw [hP0l]; omega); rw [hx'L, hy'L] at this; cases this
        omega
      let l0 := (ℓ + 1) / 2
      have hl0_hi : l0 ≤ m - delta + 1 := by
        obtain ⟨Pmax, hPp, hPl⟩ := hPex (delta - 2) (by omega)
        have hlen_le : Pmax.length ≤ 2 * min KA.card KY.card - 1 := by
          have ⟨h1, h2⟩ := (walk_len_le_two_sides hHb Pmax hPp).2.2 (by rw [hx'L, hy'L]; decide)
          by_cases hle : KA.card ≤ KY.card
          · rw [min_eq_left hle]; omega
          · rw [min_eq_right (by omega)]; omega
        dsimp only [l0]; omega
      have hpaths : ∀ j : ℕ, j < delta - 1 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) - 1 := by
        intro j hj
        obtain ⟨P, hPp, hPl⟩ := hPex j hj
        obtain ⟨Q, hQp, hQl⟩ := lift_walk_emb emb hadj P hPp
        have he1 : (emb x').val = x := congrArg Subtype.val (emb.apply_symm_apply ⟨x, hx⟩)
        have he2 : (emb y').val = y := congrArg Subtype.val (emb.apply_symm_apply ⟨y, hy⟩)
        exact ⟨Q.copy he1 he2,
          by rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]; exact hQp.support_nodup,
          by rw [SimpleGraph.Walk.length_copy, hQl, hPl]; omega⟩
      exact ⟨opp_trade_of_table (fun v => (hw v).1) (fun u v hu hv => (htrade_opp u v hu hv).1) oa1 hoa1_chk hxL hyR
              (by have := (hw x).1; omega) (by have := (hw y).1; omega) (fun h => by cases h) l0 (by omega) hl0_hi (by omega) hpaths,
             opp_trade_of_table (fun v => (hw v).2) (fun u v hu hv => (htrade_opp u v hu hv).2) oa2 hoa2_chk hxL hyR
              (by have := (hw x).2; omega) (by have := (hw y).2; omega) (fun h => by cases h) l0 (by omega) hl0_hi (by omega) hpaths⟩
    obtain ⟨MA1, MY1, hMA1, hMY1, hoa1a, hoa1b, hs1⟩ := exists_case1_weight_bound (fun v _ => (hw v).1) st1 oa1
      (fun x hx y hy hxy hs => (hsame_K x hx y hy hxy hs).1)
      (fun x hx y hy hxL hyR => (hopp_all_K x hx y hy hxL hyR).1) hKA_ne hKY_ne
    obtain ⟨MA2, MY2, hMA2, hMY2, hoa2a, hoa2b, hs2⟩ := exists_case1_weight_bound (fun v _ => (hw v).2) st2 oa2
      (fun x hx y hy hxy hs => (hsame_K x hx y hy hxy hs).2)
      (fun x hx y hy hxL hyR => (hopp_all_K x hx y hy hxL hyR).2) hKA_ne hKY_ne
    rw [hKL_eq, hKR_eq] at hs1 hs2
    have hle_add : (∑ v ∈ K, wc v) ≤ (∑ v ∈ K, w1 v) + (∑ v ∈ K, w2 v) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun v _ => min_le_left _ _
    unfold checkCase1PairLamLt at hC1_win
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hC1_win MA1 (List.mem_range.mpr (by omega)))
      MY1 (List.mem_range.mpr (by omega))
    rw [if_pos ⟨hoa1a, hoa1b⟩] at h1
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 MA2 (List.mem_range.mpr (by omega)))
      MY2 (List.mem_range.mpr (by omega))
    rw [if_pos ⟨hoa2a, hoa2b⟩, decide_eq_true_eq] at h2
    have hsw := hle_add.trans (Nat.add_le_add hs1 hs2)
    have hD := Nat.mul_le_mul_left D heK_le
    have hL := Nat.mul_le_mul_left lam hsw
    rw [hKcard] at hlow; omega
  · have hopp_K := opp_adj_trade_in_core hghlm hdel2 hRb hRfree hw htrade_opp hK4 hKc hK2c hKdeg
      oj1 oj2 hoj1_len hoj2_len hoj1_chk hoj2_chk
    obtain ⟨a1, a2, y1, y2, ha1, ha2, hy1, hy2, hsw⟩ :=
      exists_b2_joint_bound hRb (fun v _ => hw v) hKdeg (by omega) oj1 oj2
        (fun x hx y hy hxL hyR hxy => (hopp_K x hx y hy hxL hyR hxy).1)
        (fun x hx y hy hxL hyR hxy => (hopp_K x hx y hy hxL hyR hxy).2)
        hKA_ne hKY_ne
    rw [hKL_eq, hKR_eq] at hsw
    unfold checkB2JointLamLt at hB2_win
    have h4 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hB2_win
      a1 (List.mem_range.mpr (by omega))) a2 (List.mem_range.mpr (by omega)))
      y1 (List.mem_range.mpr (by omega))) y2 (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq] at h4
    have hD := Nat.mul_le_mul_left D heK_le
    have hL := Nat.mul_le_mul_left lam hsw
    rw [hKcard] at hlow; exact lt_asymm hlow ((Nat.add_le_add hD hL).trans_lt h4)
private def df_11_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 33, 34, 35, 36, 38, 48, 49, 50, 51], [64, 65, 66, 67, 68, 70, 72, 73, 76, 96, 97, 98, 99, 100, 102, 128, 129, 130, 131, 132, 134, 136, 137, 140, 144], [145, 146, 147, 152, 153, 192, 193, 194, 195, 196, 198, 200, 201, 204, 256, 257, 258, 259, 260, 262, 264, 265, 268, 272, 273], [274, 275, 280, 281, 288, 289, 290, 291, 292, 294, 304, 305, 306, 307, 384, 385, 386, 387, 388, 390, 392, 393, 396, 400, 401], [402, 403, 408, 409, 512, 513, 514, 515, 516, 518, 520, 521, 524, 528, 529, 530, 531, 536, 537, 544, 545, 546, 547, 548, 550], [560, 561, 562, 563, 576, 577, 578, 579, 580, 582, 584, 585, 588, 608, 609, 610, 611, 612, 614, 768, 769, 770, 771, 772, 774], [776, 777, 780, 784, 785, 786, 787, 792, 793, 800, 801, 802, 803, 804, 806, 816, 817, 818, 819, 1024, 1026, 1028, 1030, 1032, 1036], [1040, 1042, 1048, 1056, 1058, 1060, 1062, 1072, 1074, 1088, 1090, 1092, 1094, 1096, 1100, 1120, 1122, 1124, 1126, 1152, 1154, 1156, 1158, 1160, 1164], [1168, 1170, 1176, 1216, 1218, 1220, 1222, 1224, 1228, 1536, 1538, 1540, 1542, 1544, 1548, 1552, 1554, 1560, 1568, 1570, 1572, 1574, 1584, 1586, 1600], [1602, 1604, 1606, 1608, 1612, 1632, 1634, 1636, 1638, 2048, 2049, 2052, 2056, 2057, 2060, 2064, 2065, 2072, 2073, 2080, 2081, 2084, 2096, 2097, 2112], [2113, 2116, 2120, 2121, 2124, 2144, 2145, 2148, 2176, 2177, 2180, 2184, 2185, 2188, 2192, 2193, 2200, 2201, 2240, 2241, 2244, 2248, 2249, 2252, 2304], [2305, 2308, 2312, 2313, 2316, 2320, 2321, 2328, 2329, 2336, 2337, 2340, 2352, 2353, 2432, 2433, 2436, 2440, 2441, 2444, 2448, 2449, 2456, 2457, 3072], [3076, 3080, 3084, 3088, 3096, 3104, 3108, 3120, 3136, 3140, 3144, 3148, 3168, 3172, 3200, 3204, 3208, 3212, 3216, 3224, 3264, 3268, 3272, 3276]]
private lemma cov_11_1 : ∀ mk : ℕ, mk < 1 <<< 12 → isDfreeMask 12 1 mk = true → ∃ c ∈ df_11_1, mk ∈ c :=
  dfree_cover_of_tree 12 1 df_11_1 (by decide +kernel)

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

private lemma checkSameTradeTable_mono_W {m d W W' k l0_min l0_max : ℕ} {tbl : List ℕ}
    (hWW : W ≤ W') (h : checkSameTradeTable m d W' k l0_min l0_max tbl = true) :
    checkSameTradeTable m d W k l0_min l0_max tbl = true := by
  unfold checkSameTradeTable at h ⊢
  rw [List.all_eq_true]; intro wS hwS; rw [List.all_eq_true]; intro di hdi
  have h1 := decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h wS hwS) di hdi)
  rw [decide_eq_true_eq]; exact (min_le_min_right _ hWW).trans h1
private lemma checkOppTradeTable_mono_W {m d W W' k l0_min l0_max : ℕ} {hasEdge : Bool} {tbl : List ℕ}
    (hWW : W ≤ W') (h : checkOppTradeTable m d W' k l0_min l0_max hasEdge tbl = true) :
    checkOppTradeTable m d W k l0_min l0_max hasEdge tbl = true := by
  unfold checkOppTradeTable at h ⊢
  rw [List.all_eq_true]; intro wS hwS; rw [List.all_eq_true]; intro di hdi
  have h1 := decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h wS hwS) di hdi)
  rw [decide_eq_true_eq]
  exact ⟨(min_le_min_right _ hWW).trans h1.1, (min_le_min_right _ hWW).trans h1.2⟩
private lemma ch3_5_zero {a : ℕ} (h5 : 5 ≤ a) : [6, 4, 4, 4, 4, 0, 0].getD a 0 = 0 := by
  match a with
  | 5 => rfl
  | 6 => rfl
  | _ + 7 => rfl
private lemma cherry_3conn_paths_m11_d5 {a b : ℕ}
    (hghlm : BipGHLM)
    {R : SimpleGraph (Fin a ⊕ Fin b)}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRfree : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    {K : Finset (Fin a ⊕ Fin b)} (hK4 : 4 ≤ K.card)
    (hK2c : ∀ z : (K : Set (Fin a ⊕ Fin b)), ((R.induce (K : Set (Fin a ⊕ Fin b))).induce {q | q ≠ z}).Connected)
    (hK3c : ∀ z1 z2 : (K : Set (Fin a ⊕ Fin b)), z1 ≠ z2 →
      ((R.induce (K : Set (Fin a ⊕ Fin b))).induce {q | q ≠ z1 ∧ q ≠ z2}).Connected)
    (hKdeg : ∀ v ∈ K, 5 ≤ (K.filter (R.Adj v)).card)
    {x y z : Fin a ⊕ Fin b} (hxK : x ∈ K) (hyK : y ∈ K) (hzK : z ∈ K)
    (hxy : x ≠ y) (hxz : R.Adj x z) (hzy : R.Adj z y) :
    x.isLeft = y.isLeft ∧
    (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
    (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j)) := by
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
          apply Subtype.ext; apply Subtype.ext; dsimp only
          exact congrArg Subtype.val (emb.apply_symm_apply ⟨u, Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), hu⟩⟩)
        map_rel_iff' := fun {u v} => (hadj u v).symm }
    constructor
    · haveI : Nonempty _ := by obtain ⟨w0⟩ := (hK2c ⟨z, hzK⟩).nonempty; exact ⟨iso1.symm w0⟩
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
             fun h => r.2.2 (Subtype.ext (by have h1 := congrArg (fun t => (emb t).val) h; simpa [vK] using h1))⟩
          map_rel' := fun {r1 r2} h => (hadj _ _).mpr (by
            change R.Adj (emb (emb.symm _)).val (emb (emb.symm _)).val
            rw [emb.apply_symm_apply, emb.apply_symm_apply]; exact h) }
      exact ⟨(P.map hom).copy
        (Subtype.ext (emb.injective (by change emb (emb.symm _) = emb u; rw [emb.apply_symm_apply])))
        (Subtype.ext (emb.injective (by change emb (emb.symm _) = emb q; rw [emb.apply_symm_apply])))⟩
  have hHz_deg : ∀ v, 4 ≤ (Finset.univ.filter fun q => Hz.Adj v q).card := by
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
  have hpaths : ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j) ∧ z ∉ P.support := by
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
  have hl0_hi : l0 ≤ 7 := by
    by_contra hbig; push_neg at hbig
    obtain ⟨P, hPp, hPl, hznot⟩ := hpaths 2 (by omega)
    exact hRfree ((l0 + 2) + 1) (by omega) (cycle_of_path_and_cherry hxz hzy (l0 + 2) (by omega) P hPp hPl hznot)
  have hP0 : ∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2 :=
    ⟨SimpleGraph.Walk.cons hxz (SimpleGraph.Walk.cons hzy SimpleGraph.Walk.nil),
     by simp [SimpleGraph.Walk.isPath_def, hxz.ne, hzy.ne, hxy], rfl⟩
  exact ⟨hsame, hP0, ⟨l0, by omega, hl0_hi, fun j hj => by obtain ⟨P, hPp, hPl, _⟩ := hpaths j hj; exact ⟨P, hPp, hPl⟩⟩⟩
private lemma kill_core_m11_d7 (hghlm : BipGHLM) (hjvz : JacksonVZ)
    {W1 W2 Wkn C : ℕ} (hW1 : W1 ≤ 6) (hW2 : W2 ≤ 6)
    {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w1 w2 : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x) ∧
        w1 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x) ∧
        w2 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w2 y)))
    {K : Finset (Fin 19 ⊕ Fin 18)} {u : Fin 19 ⊕ Fin 18 → ℕ}
    (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set (Fin 19 ⊕ Fin 18))).Connected)
    (hK2c : ∀ x : (K : Set (Fin 19 ⊕ Fin 18)), ((R.induce (K : Set (Fin 19 ⊕ Fin 18))).induce {z | z ≠ x}).Connected)
    (hKphi : phi2 K u < 10000 * bipEdgesIn R K)
    (hKdeg : ∀ v ∈ K, 7 ≤ (K.filter (R.Adj v)).card)
    (hEnv : ∀ v ∈ K, C ≤ u v + 10000 * min (w1 v + w2 v) Wkn)
    (st7 oa7 oj7 : List ℕ)
    (hst7_chk : checkSameTradeTable 11 1 6 6 1 5 st7 = true)
    (hoa7_chk : checkOppTradeTable 11 1 6 6 2 5 false oa7 = true)
    (hoj7_chk : checkOppTradeTable 11 1 6 6 2 5 true oj7 = true)
    (hst7_len : 6 < st7.length) (hoa7_len : 6 < oa7.length) (hoj7_len : 6 < oj7.length)
    (hc1_grid : checkC1GridOk 11 19 18 6 6 Wkn 10000 10000 C 7 st7 st7 oa7 oa7 oj7 oj7 = true) :
    False := by
  let KA := Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ K
  let KY := Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ K
  obtain ⟨hKA_ge, hKA_le, hKY_ge, hKY_le, hKcard, _, _, _⟩ :=
    core_sides_and_props (m := 11) (delta := 7) (by omega) (by omega) hjvz hRb hRf hK4 hKc hK2c hKdeg
  change 7 ≤ KA.card at hKA_ge; change KA.card ≤ 19 at hKA_le
  change 7 ≤ KY.card at hKY_ge; change KY.card ≤ 18 at hKY_le
  change K.card = KA.card + KY.card at hKcard
  by_cases hC1 : min KA.card KY.card ≤ 10
  · have hlow := low_of_phi2_linear (by omega) hEnv hKphi
    have hcell := List.all_eq_true.mp (List.all_eq_true.mp hc1_grid (KA.card - 7) (List.mem_range.mpr (by omega)))
      (KY.card - 7) (List.mem_range.mpr (by omega))
    dsimp only [] at hcell
    rw [show 7 + (KA.card - 7) = KA.card by omega, show 7 + (KY.card - 7) = KY.card by omega, if_pos hC1] at hcell
    exact kill_case1_core_linear (m := 11) (d1 := 1) (d2 := 1) (W1 := 6) (W2 := 6) (Wkn := Wkn) (D := 10000) (lam := 10000) (C := C) (delta := 7)
      hghlm hjvz (by omega) (by omega) hRb hRf (fun v => ⟨(hw v).1.trans hW1, (hw v).2.trans hW2⟩)
      htrade_same htrade_opp hK4 hKc hK2c hKdeg hC1 hlow st7 st7 oa7 oa7 oj7 oj7
      hst7_len hst7_len hoa7_len hoa7_len hoj7_len hoj7_len
      hst7_chk hst7_chk hoa7_chk hoa7_chk hoj7_chk hoj7_chk hcell
  · obtain ⟨H, emb, hadj, _, hHb, _, _, _, hdegA, hdegY⟩ := extract_bip_sub R hRb K
    have hH2c := two_conn_of_iso emb hadj hKc hK2c
    have hHfree : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ H) := fun k hk ⟨embC⟩ => by
      let hom : H →g R := { toFun := fun z => (emb z).val, map_rel' := fun h => (hadj _ _).mp h }
      have hinj : Function.Injective hom := fun _ _ h => emb.injective (Subtype.ext h)
      exact hRf k hk ⟨⟨⟨hom ∘ embC.toHom, fun h => hom.map_rel (embC.toHom.map_rel h)⟩,
        hinj.comp embC.injective⟩⟩
    obtain ⟨k, hk, hC2k⟩ := hjvz.2 11 KA.card KY.card (by omega) (by omega) (by omega) H hHb hH2c
      (fun x => by rw [hdegA x]; exact hKdeg _ (emb (Sum.inl x)).2)
      (fun y => by rw [hdegY y]; exact hKdeg _ (emb (Sum.inr y)).2)
    exact hHfree k hk hC2k
private def nextLoList (Wkn delta thr ojmax ds sh : ℕ) (Lo : List ℕ) : List ℕ :=
  (List.range (Wkn + 1)).map fun w =>
    if thr ≤ w then Lo.getD w 0 + delta * ds - sh
    else if w ≤ ojmax then Lo.getD w 0 - ds - sh
    else Lo.getD w 0 - sh
private def checkCherryStepArith (W1 W2 Wkn delta thr ojmax ds sh umin_next : ℕ)
    (oj : List ℕ) (Lo : List ℕ) : Bool :=
  decide (2 * ds ≤ 20 * sh ∧ 20000 ≤ umin_next ∧ 10000 * delta < umin_next) &&
  (List.range (W1 + 1)).all (fun a1 =>
    (List.range (W2 + 1)).all fun a2 =>
      if thr ≤ min (a1 + a2) Wkn then
        decide (oj.getD a1 0 + oj.getD a2 0 ≤ ojmax ∧ oj.getD a1 0 + oj.getD a2 0 < thr)
      else true) &&
  (List.range (Wkn + 1)).all (fun w =>
    if thr ≤ w then decide (sh ≤ Lo.getD w 0 + delta * ds ∧ umin_next ≤ Lo.getD w 0 + delta * ds - sh)
    else if w ≤ ojmax then decide (ds + sh ≤ Lo.getD w 0 ∧ umin_next ≤ Lo.getD w 0 - ds - sh)
    else decide (ds + sh ≤ Lo.getD w 0 ∧ umin_next ≤ Lo.getD w 0 - sh))
private lemma step_core_m11_cherry (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ)
    {W1 W2 Wkn delta thr ojmax ds sh C umin_next : ℕ}
    (hW1 : W1 ≤ 6) (hW2 : W2 ≤ 6) (hdel5 : 5 ≤ delta) (hdel6 : delta ≤ 6)
    {R : SimpleGraph (Fin 19 ⊕ Fin 18)} {w1 w2 : Fin 19 ⊕ Fin 18 → ℕ}
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x) ∧
        w1 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x) ∧
        w2 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w2 y)))
    {K : Finset (Fin 19 ⊕ Fin 18)} {u : Fin 19 ⊕ Fin 18 → ℕ}
    (hK4 : 4 ≤ K.card)
    (hKc : (R.induce (K : Set (Fin 19 ⊕ Fin 18))).Connected)
    (hK2c : ∀ x : (K : Set (Fin 19 ⊕ Fin 18)), ((R.induce (K : Set (Fin 19 ⊕ Fin 18))).induce {z | z ≠ x}).Connected)
    (hK3c : ∀ x y : (K : Set (Fin 19 ⊕ Fin 18)), x ≠ y → ((R.induce (K : Set (Fin 19 ⊕ Fin 18))).induce {z | z ≠ x ∧ z ≠ y}).Connected)
    (hKphi : phi2 K u < 10000 * bipEdgesIn R K)
    (hKdeg : ∀ v ∈ K, delta ≤ (K.filter (R.Adj v)).card)
    (Lo : List ℕ)
    (hLo : ∀ v ∈ K, Lo.getD (min (w1 v + w2 v) Wkn) 0 ≤ u v)
    (hEnv : ∀ v ∈ K, C ≤ u v + 10000 * min (w1 v + w2 v) Wkn)
    (hN_le1 : ∀ z ∈ K, ((K.filter fun v => thr ≤ min (w1 v + w2 v) Wkn).filter (R.Adj z)).card ≤ 1)
    (st oa oj : List ℕ)
    (hst_chk : checkSameTradeTable 11 1 6 (delta - 1) 1 (12 - delta) st = true)
    (hoa_chk : checkOppTradeTable 11 1 6 (delta - 1) 2 (12 - delta) false oa = true)
    (hoj_chk : checkOppTradeTable 11 1 6 (delta - 1) 2 (12 - delta) true oj = true)
    (hst_len : 6 < st.length) (hoa_len : 6 < oa.length) (hoj_len : 6 < oj.length)
    (hc1_grid : checkC1GridOk 11 19 18 W1 W2 Wkn 10000 10000 C delta st st oa oa oj oj = true)
    (hstep_arith : checkCherryStepArith W1 W2 Wkn delta thr ojmax ds sh umin_next oj Lo = true) :
    ∃ (K' : Finset (Fin 19 ⊕ Fin 18)) (u' : Fin 19 ⊕ Fin 18 → ℕ),
      4 ≤ K'.card ∧
      (R.induce (K' : Set (Fin 19 ⊕ Fin 18))).Connected ∧
      (∀ x : (K' : Set (Fin 19 ⊕ Fin 18)), ((R.induce (K' : Set (Fin 19 ⊕ Fin 18))).induce {z | z ≠ x}).Connected) ∧
      (∀ x y : (K' : Set (Fin 19 ⊕ Fin 18)), x ≠ y → ((R.induce (K' : Set (Fin 19 ⊕ Fin 18))).induce {z | z ≠ x ∧ z ≠ y}).Connected) ∧
      phi2 K' u' < 10000 * bipEdgesIn R K' ∧
      (∀ v ∈ K', delta + 1 ≤ (K'.filter (R.Adj v)).card) ∧
      (∀ v ∈ K', (nextLoList Wkn delta thr ojmax ds sh Lo).getD (min (w1 v + w2 v) Wkn) 0 ≤ u' v) ∧
      (∀ v ∈ K', C - sh - ds ≤ u' v + 10000 * min (w1 v + w2 v) Wkn) := by
  let KA := Finset.univ.filter fun x : Fin 19 => Sum.inl x ∈ K
  let KY := Finset.univ.filter fun y : Fin 18 => Sum.inr y ∈ K
  let wc : Fin 19 ⊕ Fin 18 → ℕ := fun v => min (w1 v + w2 v) Wkn
  obtain ⟨hKA_ge, hKA_le, hKY_ge, hKY_le, hKcard, _, _, _⟩ :=
    core_sides_and_props (m := 11) (delta := delta) (by omega) (by omega) hjvz hRb hRf hK4 hKc hK2c hKdeg
  change delta ≤ KA.card at hKA_ge; change KA.card ≤ 19 at hKA_le
  change delta ≤ KY.card at hKY_ge; change KY.card ≤ 18 at hKY_le
  change K.card = KA.card + KY.card at hKcard
  by_cases hC1 : min KA.card KY.card ≤ 10
  · exfalso
    have hlow := low_of_phi2_linear (by omega) hEnv hKphi
    have hcell := List.all_eq_true.mp (List.all_eq_true.mp hc1_grid (KA.card - delta) (List.mem_range.mpr (by omega)))
      (KY.card - delta) (List.mem_range.mpr (by omega))
    dsimp only [] at hcell
    rw [show delta + (KA.card - delta) = KA.card by omega, show delta + (KY.card - delta) = KY.card by omega, if_pos hC1] at hcell
    have hst_w : checkSameTradeTable 11 1 W1 (delta - 1) 1 (12 - delta) st = true :=
      checkSameTradeTable_mono_W hW1 hst_chk
    have hst_w2 : checkSameTradeTable 11 1 W2 (delta - 1) 1 (12 - delta) st = true :=
      checkSameTradeTable_mono_W hW2 hst_chk
    have hoa_w : checkOppTradeTable 11 1 W1 (delta - 1) 2 (12 - delta) false oa = true :=
      checkOppTradeTable_mono_W hW1 hoa_chk
    have hoa_w2 : checkOppTradeTable 11 1 W2 (delta - 1) 2 (12 - delta) false oa = true :=
      checkOppTradeTable_mono_W hW2 hoa_chk
    have hoj_w : checkOppTradeTable 11 1 W1 (delta - 1) 2 (12 - delta) true oj = true :=
      checkOppTradeTable_mono_W hW1 hoj_chk
    have hoj_w2 : checkOppTradeTable 11 1 W2 (delta - 1) 2 (12 - delta) true oj = true :=
      checkOppTradeTable_mono_W hW2 hoj_chk
    exact kill_case1_core_linear (m := 11) (d1 := 1) (d2 := 1) (W1 := W1) (W2 := W2) (Wkn := Wkn) (D := 10000) (lam := 10000) (C := C) (delta := delta)
      hghlm hjvz (by omega) (by omega) hRb hRf hw
      htrade_same htrade_opp hK4 hKc hK2c hKdeg hC1 hlow st st oa oa oj oj
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ((show 12 - delta = 11 - delta + 1 by omega) ▸ hst_w) ((show 12 - delta = 11 - delta + 1 by omega) ▸ hst_w2) ((show 12 - delta = 11 - delta + 1 by omega) ▸ hoa_w) ((show 12 - delta = 11 - delta + 1 by omega) ▸ hoa_w2) ((show 12 - delta = 11 - delta + 1 by omega) ▸ hoj_w) ((show 12 - delta = 11 - delta + 1 by omega) ▸ hoj_w2) hcell
  · unfold checkCherryStepArith at hstep_arith
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep_arith
    rcases hstep_arith with ⟨⟨⟨hsh_le, humin_2D, humin_del⟩, hoj_chk_thr⟩, hLo_chk⟩
    have hK22 : 22 ≤ K.card := by omega
    let E := K.filter fun v => thr ≤ wc v
    have hEK : E ⊆ K := Finset.filter_subset _ _
    have hopp_K := opp_adj_trade_in_core (m := 11) (d1 := 1) (d2 := 1) (W1 := 6) (W2 := 6) (delta := delta)
      hghlm (by omega) hRb hRf (fun v => ⟨(hw v).1.trans hW1, (hw v).2.trans hW2⟩)
      htrade_opp hK4 hKc hK2c hKdeg oj oj hoj_len hoj_len ((show 12 - delta = 11 - delta + 1 by omega) ▸ hoj_chk) ((show 12 - delta = 11 - delta + 1 by omega) ▸ hoj_chk)
    have hnbr_wc : ∀ x ∈ E, ∀ y ∈ K, R.Adj x y → wc y ≤ ojmax ∧ wc y < thr := by
      intro x hx y hy hxy
      rw [Finset.mem_filter] at hx
      have h12 : w1 y ≤ oj.getD (w1 x) 0 ∧ w2 y ≤ oj.getD (w2 x) 0 := by
        rcases hRb x y hxy with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
        · have h := hopp_K x hx.1 y hy hxL hyR hxy; exact ⟨h.1.1, h.2.1⟩
        · have h := hopp_K y hy x hx.1 hyL hxR hxy.symm; exact ⟨h.1.2, h.2.2⟩
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp hoj_chk_thr (w1 x) (List.mem_range.mpr (by have := (hw x).1; omega)))
        (w2 x) (List.mem_range.mpr (by have := (hw x).2; omega))
      rw [if_pos hx.2, decide_eq_true_eq] at hchk
      have hwy : wc y ≤ w1 y + w2 y := min_le_left _ _
      omega
    have hE_ind : ∀ x ∈ E, ∀ y ∈ E, ¬ R.Adj x y := fun x hx y hy hxy => by
      have h1 := (hnbr_wc x hx y (Finset.mem_filter.mp hy).1 hxy).2
      have h2 := (Finset.mem_filter.mp hy).2; omega
    have hphi_new := top2_cherry_discharge_step hEK (m := 11) (by omega) (by omega) hKphi hE_ind
      (fun x hx => hKdeg x (Finset.mem_filter.mp hx).1) hN_le1 hsh_le
      (fun z hz hzn => by
        have hlt : ¬ (thr ≤ wc z) := fun hge => hzn (Finset.mem_filter.mpr ⟨hz, hge⟩)
        have hLc := List.all_eq_true.mp hLo_chk (wc z) (List.mem_range.mpr (by have : wc z ≤ Wkn := min_le_right _ _; omega))
        rw [if_neg hlt] at hLc
        have hu := hLo z hz; change Lo.getD (wc z) 0 ≤ u z at hu
        split_ifs at hLc <;> (rw [decide_eq_true_eq] at hLc; omega))
      (fun x hx => by
        have hge := (Finset.mem_filter.mp hx).2
        have hLc := List.all_eq_true.mp hLo_chk (wc x) (List.mem_range.mpr (by have : wc x ≤ Wkn := min_le_right _ _; omega))
        rw [if_pos hge, decide_eq_true_eq] at hLc
        have hu := hLo x (Finset.mem_filter.mp hx).1; change Lo.getD (wc x) 0 ≤ u x at hu; omega)
    dsimp only [] at hphi_new
    let u_new : Fin 19 ⊕ Fin 18 → ℕ := fun v =>
      if v ∈ E then u v + delta * ds - sh
      else if (E.filter (R.Adj v)).Nonempty then u v - ds - sh
      else u v - sh
    have hu_new_Lo : ∀ v ∈ K, (nextLoList Wkn delta thr ojmax ds sh Lo).getD (wc v) 0 ≤ u_new v := by
      intro v hv
      have hwc_le : wc v ≤ Wkn := min_le_right _ _
      have hget : (nextLoList Wkn delta thr ojmax ds sh Lo).getD (wc v) 0 =
          if thr ≤ wc v then Lo.getD (wc v) 0 + delta * ds - sh
          else if wc v ≤ ojmax then Lo.getD (wc v) 0 - ds - sh
          else Lo.getD (wc v) 0 - sh := by
        rw [List.getD_eq_getElem _ _ (by simp [nextLoList]; omega)]
        simp [nextLoList]
      rw [hget]
      have hu := hLo v hv; change Lo.getD (wc v) 0 ≤ u v at hu
      dsimp only [u_new]
      by_cases hvE : v ∈ E
      · have hge := (Finset.mem_filter.mp hvE).2
        rw [if_pos hvE, if_pos hge]; omega
      · have hlt : ¬ (thr ≤ wc v) := fun hge => hvE (Finset.mem_filter.mpr ⟨hv, hge⟩)
        rw [if_neg hvE, if_neg hlt]
        by_cases hne : (E.filter (R.Adj v)).Nonempty
        · rw [if_pos hne]
          obtain ⟨x, hx⟩ := hne
          rw [Finset.mem_filter] at hx
          have hoj_le := (hnbr_wc x hx.1 v hv hx.2.symm).1
          rw [if_pos hoj_le]; omega
        · rw [if_neg hne]
          split_ifs <;> omega
    have hu_new_min : ∀ v ∈ K, umin_next ≤ u_new v := by
      intro v hv
      have h1 := hu_new_Lo v hv
      have hwc_le : wc v ≤ Wkn := min_le_right _ _
      have hget : (nextLoList Wkn delta thr ojmax ds sh Lo).getD (wc v) 0 =
          if thr ≤ wc v then Lo.getD (wc v) 0 + delta * ds - sh
          else if wc v ≤ ojmax then Lo.getD (wc v) 0 - ds - sh
          else Lo.getD (wc v) 0 - sh := by
        rw [List.getD_eq_getElem _ _ (by simp [nextLoList]; omega)]
        simp [nextLoList]
      rw [hget] at h1
      have hLc := List.all_eq_true.mp hLo_chk (wc v) (List.mem_range.mpr (by omega))
      split_ifs at h1 hLc <;> (rw [decide_eq_true_eq] at hLc; omega)
    have hu_new_Env : ∀ v ∈ K, C - sh - ds ≤ u_new v + 10000 * wc v := by
      intro v hv
      have hE0 := hEnv v hv; change C ≤ u v + 10000 * wc v at hE0
      dsimp only [u_new]
      by_cases hvE : v ∈ E
      · rw [if_pos hvE]; omega
      · rw [if_neg hvE]
        by_cases hne : (E.filter (R.Adj v)).Nonempty
        · rw [if_pos hne]; omega
        · rw [if_neg hne]; omega
    obtain ⟨K', hK'sub, hK'4, hK'c, hK'2c, hK'3c, hK'phi, hK'deg⟩ :=
      top2_subcore_on_K ht2 hRb (by omega) (by omega) K (by omega) u_new hu_new_min hphi_new
    refine ⟨K', u_new, hK'4, hK'c, hK'2c, hK'3c, hK'phi, ?_,
      fun v hv => hu_new_Lo v (hK'sub hv), fun v hv => hu_new_Env v (hK'sub hv)⟩
    intro v hv; have hd := hK'deg v hv
    by_contra hlt; push_neg at hlt
    have : 10000 * (K'.filter (R.Adj v)).card ≤ 10000 * delta := Nat.mul_le_mul_left 10000 (by omega)
    omega

private lemma ok_ch3_5 : checkCherry3ConnTable 11 1 5 [6, 4, 4, 4, 4, 0, 0] = true :=
  checkCherry3ConnTable_of_fast 11 1 5 df_11_1 [6, 4, 4, 4, 4, 0, 0] cov_11_1 (by decide +kernel)
private lemma ok_ch3_6 : checkCherry3ConnTable 11 1 6 [6, 3, 2, 1, 0, 0, 0] = true :=
  checkCherry3ConnTable_of_fast 11 1 6 df_11_1 [6, 3, 2, 1, 0, 0, 0] cov_11_1 (by decide +kernel)

private def ws_1_l : List ℕ := [955, 1019, 1774, 1775, 1983, 2046, 2047]
private lemma ws_1 : checkWsetCover 12 11 5 5 df_11_1 ws_1_l = true := by decide +kernel

private def ws_2_l : List ℕ := [955, 1774, 2047]
private lemma ws_2 : checkWsetCover 12 11 6 6 df_11_1 ws_2_l = true := by decide +kernel

private def ws_3_l : List ℕ := [227, 273, 435, 499, 585, 682, 795, 859, 953, 954, 955, 1017, 1019, 1092, 1254, 1255, 1462, 1463, 1526, 1527, 1614, 1615, 1710, 1772, 1773, 1774, 1775, 1820, 1822, 1823, 1886, 1887, 1980, 1981, 1982, 1983, 2044, 2045, 2046, 2047]
private lemma ws_3 : checkWsetCover 12 11 3 3 df_11_1 ws_3_l = true := by decide +kernel

private def ws_5_l : List ℕ := [955, 1774, 2047]
private lemma ws_5 : checkWsetCover 12 11 6 5 df_11_1 ws_5_l = true := by decide +kernel

private def ws_7_l : List ℕ := [955, 1774, 2047]
private lemma ws_7 : checkWsetCover 12 11 5 6 df_11_1 ws_7_l = true := by decide +kernel

private def ws_8_l : List ℕ := [227, 499, 585, 955, 1019, 1255, 1462, 1463, 1526, 1527, 1774, 1775, 1820, 1982, 1983, 2046, 2047]
private lemma ws_8 : checkWsetCover 12 11 4 4 df_11_1 ws_8_l = true := by decide +kernel

private def ws_9_l : List ℕ := [227, 499, 585, 955, 1019, 1255, 1462, 1463, 1526, 1527, 1774, 1775, 1820, 1822, 1887, 1980, 1982, 1983, 2045, 2046, 2047]
private lemma ws_9 : checkWsetCover 12 11 4 3 df_11_1 ws_9_l = true := by decide +kernel

private def ws_10_l : List ℕ := [227, 499, 585, 955, 1019, 1255, 1462, 1463, 1526, 1527, 1774, 1775, 1820, 1822, 1887, 1980, 1982, 1983, 2045, 2046, 2047]
private lemma ws_10 : checkWsetCover 12 11 3 4 df_11_1 ws_10_l = true := by decide +kernel

private def ws_11_l : List ℕ := [955, 1019, 1774, 1775, 1983, 2046, 2047]
private lemma ws_11 : checkWsetCover 12 11 5 4 df_11_1 ws_11_l = true := by decide +kernel

private def ws_12_l : List ℕ := [955, 1019, 1774, 1775, 1983, 2046, 2047]
private lemma ws_12 : checkWsetCover 12 11 4 5 df_11_1 ws_12_l = true := by decide +kernel

private def ws_13_l : List ℕ := [955, 1019, 1774, 1775, 1983, 2046, 2047]
private lemma ws_13 : checkWsetCover 12 11 5 3 df_11_1 ws_13_l = true := by decide +kernel

private def ws_14_l : List ℕ := [955, 1774, 2047]
private lemma ws_14 : checkWsetCover 12 11 6 4 df_11_1 ws_14_l = true := by decide +kernel

private def ws_15_l : List ℕ := [955, 1019, 1774, 1775, 1983, 2046, 2047]
private lemma ws_15 : checkWsetCover 12 11 3 5 df_11_1 ws_15_l = true := by decide +kernel

private def ws_16_l : List ℕ := [955, 1774, 2047]
private lemma ws_16 : checkWsetCover 12 11 4 6 df_11_1 ws_16_l = true := by decide +kernel

private def ws_17_l : List ℕ := [955, 1774, 2047]
private lemma ws_17 : checkWsetCover 12 11 6 3 df_11_1 ws_17_l = true := by decide +kernel

private def ws_18_l : List ℕ := [955, 1774, 2047]
private lemma ws_18 : checkWsetCover 12 11 3 6 df_11_1 ws_18_l = true := by decide +kernel

private lemma kp_3 : exactKneserFullForb 11 1 1 3 3 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 3 3 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_3_l ws_2_l cov_11_1 cov_11_1 ws_3 ws_2 (by decide +kernel)

private lemma kp_10 : exactKneserFullForb 11 1 1 4 4 5 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 4 5 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_8_l ws_1_l cov_11_1 cov_11_1 ws_8 ws_1 (by decide +kernel)

private lemma kp_11 : exactKneserFullForb 11 1 1 4 4 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 4 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_8_l ws_2_l cov_11_1 cov_11_1 ws_8 ws_2 (by decide +kernel)

private lemma kp_12 : exactKneserFullForb 11 1 1 4 3 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 3 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_9_l ws_2_l cov_11_1 cov_11_1 ws_9 ws_2 (by decide +kernel)

private lemma kp_13 : exactKneserFullForb 11 1 1 4 4 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 4 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_8_l ws_5_l cov_11_1 cov_11_1 ws_8 ws_5 (by decide +kernel)

private lemma kp_14 : exactKneserFullForb 11 1 1 3 4 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 3 4 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_10_l ws_2_l cov_11_1 cov_11_1 ws_10 ws_2 (by decide +kernel)

private lemma kp_15 : exactKneserFullForb 11 1 1 3 4 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 3 4 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_10_l ws_5_l cov_11_1 cov_11_1 ws_10 ws_5 (by decide +kernel)

private lemma kp_16 : exactKneserFullForb 11 1 1 4 4 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 4 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_8_l ws_7_l cov_11_1 cov_11_1 ws_8 ws_7 (by decide +kernel)

private lemma kp_17 : exactKneserFullForb 11 1 1 4 3 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 3 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_9_l ws_7_l cov_11_1 cov_11_1 ws_9 ws_7 (by decide +kernel)

private lemma kp_18 : exactKneserFullForb 11 1 1 5 5 5 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 5 5 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_1_l ws_1_l cov_11_1 cov_11_1 ws_1 ws_1 (by decide +kernel)

private lemma kp_19 : exactKneserFullForb 11 1 1 5 4 5 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 4 5 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_11_l ws_1_l cov_11_1 cov_11_1 ws_11 ws_1 (by decide +kernel)

private lemma kp_20 : exactKneserFullForb 11 1 1 5 5 5 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 5 5 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_1_l ws_11_l cov_11_1 cov_11_1 ws_1 ws_11 (by decide +kernel)

private lemma kp_21 : exactKneserFullForb 11 1 1 4 5 5 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 5 5 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_12_l ws_1_l cov_11_1 cov_11_1 ws_12 ws_1 (by decide +kernel)

private lemma kp_22 : exactKneserFullForb 11 1 1 4 5 5 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 5 5 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_12_l ws_11_l cov_11_1 cov_11_1 ws_12 ws_11 (by decide +kernel)

private lemma kp_23 : exactKneserFullForb 11 1 1 5 5 4 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 5 4 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_1_l ws_12_l cov_11_1 cov_11_1 ws_1 ws_12 (by decide +kernel)

private lemma kp_24 : exactKneserFullForb 11 1 1 5 4 4 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 4 4 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_11_l ws_12_l cov_11_1 cov_11_1 ws_11 ws_12 (by decide +kernel)

private lemma kp_25 : exactKneserFullForb 11 1 1 5 5 4 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 5 4 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_1_l ws_8_l cov_11_1 cov_11_1 ws_1 ws_8 (by decide +kernel)

private lemma kp_26 : exactKneserFullForb 11 1 1 5 5 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 5 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_1_l ws_2_l cov_11_1 cov_11_1 ws_1 ws_2 (by decide +kernel)

private lemma kp_27 : exactKneserFullForb 11 1 1 5 4 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 4 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_11_l ws_2_l cov_11_1 cov_11_1 ws_11 ws_2 (by decide +kernel)

private lemma kp_28 : exactKneserFullForb 11 1 1 5 5 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 5 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_1_l ws_5_l cov_11_1 cov_11_1 ws_1 ws_5 (by decide +kernel)

private lemma kp_29 : exactKneserFullForb 11 1 1 5 3 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 3 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_13_l ws_2_l cov_11_1 cov_11_1 ws_13 ws_2 (by decide +kernel)

private lemma kp_30 : exactKneserFullForb 11 1 1 5 4 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 4 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_11_l ws_5_l cov_11_1 cov_11_1 ws_11 ws_5 (by decide +kernel)

private lemma kp_31 : exactKneserFullForb 11 1 1 5 5 6 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 5 6 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_1_l ws_14_l cov_11_1 cov_11_1 ws_1 ws_14 (by decide +kernel)

private lemma kp_32 : exactKneserFullForb 11 1 1 4 5 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 5 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_12_l ws_2_l cov_11_1 cov_11_1 ws_12 ws_2 (by decide +kernel)

private lemma kp_33 : exactKneserFullForb 11 1 1 4 5 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 5 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_12_l ws_5_l cov_11_1 cov_11_1 ws_12 ws_5 (by decide +kernel)

private lemma kp_34 : exactKneserFullForb 11 1 1 4 5 6 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 5 6 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_12_l ws_14_l cov_11_1 cov_11_1 ws_12 ws_14 (by decide +kernel)

private lemma kp_35 : exactKneserFullForb 11 1 1 5 5 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 5 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_1_l ws_7_l cov_11_1 cov_11_1 ws_1 ws_7 (by decide +kernel)

private lemma kp_36 : exactKneserFullForb 11 1 1 5 4 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 4 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_11_l ws_7_l cov_11_1 cov_11_1 ws_11 ws_7 (by decide +kernel)

private lemma kp_37 : exactKneserFullForb 11 1 1 5 3 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 3 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_13_l ws_7_l cov_11_1 cov_11_1 ws_13 ws_7 (by decide +kernel)

private lemma kp_38 : exactKneserFullForb 11 1 1 3 5 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 3 5 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_15_l ws_2_l cov_11_1 cov_11_1 ws_15 ws_2 (by decide +kernel)

private lemma kp_39 : exactKneserFullForb 11 1 1 3 5 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 3 5 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_15_l ws_5_l cov_11_1 cov_11_1 ws_15 ws_5 (by decide +kernel)

private lemma kp_40 : exactKneserFullForb 11 1 1 3 5 6 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 3 5 6 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_15_l ws_14_l cov_11_1 cov_11_1 ws_15 ws_14 (by decide +kernel)

private lemma kp_41 : exactKneserFullForb 11 1 1 4 5 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 5 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_12_l ws_7_l cov_11_1 cov_11_1 ws_12 ws_7 (by decide +kernel)

private lemma kp_42 : exactKneserFullForb 11 1 1 5 5 4 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 5 4 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_1_l ws_16_l cov_11_1 cov_11_1 ws_1 ws_16 (by decide +kernel)

private lemma kp_43 : exactKneserFullForb 11 1 1 5 4 4 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 4 4 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_11_l ws_16_l cov_11_1 cov_11_1 ws_11 ws_16 (by decide +kernel)

private lemma kp_44 : exactKneserFullForb 11 1 1 5 3 4 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 3 4 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_13_l ws_16_l cov_11_1 cov_11_1 ws_13 ws_16 (by decide +kernel)

private lemma kp_45 : exactKneserFullForb 11 1 1 6 6 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_2_l cov_11_1 cov_11_1 ws_2 ws_2 (by decide +kernel)

private lemma kp_46 : exactKneserFullForb 11 1 1 6 5 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_2_l cov_11_1 cov_11_1 ws_5 ws_2 (by decide +kernel)

private lemma kp_47 : exactKneserFullForb 11 1 1 6 6 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_5_l cov_11_1 cov_11_1 ws_2 ws_5 (by decide +kernel)

private lemma kp_48 : exactKneserFullForb 11 1 1 6 4 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 4 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_14_l ws_2_l cov_11_1 cov_11_1 ws_14 ws_2 (by decide +kernel)

private lemma kp_49 : exactKneserFullForb 11 1 1 6 5 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_5_l cov_11_1 cov_11_1 ws_5 ws_5 (by decide +kernel)

private lemma kp_50 : exactKneserFullForb 11 1 1 6 6 6 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 6 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_14_l cov_11_1 cov_11_1 ws_2 ws_14 (by decide +kernel)

private lemma kp_51 : exactKneserFullForb 11 1 1 6 3 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 3 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_17_l ws_2_l cov_11_1 cov_11_1 ws_17 ws_2 (by decide +kernel)

private lemma kp_52 : exactKneserFullForb 11 1 1 6 4 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 4 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_14_l ws_5_l cov_11_1 cov_11_1 ws_14 ws_5 (by decide +kernel)

private lemma kp_53 : exactKneserFullForb 11 1 1 6 5 6 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 6 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_14_l cov_11_1 cov_11_1 ws_5 ws_14 (by decide +kernel)

private lemma kp_54 : exactKneserFullForb 11 1 1 6 6 6 3 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 6 3 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_17_l cov_11_1 cov_11_1 ws_2 ws_17 (by decide +kernel)

private lemma kp_55 : exactKneserFullForb 11 1 1 5 6 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_2_l cov_11_1 cov_11_1 ws_7 ws_2 (by decide +kernel)

private lemma kp_56 : exactKneserFullForb 11 1 1 5 6 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_5_l cov_11_1 cov_11_1 ws_7 ws_5 (by decide +kernel)

private lemma kp_57 : exactKneserFullForb 11 1 1 5 6 6 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 6 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_14_l cov_11_1 cov_11_1 ws_7 ws_14 (by decide +kernel)

private lemma kp_58 : exactKneserFullForb 11 1 1 5 6 6 3 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 6 3 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_17_l cov_11_1 cov_11_1 ws_7 ws_17 (by decide +kernel)

private lemma kp_59 : exactKneserFullForb 11 1 1 6 6 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_7_l cov_11_1 cov_11_1 ws_2 ws_7 (by decide +kernel)

private lemma kp_60 : exactKneserFullForb 11 1 1 6 5 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_7_l cov_11_1 cov_11_1 ws_5 ws_7 (by decide +kernel)

private lemma kp_61 : exactKneserFullForb 11 1 1 6 6 5 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 5 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_1_l cov_11_1 cov_11_1 ws_2 ws_1 (by decide +kernel)

private lemma kp_62 : exactKneserFullForb 11 1 1 6 4 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 4 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_14_l ws_7_l cov_11_1 cov_11_1 ws_14 ws_7 (by decide +kernel)

private lemma kp_63 : exactKneserFullForb 11 1 1 6 5 5 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 5 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_1_l cov_11_1 cov_11_1 ws_5 ws_1 (by decide +kernel)

private lemma kp_64 : exactKneserFullForb 11 1 1 6 6 5 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 5 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_11_l cov_11_1 cov_11_1 ws_2 ws_11 (by decide +kernel)

private lemma kp_65 : exactKneserFullForb 11 1 1 6 3 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 3 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_17_l ws_7_l cov_11_1 cov_11_1 ws_17 ws_7 (by decide +kernel)

private lemma kp_66 : exactKneserFullForb 11 1 1 6 4 5 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 4 5 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_14_l ws_1_l cov_11_1 cov_11_1 ws_14 ws_1 (by decide +kernel)

private lemma kp_67 : exactKneserFullForb 11 1 1 6 5 5 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 5 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_11_l cov_11_1 cov_11_1 ws_5 ws_11 (by decide +kernel)

private lemma kp_68 : exactKneserFullForb 11 1 1 6 6 5 3 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 5 3 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_13_l cov_11_1 cov_11_1 ws_2 ws_13 (by decide +kernel)

private lemma kp_69 : exactKneserFullForb 11 1 1 4 6 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 6 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_16_l ws_2_l cov_11_1 cov_11_1 ws_16 ws_2 (by decide +kernel)

private lemma kp_70 : exactKneserFullForb 11 1 1 4 6 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 6 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_16_l ws_5_l cov_11_1 cov_11_1 ws_16 ws_5 (by decide +kernel)

private lemma kp_71 : exactKneserFullForb 11 1 1 4 6 6 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 6 6 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_16_l ws_14_l cov_11_1 cov_11_1 ws_16 ws_14 (by decide +kernel)

private lemma kp_72 : exactKneserFullForb 11 1 1 4 6 6 3 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 6 6 3 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_16_l ws_17_l cov_11_1 cov_11_1 ws_16 ws_17 (by decide +kernel)

private lemma kp_73 : exactKneserFullForb 11 1 1 5 6 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_7_l cov_11_1 cov_11_1 ws_7 ws_7 (by decide +kernel)

private lemma kp_74 : exactKneserFullForb 11 1 1 5 6 5 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 5 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_1_l cov_11_1 cov_11_1 ws_7 ws_1 (by decide +kernel)

private lemma kp_75 : exactKneserFullForb 11 1 1 5 6 5 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 5 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_11_l cov_11_1 cov_11_1 ws_7 ws_11 (by decide +kernel)

private lemma kp_76 : exactKneserFullForb 11 1 1 5 6 5 3 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 5 3 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_13_l cov_11_1 cov_11_1 ws_7 ws_13 (by decide +kernel)

private lemma kp_77 : exactKneserFullForb 11 1 1 6 6 4 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 4 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_16_l cov_11_1 cov_11_1 ws_2 ws_16 (by decide +kernel)

private lemma kp_78 : exactKneserFullForb 11 1 1 6 5 4 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 4 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_16_l cov_11_1 cov_11_1 ws_5 ws_16 (by decide +kernel)

private lemma kp_79 : exactKneserFullForb 11 1 1 6 6 4 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 4 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_12_l cov_11_1 cov_11_1 ws_2 ws_12 (by decide +kernel)

private lemma kp_80 : exactKneserFullForb 11 1 1 6 4 4 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 4 4 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_14_l ws_16_l cov_11_1 cov_11_1 ws_14 ws_16 (by decide +kernel)

private lemma kp_81 : exactKneserFullForb 11 1 1 6 5 4 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 4 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_12_l cov_11_1 cov_11_1 ws_5 ws_12 (by decide +kernel)

private lemma kp_82 : exactKneserFullForb 11 1 1 6 6 4 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 4 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_8_l cov_11_1 cov_11_1 ws_2 ws_8 (by decide +kernel)

private lemma kp_83 : exactKneserFullForb 11 1 1 6 3 4 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 3 4 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_17_l ws_16_l cov_11_1 cov_11_1 ws_17 ws_16 (by decide +kernel)

private lemma kp_84 : exactKneserFullForb 11 1 1 6 4 4 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 4 4 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_14_l ws_12_l cov_11_1 cov_11_1 ws_14 ws_12 (by decide +kernel)

private lemma kp_85 : exactKneserFullForb 11 1 1 6 5 4 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 4 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_8_l cov_11_1 cov_11_1 ws_5 ws_8 (by decide +kernel)

private lemma kp_86 : exactKneserFullForb 11 1 1 6 6 4 3 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 4 3 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_9_l cov_11_1 cov_11_1 ws_2 ws_9 (by decide +kernel)

private lemma kp_87 : exactKneserFullForb 11 1 1 3 6 6 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 3 6 6 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_18_l ws_2_l cov_11_1 cov_11_1 ws_18 ws_2 (by decide +kernel)

private lemma kp_88 : exactKneserFullForb 11 1 1 3 6 6 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 3 6 6 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_18_l ws_5_l cov_11_1 cov_11_1 ws_18 ws_5 (by decide +kernel)

private lemma kp_89 : exactKneserFullForb 11 1 1 3 6 6 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 3 6 6 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_18_l ws_14_l cov_11_1 cov_11_1 ws_18 ws_14 (by decide +kernel)

private lemma kp_90 : exactKneserFullForb 11 1 1 3 6 6 3 = true :=
  exactKneserFullForb_of_wsets 11 1 1 3 6 6 3 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_18_l ws_17_l cov_11_1 cov_11_1 ws_18 ws_17 (by decide +kernel)

private lemma kp_91 : exactKneserFullForb 11 1 1 4 6 5 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 6 5 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_16_l ws_7_l cov_11_1 cov_11_1 ws_16 ws_7 (by decide +kernel)

private lemma kp_92 : exactKneserFullForb 11 1 1 4 6 5 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 6 5 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_16_l ws_1_l cov_11_1 cov_11_1 ws_16 ws_1 (by decide +kernel)

private lemma kp_93 : exactKneserFullForb 11 1 1 4 6 5 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 6 5 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_16_l ws_11_l cov_11_1 cov_11_1 ws_16 ws_11 (by decide +kernel)

private lemma kp_94 : exactKneserFullForb 11 1 1 4 6 5 3 = true :=
  exactKneserFullForb_of_wsets 11 1 1 4 6 5 3 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_16_l ws_13_l cov_11_1 cov_11_1 ws_16 ws_13 (by decide +kernel)

private lemma kp_95 : exactKneserFullForb 11 1 1 5 6 4 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 4 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_16_l cov_11_1 cov_11_1 ws_7 ws_16 (by decide +kernel)

private lemma kp_96 : exactKneserFullForb 11 1 1 5 6 4 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 4 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_12_l cov_11_1 cov_11_1 ws_7 ws_12 (by decide +kernel)

private lemma kp_97 : exactKneserFullForb 11 1 1 5 6 4 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 4 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_8_l cov_11_1 cov_11_1 ws_7 ws_8 (by decide +kernel)

private lemma kp_98 : exactKneserFullForb 11 1 1 5 6 4 3 = true :=
  exactKneserFullForb_of_wsets 11 1 1 5 6 4 3 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_7_l ws_9_l cov_11_1 cov_11_1 ws_7 ws_9 (by decide +kernel)

private lemma kp_99 : exactKneserFullForb 11 1 1 6 6 3 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 3 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_18_l cov_11_1 cov_11_1 ws_2 ws_18 (by decide +kernel)

private lemma kp_100 : exactKneserFullForb 11 1 1 6 5 3 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 3 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_18_l cov_11_1 cov_11_1 ws_5 ws_18 (by decide +kernel)

private lemma kp_101 : exactKneserFullForb 11 1 1 6 6 3 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 3 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_15_l cov_11_1 cov_11_1 ws_2 ws_15 (by decide +kernel)

private lemma kp_102 : exactKneserFullForb 11 1 1 6 4 3 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 4 3 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_14_l ws_18_l cov_11_1 cov_11_1 ws_14 ws_18 (by decide +kernel)

private lemma kp_103 : exactKneserFullForb 11 1 1 6 5 3 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 3 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_15_l cov_11_1 cov_11_1 ws_5 ws_15 (by decide +kernel)

private lemma kp_104 : exactKneserFullForb 11 1 1 6 6 3 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 3 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_10_l cov_11_1 cov_11_1 ws_2 ws_10 (by decide +kernel)

private lemma kp_105 : exactKneserFullForb 11 1 1 6 3 3 6 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 3 3 6 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_17_l ws_18_l cov_11_1 cov_11_1 ws_17 ws_18 (by decide +kernel)

private lemma kp_106 : exactKneserFullForb 11 1 1 6 4 3 5 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 4 3 5 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_14_l ws_15_l cov_11_1 cov_11_1 ws_14 ws_15 (by decide +kernel)

private lemma kp_107 : exactKneserFullForb 11 1 1 6 5 3 4 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 5 3 4 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_5_l ws_10_l cov_11_1 cov_11_1 ws_5 ws_10 (by decide +kernel)

private lemma kp_108 : exactKneserFullForb 11 1 1 6 6 3 3 = true :=
  exactKneserFullForb_of_wsets 11 1 1 6 6 3 3 (by omega) (by omega) (by omega) (by omega)
    df_11_1 df_11_1 ws_2_l ws_3_l cov_11_1 cov_11_1 ws_2 ws_3 (by decide +kernel)

private lemma kcl_8 : checkKneserCliques 11 1 1 5 5 8 [[(5, 5), (4, 5), (5, 4)]] = true := by
  refine checkKneserCliques_of_pairs 11 1 1 5 5 8 [[(5, 5), (4, 5), (5, 4)]] (by decide +kernel) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact kp_18
  · exact kp_19
  · exact kp_20
  · exact kp_21
  · exact kp_10
  · exact kp_22
  · exact kp_23
  · exact kp_24
  · exact kp_25

private lemma kcl_9 : checkKneserCliques 11 1 1 5 6 8 [[(5, 6), (4, 6), (5, 5), (3, 6), (4, 5), (5, 4)]] = true := by
  refine checkKneserCliques_of_pairs 11 1 1 5 6 8 [[(5, 6), (4, 6), (5, 5), (3, 6), (4, 5), (5, 4)]] (by decide +kernel) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact kp_26
  · exact kp_27
  · exact kp_28
  · exact kp_29
  · exact kp_30
  · exact kp_31
  · exact kp_32
  · exact kp_11
  · exact kp_33
  · exact kp_12
  · exact kp_13
  · exact kp_34
  · exact kp_35
  · exact kp_36
  · exact kp_18
  · exact kp_37
  · exact kp_19
  · exact kp_20
  · exact kp_38
  · exact kp_14
  · exact kp_39
  · exact kp_3
  · exact kp_15
  · exact kp_40
  · exact kp_41
  · exact kp_16
  · exact kp_21
  · exact kp_17
  · exact kp_10
  · exact kp_22
  · exact kp_42
  · exact kp_43
  · exact kp_23
  · exact kp_44
  · exact kp_24
  · exact kp_25

private lemma kcl_10 : checkKneserCliques 11 1 1 6 6 8 [[(6, 6), (5, 6), (6, 5), (4, 6), (5, 5), (6, 4), (3, 6), (4, 5), (5, 4), (6, 3)]] = true := by
  refine checkKneserCliques_of_pairs 11 1 1 6 6 8 [[(6, 6), (5, 6), (6, 5), (4, 6), (5, 5), (6, 4), (3, 6), (4, 5), (5, 4), (6, 3)]] (by decide +kernel) fun cl hcl p hp q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  subst hcl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact kp_45
  · exact kp_46
  · exact kp_47
  · exact kp_48
  · exact kp_49
  · exact kp_50
  · exact kp_51
  · exact kp_52
  · exact kp_53
  · exact kp_54
  · exact kp_55
  · exact kp_26
  · exact kp_56
  · exact kp_27
  · exact kp_28
  · exact kp_57
  · exact kp_29
  · exact kp_30
  · exact kp_31
  · exact kp_58
  · exact kp_59
  · exact kp_60
  · exact kp_61
  · exact kp_62
  · exact kp_63
  · exact kp_64
  · exact kp_65
  · exact kp_66
  · exact kp_67
  · exact kp_68
  · exact kp_69
  · exact kp_32
  · exact kp_70
  · exact kp_11
  · exact kp_33
  · exact kp_71
  · exact kp_12
  · exact kp_13
  · exact kp_34
  · exact kp_72
  · exact kp_73
  · exact kp_35
  · exact kp_74
  · exact kp_36
  · exact kp_18
  · exact kp_75
  · exact kp_37
  · exact kp_19
  · exact kp_20
  · exact kp_76
  · exact kp_77
  · exact kp_78
  · exact kp_79
  · exact kp_80
  · exact kp_81
  · exact kp_82
  · exact kp_83
  · exact kp_84
  · exact kp_85
  · exact kp_86
  · exact kp_87
  · exact kp_38
  · exact kp_88
  · exact kp_14
  · exact kp_39
  · exact kp_89
  · exact kp_3
  · exact kp_15
  · exact kp_40
  · exact kp_90
  · exact kp_91
  · exact kp_41
  · exact kp_92
  · exact kp_16
  · exact kp_21
  · exact kp_93
  · exact kp_17
  · exact kp_10
  · exact kp_22
  · exact kp_94
  · exact kp_95
  · exact kp_42
  · exact kp_96
  · exact kp_43
  · exact kp_23
  · exact kp_97
  · exact kp_44
  · exact kp_24
  · exact kp_25
  · exact kp_98
  · exact kp_99
  · exact kp_100
  · exact kp_101
  · exact kp_102
  · exact kp_103
  · exact kp_104
  · exact kp_105
  · exact kp_106
  · exact kp_107
  · exact kp_108

private lemma st_1 : checkSameTradeTable 11 1 6 5 1 6 [6, 4, 4, 2, 2, 0, 0] = true :=
  checkSameTradeTable_of_fast 11 1 6 5 1 6 df_11_1 [6, 4, 4, 2, 2, 0, 0] cov_11_1 (by decide +kernel)

private lemma st_2 : checkSameTradeTable 11 1 6 4 1 7 [6, 4, 4, 2, 2, 0, 0] = true :=
  checkSameTradeTable_of_fast 11 1 6 4 1 7 df_11_1 [6, 4, 4, 2, 2, 0, 0] cov_11_1 (by decide +kernel)

private lemma st_3 : checkSameTradeTable 11 1 6 6 1 5 [6, 3, 2, 1, 0, 0, 0] = true :=
  checkSameTradeTable_of_fast 11 1 6 6 1 5 df_11_1 [6, 3, 2, 1, 0, 0, 0] cov_11_1 (by decide +kernel)

private lemma oa_1 : checkOppTradeTable 11 1 6 5 2 6 false [6, 4, 3, 2, 1, 0, 0] = true :=
  checkOppTradeTable_of_fast 11 1 6 5 2 6 false df_11_1 [6, 4, 3, 2, 1, 0, 0] cov_11_1 (by decide +kernel)

private lemma oa_3 : checkOppTradeTable 11 1 6 5 2 6 true [6, 2, 2, 0, 0, 0, 0] = true :=
  checkOppTradeTable_of_fast 11 1 6 5 2 6 true df_11_1 [6, 2, 2, 0, 0, 0, 0] cov_11_1 (by decide +kernel)

private lemma oa_4 : checkOppTradeTable 11 1 6 4 2 7 false [6, 4, 4, 3, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 11 1 6 4 2 7 false df_11_1 [6, 4, 4, 3, 2, 0, 0] cov_11_1 (by decide +kernel)

private lemma oa_5 : checkOppTradeTable 11 1 6 4 2 7 true [6, 4, 4, 2, 2, 0, 0] = true :=
  checkOppTradeTable_of_fast 11 1 6 4 2 7 true df_11_1 [6, 4, 4, 2, 2, 0, 0] cov_11_1 (by decide +kernel)

private lemma oa_6 : checkOppTradeTable 11 1 6 6 2 5 false [6, 4, 3, 2, 1, 0, 0] = true :=
  checkOppTradeTable_of_fast 11 1 6 6 2 5 false df_11_1 [6, 4, 3, 2, 1, 0, 0] cov_11_1 (by decide +kernel)

private lemma oa_7 : checkOppTradeTable 11 1 6 6 2 5 true [6, 2, 2, 0, 0, 0, 0] = true :=
  checkOppTradeTable_of_fast 11 1 6 6 2 5 true df_11_1 [6, 2, 2, 0, 0, 0, 0] cov_11_1 (by decide +kernel)



private def survList_11 : List (ℕ × ℕ × ℕ × ℕ) := [(1, 1, 5, 5), (1, 1, 5, 6), (1, 1, 6, 6)]

private def checkNonSurv_11 : Bool :=
  (List.range 7).all fun W1 =>
    (List.range 7).all fun W2 =>
      if W2 < W1 then true
      else if ¬ (5 ≤ W1) then true
      else if survList_11.contains (1, 1, W1, W2) then true
      else
        let used := eC10_11 11 1 W1 + eC10_11 11 1 W2 + e12EdgeBound e12_10_11 11 1 1 W1 W2
        decide (3 * (used + jacksonBound 11 19 18 + (19 + 18) * (W1 + W2)) < (4 * 11 - 1) * (4 * 11 - 2))

set_option maxRecDepth 4000 in
private lemma ok_nonSurv_11 : checkNonSurv_11 = true := by decide +kernel

private lemma close_m11_1step_6to7 (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ)
    (W1 W2 T0 Wkn C0 thr6 ojmax6 ds6 sh6 umin2 : ℕ)
    (hW1 : W1 ≤ 6) (hW2 : W2 ≤ 6)
    (R : SimpleGraph (Fin 19 ⊕ Fin 18)) (w1 w2 : Fin 19 ⊕ Fin 18 → ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hT0 : T0 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 11 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x) ∧
        w1 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x) ∧
        w2 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w2 y)))
    (cls : List (List (ℕ × ℕ)))
    (hkn_chk : checkKneserCliques 11 1 1 W1 W2 Wkn cls = true)
    (hinit : (37 * C0 < 10000 * (T0 - 2 * cliqueExCap Wkn cls) ∨
              35 * C0 + 2 * 10000 * Wkn < 10000 * (T0 - 2 * cliqueExCap Wkn cls)) ∧
             10000 * Wkn + 50000 < C0 ∧ 2 * cliqueExCap Wkn cls < T0)
    (hch3_kill : ((List.range (W1 + 1)).all fun a1 => (List.range (W2 + 1)).all fun a2 =>
      if thr6 ≤ min (a1 + a2) Wkn then decide ([6, 3, 2, 1, 0, 0, 0].getD a1 0 + [6, 3, 2, 1, 0, 0, 0].getD a2 0 < thr6) else true) = true)
    (hc1_6 : checkC1GridOk 11 19 18 W1 W2 Wkn 10000 10000 C0 6 [6, 4, 4, 2, 2, 0, 0] [6, 4, 4, 2, 2, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 2, 2, 0, 0, 0, 0] [6, 2, 2, 0, 0, 0, 0] = true)
    (hstep6 : checkCherryStepArith W1 W2 Wkn 6 thr6 ojmax6 ds6 sh6 umin2 [6, 2, 2, 0, 0, 0, 0] ((List.range (Wkn + 1)).map fun w => C0 - 10000 * w) = true)
    (hc1_7 : checkC1GridOk 11 19 18 6 6 Wkn 10000 10000 (C0 - sh6 - ds6) 7 [6, 3, 2, 1, 0, 0, 0] [6, 3, 2, 1, 0, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 2, 2, 0, 0, 0, 0] [6, 2, 2, 0, 0, 0, 0] = true) :
    False := by
  let ex := cliqueExCap Wkn cls
  let wc : Fin 19 ⊕ Fin 18 → ℕ := fun v => min (w1 v + w2 v) Wkn
  let u0 : Fin 19 ⊕ Fin 18 → ℕ := fun v => C0 - 10000 * wc v
  let umin0 := C0 - 10000 * Wkn
  have hkn_sum := sum_w_le_kneser_cliques hw hkn cls hkn_chk Finset.univ
  change (∑ v : Fin 19 ⊕ Fin 18, (w1 v + w2 v)) ≤ (∑ v : Fin 19 ⊕ Fin 18, wc v) + 2 * ex at hkn_sum
  have hsum_wc : T0 - 2 * ex ≤ bipEdgesIn R Finset.univ + ∑ v : Fin 19 ⊕ Fin 18, wc v := by omega
  have hu0_ge : ∀ v, umin0 ≤ u0 v := fun v => by
    have : 10000 * wc v ≤ 10000 * Wkn := Nat.mul_le_mul_left 10000 (min_le_right _ _)
    dsimp only [u0, umin0]; omega
  have hsum_u0 : (∑ v : Fin 19 ⊕ Fin 18, u0 v) + 10000 * (∑ v : Fin 19 ⊕ Fin 18, wc v) = 37 * C0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have heq : ∀ v : Fin 19 ⊕ Fin 18, u0 v + 10000 * wc v = C0 := fun v => by
      have : 10000 * wc v ≤ 10000 * Wkn := Nat.mul_le_mul_left 10000 (min_le_right _ _)
      dsimp only [u0]; omega
    simp only [heq, Finset.sum_const, smul_eq_mul]; rfl
  have hphi0 : phi2 (Finset.univ : Finset (Fin 19 ⊕ Fin 18)) u0 < 10000 * bipEdgesIn R Finset.univ := by
    have hmul : 10000 * (T0 - 2 * ex) ≤ 10000 * bipEdgesIn R Finset.univ + 10000 * ∑ v : Fin 19 ⊕ Fin 18, wc v := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 10000 hsum_wc
    unfold phi2
    rcases hinit.1 with hC1 | hC2
    · change 37 * C0 < 10000 * (T0 - 2 * ex) at hC1; exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
    · obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by decide : 1 < (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card)
      have hp_mem : (x1, x2) ∈ (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).offDiag := Finset.mem_offDiag.mpr ⟨hx1, hx2, hne⟩
      have himg : u0 x1 + u0 x2 ∈ Finset.univ.offDiag.image (fun q => u0 q.1 + u0 q.2) := Finset.mem_image_of_mem _ hp_mem
      obtain ⟨M, hM⟩ := Finset.max_of_nonempty ⟨u0 x1 + u0 x2, himg⟩
      have hM_ge : 2 * umin0 ≤ M := by
        have hle : u0 x1 + u0 x2 ≤ M := WithBot.coe_le_coe.mp (hM ▸ Finset.le_max himg)
        have h1 := hu0_ge x1; have h2 := hu0_ge x2; omega
      rw [hM]; change (∑ v : Fin 19 ⊕ Fin 18, u0 v) - M < 10000 * bipEdgesIn R Finset.univ
      have hsum_ge : 2 * umin0 ≤ ∑ v : Fin 19 ⊕ Fin 18, u0 v := by
        have h1 := hu0_ge x1; have h2 := hu0_ge x2
        have hle : u0 x1 + u0 x2 ≤ ∑ v : Fin 19 ⊕ Fin 18, u0 v := by
          rw [← Finset.sum_pair hne]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        omega
      have h2u : 2 * C0 = 2 * umin0 + 2 * 10000 * Wkn := by dsimp only [umin0]; omega
      change 35 * C0 + 2 * 10000 * Wkn < 10000 * (T0 - 2 * ex) at hC2
      omega
  obtain ⟨K0, hK04, hK0c, hK02c, hK03c, hK0phi, hK0deg⟩ :=
    ht2.1 10000 19 18 umin0 (by omega) (by dsimp only [umin0]; omega) (by omega) R hRb u0 hu0_ge hphi0
  have hK0deg6 : ∀ v ∈ K0, 6 ≤ (K0.filter (R.Adj v)).card := fun v hv => by
    have hd := hK0deg v hv; by_contra hlt; push_neg at hlt
    have : 10000 * (K0.filter (R.Adj v)).card ≤ 50000 := by omega
    dsimp only [umin0] at hd; omega
  have hLo0 : ∀ v ∈ K0, ((List.range (Wkn + 1)).map fun w => C0 - 10000 * w).getD (wc v) 0 ≤ u0 v := fun v _ => by
    have hwc_le : wc v ≤ Wkn := min_le_right _ _
    rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [u0]
  have hEnv0 : ∀ v ∈ K0, C0 ≤ u0 v + 10000 * wc v := fun v _ => by
    have : 10000 * wc v ≤ 10000 * Wkn := Nat.mul_le_mul_left 10000 (min_le_right _ _)
    dsimp only [u0]; omega
  have hN0 : ∀ z ∈ K0, ((K0.filter fun v => thr6 ≤ wc v).filter (R.Adj z)).card ≤ 1 := by
    intro z hz; by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < ((K0.filter fun v => thr6 ≤ wc v).filter (R.Adj z)).card)
    rw [Finset.mem_filter] at hx hy
    have hxK := (Finset.mem_filter.mp hx.1).1; have hxw := (Finset.mem_filter.mp hx.1).2
    have hyK := (Finset.mem_filter.mp hy.1).1; have hyw := (Finset.mem_filter.mp hy.1).2
    have hle1 := cherry_3conn_of_table hghlm hRb hRf (fun a b hab hs => (htrade_same a b hab hs).1)
      hK04 hK02c hK03c (by omega) (by omega) hK0deg6 [6, 3, 2, 1, 0, 0, 0] ok_ch3_6 hxK hyK hz hxy hx.2.symm hy.2 (by simp only [List.length_cons, List.length_nil]; have := (hw x).1; omega)
    have hle2 := cherry_3conn_of_table hghlm hRb hRf (fun a b hab hs => (htrade_same a b hab hs).2)
      hK04 hK02c hK03c (by omega) (by omega) hK0deg6 [6, 3, 2, 1, 0, 0, 0] ok_ch3_6 hxK hyK hz hxy hx.2.symm hy.2 (by simp only [List.length_cons, List.length_nil]; have := (hw x).2; omega)
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hch3_kill (w1 x) (List.mem_range.mpr (by have := (hw x).1; omega)))
      (w2 x) (List.mem_range.mpr (by have := (hw x).2; omega))
    rw [if_pos hxw, decide_eq_true_eq] at hchk
    have hwy : wc y ≤ w1 y + w2 y := min_le_left _ _
    omega
  obtain ⟨K1, u1, hK14, hK1c, hK12c, _, hK1phi, hK1deg, _, hEnv1⟩ :=
    step_core_m11_cherry ht2 hghlm hjvz hW1 hW2 (by omega) (by omega) hRb hRf hw htrade_same htrade_opp
      hK04 hK0c hK02c hK03c hK0phi hK0deg6 _ hLo0 hEnv0 hN0
      [6, 4, 4, 2, 2, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 2, 2, 0, 0, 0, 0] st_1 oa_1 oa_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) hc1_6 hstep6
  exact kill_core_m11_d7 hghlm hjvz hW1 hW2 hRb hRf hw htrade_same htrade_opp
    hK14 hK1c hK12c hK1phi hK1deg hEnv1
    [6, 3, 2, 1, 0, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 2, 2, 0, 0, 0, 0] st_3 oa_6 oa_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) hc1_7
private lemma close_m11_2step_5to6to7 (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ)
    (W1 W2 T0 Wkn C0 thr5 ojmax5 ds5 sh5 umin1 thr6 ojmax6 ds6 sh6 umin2 : ℕ)
    (hW1 : W1 ≤ 6) (hW2 : W2 ≤ 6)
    (R : SimpleGraph (Fin 19 ⊕ Fin 18)) (w1 w2 : Fin 19 ⊕ Fin 18 → ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2)
    (hT0 : T0 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v))
    (hkn : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 11 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (htrade_same : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x)))
    (htrade_opp : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x) ∧
        w1 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w1 y)) ∧
      (∀ forb : ℕ → Bool,
        (∀ r : ℕ, r < 12 → forb r = true →
          ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
            ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧
              ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x) ∧
        w2 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w2 y)))
    (cls : List (List (ℕ × ℕ)))
    (hkn_chk : checkKneserCliques 11 1 1 W1 W2 Wkn cls = true)
    (hnoF10 : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) →
      (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j)) →
      thr5 ≤ min (w1 x + w2 x) Wkn → thr5 ≤ min (w1 y + w2 y) Wkn →
      w1 y ≤ [6, 4, 4, 4, 4, 0, 0].getD (w1 x) 0 → w2 y ≤ [6, 4, 4, 4, 4, 0, 0].getD (w2 x) 0 →
      w1 x ≤ [6, 4, 4, 4, 4, 0, 0].getD (w1 y) 0 → w2 x ≤ [6, 4, 4, 4, 4, 0, 0].getD (w2 y) 0 → False)
    (hinit : (37 * C0 < 10000 * (T0 - 2 * cliqueExCap Wkn cls) ∨
              35 * C0 + 2 * 10000 * Wkn < 10000 * (T0 - 2 * cliqueExCap Wkn cls)) ∧
             10000 * Wkn + 40000 < C0 ∧ 2 * cliqueExCap Wkn cls < T0)
    (hch3_kill6 : ((List.range (W1 + 1)).all fun a1 => (List.range (W2 + 1)).all fun a2 =>
      if thr6 ≤ min (a1 + a2) Wkn then decide ([6, 3, 2, 1, 0, 0, 0].getD a1 0 + [6, 3, 2, 1, 0, 0, 0].getD a2 0 < thr6) else true) = true)
    (hc1_5 : checkC1GridOk 11 19 18 W1 W2 Wkn 10000 10000 C0 5 [6, 4, 4, 2, 2, 0, 0] [6, 4, 4, 2, 2, 0, 0] [6, 4, 4, 3, 2, 0, 0] [6, 4, 4, 3, 2, 0, 0] [6, 4, 4, 2, 2, 0, 0] [6, 4, 4, 2, 2, 0, 0] = true)
    (hstep5 : checkCherryStepArith W1 W2 Wkn 5 thr5 ojmax5 ds5 sh5 umin1 [6, 4, 4, 2, 2, 0, 0] ((List.range (Wkn + 1)).map fun w => C0 - 10000 * w) = true)
    (hc1_6 : checkC1GridOk 11 19 18 W1 W2 Wkn 10000 10000 (C0 - sh5 - ds5) 6 [6, 4, 4, 2, 2, 0, 0] [6, 4, 4, 2, 2, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 2, 2, 0, 0, 0, 0] [6, 2, 2, 0, 0, 0, 0] = true)
    (hstep6 : checkCherryStepArith W1 W2 Wkn 6 thr6 ojmax6 ds6 sh6 umin2 [6, 2, 2, 0, 0, 0, 0] (nextLoList Wkn 5 thr5 ojmax5 ds5 sh5 ((List.range (Wkn + 1)).map fun w => C0 - 10000 * w)) = true)
    (hc1_7 : checkC1GridOk 11 19 18 6 6 Wkn 10000 10000 (C0 - sh5 - ds5 - sh6 - ds6) 7 [6, 3, 2, 1, 0, 0, 0] [6, 3, 2, 1, 0, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 2, 2, 0, 0, 0, 0] [6, 2, 2, 0, 0, 0, 0] = true) :
    False := by
  let ex := cliqueExCap Wkn cls
  let wc : Fin 19 ⊕ Fin 18 → ℕ := fun v => min (w1 v + w2 v) Wkn
  let u0 : Fin 19 ⊕ Fin 18 → ℕ := fun v => C0 - 10000 * wc v
  let umin0 := C0 - 10000 * Wkn
  have hkn_sum := sum_w_le_kneser_cliques hw hkn cls hkn_chk Finset.univ
  change (∑ v : Fin 19 ⊕ Fin 18, (w1 v + w2 v)) ≤ (∑ v : Fin 19 ⊕ Fin 18, wc v) + 2 * ex at hkn_sum
  have hsum_wc : T0 - 2 * ex ≤ bipEdgesIn R Finset.univ + ∑ v : Fin 19 ⊕ Fin 18, wc v := by omega
  have hu0_ge : ∀ v, umin0 ≤ u0 v := fun v => by
    have : 10000 * wc v ≤ 10000 * Wkn := Nat.mul_le_mul_left 10000 (min_le_right _ _)
    dsimp only [u0, umin0]; omega
  have hsum_u0 : (∑ v : Fin 19 ⊕ Fin 18, u0 v) + 10000 * (∑ v : Fin 19 ⊕ Fin 18, wc v) = 37 * C0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have heq : ∀ v : Fin 19 ⊕ Fin 18, u0 v + 10000 * wc v = C0 := fun v => by
      have : 10000 * wc v ≤ 10000 * Wkn := Nat.mul_le_mul_left 10000 (min_le_right _ _)
      dsimp only [u0]; omega
    simp only [heq, Finset.sum_const, smul_eq_mul]; rfl
  have hphi0 : phi2 (Finset.univ : Finset (Fin 19 ⊕ Fin 18)) u0 < 10000 * bipEdgesIn R Finset.univ := by
    have hmul : 10000 * (T0 - 2 * ex) ≤ 10000 * bipEdgesIn R Finset.univ + 10000 * ∑ v : Fin 19 ⊕ Fin 18, wc v := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 10000 hsum_wc
    unfold phi2
    rcases hinit.1 with hC1 | hC2
    · change 37 * C0 < 10000 * (T0 - 2 * ex) at hC1; exact lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
    · obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by decide : 1 < (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).card)
      have hp_mem : (x1, x2) ∈ (Finset.univ : Finset (Fin 19 ⊕ Fin 18)).offDiag := Finset.mem_offDiag.mpr ⟨hx1, hx2, hne⟩
      have himg : u0 x1 + u0 x2 ∈ Finset.univ.offDiag.image (fun q => u0 q.1 + u0 q.2) := Finset.mem_image_of_mem _ hp_mem
      obtain ⟨M, hM⟩ := Finset.max_of_nonempty ⟨u0 x1 + u0 x2, himg⟩
      have hM_ge : 2 * umin0 ≤ M := by
        have hle : u0 x1 + u0 x2 ≤ M := WithBot.coe_le_coe.mp (hM ▸ Finset.le_max himg)
        have h1 := hu0_ge x1; have h2 := hu0_ge x2; omega
      rw [hM]; change (∑ v : Fin 19 ⊕ Fin 18, u0 v) - M < 10000 * bipEdgesIn R Finset.univ
      have hsum_ge : 2 * umin0 ≤ ∑ v : Fin 19 ⊕ Fin 18, u0 v := by
        have h1 := hu0_ge x1; have h2 := hu0_ge x2
        have hle : u0 x1 + u0 x2 ≤ ∑ v : Fin 19 ⊕ Fin 18, u0 v := by
          rw [← Finset.sum_pair hne]; exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        omega
      have h2u : 2 * C0 = 2 * umin0 + 2 * 10000 * Wkn := by dsimp only [umin0]; omega
      change 35 * C0 + 2 * 10000 * Wkn < 10000 * (T0 - 2 * ex) at hC2
      omega
  obtain ⟨K0, hK04, hK0c, hK02c, hK03c, hK0phi, hK0deg⟩ :=
    ht2.1 10000 19 18 umin0 (by omega) (by dsimp only [umin0]; omega) (by omega) R hRb u0 hu0_ge hphi0
  have hK0deg5 : ∀ v ∈ K0, 5 ≤ (K0.filter (R.Adj v)).card := fun v hv => by
    have hd := hK0deg v hv; by_contra hlt; push_neg at hlt
    have : 10000 * (K0.filter (R.Adj v)).card ≤ 40000 := by omega
    dsimp only [umin0] at hd; omega
  have hLo0 : ∀ v ∈ K0, ((List.range (Wkn + 1)).map fun w => C0 - 10000 * w).getD (wc v) 0 ≤ u0 v := fun v _ => by
    have hwc_le : wc v ≤ Wkn := min_le_right _ _
    rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp [u0]
  have hEnv0 : ∀ v ∈ K0, C0 ≤ u0 v + 10000 * wc v := fun v _ => by
    have : 10000 * wc v ≤ 10000 * Wkn := Nat.mul_le_mul_left 10000 (min_le_right _ _)
    dsimp only [u0]; omega
  have hN0 : ∀ z ∈ K0, ((K0.filter fun v => thr5 ≤ wc v).filter (R.Adj z)).card ≤ 1 := by
    intro z hz; by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < ((K0.filter fun v => thr5 ≤ wc v).filter (R.Adj z)).card)
    rw [Finset.mem_filter] at hx hy
    have hxK := (Finset.mem_filter.mp hx.1).1; have hxw := (Finset.mem_filter.mp hx.1).2
    have hyK := (Finset.mem_filter.mp hy.1).1; have hyw := (Finset.mem_filter.mp hy.1).2
    obtain ⟨hsame, hP0, hl0⟩ := cherry_3conn_paths_m11_d5 hghlm hRb hRf hK04 hK02c hK03c hK0deg5 hxK hyK hz hxy hx.2.symm hy.2
    have h1y := cherry_3conn_of_table hghlm hRb hRf (fun a b hab hs => (htrade_same a b hab hs).1)
      hK04 hK02c hK03c (by omega) (by omega) hK0deg5 [6, 4, 4, 4, 4, 0, 0] ok_ch3_5 hxK hyK hz hxy hx.2.symm hy.2 (by simp only [List.length_cons, List.length_nil]; have := (hw x).1; omega)
    have h2y := cherry_3conn_of_table hghlm hRb hRf (fun a b hab hs => (htrade_same a b hab hs).2)
      hK04 hK02c hK03c (by omega) (by omega) hK0deg5 [6, 4, 4, 4, 4, 0, 0] ok_ch3_5 hxK hyK hz hxy hx.2.symm hy.2 (by simp only [List.length_cons, List.length_nil]; have := (hw x).2; omega)
    have h1x := cherry_3conn_of_table hghlm hRb hRf (fun a b hab hs => (htrade_same a b hab hs).1)
      hK04 hK02c hK03c (by omega) (by omega) hK0deg5 [6, 4, 4, 4, 4, 0, 0] ok_ch3_5 hyK hxK hz hxy.symm hy.2.symm hx.2 (by simp only [List.length_cons, List.length_nil]; have := (hw y).1; omega)
    have h2x := cherry_3conn_of_table hghlm hRb hRf (fun a b hab hs => (htrade_same a b hab hs).2)
      hK04 hK02c hK03c (by omega) (by omega) hK0deg5 [6, 4, 4, 4, 4, 0, 0] ok_ch3_5 hyK hxK hz hxy.symm hy.2.symm hx.2 (by simp only [List.length_cons, List.length_nil]; have := (hw y).2; omega)
    exact hnoF10 x y hxy hsame hP0 hl0 hxw hyw h1y h2y h1x h2x
  obtain ⟨K1, u1, hK14, hK1c, hK12c, hK13c, hK1phi, hK1deg, hLo1, hEnv1⟩ :=
    step_core_m11_cherry ht2 hghlm hjvz hW1 hW2 (by omega) (by omega) hRb hRf hw htrade_same htrade_opp
      hK04 hK0c hK02c hK03c hK0phi hK0deg5 _ hLo0 hEnv0 hN0
      [6, 4, 4, 2, 2, 0, 0] [6, 4, 4, 3, 2, 0, 0] [6, 4, 4, 2, 2, 0, 0] st_2 oa_4 oa_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) hc1_5 hstep5
  have hN1 : ∀ z ∈ K1, ((K1.filter fun v => thr6 ≤ wc v).filter (R.Adj z)).card ≤ 1 := by
    intro z hz; by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < ((K1.filter fun v => thr6 ≤ wc v).filter (R.Adj z)).card)
    rw [Finset.mem_filter] at hx hy
    have hxK := (Finset.mem_filter.mp hx.1).1; have hxw := (Finset.mem_filter.mp hx.1).2
    have hyK := (Finset.mem_filter.mp hy.1).1; have hyw := (Finset.mem_filter.mp hy.1).2
    have hle1 := cherry_3conn_of_table hghlm hRb hRf (fun a b hab hs => (htrade_same a b hab hs).1)
      hK14 hK12c hK13c (by omega) (by omega) hK1deg [6, 3, 2, 1, 0, 0, 0] ok_ch3_6 hxK hyK hz hxy hx.2.symm hy.2 (by simp only [List.length_cons, List.length_nil]; have := (hw x).1; omega)
    have hle2 := cherry_3conn_of_table hghlm hRb hRf (fun a b hab hs => (htrade_same a b hab hs).2)
      hK14 hK12c hK13c (by omega) (by omega) hK1deg [6, 3, 2, 1, 0, 0, 0] ok_ch3_6 hxK hyK hz hxy hx.2.symm hy.2 (by simp only [List.length_cons, List.length_nil]; have := (hw x).2; omega)
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp hch3_kill6 (w1 x) (List.mem_range.mpr (by have := (hw x).1; omega)))
      (w2 x) (List.mem_range.mpr (by have := (hw x).2; omega))
    rw [if_pos hxw, decide_eq_true_eq] at hchk
    have hwy : wc y ≤ w1 y + w2 y := min_le_left _ _
    omega
  obtain ⟨K2, u2, hK24, hK2c, hK22c, _, hK2phi, hK2deg, _, hEnv2⟩ :=
    step_core_m11_cherry ht2 hghlm hjvz hW1 hW2 (by omega) (by omega) hRb hRf hw htrade_same htrade_opp
      hK14 hK1c hK12c hK13c hK1phi hK1deg _ hLo1 hEnv1 hN1
      [6, 4, 4, 2, 2, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 2, 2, 0, 0, 0, 0] st_1 oa_1 oa_3 (by decide +kernel) (by decide +kernel) (by decide +kernel) hc1_6 hstep6
  exact kill_core_m11_d7 hghlm hjvz hW1 hW2 hRb hRf hw htrade_same htrade_opp
    hK24 hK2c hK22c hK2phi hK2deg hEnv2
    [6, 3, 2, 1, 0, 0, 0] [6, 4, 3, 2, 1, 0, 0] [6, 2, 2, 0, 0, 0, 0] st_3 oa_6 oa_7 (by decide +kernel) (by decide +kernel) (by decide +kernel) hc1_7

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
private lemma r2m_box_8
    (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ)
    (R : SimpleGraph (Fin 19 ⊕ Fin 18)) (w1 w2 : Fin 19 ⊕ Fin 18 → ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 5 ∧ w2 v ≤ 5)
    (hedge : (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC10_11 11 1 5 + eC10_11 11 1 5 +
      e12EdgeBound e12_10_11 11 1 1 5 5 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hSame12 : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x)))
    (hOpp12 : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x) ∧ w1 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w1 y)) ∧
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x) ∧ w2 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w2 y)))
    (hKnFull : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 11 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (hF10 : ∃ eC1 eC2 : ℕ, eC1 ≤ eC10_11 11 1 5 ∧ eC2 ≤ eC10_11 11 1 5 ∧
      (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC1 + eC2 + e12EdgeBound e12_10_11 11 1 1 5 5 +
        (Finset.univ.filter fun p : Fin 19 × Fin 18 => R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
      ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w1 x ∧ 4 ≤ w1 y ∧
        (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
        (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC1 ≤ 28) ∧
      ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w2 x ∧ 4 ≤ w2 y ∧
        (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
        (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC2 ≤ 28)) : False := by
  obtain ⟨eC1, eC2, heC1, heC2, hedgeF, hF10_1, hF10_2⟩ := hF10
  rw [← bipEdgesIn_univ_eq] at hedgeF
  by_cases h12 : (∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w1 x ∧ 4 ≤ w1 y ∧ (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧ (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) ∧ (∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w2 x ∧ 4 ≤ w2 y ∧ (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧ (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j)))
  · have he1 : eC1 ≤ 28 := hF10_1 h12.1
    have he2 : eC2 ≤ 28 := hF10_2 h12.2
    have hT0 : 486 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
      have h12e : e12EdgeBound e12_10_11 11 1 1 5 5 = 60 := by decide +kernel
      omega
    exact close_m11_1step_6to7 ht2 hghlm hjvz 5 5 486 8 133142 6 2 1500 150 61992 (by omega) (by omega)
      R w1 w2 hRb hRf hw hT0 hKnFull hSame12 hOpp12 [[(5, 5), (4, 5), (5, 4)]] kcl_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have hT0 : 454 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
      have hused : eC10_11 11 1 5 + eC10_11 11 1 5 + e12EdgeBound e12_10_11 11 1 1 5 5 = 148 := by decide +kernel
      omega
    exact close_m11_2step_5to6to7 ht2 hghlm hjvz 5 5 454 8 123999 8 4 1500 150 51349 6 2 1500 150 60199 (by omega) (by omega)
      R w1 w2 hRb hRf hw hT0 hKnFull hSame12 hOpp12 [[(5, 5), (4, 5), (5, 4)]] kcl_8
      (fun x y hxy hsame hP0 hl0 hxw hyw h1y h2y h1x h2x => by
        have hx1 : w1 x ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw y).2; omega
        have hx2 : w2 x ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw y).1; omega
        have hy1 : w1 y ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw x).2; omega
        have hy2 : w2 y ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw x).1; omega
        exact h12 ⟨⟨x, y, hxy, hsame, by omega, by omega, hP0, hl0⟩, ⟨x, y, hxy, hsame, by omega, by omega, hP0, hl0⟩⟩)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
private lemma r2m_box_9
    (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ)
    (R : SimpleGraph (Fin 19 ⊕ Fin 18)) (w1 w2 : Fin 19 ⊕ Fin 18 → ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 5 ∧ w2 v ≤ 6)
    (hedge : (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC10_11 11 1 5 + eC10_11 11 1 6 +
      e12EdgeBound e12_10_11 11 1 1 5 6 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hSame12 : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x)))
    (hOpp12 : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x) ∧ w1 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w1 y)) ∧
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x) ∧ w2 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w2 y)))
    (hKnFull : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 11 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (hF10 : ∃ eC1 eC2 : ℕ, eC1 ≤ eC10_11 11 1 5 ∧ eC2 ≤ eC10_11 11 1 6 ∧
      (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC1 + eC2 + e12EdgeBound e12_10_11 11 1 1 5 6 +
        (Finset.univ.filter fun p : Fin 19 × Fin 18 => R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
      ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w1 x ∧ 4 ≤ w1 y ∧
        (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
        (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC1 ≤ 28) ∧
      ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w2 x ∧ 4 ≤ w2 y ∧
        (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
        (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC2 ≤ 28)) : False := by
  obtain ⟨eC1, eC2, heC1, heC2, hedgeF, hF10_1, hF10_2⟩ := hF10
  rw [← bipEdgesIn_univ_eq] at hedgeF
  by_cases h12 : (∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w1 x ∧ 4 ≤ w1 y ∧ (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧ (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) ∧ (∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w2 x ∧ 4 ≤ w2 y ∧ (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧ (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j)))
  · have he1 : eC1 ≤ 28 := hF10_1 h12.1
    have he2 : eC2 ≤ 28 := hF10_2 h12.2
    have hT0 : 486 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
      have h12e : e12EdgeBound e12_10_11 11 1 1 5 6 = 60 := by decide +kernel
      omega
    exact close_m11_1step_6to7 ht2 hghlm hjvz 5 6 486 8 132571 7 2 1500 150 61421 (by omega) (by omega)
      R w1 w2 hRb hRf hw hT0 hKnFull hSame12 hOpp12 [[(5, 6), (4, 6), (5, 5), (3, 6), (4, 5), (5, 4)]] kcl_9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have hT0 : 456 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
      have hused : eC10_11 11 1 5 + eC10_11 11 1 6 + e12EdgeBound e12_10_11 11 1 1 5 6 = 146 := by decide +kernel
      omega
    exact close_m11_2step_5to6to7 ht2 hghlm hjvz 5 6 456 8 123999 8 4 1500 150 51349 7 2 1500 150 60199 (by omega) (by omega)
      R w1 w2 hRb hRf hw hT0 hKnFull hSame12 hOpp12 [[(5, 6), (4, 6), (5, 5), (3, 6), (4, 5), (5, 4)]] kcl_9
      (fun x y hxy hsame hP0 hl0 hxw hyw h1y h2y h1x h2x => by
        have hx1 : w1 x ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw y).2; omega
        have hx2 : w2 x ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw y).1; omega
        have hy1 : w1 y ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw x).2; omega
        have hy2 : w2 y ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw x).1; omega
        exact h12 ⟨⟨x, y, hxy, hsame, by omega, by omega, hP0, hl0⟩, ⟨x, y, hxy, hsame, by omega, by omega, hP0, hl0⟩⟩)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4000 in
private lemma r2m_box_10
    (ht2 : Top2CoreEngine) (hghlm : BipGHLM) (hjvz : JacksonVZ)
    (R : SimpleGraph (Fin 19 ⊕ Fin 18)) (w1 w2 : Fin 19 ⊕ Fin 18 → ℕ)
    (hRb : ∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hRf : ∀ k : ℕ, 11 ≤ k → ¬ (cycleGraph (2 * k) ⊑ R))
    (hw : ∀ v, w1 v ≤ 6 ∧ w2 v ≤ 6)
    (hedge : (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC10_11 11 1 6 + eC10_11 11 1 6 +
      e12EdgeBound e12_10_11 11 1 1 6 6 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)))
    (hSame12 : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (12 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x)))
    (hOpp12 : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT 12 1 forb (w1 x) ∧ w1 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w1 y)) ∧
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 12 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 12 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (12 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT 12 1 forb (w2 x) ∧ w2 x ≤ exactMaxT 12 1 (fun r => forb ((12 - r) % 12)) (w2 y)))
    (hKnFull : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 11 1 1 (w1 x) (w1 y) (w2 x) (w2 y) = false)
    (hF10 : ∃ eC1 eC2 : ℕ, eC1 ≤ eC10_11 11 1 6 ∧ eC2 ≤ eC10_11 11 1 6 ∧
      (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC1 + eC2 + e12EdgeBound e12_10_11 11 1 1 6 6 +
        (Finset.univ.filter fun p : Fin 19 × Fin 18 => R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
      ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w1 x ∧ 4 ≤ w1 y ∧
        (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
        (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC1 ≤ 28) ∧
      ((∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w2 x ∧ 4 ≤ w2 y ∧
        (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧
        (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) → eC2 ≤ 28)) : False := by
  obtain ⟨eC1, eC2, heC1, heC2, hedgeF, hF10_1, hF10_2⟩ := hF10
  rw [← bipEdgesIn_univ_eq] at hedgeF
  by_cases h12 : (∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w1 x ∧ 4 ≤ w1 y ∧ (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧ (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j))) ∧ (∃ x y, x ≠ y ∧ x.isLeft = y.isLeft ∧ 4 ≤ w2 x ∧ 4 ≤ w2 y ∧ (∃ P0 : R.Walk x y, P0.IsPath ∧ P0.length = 2) ∧ (∃ l0 : ℕ, 1 ≤ l0 ∧ l0 ≤ 7 ∧ ∀ j : ℕ, j < 3 → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * (l0 + j)))
  · have he1 : eC1 ≤ 28 := hF10_1 h12.1
    have he2 : eC2 ≤ 28 := hF10_2 h12.2
    have hT0 : 486 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
      have h12e : e12EdgeBound e12_10_11 11 1 1 6 6 = 60 := by decide +kernel
      omega
    exact close_m11_1step_6to7 ht2 hghlm hjvz 6 6 486 8 131999 7 2 1500 150 60849 (by omega) (by omega)
      R w1 w2 hRb hRf hw hT0 hKnFull hSame12 hOpp12 [[(6, 6), (5, 6), (6, 5), (4, 6), (5, 5), (6, 4), (3, 6), (4, 5), (5, 4), (6, 3)]] kcl_10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have hT0 : 458 ≤ bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v) := by
      have hused : eC10_11 11 1 6 + eC10_11 11 1 6 + e12EdgeBound e12_10_11 11 1 1 6 6 = 144 := by decide +kernel
      omega
    exact close_m11_2step_5to6to7 ht2 hghlm hjvz 6 6 458 8 123999 8 4 1500 150 51349 7 2 1500 150 60199 (by omega) (by omega)
      R w1 w2 hRb hRf hw hT0 hKnFull hSame12 hOpp12 [[(6, 6), (5, 6), (6, 5), (4, 6), (5, 5), (6, 4), (3, 6), (4, 5), (5, 4), (6, 3)]] kcl_10
      (fun x y hxy hsame hP0 hl0 hxw hyw h1y h2y h1x h2x => by
        have hx1 : w1 x ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw y).2; omega
        have hx2 : w2 x ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw y).1; omega
        have hy1 : w1 y ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw x).2; omega
        have hy2 : w2 y ≤ 4 := by by_contra h5; push_neg at h5; have hz := ch3_5_zero h5; have := (hw x).1; omega
        exact h12 ⟨⟨x, y, hxy, hsame, by omega, by omega, hP0, hl0⟩, ⟨x, y, hxy, hsame, by omega, by omega, hP0, hl0⟩⟩)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


set_option maxRecDepth 4000 in
theorem main : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro ht2 hghlm hjvz d1 d2 hd1 hd7 hd12 hdhi hmic hP W1 W2 hW1 hW2 hord hPW hR
  change isMicroR2_10_11 11 d1 d2 = true at hmic
  change W1 ≤ dCSharp 11 d1 at hW1
  change W2 ≤ dCSharp 11 d2 at hW2
  obtain ⟨R, w1, w2, hRb, hRf, hw, hedge, hSame12, hOpp12, hKnFull, hF10⟩ := hR
  rw [← bipEdgesIn_univ_eq] at hedge
  change (4 * 11 - 1) * (4 * 11 - 2) ≤ 3 * (eC10_11 11 d1 W1 + eC10_11 11 d2 W2 +
    e12EdgeBound e12_10_11 11 d1 d2 W1 W2 + bipEdgesIn R Finset.univ + ∑ v, (w1 v + w2 v)) at hedge
  have hSame12' : ∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 11 + d1 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d1 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (11 + d1 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w1 y ≤ exactMaxT (11 + d1) d1 forb (w1 x)) ∧
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 11 + d2 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d2 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ j + (11 + d2 - r) + 1 = h) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
        w2 y ≤ exactMaxT (11 + d2) d2 forb (w2 x)) := hSame12
  have hOpp12' : ∀ x y, x.isLeft → y.isRight →
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 11 + d1 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d1 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (11 + d1 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w1 y ≤ exactMaxT (11 + d1) d1 forb (w1 x) ∧ w1 x ≤ exactMaxT (11 + d1) d1 (fun r => forb ((11 + d1 - r) % (11 + d1))) (w1 y)) ∧
      (∀ forb : ℕ → Bool, (∀ r : ℕ, r < 11 + d2 → forb r = true → ∃ h : ℕ, 11 ≤ h ∧ h < 11 + d2 ∧
        ∃ j : ℕ, 1 ≤ j ∧ (j + r + 1 = h ∨ (0 < r ∧ j + (11 + d2 - r) = h)) ∧ ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j - 1) →
        w2 y ≤ exactMaxT (11 + d2) d2 forb (w2 x) ∧ w2 x ≤ exactMaxT (11 + d2) d2 (fun r => forb ((11 + d2 - r) % (11 + d2))) (w2 y)) := hOpp12
  have hKnFull' : ∀ x y, x ≠ y → x.isLeft = y.isLeft → exactKneserFullForb 11 d1 d2 (w1 x) (w1 y) (w2 x) (w2 y) = false := hKnFull
  by_cases hsurv : survList_11.contains (d1, d2, W1, W2) = true
  · simp only [survList_11, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsurv
    rcases hsurv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact r2m_box_8 ht2 hghlm hjvz R w1 w2 hRb hRf hw hedge hSame12' hOpp12' hKnFull' (hF10 rfl rfl rfl)
    · exact r2m_box_9 ht2 hghlm hjvz R w1 w2 hRb hRf hw hedge hSame12' hOpp12' hKnFull' (hF10 rfl rfl rfl)
    · exact r2m_box_10 ht2 hghlm hjvz R w1 w2 hRb hRf hw hedge hSame12' hOpp12' hKnFull' (hF10 rfl rfl rfl)
  · rcases hP with ⟨rfl, rfl⟩
    have hW1_6 : W1 ≤ 6 := by unfold dCSharp at hW1; norm_num at hW1; omega
    have hW2_6 : W2 ≤ 6 := by unfold dCSharp at hW2; norm_num at hW2; omega
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp ok_nonSurv_11 W1 (List.mem_range.mpr (by omega))) W2 (List.mem_range.mpr (by omega))
    dsimp only [] at hchk
    have hno_ord : ¬ (W2 < W1) := by have := hord rfl; omega
    rw [if_neg hno_ord, if_neg (not_not.mpr hPW), if_neg hsurv, decide_eq_true_eq] at hchk
    have hjb : jacksonBound 11 (2 * 11 - 1 - 1 - 1) (2 * 11 - 2 - 1 - 1) = jacksonBound 11 19 18 := rfl
    exact close_r2_direct_eg hjvz (m := 11) (d1 := 1) (d2 := 1) (W1 := W1) (W2 := W2)
      (T0 := ((4 * 11 - 1) * (4 * 11 - 2) + 2) / 3 - (eC10_11 11 1 W1 + eC10_11 11 1 W2 + e12EdgeBound e12_10_11 11 1 1 W1 W2))
      (by omega) hRb hRf hw (by omega) (by rw [hjb]; omega)

end Erdos556R2Micro_11_H1_H3

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 :=
  Erdos556R2Micro_11_H1_H3.main
