import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1

namespace H4R1H1R1H4R1H1

section
open SimpleGraph
open scoped Classical
 Finset


def CycleBounds : Prop :=
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      2 * (Finset.univ.filter fun p : Fin L × Fin L =>
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if d ≤ m - 2 then 4 * L + (m - 2 - d) * L else 4 * L) ∧
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ S : Finset (Fin L),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 →
        (⟨(x.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ S) →
      S.card ≤ 2 * (L / (d + 3)) + min 2 (L % (d + 3))) ∧
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        L2 * (2 * (L1 / (d1 + 3)) + min 2 (L1 % (d1 + 3))) + 3 * (L1 + L2))

def KneserBounds : Prop :=
  ∀ (L : ℕ) [NeZero L], 10 ≤ L →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, x + 2 ∉ S) → (∀ y ∈ T, y + 2 ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (L < 3 * S.card → L < 3 * T.card → 3 * L ≤ 5 * D.card) ∧
      (2 * L < 5 * S.card → 2 * L < 5 * T.card → 5 * L ≤ 7 * D.card) ∧
      (3 * L < 7 * S.card → 3 * L < 7 * T.card → 3 * L ≤ 4 * D.card) ∧
      (∀ k : ℕ, 3 ≤ k →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        2 * S.card + T.card ≤ L - k + 2 + L / (k - 1))

def phi1 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.image u).max.getD 0)

def phi2 {a b : ℕ} (S : Finset (Fin a ⊕ Fin b)) (u : Fin a ⊕ Fin b → ℕ) : ℕ :=
  (∑ v ∈ S, u v) - ((S.offDiag.image (fun p => u p.1 + u p.2)).max.getD 0)

private noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
    (S : Finset (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.filter fun p : Fin a × Fin b =>
    Sum.inl p.1 ∈ S ∧ Sum.inr p.2 ∈ S ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card

def Top2CoreEngine : Prop :=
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

def FiniteEngines : Prop :=
  (∀ (L d : ℕ) [NeZero L], 6 ≤ L → 1 ≤ d →
    ∀ (S T : Finset (ZMod L)), S.Nonempty → T.Nonempty →
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod L) ∉ S) →
      (∀ y ∈ T, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → y + (t : ZMod L) ∉ T) →
      let D := (S ×ˢ T).image (fun p : ZMod L × ZMod L => p.1 - p.2)
      (∀ k : ℕ, 2 * d + 3 ≤ k → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (d + 3) * (S.card + T.card) ≤ 2 * (L + 2 * d + 3 - k)) ∧
      (∀ k : ℕ, d + 2 ≤ k → k ≤ 2 * d + 2 → k < L →
        (∃ a : ZMod L, ∀ t : ℕ, t < k → a + (t : ZMod L) ∉ D) →
        (k - d) * S.card + (d + 3) * T.card ≤ 2 * L) ∧
      (d = 1 → (3 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → 5 * (S.card + T.card) ≤ 4 * L) ∧
      (d = 2 → (3 : ZMod L) ∉ D → (4 : ZMod L) ∉ D → (-(3 : ZMod L)) ∉ D → (-(4 : ZMod L)) ∉ D →
        3 * (S.card + T.card) ≤ 2 * L)) ∧
  (∀ (m : ℕ) (_hm : 6 ≤ m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      2 * (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        if L % 4 = 0 then L * L else if L % 2 = 1 then (L - 1) * (L - 1) else (L - 2) * (L - 2)) ∧
  (∀ (D a b u_min : ℕ), 1 ≤ D → D ≤ u_min → 2 ≤ a + b →
    ∀ G : SimpleGraph (Fin a ⊕ Fin b),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      ∀ u : Fin a ⊕ Fin b → ℕ, (∀ v, u_min ≤ u v) →
      phi1 (Finset.univ : Finset (Fin a ⊕ Fin b)) u < D * bipEdgesIn G Finset.univ →
      ∃ K : Finset (Fin a ⊕ Fin b), 3 ≤ K.card ∧
        (G.induce (K : Set (Fin a ⊕ Fin b))).Connected ∧
        (∀ x : (K : Set (Fin a ⊕ Fin b)),
          ((G.induce (K : Set (Fin a ⊕ Fin b))).induce {z | z ≠ x}).Connected) ∧
        phi1 K u < D * bipEdgesIn G K ∧
        ∀ v ∈ K, u_min < D * (K.filter (G.Adj v)).card)

def BipGHLM : Prop :=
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

def JacksonVZ : Prop :=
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

/-- Exact cyclic `{2..d+1}`-free bound `dCSharp m d` on `ZMod (m + d)`. -/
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

def CrossAndChordEngines : Prop :=
  -- (1) Sharp cyclic `{2..d+1}`-free bound `dCSharp`
  (∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
    ∀ S : Finset (ZMod (m + d)),
      (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod (m + d)) ∉ S) →
      S.card ≤ dCSharp m d) ∧
  -- (2) Sharp single-cycle edge bound `eCSharp`
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin L ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        eCSharp m d) ∧
  -- (3) Exact `1-chord+v` diagonal chord-kill for `d = 1` + analytic `minFcapD1` / `minFcapD2`
  (∀ (m : ℕ) (_hm : 5 ≤ m),
    let L := m + 1
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ 2 * L + ∑ t ∈ Finset.Icc 3 (L - 2),
        alphaCycRuns L (fun p =>
          let q := (p + L - t) % L
          let inS : ℕ → Bool := fun x => decide (⟨x % L, Nat.mod_lt _ (by omega)⟩ ∈ S)
          !( (inS (p + 1) && inS (q + 1)) ||
             (inS (p + L - 1) && inS (q + L - 2)) ||
             (inS p && inS (q + 2)) ||
             (inS (p + L - 2) && inS (q + L - 1)) )) ∧
      eC ≤ 2 * L + ((m - 3) * L - minFcapD1 L S.card) / 2) ∧
  (∀ (m : ℕ) (_hm : 5 ≤ m),
    let L := m + 2
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) → ¬ (cycleGraph (2 * (m + 1)) ⊑ G) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ 2 * L + ((m - 4) * L - minFcapD2 L S.card) / 2) ∧
  -- (4) Theorem H3-2 Doubleton Cylinder 2-Row Cross-Cycle Bound (`1 <= d1 < d2`)
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 < d2),
    let L1 := m + d1
    let L2 := m + d2
    let H := L1 - d1 - 1
    4 < H →
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      let z0 := if L1 % 2 = 0 then 2 else 1
      let e12 := (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
      e12 ≤ 2 * ((L2 * ((H * dCSharp m d1 + 2 * L1 - 3 * z0) / 2)) / H) ∧
      (d1 = 1 → d2 = 2 → 3 ≤ H - 1 →
        e12 ≤ 2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H)) ∧
      (d1 = 1 → d2 = 3 → 4 ≤ H - 1 →
        let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
        e12 ≤ 2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H))) ∧
  -- (5) Theorem H3-1 General `d1 = d2 >= 2` + Theorem H4-1C' Rotated-Grid Odd-`L` (`d1 = d2 = 1`)
  (∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 2 ≤ d),
    let L := m + d
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ eC1C2EqualGen m d) ∧
  (∀ (m W1 W2 : ℕ) (_hm : 6 ≤ m) (_hodd : (m + 1) % 2 = 1),
    let L := m + 1
    let M := (L - 1) / 2
    ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G) →
      (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
        G.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ W1) →
      (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
        G.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ W2) →
      (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
        G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ W2) →
      (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
        G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ W1) →
      (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
        ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
        2 * max (h41cPrimeCaseA L) (M * M - (M - min W1 W2) * (M - min W1 W2))) ∧
  -- (6) Universal Pure-`Int` 1D-Bracketed Tensor PSD Delsarte Bound
  (∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2),
    let L1 := m + d1
    let L2 := m + d2
    ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
      ∀ (terms : List ((Fin L2 → ℤ) × (Fin L2 → ℤ) × (Fin L1 → ℤ) × (Fin L1 → ℤ) × ℕ))
        (D_hi M1 : ℤ), 0 < M1 →
        (∀ (x : Fin L2) (y : Fin L1),
          (terms.map fun t => (t.2.2.2.2 : ℤ) *
            (t.1 x * t.1 x + t.2.1 x * t.2.1 x) *
            (t.2.2.1 y * t.2.2.1 y + t.2.2.2.1 y * t.2.2.2.1 y)).sum ≤ D_hi) →
        (∀ (x x' : Fin L2) (y y' : Fin L1),
          (x ≠ x' ∨ y ≠ y') →
          isForbDelsarte m d1 d2 ((x.val + L2 - x'.val) % L2) ((y.val + L1 - y'.val) % L1) = false →
          (terms.map fun t => (t.2.2.2.2 : ℤ) *
            (t.1 x * t.1 x' + t.2.1 x * t.2.1 x') *
            (t.2.2.1 y * t.2.2.1 y' + t.2.2.2.1 y * t.2.2.2.1 y')).sum ≤ -M1) →
        (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
          ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          2 * (1 + (D_hi / M1).toNat))

def TradeoffAndZipperEngines : Prop :=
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

def eC14_20 (m d W0 : ℕ) : ℕ :=
  if m = 14 ∧ d = 1 ∧ W0 = 5 then 84
  else if m = 14 ∧ d = 1 ∧ W0 = 6 then 68
  else if m = 14 ∧ d = 1 ∧ W0 = 7 then 61
  else if m = 14 ∧ d = 2 ∧ W0 = 5 then 100
  else if m = 14 ∧ d = 2 ∧ W0 = 6 then 82
  else if m = 15 ∧ d = 1 ∧ W0 = 4 then 114
  else if m = 15 ∧ d = 1 ∧ W0 = 5 then 104
  else if m = 15 ∧ d = 1 ∧ W0 = 6 then 86
  else if m = 15 ∧ d = 1 ∧ W0 = 7 then 82
  else if m = 15 ∧ d = 1 ∧ W0 = 8 then 64
  else if m = 16 ∧ d = 1 ∧ W0 = 5 then 134
  else if m = 16 ∧ d = 1 ∧ W0 = 6 then 120
  else if m = 16 ∧ d = 1 ∧ W0 = 7 then 110
  else if m = 16 ∧ d = 1 ∧ W0 = 8 then 92
  else if m = 17 ∧ d = 1 ∧ W0 = 5 then 156
  else if m = 17 ∧ d = 1 ∧ W0 = 6 then 134
  else if m = 17 ∧ d = 1 ∧ W0 = 7 then 128
  else if m = 17 ∧ d = 1 ∧ W0 = 8 then 111
  else if m = 18 ∧ d = 1 ∧ W0 = 8 then 156
  else if m = 18 ∧ d = 1 ∧ W0 = 9 then 136
  else if m = 19 ∧ d = 1 ∧ W0 = 6 then 172
  else if m = 19 ∧ d = 1 ∧ W0 = 7 then 163
  else if m = 19 ∧ d = 1 ∧ W0 = 8 then 150
  else if m = 19 ∧ d = 1 ∧ W0 = 9 then 147
  else if m = 19 ∧ d = 1 ∧ W0 = 10 then 129
  else if m = 20 ∧ d = 1 ∧ W0 = 10 then 179
  else chordBound m d W0

def e12_14_20 (m d1 d2 : ℕ) : ℕ :=
  if m = 14 ∧ d1 = 1 ∧ d2 = 2 then 110
  else if m = 14 ∧ d1 = 2 ∧ d2 = 2 then 94
  else if m = 15 ∧ d1 = 1 ∧ d2 = 2 then 118
  else if m = 15 ∧ d1 = 1 ∧ d2 = 3 then 102
  else if m = 15 ∧ d1 = 3 ∧ d2 = 3 then 72
  else if m = 16 ∧ d1 = 1 ∧ d2 = 2 then 128
  else if m = 16 ∧ d1 = 2 ∧ d2 = 2 then 116
  else if m = 18 ∧ d1 = 1 ∧ d2 = 2 then 166
  else if m = 20 ∧ d1 = 1 ∧ d2 = 2 then 202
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

def ValidECBound (eCB : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (d : ℕ) (_hd1 : 1 ≤ d) (_hd_hi : d ≤ 2 * m - 2),
    let L := m + d
    ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
      (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
      let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
      let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
      eC ≤ eCB m d S.card


end


/- ### Universal Disjoint-Clique 2-Chord & 2-Chord+v Verifier (`TwoChordCliqueCoverEngine`) -/

def arcLen (N x y : ℕ) (ccw : Bool) : ℕ :=
  if ccw then (x + N - y) % N else (y + N - x) % N

def arcVerts (N x y : ℕ) (ccw : Bool) : List ℕ :=
  let len := arcLen N x y ccw
  (List.range (len + 1)).map fun j =>
    if ccw then (x + N - j % N) % N else (x + j) % N

def arcMask (N x y : ℕ) (ccw : Bool) : ℕ :=
  (arcVerts N x y ccw).foldl (fun acc v => acc ||| (1 <<< v)) 0

def check1Bridge (m L p q wit : ℕ) : Bool :=
  let kOff := wit >>> 1
  let ccw := (wit &&& 1) == 1
  decide (m + kOff < L ∧ arcLen (2 * L) (2 * p) (2 * q + 1) ccw + 1 = 2 * (m + kOff))

def check2Bridge (m L A0 B0 len0 A1 B1 len1 wit : ℕ) : Bool :=
  let N := 2 * L
  let kOff := wit >>> 3
  let i1 := (wit >>> 2) &&& 1
  let d0 := ((wit >>> 1) &&& 1) == 1
  let d1 := (wit &&& 1) == 1
  let u1 := if i1 == 0 then A1 else B1
  let v1 := if i1 == 0 then B1 else A1
  decide (m + kOff < L ∧
    len0 + len1 + arcLen N B0 u1 d0 + arcLen N v1 A0 d1 = 2 * (m + kOff) ∧
    (arcMask N B0 u1 d0 &&& arcMask N v1 A0 d1) = 0)

def check3Bridge (m L C1 D1 C2 D2 V1 V2 wit : ℕ) : Bool :=
  let N := 2 * L
  let kOff := wit >>> 6
  let i1 := (wit >>> 5) &&& 1
  let i2 := (wit >>> 4) &&& 1
  let ord := (wit >>> 3) &&& 1
  let d0 := ((wit >>> 2) &&& 1) == 1
  let d1 := ((wit >>> 1) &&& 1) == 1
  let d2 := (wit &&& 1) == 1
  let u1 := if i1 == 0 then C2 else D2
  let v1 := if i1 == 0 then D2 else C2
  let u2 := if i2 == 0 then V1 else V2
  let v2 := if i2 == 0 then V2 else V1
  let x0 := D1
  let y0 := if ord == 0 then u1 else u2
  let x1 := if ord == 0 then v1 else v2
  let y1 := if ord == 0 then u2 else u1
  let x2 := if ord == 0 then v2 else v1
  let y2 := C1
  let m0 := arcMask N x0 y0 d0
  let m1 := arcMask N x1 y1 d1
  let m2 := arcMask N x2 y2 d2
  decide (m + kOff < L ∧
    4 + arcLen N x0 y0 d0 + arcLen N x1 y1 d1 + arcLen N x2 y2 d2 = 2 * (m + kOff) ∧
    (m0 &&& m1) = 0 ∧ ((m0 ||| m1) &&& m2) = 0)

def killedD1 (m L sm p q : ℕ) : Bool :=
  let inS : ℕ → Bool := fun x => sm.testBit (x % L)
  let t := (p + L - q) % L
  (t == 2 && check1Bridge m L p q 0) ||
  (t == L - 1 && check1Bridge m L p q 1) ||
  (inS (p + 1) && inS (q + 1) && decide ((p + 1) % L ≠ (q + 1) % L) &&
    check2Bridge m L (2 * p) (2 * q + 1) 1 (2 * ((p + 1) % L) + 1) (2 * ((q + 1) % L) + 1) 2 2) ||
  (inS (p + L - 1) && inS (q + L - 2) && decide ((p + L - 1) % L ≠ (q + L - 2) % L) &&
    check2Bridge m L (2 * p) (2 * q + 1) 1 (2 * ((p + L - 1) % L) + 1) (2 * ((q + L - 2) % L) + 1) 2 1) ||
  (inS p && inS (q + 2) && decide (p % L ≠ (q + 2) % L) &&
    check2Bridge m L (2 * p) (2 * q + 1) 1 (2 * (p % L) + 1) (2 * ((q + 2) % L) + 1) 2 2) ||
  (inS (p + L - 2) && inS (q + L - 1) && decide ((p + L - 2) % L ≠ (q + L - 1) % L) &&
    check2Bridge m L (2 * p) (2 * q + 1) 1 (2 * ((p + L - 2) % L) + 1) (2 * ((q + L - 1) % L) + 1) 2 1)

def sum1cvD1 (L sm : ℕ) : ℕ :=
  let inS : ℕ → Bool := fun x => sm.testBit (x % L)
  ((List.range (L - 4)).map fun idx =>
    let t := idx + 3
    alphaCycRuns L (fun p =>
      let q := (p + L - t) % L
      !( (inS (p + 1) && inS (q + 1)) ||
         (inS (p + L - 1) && inS (q + L - 2)) ||
         (inS p && inS (q + 2)) ||
         (inS (p + L - 2) && inS (q + L - 1)) ))).sum

def ckKillOk (m L sm c kwit : ℕ) : Bool :=
  let p := c / L
  let q := c % L
  if kwit % 2 == 0 then check1Bridge m L p q (kwit / 2)
  else
    let q0 := kwit / 2
    let s1 := q0 % L
    let q1 := q0 / L
    let s2 := q1 % L
    let wit := q1 / L
    sm.testBit s1 && sm.testBit s2 && decide (s1 ≠ s2) &&
      check2Bridge m L (2 * p) (2 * q + 1) 1 (2 * s1 + 1) (2 * s2 + 1) 2 wit

def ckPairOk (m L sm c1 c2 pwit : ℕ) : Bool :=
  let p1 := c1 / L
  let q1 := c1 % L
  let p2 := c2 / L
  let q2 := c2 % L
  if pwit % 2 == 0 then
    check2Bridge m L (2 * p1) (2 * q1 + 1) 1 (2 * p2) (2 * q2 + 1) 1 (pwit / 2)
  else
    let q0 := pwit / 2
    let s1 := q0 % L
    let q1_ := q0 / L
    let s2 := q1_ % L
    let wit := q1_ / L
    sm.testBit s1 && sm.testBit s2 && decide (s1 ≠ s2) &&
      check3Bridge m L (2 * p1) (2 * q1 + 1) (2 * p2) (2 * q2 + 1) (2 * s1 + 1) (2 * s2 + 1) wit

def ckPairsList (m L sm : ℕ) (vs : List ℕ) : List ℕ → Bool :=
  List.rec
    (fun pwits => pwits.isEmpty)
    (fun c cs ih pwits =>
      let k := cs.length
      if pwits.length < k then false
      else
        let row := (cs.zip (pwits.take k)).all fun p => ckPairOk m L sm c p.1 p.2
        row && ih (pwits.drop k))
    vs

def ckOrbitOk (m d sm B : ℕ) (kills : List (ℕ × ℕ)) (cliques : List (List ℕ × List ℕ)) : Bool :=
  let L := m + d
  if d == 1 && 2 * L + sum1cvD1 L sm ≤ B then true
  else
    let kOk := kills.all fun e => decide (e.1 < L * L) && ckKillOk m L sm e.1 e.2
    if !kOk then false
    else
      let killMask := kills.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
      let stSurv := (List.range L).foldl (fun (st : ℕ × ℕ) p =>
        (List.range L).foldl (fun (st2 : ℕ × ℕ) q =>
          if q == p || q == (p + L - 1) % L then st2
          else
            let c := p * L + q
            if (d == 1 && killedD1 m L sm p q) || killMask.testBit c then st2
            else (st2.1 ||| (1 <<< c), st2.2 + 1)) st) (0, 0)
      let survMask := stSurv.1
      let nU := stSurv.2
      let res := cliques.foldl (fun (st : Bool × ℕ × ℕ) cl =>
        if !st.1 then st
        else
          let vs := cl.1
          let pwits := cl.2
          if vs.length < 2 then (false, st.2.1, st.2.2)
          else
            let vSt := vs.foldl (fun (vst : Bool × ℕ) c =>
              if !vst.1 then vst
              else if survMask.testBit c && !(vst.2.testBit c) then (true, vst.2 ||| (1 <<< c))
              else (false, vst.2)) (true, st.2.1)
            if !vSt.1 || !ckPairsList m L sm vs pwits then (false, vSt.2, st.2.2)
            else (true, vSt.2, st.2.2 + (vs.length - 1))) (true, 0, 0)
      res.1 && decide (2 * L + nU - res.2.2 ≤ B)

def rotMask (L sm s : ℕ) : ℕ :=
  (List.range L).foldl (fun acc i =>
    if sm.testBit i then acc ||| (1 <<< ((i + s) % L)) else acc) 0

def revMask (L sm : ℕ) : ℕ :=
  (List.range L).foldl (fun acc i =>
    if sm.testBit i then acc ||| (1 <<< (L - 1 - i)) else acc) 0

def isCanonMask (L sm : ℕ) : Bool :=
  let rm := revMask L sm
  (List.range L).all fun s => decide (sm ≤ rotMask L sm s ∧ sm ≤ rotMask L rm s)

def dfreeForbMask (L d pos : ℕ) : ℕ :=
  (List.range d).foldl (fun acc j =>
    let t := j + 2
    acc ||| (1 <<< ((pos + t) % L)) ||| (1 <<< ((pos + L - t) % L))) 0

def genDfreeAux (L d W0 fuel : ℕ) : ℕ → ℕ → ℕ → List ℕ :=
  Nat.rec
    (fun _ _ _ => [])
    (fun _ ih pos sz mask =>
      if sz == W0 then if isCanonMask L mask then [mask] else []
      else if pos ≥ L || sz + (L - pos) < W0 then []
      else
        let b0 := ih (pos + 1) sz mask
        if (mask &&& dfreeForbMask L d pos) == 0 then
          b0 ++ ih (pos + 1) (sz + 1) (mask ||| (1 <<< pos))
        else b0)
    fuel

def genCanonOrbits (L d W0 : ℕ) : List ℕ :=
  if W0 == 0 then [0] else genDfreeAux L d W0 (L + 1) 1 1 1

def ckAllOrbitsOk (m d W0 B : ℕ)
    (certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ))) : Bool :=
  let L := m + d
  (genCanonOrbits L d W0).all fun sm =>
    if d == 1 && 2 * L + sum1cvD1 L sm ≤ B then true
    else
      (certs.find? (fun e => e.1 == sm)).elim false fun e => ckOrbitOk m d sm B e.2.1 e.2.2


open SimpleGraph
open scoped Classical
def TwoChordCliqueCoverEngine : Prop :=
  CrossAndChordEngines →
  ∀ (m d W0 B : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d) (_hd2 : d ≤ 2) (_hW0 : 1 ≤ W0),
    ∀ (certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ))),
      ckAllOrbitsOk m d W0 B certs = true →
      let L := m + d
      ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
        (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
        let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
        S.card = W0 →
        (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ B


open Finset

/-! ### Part 1: Vertices, Arcs, and Cycle Embedding -/

def cycVert (L : ℕ) (hL : 0 < L) (u : ℕ) : Fin (L + 1) ⊕ Fin L :=
  let v := u % (2 * L)
  if v % 2 = 0 then
    Sum.inl ⟨v / 2, by have := Nat.mod_lt u (by omega : 0 < 2 * L); omega⟩
  else
    Sum.inr ⟨v / 2, by have := Nat.mod_lt u (by omega : 0 < 2 * L); omega⟩

lemma cycVert_congr {L : ℕ} (hL : 0 < L) {a b : ℕ} (hab : a % (2 * L) = b % (2 * L)) :
    cycVert L hL a = cycVert L hL b := by
  unfold cycVert; dsimp only
  by_cases ha : (a % (2 * L)) % 2 = 0
  · have hb : (b % (2 * L)) % 2 = 0 := by rw [← hab]; exact ha
    simp only [ha, hb, ↓reduceIte]; exact congrArg Sum.inl (Fin.ext (by dsimp; rw [hab]))
  · have hb : ¬((b % (2 * L)) % 2 = 0) := by rw [← hab]; exact ha
    simp only [ha, hb, ↓reduceIte]; exact congrArg Sum.inr (Fin.ext (by dsimp; rw [hab]))

lemma cycVert_inj {L : ℕ} (hL : 0 < L) {u v : ℕ} (hu : u < 2 * L) (hv : v < 2 * L)
    (heq : cycVert L hL u = cycVert L hL v) : u = v := by
  unfold cycVert at heq; dsimp only at heq
  have hu' : u % (2 * L) = u := Nat.mod_eq_of_lt hu
  have hv' : v % (2 * L) = v := Nat.mod_eq_of_lt hv
  by_cases h1 : (u % (2 * L)) % 2 = 0 <;> by_cases h2 : (v % (2 * L)) % 2 = 0
  · simp only [h1, h2, ↓reduceIte] at heq
    have := congrArg Fin.val (Sum.inl.inj heq); dsimp at this; rw [hu'] at this h1; rw [hv'] at this h2; omega
  · simp only [h1, h2, ↓reduceIte] at heq; cases heq
  · simp only [h1, h2, ↓reduceIte] at heq; cases heq
  · simp only [h1, h2, ↓reduceIte] at heq
    have := congrArg Fin.val (Sum.inr.inj heq); dsimp at this; rw [hu'] at this h1; rw [hv'] at this h2; omega

lemma cycVert_ne_v {L : ℕ} (hL : 0 < L) (u : ℕ) :
    cycVert L hL u ≠ Sum.inl ⟨L, by omega⟩ := by
  unfold cycVert; dsimp only
  by_cases h : (u % (2 * L)) % 2 = 0
  · simp only [h, ↓reduceIte]
    intro heq
    have hv := congrArg Fin.val (Sum.inl.inj heq); dsimp at hv
    have hlt := Nat.mod_lt u (by omega : 0 < 2 * L); omega
  · simp only [h, ↓reduceIte]; intro heq; cases heq

lemma cycVert_2p {L p : ℕ} (hL : 0 < L) (hp : p < L) :
    cycVert L hL (2 * p) = Sum.inl ⟨p, by omega⟩ := by
  unfold cycVert; dsimp only
  have hlt : (2 * p) % (2 * L) = 2 * p := Nat.mod_eq_of_lt (by omega)
  simp only [show ((2 * p) % (2 * L)) % 2 = 0 by omega, ↓reduceIte]
  exact congrArg Sum.inl (Fin.ext (by dsimp; omega))

lemma cycVert_2q1 {L q : ℕ} (hL : 0 < L) (hq : q < L) :
    cycVert L hL (2 * q + 1) = Sum.inr ⟨q, hq⟩ := by
  unfold cycVert; dsimp only
  have hlt : (2 * q + 1) % (2 * L) = 2 * q + 1 := Nat.mod_eq_of_lt (by omega)
  simp only [show ¬(((2 * q + 1) % (2 * L)) % 2 = 0) by omega, ↓reduceIte]
  exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

lemma cycVert_step_adj {L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin (L + 1) ⊕ Fin L))
    (hxy : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin L, G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) hL; omega⟩))
    (u : ℕ) :
    G.Adj (cycVert L hL u) (cycVert L hL ((u + 1) % (2 * L))) := by
  set r := u % (2 * L)
  have hr : r < 2 * L := Nat.mod_lt u (by omega)
  have h1 : cycVert L hL u = cycVert L hL r := cycVert_congr hL (Nat.mod_mod u (2 * L)).symm
  have h2 : cycVert L hL ((u + 1) % (2 * L)) = cycVert L hL ((r + 1) % (2 * L)) :=
    cycVert_congr hL (by rw [Nat.mod_mod, Nat.mod_mod]; exact (Nat.mod_add_mod u (2 * L) 1).symm)
  rw [h1, h2]
  by_cases hev : r % 2 = 0
  · set k := r / 2
    have hp : r = 2 * k := by omega
    have hq : (r + 1) % (2 * L) = 2 * k + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hq, hp, cycVert_2p hL (by omega), cycVert_2q1 hL (by omega)]
    exact hxy ⟨k, by omega⟩
  · set k := r / 2
    have hq : r = 2 * k + 1 := by omega
    have hp : (r + 1) % (2 * L) = 2 * ((k + 1) % L) := by
      by_cases hlast : r = 2 * L - 1
      · rw [show r + 1 = 2 * L by omega, Nat.mod_self, show k + 1 = L by omega, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hp, hq, cycVert_2q1 hL (by omega), cycVert_2p hL (Nat.mod_lt _ hL)]
    exact hyx ⟨k, by omega⟩

lemma cycVert_step_ccw {L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin (L + 1) ⊕ Fin L))
    (hxy : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin L, G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) hL; omega⟩))
    (u : ℕ) (hu : u < 2 * L) :
    G.Adj (cycVert L hL u) (cycVert L hL ((u + 2 * L - 1) % (2 * L))) := by
  have h1 := cycVert_step_adj hL G hxy hyx ((u + 2 * L - 1) % (2 * L))
  have heq : ((u + 2 * L - 1) % (2 * L) + 1) % (2 * L) = u := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show u + 2 * L - 1 + 1 = u + 2 * L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  rw [heq] at h1
  exact h1.symm

lemma arcLen_lt {N x y : ℕ} (hN : 0 < N) (ccw : Bool) : arcLen N x y ccw < N := by
  unfold arcLen; cases ccw <;> exact Nat.mod_lt _ hN

lemma arcVerts_length (N x y : ℕ) (ccw : Bool) :
    (arcVerts N x y ccw).length = arcLen N x y ccw + 1 := by
  simp [arcVerts]

lemma arcVerts_lt {N x y : ℕ} (hN : 0 < N) (ccw : Bool) {v : ℕ}
    (hv : v ∈ arcVerts N x y ccw) : v < N := by
  simp only [arcVerts, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨j, _, rfl⟩
  cases ccw <;> exact Nat.mod_lt _ hN

lemma arcVerts_getElem {N x y : ℕ} (ccw : Bool) {i : ℕ}
    (hi : i < (arcVerts N x y ccw).length) :
    (arcVerts N x y ccw)[i] =
      if ccw then (x + N - i % N) % N else (x + i) % N := by
  simp [arcVerts]

lemma arcVerts_first {N x y : ℕ} (hN : 0 < N) (hx : x < N) (ccw : Bool) :
    (arcVerts N x y ccw)[0]'(by rw [arcVerts_length]; omega) = x := by
  rw [arcVerts_getElem]; cases ccw <;> simp [Nat.mod_eq_of_lt hx]

lemma arcVerts_last {N x y : ℕ} (hN : 0 < N) (hx : x < N) (hy : y < N) (ccw : Bool) :
    (arcVerts N x y ccw)[arcLen N x y ccw]'(by rw [arcVerts_length]; omega) = y := by
  rw [arcVerts_getElem]
  have hlt : arcLen N x y ccw < N := arcLen_lt hN ccw
  cases ccw
  · simp only [Bool.false_eq_true, ↓reduceIte, arcLen]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show x + (y + N - x) = y + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  · simp only [↓reduceIte, Nat.mod_eq_of_lt hlt, arcLen]
    by_cases hyx : y ≤ x
    · have h1 : (x + N - y) % N = x - y := by
        rw [show x + N - y = (x - y) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.mod_eq_of_lt (by omega : x - y < N), show x + N - (x - y) = y + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · have h1 : (x + N - y) % N = x + N - y := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_eq_of_lt (by omega : x + N - y < N), show x + N - (x + N - y) = y by omega, Nat.mod_eq_of_lt hy]

lemma arcVerts_nodup {N x y : ℕ} (hN : 0 < N) (ccw : Bool) :
    (arcVerts N x y ccw).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi : i.val < arcLen N x y ccw + 1 := by simpa [arcVerts_length] using i.isLt
  have hj : j.val < arcLen N x y ccw + 1 := by simpa [arcVerts_length] using j.isLt
  have hlen : arcLen N x y ccw < N := arcLen_lt hN ccw
  dsimp only at hij; rw [arcVerts_getElem, arcVerts_getElem] at hij
  cases ccw
  · simp only [Bool.false_eq_true, ↓reduceIte] at hij
    have hsub : ∀ a b : ℕ, a < N → b < N → (x + a) % N = (x + b) % N → a = b := by
      intro a b ha hb h
      have h2 : ((x + a) + (N - x % N)) % N = ((x + b) + (N - x % N)) % N := by
        rw [Nat.add_mod, h, ← Nat.add_mod]
      have hs : ∀ z : ℕ, z < N → (x + z + (N - x % N)) % N = z := by
        intro z hz
        have hdm := (Nat.div_add_mod x N).symm
        have hr := Nat.mod_lt x hN
        rw [show x + z + (N - x % N) = z + N * (x / N + 1) by rw [Nat.mul_add, mul_one]; omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
      rw [hs a ha, hs b hb] at h2; exact h2
    exact Fin.ext (hsub i.val j.val (by omega) (by omega) hij)
  · simp only [↓reduceIte] at hij
    rw [Nat.mod_eq_of_lt (by omega : i.val < N), Nat.mod_eq_of_lt (by omega : j.val < N)] at hij
    have hsub : ∀ a b : ℕ, a < N → b < N → (x + N - a) % N = (x + N - b) % N → a = b := by
      intro a b ha hb h
      have h2 : ((x + N - a) + (N - x % N)) % N = ((x + N - b) + (N - x % N)) % N := by
        rw [Nat.add_mod, h, ← Nat.add_mod]
      have hs : ∀ z : ℕ, z < N → (x + N - z + (N - x % N)) % N = (N - z) % N := by
        intro z hz
        have hdm := (Nat.div_add_mod x N).symm
        have hr := Nat.mod_lt x hN
        rw [show x + N - z + (N - x % N) = (N - z) + N * (x / N + 1) by rw [Nat.mul_add, mul_one]; omega,
            Nat.add_mul_mod_self_left]
      rw [hs a ha, hs b hb] at h2
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · omega
      · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
    exact Fin.ext (hsub i.val j.val (by omega) (by omega) hij)

lemma arcVerts_step_adj {L : ℕ} (hL : 0 < L)
    (G : SimpleGraph (Fin (L + 1) ⊕ Fin L))
    (hxy : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin L, G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) hL; omega⟩))
    (x y : ℕ) (ccw : Bool) (i : ℕ) (hi : i + 1 < (arcVerts (2 * L) x y ccw).length) :
    G.Adj (cycVert L hL ((arcVerts (2 * L) x y ccw)[i]'(by omega)))
          (cycVert L hL ((arcVerts (2 * L) x y ccw)[i + 1]'hi)) := by
  have hlen : arcLen (2 * L) x y ccw < 2 * L := arcLen_lt (by omega) ccw
  have hlt : i + 1 ≤ arcLen (2 * L) x y ccw := by rw [arcVerts_length] at hi; omega
  rw [arcVerts_getElem, arcVerts_getElem]
  cases ccw
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := cycVert_step_adj hL G hxy hyx ((x + i) % (2 * L))
    have heq : ((x + i) % (2 * L) + 1) % (2 * L) = (x + (i + 1)) % (2 * L) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show x + i + 1 = x + (i + 1) by omega]
    rw [heq] at h1; exact h1
  · simp only [↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega : i < 2 * L), Nat.mod_eq_of_lt (by omega : i + 1 < 2 * L)]
    have h1 := cycVert_step_ccw hL G hxy hyx ((x + 2 * L - i) % (2 * L)) (Nat.mod_lt _ (by omega))
    have heq : ((x + 2 * L - i) % (2 * L) + 2 * L - 1) % (2 * L) = (x + 2 * L - (i + 1)) % (2 * L) := by
      set r := (x + 2 * L - i) % (2 * L)
      have hr : r < 2 * L := Nat.mod_lt _ (by omega)
      have hdm : x + 2 * L - i = 2 * L * ((x + 2 * L - i) / (2 * L)) + r := (Nat.div_add_mod _ _).symm
      by_cases hr0 : r = 0
      · rw [hr0, show 0 + 2 * L - 1 = 2 * L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have hq : 1 ≤ (x + 2 * L - i) / (2 * L) := by cases hdiv : (x + 2 * L - i) / (2 * L) with | zero => rw [hdiv, hr0, mul_zero, add_zero] at hdm; omega | succ _ => omega
        have heq2 : x + 2 * L - (i + 1) = (2 * L - 1) + 2 * L * ((x + 2 * L - i) / (2 * L) - 1) := by
          have : 2 * L * ((x + 2 * L - i) / (2 * L) - 1) + 2 * L = 2 * L * ((x + 2 * L - i) / (2 * L)) := by
            rw [show 2 * L * ((x + 2 * L - i) / (2 * L) - 1) + 2 * L = 2 * L * (((x + 2 * L - i) / (2 * L) - 1) + 1) by ring, Nat.sub_add_cancel hq]
          omega
        rw [heq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · rw [show r + 2 * L - 1 = (r - 1) + 2 * L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have heq2 : x + 2 * L - (i + 1) = (r - 1) + 2 * L * ((x + 2 * L - i) / (2 * L)) := by omega
        rw [heq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [heq] at h1; exact h1

lemma foldl_or_testBit_iff (l : List ℕ) (acc v : ℕ) :
    (l.foldl (fun a x => a ||| (1 <<< x)) acc).testBit v = (acc.testBit v || decide (v ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le, List.mem_cons]
    by_cases hvx : v = x
    · subst hvx; simp
    · have hne : (1 : ℕ).testBit (v - x) = false ∨ ¬ (x ≤ v) := by
        by_cases hle : x ≤ v
        · left; have hpos : 0 < v - x := by omega
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : v - x ≠ 0) with ⟨k, hk⟩
          rw [hk]; simp [Nat.testBit_succ]
        · right; exact hle
      rcases hne with h1 | h2
      · simp [h1, hvx]
      · simp [h2, hvx]

lemma arcMask_testBit {N x y : ℕ} {ccw : Bool} {v : ℕ} (hv : v ∈ arcVerts N x y ccw) :
    (arcMask N x y ccw).testBit v = true := by
  unfold arcMask; rw [foldl_or_testBit_iff]; simp [hv]

lemma disjoint_of_and_zero {l1 l2 : List ℕ} {m1 m2 : ℕ}
    (h1 : ∀ v ∈ l1, m1.testBit v = true)
    (h2 : ∀ v ∈ l2, m2.testBit v = true)
    (hand : (m1 &&& m2) = 0) :
    List.Disjoint l1 l2 := by
  intro v hv1 hv2
  have hb := congrArg (fun n => n.testBit v) hand
  simp [Nat.testBit_and, h1 v hv1, h2 v hv2] at hb

lemma cycle_of_list {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (n : ℕ) (hn : 3 ≤ n) (vs : List α)
    (hlen : vs.length = n) (hnodup : vs.Nodup)
    (hadj : ∀ i : Fin n, G.Adj (vs[i.val]'(by omega)) (vs[(i.val + 1) % n]'(by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n); omega))) :
    cycleGraph n ⊑ G := by
  let emb : Fin n → α := fun i => vs[i.val]'(by omega)
  have hinj : Function.Injective emb := by
    intro a b hab
    have hnd := (List.nodup_iff_injective_getElem.mp hnodup)
    have hfin := @hnd ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
    exact Fin.ext (congrArg (Fin.val : Fin vs.length → ℕ) hfin)
  refine ⟨⟨⟨emb, ?_⟩, hinj⟩⟩
  intro a b hab
  have hcyc : b = ⟨(a.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∨
              a = ⟨(b.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    cases n with
    | zero => omega
    | succ n1 =>
      cases n1 with
      | zero => omega
      | succ n2 =>
        cases n2 with
        | zero => omega
        | succ n3 =>
          rw [SimpleGraph.cycleGraph_adj] at hab
          have hsub : ∀ x y : Fin (n3 + 3), (x - y : Fin (n3 + 3)) = 1 →
              x = ⟨(y.val + 1) % (n3 + 3), Nat.mod_lt _ (by omega)⟩ := by
            intro x y h
            have h1 : x = y + 1 := by rw [← h, add_sub_cancel]
            rw [h1]; ext; simp [Fin.val_add]
          rcases hab with h | h
          · right; exact hsub a b h
          · left; exact hsub b a h
  rcases hcyc with rfl | rfl
  · exact hadj a
  · exact (hadj b).symm

/-! ### Part 2: Soundness of `check1Bridge`, `check2Bridge`, `check3Bridge` -/

lemma check1Bridge_false {m d p q wit : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hp : p < m + d) (hq : q < m + d)
    (hchk : check1Bridge m (m + d) p q wit = true)
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (hxy : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (hchord : G.Adj (Sum.inl ⟨p, by omega⟩) (Sum.inr ⟨q, hq⟩)) :
    False := by
  let L := m + d
  have hL : 0 < L := by omega
  change check1Bridge m L p q wit = true at hchk
  unfold check1Bridge at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hk_lt, hlen_eq⟩
  set k := m + (wit >>> 1)
  set ccw := (wit &&& 1) == 1
  set av := arcVerts (2 * L) (2 * p) (2 * q + 1) ccw
  have hav_len : av.length = 2 * k := by rw [arcVerts_length]; omega
  apply hno k (by omega) hk_lt
  refine cycle_of_list G (2 * k) (by omega) (av.map (cycVert L hL)) ?_ ?_ ?_
  · simp [hav_len]
  · refine (arcVerts_nodup (by omega) ccw).map_on ?_
    intro u hu v hv huv
    exact cycVert_inj hL (arcVerts_lt (by omega) ccw hu) (arcVerts_lt (by omega) ccw hv) huv
  · intro i
    simp only [List.getElem_map]
    by_cases hlast : i.val = 2 * k - 1
    · have h0 : (i.val + 1) % (2 * k) = 0 := by rw [show i.val + 1 = 2 * k by omega]; exact Nat.mod_self _
      have hi_eq : i.val = arcLen (2 * L) (2 * p) (2 * q + 1) ccw := by omega
      simp only [h0]
      simp only [hi_eq]
      rw [arcVerts_last (by omega) (by omega) (by omega) ccw,
          arcVerts_first (by omega) (by omega) ccw, cycVert_2q1 hL hq, cycVert_2p hL hp]
      exact hchord.symm
    · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hnext]
      exact arcVerts_step_adj hL G hxy hyx (2 * p) (2 * q + 1) ccw i.val (by rw [arcVerts_length]; omega)

lemma check2Bridge_chord_chord_false {m d p1 q1 p2 q2 wit : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hp1 : p1 < m + d) (hq1 : q1 < m + d) (hp2 : p2 < m + d) (hq2 : q2 < m + d)
    (hchk : check2Bridge m (m + d) (2 * p1) (2 * q1 + 1) 1 (2 * p2) (2 * q2 + 1) 1 wit = true)
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (hxy : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (hc1 : G.Adj (Sum.inl ⟨p1, by omega⟩) (Sum.inr ⟨q1, hq1⟩))
    (hc2 : G.Adj (Sum.inl ⟨p2, by omega⟩) (Sum.inr ⟨q2, hq2⟩)) :
    False := by
  let L := m + d
  have hL : 0 < L := by omega
  change check2Bridge m L (2 * p1) (2 * q1 + 1) 1 (2 * p2) (2 * q2 + 1) 1 wit = true at hchk
  unfold check2Bridge at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hk_lt, hlen_eq, hand⟩
  set k := m + (wit >>> 3)
  set i1 := (wit >>> 2) &&& 1
  set d0 := ((wit >>> 1) &&& 1) == 1
  set d1 := (wit &&& 1) == 1
  set u1 := if i1 == 0 then 2 * p2 else 2 * q2 + 1
  set v1 := if i1 == 0 then 2 * q2 + 1 else 2 * p2
  set a0 := arcVerts (2 * L) (2 * q1 + 1) u1 d0
  set a1 := arcVerts (2 * L) v1 (2 * p1) d1
  have hu1_lt : u1 < 2 * L := by dsimp [u1]; split_ifs <;> omega
  have hv1_lt : v1 < 2 * L := by dsimp [v1]; split_ifs <;> omega
  have hdisj : List.Disjoint a0 a1 :=
    disjoint_of_and_zero (fun _ h => arcMask_testBit h) (fun _ h => arcMask_testBit h) hand
  have hvs_len : (a0 ++ a1).length = 2 * k := by simp [a0, a1, arcVerts_length]; omega
  have hvs_nd : (a0 ++ a1).Nodup :=
    List.nodup_append.mpr ⟨arcVerts_nodup (by omega) d0, arcVerts_nodup (by omega) d1, fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩
  have hbridge2 : G.Adj (cycVert L hL u1) (cycVert L hL v1) := by
    dsimp [u1, v1]; split_ifs
    · rw [cycVert_2p hL hp2, cycVert_2q1 hL hq2]; exact hc2
    · rw [cycVert_2q1 hL hq2, cycVert_2p hL hp2]; exact hc2.symm
  have hbridge1 : G.Adj (cycVert L hL (2 * p1)) (cycVert L hL (2 * q1 + 1)) := by
    rw [cycVert_2p hL hp1, cycVert_2q1 hL hq1]; exact hc1
  apply hno k (by omega) hk_lt
  refine cycle_of_list G (2 * k) (by omega) ((a0 ++ a1).map (cycVert L hL)) ?_ ?_ ?_
  · rw [List.length_map, hvs_len]
  · refine hvs_nd.map_on ?_
    intro x hx y hy hxy_eq
    have hxlt : x < 2 * L := by
      rcases List.mem_append.mp hx with h | h
      · exact arcVerts_lt (by omega) d0 h
      · exact arcVerts_lt (by omega) d1 h
    have hylt : y < 2 * L := by
      rcases List.mem_append.mp hy with h | h
      · exact arcVerts_lt (by omega) d0 h
      · exact arcVerts_lt (by omega) d1 h
    exact cycVert_inj hL hxlt hylt hxy_eq
  · intro i
    simp only [List.getElem_map]
    have ha0_pos : 0 < a0.length := by simp [a0, arcVerts_length]
    have ha1_pos : 0 < a1.length := by simp [a1, arcVerts_length]
    have hvs_sum : a0.length + a1.length = 2 * k := by simpa [List.length_append] using hvs_len
    by_cases h1 : i.val + 1 < a0.length
    · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hnext, List.getElem_append_left (by omega : i.val < a0.length), List.getElem_append_left h1]
      exact arcVerts_step_adj hL G hxy hyx (2 * q1 + 1) u1 d0 i.val h1
    · by_cases h2 : i.val + 1 = a0.length
      · have hnext : (i.val + 1) % (2 * k) = a0.length := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hnext, List.getElem_append_left (by omega : i.val < a0.length),
                   List.getElem_append_right (le_refl a0.length), Nat.sub_self]
        have hi_eq : i.val = arcLen (2 * L) (2 * q1 + 1) u1 d0 := by
          have : a0.length = arcLen (2 * L) (2 * q1 + 1) u1 d0 + 1 := arcVerts_length ..; omega
        simp only [hi_eq]
        rw [arcVerts_last (by omega) (by omega) hu1_lt d0, arcVerts_first (by omega) hv1_lt d1]
        exact hbridge2
      · by_cases h3 : i.val + 1 < 2 * k
        · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt h3
          simp only [hnext, List.getElem_append_right (by omega : a0.length ≤ i.val),
                     List.getElem_append_right (by omega : a0.length ≤ i.val + 1)]
          have hsub : i.val + 1 - a0.length = (i.val - a0.length) + 1 := by omega
          simp only [hsub]
          exact arcVerts_step_adj hL G hxy hyx v1 (2 * p1) d1 (i.val - a0.length) (by change _ < a1.length; omega)
        · have h0 : (i.val + 1) % (2 * k) = 0 := by rw [show i.val + 1 = 2 * k by omega]; exact Nat.mod_self _
          simp only [h0, List.getElem_append_right (by omega : a0.length ≤ i.val),
                     List.getElem_append_left ha0_pos]
          have hi_eq : i.val - a0.length = arcLen (2 * L) v1 (2 * p1) d1 := by
            have : a1.length = arcLen (2 * L) v1 (2 * p1) d1 + 1 := arcVerts_length ..; omega
          simp only [hi_eq]
          rw [arcVerts_last (by omega) hv1_lt (by omega) d1, arcVerts_first (by omega) (by omega) d0]
          exact hbridge1

private lemma getElem_cons_sub {α : Type*} (x : α) (l : List α) {k : ℕ} (hk : k < (x :: l).length) (hpos : 0 < k) :
    (x :: l)[k]'hk = l[k - 1]'(by simp at hk; omega) := by
  cases k with
  | zero => omega
  | succ n => rfl

lemma check2Bridge_chord_v_false {m d p q s1 s2 wit : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hp : p < m + d) (hq : q < m + d) (hs1 : s1 < m + d) (hs2 : s2 < m + d)
    (hchk : check2Bridge m (m + d) (2 * p) (2 * q + 1) 1 (2 * s1 + 1) (2 * s2 + 1) 2 wit = true)
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (hxy : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (hc : G.Adj (Sum.inl ⟨p, by omega⟩) (Sum.inr ⟨q, hq⟩))
    (hv1 : G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr ⟨s1, hs1⟩))
    (hv2 : G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr ⟨s2, hs2⟩)) :
    False := by
  let L := m + d
  have hL : 0 < L := by omega
  change check2Bridge m L (2 * p) (2 * q + 1) 1 (2 * s1 + 1) (2 * s2 + 1) 2 wit = true at hchk
  unfold check2Bridge at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hk_lt, hlen_eq, hand⟩
  set k := m + (wit >>> 3)
  set i1 := (wit >>> 2) &&& 1
  set d0 := ((wit >>> 1) &&& 1) == 1
  set d1 := (wit &&& 1) == 1
  set u1 := if i1 == 0 then 2 * s1 + 1 else 2 * s2 + 1
  set v1 := if i1 == 0 then 2 * s2 + 1 else 2 * s1 + 1
  set a0 := arcVerts (2 * L) (2 * q + 1) u1 d0
  set a1 := arcVerts (2 * L) v1 (2 * p) d1
  set vtx : Fin (L + 1) ⊕ Fin L := Sum.inl ⟨L, by omega⟩
  have hu1_lt : u1 < 2 * L := by dsimp [u1]; split_ifs <;> omega
  have hv1_lt : v1 < 2 * L := by dsimp [v1]; split_ifs <;> omega
  have hdisj : List.Disjoint a0 a1 :=
    disjoint_of_and_zero (fun _ h => arcMask_testBit h) (fun _ h => arcMask_testBit h) hand
  set vs : List (Fin (L + 1) ⊕ Fin L) := a0.map (cycVert L hL) ++ [vtx] ++ a1.map (cycVert L hL)
  have hvs_len : vs.length = 2 * k := by simp [vs, a0, a1, arcVerts_length]; omega
  have hmap_nd : ∀ (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < 2 * L), (l.map (cycVert L hL)).Nodup := by
    intro l hnd hlt
    exact hnd.map_on (fun x hx y hy h => cycVert_inj hL (hlt x hx) (hlt y hy) h)
  have hvs_nd : vs.Nodup := by
    simp only [vs, List.append_assoc, List.singleton_append, List.nodup_append, List.nodup_cons, List.not_mem_nil,
               not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨hmap_nd a0 (arcVerts_nodup (by omega) d0) (fun _ h => arcVerts_lt (by omega) d0 h),
            ⟨?_, hmap_nd a1 (arcVerts_nodup (by omega) d1) (fun _ h => arcVerts_lt (by omega) d1 h)⟩, ?_⟩
    · intro hmem; rcases List.mem_map.mp hmem with ⟨x, _, hx⟩; exact cycVert_ne_v hL x hx
    · intro x hx y hy heq; subst heq
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases List.mem_cons.mp hy with h1 | h2
      · exact cycVert_ne_v hL u h1
      · rcases List.mem_map.mp h2 with ⟨w, hw, heqw⟩
        have := cycVert_inj hL (arcVerts_lt (by omega) d0 hu) (arcVerts_lt (by omega) d1 hw) heqw.symm
        subst this; exact hdisj hu hw
  have hadj_u1v : G.Adj (cycVert L hL u1) vtx := by
    dsimp [u1, vtx]; split_ifs
    · rw [cycVert_2q1 hL hs1]; exact hv1.symm
    · rw [cycVert_2q1 hL hs2]; exact hv2.symm
  have hadj_vv1 : G.Adj vtx (cycVert L hL v1) := by
    dsimp [v1, vtx]; split_ifs
    · rw [cycVert_2q1 hL hs2]; exact hv2
    · rw [cycVert_2q1 hL hs1]; exact hv1
  have hbridge1 : G.Adj (cycVert L hL (2 * p)) (cycVert L hL (2 * q + 1)) := by
    rw [cycVert_2p hL hp, cycVert_2q1 hL hq]; exact hc
  apply hno k (by omega) hk_lt
  apply cycle_of_list G (2 * k) (by omega) vs hvs_len hvs_nd
  intro i
  have ha0_pos : 0 < a0.length := by simp [a0, arcVerts_length]
  have ha1_pos : 0 < a1.length := by simp [a1, arcVerts_length]
  have hvs_sum : a0.length + 1 + a1.length = 2 * k := by simp [vs, List.length_append] at hvs_len; omega
  have hget : ∀ (idx : ℕ) (hidx : idx < vs.length),
      vs[idx]'hidx =
        if hlt : idx < a0.length then cycVert L hL (a0[idx]'hlt)
        else if heq : idx = a0.length then vtx
        else cycVert L hL (a1[idx - a0.length - 1]'(by simp [vs] at hidx; omega)) := by
    intro idx hidx
    simp only [vs, List.append_assoc]
    split_ifs with hlt heq
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
    · subst heq; rw [List.getElem_append_right (by simp)]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.singleton_append]
      rw [getElem_cons_sub _ _ _ (by omega), List.getElem_map]
  rw [hget i.val (by omega), hget ((i.val + 1) % (2 * k)) (by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 2 * k); omega)]
  by_cases h1 : i.val + 1 < a0.length
  · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hnext, show i.val < a0.length by omega, h1, ↓reduceDIte]
    exact arcVerts_step_adj hL G hxy hyx (2 * q + 1) u1 d0 i.val h1
  · by_cases h2 : i.val + 1 = a0.length
    · have hnext : (i.val + 1) % (2 * k) = a0.length := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hnext, show i.val < a0.length by omega, lt_irrefl a0.length, ↓reduceDIte]
      have hi_eq : i.val = arcLen (2 * L) (2 * q + 1) u1 d0 := by
        have : a0.length = arcLen (2 * L) (2 * q + 1) u1 d0 + 1 := arcVerts_length ..; omega
      simp only [hi_eq]; rw [arcVerts_last (by omega) (by omega) hu1_lt d0]; exact hadj_u1v
    · by_cases h3 : i.val = a0.length
      · have hnext : (i.val + 1) % (2 * k) = a0.length + 1 := by rw [h3]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hnext]
        simp only [h3, lt_irrefl a0.length, show ¬ (a0.length + 1 < a0.length) by omega,
                   show ¬ (a0.length + 1 = a0.length) by omega, ↓reduceDIte]
        have h0 : a0.length + 1 - a0.length - 1 = 0 := by omega
        simp only [h0]; rw [arcVerts_first (by omega) hv1_lt d1]; exact hadj_vv1
      · by_cases h4 : i.val + 1 < 2 * k
        · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt h4
          simp only [hnext, show ¬ (i.val < a0.length) by omega, show ¬ (i.val = a0.length) by omega,
                     show ¬ (i.val + 1 < a0.length) by omega, show ¬ (i.val + 1 = a0.length) by omega, ↓reduceDIte]
          have hsub : i.val + 1 - a0.length - 1 = (i.val - a0.length - 1) + 1 := by omega
          simp only [hsub]
          exact arcVerts_step_adj hL G hxy hyx v1 (2 * p) d1 (i.val - a0.length - 1) (by change _ < a1.length; omega)
        · have h0 : (i.val + 1) % (2 * k) = 0 := by rw [show i.val + 1 = 2 * k by omega]; exact Nat.mod_self _
          simp only [h0, show ¬ (i.val < a0.length) by omega, show ¬ (i.val = a0.length) by omega,
                     ha0_pos, ↓reduceDIte]
          have hi_eq : i.val - a0.length - 1 = arcLen (2 * L) v1 (2 * p) d1 := by
            have : a1.length = arcLen (2 * L) v1 (2 * p) d1 + 1 := arcVerts_length ..; omega
          simp only [hi_eq]
          rw [arcVerts_last (by omega) hv1_lt (by omega) d1, arcVerts_first (by omega) (by omega) d0]
          exact hbridge1

lemma check3Bridge_false {m d p1 q1 p2 q2 s1 s2 wit : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hp1 : p1 < m + d) (hq1 : q1 < m + d) (hp2 : p2 < m + d) (hq2 : q2 < m + d)
    (hs1 : s1 < m + d) (hs2 : s2 < m + d)
    (hchk : check3Bridge m (m + d) (2 * p1) (2 * q1 + 1) (2 * p2) (2 * q2 + 1) (2 * s1 + 1) (2 * s2 + 1) wit = true)
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (hxy : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (hc1 : G.Adj (Sum.inl ⟨p1, by omega⟩) (Sum.inr ⟨q1, hq1⟩))
    (hc2 : G.Adj (Sum.inl ⟨p2, by omega⟩) (Sum.inr ⟨q2, hq2⟩))
    (hv1 : G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr ⟨s1, hs1⟩))
    (hv2 : G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr ⟨s2, hs2⟩)) :
    False := by
  let L := m + d
  have hL : 0 < L := by omega
  change check3Bridge m L (2 * p1) (2 * q1 + 1) (2 * p2) (2 * q2 + 1) (2 * s1 + 1) (2 * s2 + 1) wit = true at hchk
  unfold check3Bridge at hchk
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with ⟨hk_lt, hlen_eq, hand01, hand012⟩
  set k := m + (wit >>> 6)
  set i1 := (wit >>> 5) &&& 1
  set i2 := (wit >>> 4) &&& 1
  set ord := (wit >>> 3) &&& 1
  set d0 := ((wit >>> 2) &&& 1) == 1
  set d1 := ((wit >>> 1) &&& 1) == 1
  set d2 := (wit &&& 1) == 1
  set u1 := if i1 == 0 then 2 * p2 else 2 * q2 + 1
  set v1 := if i1 == 0 then 2 * q2 + 1 else 2 * p2
  set u2 := if i2 == 0 then 2 * s1 + 1 else 2 * s2 + 1
  set v2 := if i2 == 0 then 2 * s2 + 1 else 2 * s1 + 1
  set y0 := if ord == 0 then u1 else u2
  set x1 := if ord == 0 then v1 else v2
  set y1 := if ord == 0 then u2 else u1
  set x2 := if ord == 0 then v2 else v1
  set a0 := arcVerts (2 * L) (2 * q1 + 1) y0 d0
  set a1 := arcVerts (2 * L) x1 y1 d1
  set a2 := arcVerts (2 * L) x2 (2 * p1) d2
  set vtx : Fin (L + 1) ⊕ Fin L := Sum.inl ⟨L, by omega⟩
  have hu1_lt : u1 < 2 * L := by dsimp [u1]; split_ifs <;> omega
  have hv1_lt : v1 < 2 * L := by dsimp [v1]; split_ifs <;> omega
  have hu2_lt : u2 < 2 * L := by dsimp [u2]; split_ifs <;> omega
  have hv2_lt : v2 < 2 * L := by dsimp [v2]; split_ifs <;> omega
  have hy0_lt : y0 < 2 * L := by dsimp [y0]; split_ifs <;> omega
  have hx1_lt : x1 < 2 * L := by dsimp [x1]; split_ifs <;> omega
  have hy1_lt : y1 < 2 * L := by dsimp [y1]; split_ifs <;> omega
  have hx2_lt : x2 < 2 * L := by dsimp [x2]; split_ifs <;> omega
  have hd01 : List.Disjoint a0 a1 :=
    disjoint_of_and_zero (fun _ h => arcMask_testBit h) (fun _ h => arcMask_testBit h) hand01
  have hd02 : List.Disjoint a0 a2 :=
    disjoint_of_and_zero
      (m1 := arcMask (2 * L) (2 * q1 + 1) y0 d0 ||| arcMask (2 * L) x1 y1 d1)
      (m2 := arcMask (2 * L) x2 (2 * p1) d2)
      (fun _ h => by simp [Nat.testBit_or, arcMask_testBit h]) (fun _ h => arcMask_testBit h) hand012
  have hd12 : List.Disjoint a1 a2 :=
    disjoint_of_and_zero
      (m1 := arcMask (2 * L) (2 * q1 + 1) y0 d0 ||| arcMask (2 * L) x1 y1 d1)
      (m2 := arcMask (2 * L) x2 (2 * p1) d2)
      (fun _ h => by simp [Nat.testBit_or, arcMask_testBit h]) (fun _ h => arcMask_testBit h) hand012
  have hbridge1 : G.Adj (cycVert L hL (2 * p1)) (cycVert L hL (2 * q1 + 1)) := by
    rw [cycVert_2p hL hp1, cycVert_2q1 hL hq1]; exact hc1
  have hbridge2 : G.Adj (cycVert L hL u1) (cycVert L hL v1) := by
    dsimp [u1, v1]; split_ifs
    · rw [cycVert_2p hL hp2, cycVert_2q1 hL hq2]; exact hc2
    · rw [cycVert_2q1 hL hq2, cycVert_2p hL hp2]; exact hc2.symm
  have hadj_u2v : G.Adj (cycVert L hL u2) vtx := by
    dsimp [u2, vtx]; split_ifs
    · rw [cycVert_2q1 hL hs1]; exact hv1.symm
    · rw [cycVert_2q1 hL hs2]; exact hv2.symm
  have hadj_vv2 : G.Adj vtx (cycVert L hL v2) := by
    dsimp [v2, vtx]; split_ifs
    · rw [cycVert_2q1 hL hs2]; exact hv2
    · rw [cycVert_2q1 hL hs1]; exact hv1
  have hmap_nd : ∀ (l : List ℕ) (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < 2 * L), (l.map (cycVert L hL)).Nodup :=
    fun l hnd hlt => hnd.map_on (fun x hx y hy h => cycVert_inj hL (hlt x hx) (hlt y hy) h)
  have hdisj_map : ∀ {l1 l2 : List ℕ}, List.Disjoint l1 l2 →
      (∀ x ∈ l1, x < 2 * L) → (∀ y ∈ l2, y < 2 * L) →
      List.Disjoint (l1.map (cycVert L hL)) (l2.map (cycVert L hL)) := by
    intro l1 l2 hd h1 h2 z hz1 hz2
    rcases List.mem_map.mp hz1 with ⟨u, hu, rfl⟩
    rcases List.mem_map.mp hz2 with ⟨w, hw, heq⟩
    have := cycVert_inj hL (h1 u hu) (h2 w hw) heq.symm
    subst this; exact hd hu hw
  set m0 := a0.map (cycVert L hL)
  set m1 := a1.map (cycVert L hL)
  set m2 := a2.map (cycVert L hL)
  have hm0_nd : m0.Nodup := hmap_nd a0 (arcVerts_nodup (by omega) d0) (fun _ h => arcVerts_lt (by omega) d0 h)
  have hm1_nd : m1.Nodup := hmap_nd a1 (arcVerts_nodup (by omega) d1) (fun _ h => arcVerts_lt (by omega) d1 h)
  have hm2_nd : m2.Nodup := hmap_nd a2 (arcVerts_nodup (by omega) d2) (fun _ h => arcVerts_lt (by omega) d2 h)
  have hm01 : List.Disjoint m0 m1 := hdisj_map hd01 (fun _ h => arcVerts_lt (by omega) d0 h) (fun _ h => arcVerts_lt (by omega) d1 h)
  have hm02 : List.Disjoint m0 m2 := hdisj_map hd02 (fun _ h => arcVerts_lt (by omega) d0 h) (fun _ h => arcVerts_lt (by omega) d2 h)
  have hm12 : List.Disjoint m1 m2 := hdisj_map hd12 (fun _ h => arcVerts_lt (by omega) d1 h) (fun _ h => arcVerts_lt (by omega) d2 h)
  have hv_not : ∀ (l : List ℕ), vtx ∉ l.map (cycVert L hL) := by
    intro l hmem; rcases List.mem_map.mp hmem with ⟨x, _, hx⟩; exact cycVert_ne_v hL x hx
  have ha0_pos : 0 < a0.length := by simp [a0, arcVerts_length]
  have ha1_pos : 0 < a1.length := by simp [a1, arcVerts_length]
  have ha2_pos : 0 < a2.length := by simp [a2, arcVerts_length]
  apply hno k (by omega) hk_lt
  by_cases hord : ord == 0
  · set vs := m0 ++ m1 ++ [vtx] ++ m2
    have hvs_len : vs.length = 2 * k := by simp [vs, m0, m1, m2, a0, a1, a2, arcVerts_length]; omega
    have hvs_nd : vs.Nodup := by
      simp only [vs, List.append_assoc, List.singleton_append, List.nodup_append, List.nodup_cons, List.not_mem_nil,
                 not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨hm0_nd, ⟨hm1_nd, ⟨hv_not a2, hm2_nd⟩, ?_⟩, ?_⟩
      · intro x hx y hy heq; subst heq
        rcases List.mem_cons.mp hy with rfl | h2
        · exact hv_not a1 hx
        · exact hm12 hx h2
      · intro x hx y hy heq; subst heq
        rcases List.mem_append.mp hy with h1 | h2
        · exact hm01 hx h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hv_not a0 hx
          · exact hm02 hx h3
    apply cycle_of_list G (2 * k) (by omega) vs hvs_len hvs_nd
    intro i
    have hvs_sum : a0.length + a1.length + 1 + a2.length = 2 * k := by simp [vs, m0, m1, m2, List.length_append] at hvs_len; omega
    have hget : ∀ (idx : ℕ) (hidx : idx < vs.length),
        vs[idx]'hidx =
          if h0 : idx < a0.length then cycVert L hL (a0[idx]'h0)
          else if h1 : idx < a0.length + a1.length then cycVert L hL (a1[idx - a0.length]'(by omega))
          else if h2 : idx = a0.length + a1.length then vtx
          else cycVert L hL (a2[idx - a0.length - a1.length - 1]'(by simp [vs, m0, m1, m2] at hidx; omega)) := by
      intro idx hidx; simp only [vs, List.append_assoc]
      split_ifs with h0 h1 h2
      · rw [List.getElem_append_left (by simp [m0, h0])]; simp [m0]
      · rw [List.getElem_append_right (by simp [m0]; omega), List.getElem_append_left (by simp [m0, m1]; omega)]; simp [m0, m1]
      · rw [List.getElem_append_right (by simp [m0]; omega), List.getElem_append_right (by simp [m0, m1]; omega)]
        have : idx - m0.length - m1.length = 0 := by simp [m0, m1]; omega
        simp [this]
      · rw [List.getElem_append_right (by simp [m0]; omega), List.getElem_append_right (by simp [m0, m1]; omega)]
        simp only [List.singleton_append]
        rw [getElem_cons_sub _ _ _ (by simp [m0, m1]; omega)]; simp [m0, m1, m2]
    rw [hget i.val (by omega), hget ((i.val + 1) % (2 * k)) (by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 2 * k); omega)]
    have hy0_eq : y0 = u1 := by simp [y0, hord]
    have hx1_eq : x1 = v1 := by simp [x1, hord]
    have hy1_eq : y1 = u2 := by simp [y1, hord]
    have hx2_eq : x2 = v2 := by simp [x2, hord]
    by_cases c0 : i.val + 1 < a0.length
    · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hnext, show i.val < a0.length by omega, c0, ↓reduceDIte]
      exact arcVerts_step_adj hL G hxy hyx (2 * q1 + 1) y0 d0 i.val c0
    · by_cases c1 : i.val + 1 = a0.length
      · have hnext : (i.val + 1) % (2 * k) = a0.length := by rw [c1]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hnext, show i.val < a0.length by omega, lt_irrefl a0.length,
                   show a0.length < a0.length + a1.length by omega, Nat.sub_self, ↓reduceDIte]
        have hi_eq : i.val = arcLen (2 * L) (2 * q1 + 1) y0 d0 := by have : a0.length = arcLen (2 * L) (2 * q1 + 1) y0 d0 + 1 := arcVerts_length ..; omega
        simp only [hi_eq]; rw [arcVerts_last (by omega) (by omega) hy0_lt d0, arcVerts_first (by omega) hx1_lt d1, hy0_eq, hx1_eq]
        exact hbridge2
      · by_cases c2 : i.val + 1 < a0.length + a1.length
        · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hnext, show ¬ (i.val < a0.length) by omega, show i.val < a0.length + a1.length by omega,
                     show ¬ (i.val + 1 < a0.length) by omega, c2, ↓reduceDIte]
          have hsub : i.val + 1 - a0.length = (i.val - a0.length) + 1 := by omega
          simp only [hsub]; exact arcVerts_step_adj hL G hxy hyx x1 y1 d1 (i.val - a0.length) (by change _ < a1.length; omega)
        · by_cases c3 : i.val + 1 = a0.length + a1.length
          · have hnext : (i.val + 1) % (2 * k) = a0.length + a1.length := by rw [c3]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hnext, show ¬ (i.val < a0.length) by omega, show i.val < a0.length + a1.length by omega,
                       show ¬ (a0.length + a1.length < a0.length) by omega, lt_irrefl (a0.length + a1.length), ↓reduceDIte]
            have hi_eq : i.val - a0.length = arcLen (2 * L) x1 y1 d1 := by have : a1.length = arcLen (2 * L) x1 y1 d1 + 1 := arcVerts_length ..; omega
            simp only [hi_eq]; rw [arcVerts_last (by omega) hx1_lt hy1_lt d1, hy1_eq]; exact hadj_u2v
          · by_cases c4 : i.val = a0.length + a1.length
            · have hnext : (i.val + 1) % (2 * k) = a0.length + a1.length + 1 := by rw [c4]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hnext]
              simp only [c4, show ¬ (a0.length + a1.length < a0.length) by omega,
                         lt_irrefl (a0.length + a1.length), show ¬ (a0.length + a1.length + 1 < a0.length) by omega,
                         show ¬ (a0.length + a1.length + 1 < a0.length + a1.length) by omega,
                         show ¬ (a0.length + a1.length + 1 = a0.length + a1.length) by omega, ↓reduceDIte]
              have h0 : a0.length + a1.length + 1 - a0.length - a1.length - 1 = 0 := by omega
              simp only [h0]; rw [arcVerts_first (by omega) hx2_lt d2, hx2_eq]; exact hadj_vv2
            · by_cases c5 : i.val + 1 < 2 * k
              · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt c5
                simp only [hnext, show ¬ (i.val < a0.length) by omega, show ¬ (i.val < a0.length + a1.length) by omega,
                           show ¬ (i.val = a0.length + a1.length) by omega,
                           show ¬ (i.val + 1 < a0.length) by omega, show ¬ (i.val + 1 < a0.length + a1.length) by omega,
                           show ¬ (i.val + 1 = a0.length + a1.length) by omega, ↓reduceDIte]
                have hsub : i.val + 1 - a0.length - a1.length - 1 = (i.val - a0.length - a1.length - 1) + 1 := by omega
                simp only [hsub]; exact arcVerts_step_adj hL G hxy hyx x2 (2 * p1) d2 (i.val - a0.length - a1.length - 1) (by change _ < a2.length; omega)
              · have h0 : (i.val + 1) % (2 * k) = 0 := by rw [show i.val + 1 = 2 * k by omega]; exact Nat.mod_self _
                simp only [h0, show ¬ (i.val < a0.length) by omega, show ¬ (i.val < a0.length + a1.length) by omega,
                           show ¬ (i.val = a0.length + a1.length) by omega, ha0_pos, ↓reduceDIte]
                have hi_eq : i.val - a0.length - a1.length - 1 = arcLen (2 * L) x2 (2 * p1) d2 := by
                  have : a2.length = arcLen (2 * L) x2 (2 * p1) d2 + 1 := arcVerts_length ..; omega
                simp only [hi_eq]; rw [arcVerts_last (by omega) hx2_lt (by omega) d2, arcVerts_first (by omega) (by omega) d0]
                exact hbridge1
  · set vs := m0 ++ [vtx] ++ m1 ++ m2
    have hvs_len : vs.length = 2 * k := by simp [vs, m0, m1, m2, a0, a1, a2, arcVerts_length]; omega
    have hvs_nd : vs.Nodup := by
      simp only [vs, List.append_assoc, List.singleton_append, List.nodup_append, List.nodup_cons, List.not_mem_nil,
                 not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨hm0_nd, ⟨?_, ⟨hm1_nd, hm2_nd, fun a ha b hb hab => hm12 ha (hab ▸ hb)⟩⟩, ?_⟩
      · intro hmem; rcases List.mem_append.mp hmem with h1 | h2
        · exact hv_not a1 h1
        · exact hv_not a2 h2
      · intro x hx y hy heq; subst heq
        rcases List.mem_cons.mp hy with rfl | h12
        · exact hv_not a0 hx
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hm01 hx h1
          · exact hm02 hx h2
    apply cycle_of_list G (2 * k) (by omega) vs hvs_len hvs_nd
    intro i
    have hvs_sum : a0.length + 1 + a1.length + a2.length = 2 * k := by simp [vs, m0, m1, m2, List.length_append] at hvs_len; omega
    have hget : ∀ (idx : ℕ) (hidx : idx < vs.length),
        vs[idx]'hidx =
          if h0 : idx < a0.length then cycVert L hL (a0[idx]'h0)
          else if h1 : idx = a0.length then vtx
          else if h2 : idx < a0.length + 1 + a1.length then cycVert L hL (a1[idx - a0.length - 1]'(by omega))
          else cycVert L hL (a2[idx - a0.length - 1 - a1.length]'(by simp [vs, m0, m1, m2] at hidx; omega)) := by
      intro idx hidx; simp only [vs, List.append_assoc]
      split_ifs with h0 h1 h2
      · rw [List.getElem_append_left (by simp [m0, h0])]; simp [m0]
      · subst h1; rw [List.getElem_append_right (by simp [m0])]; simp [m0]
      · rw [List.getElem_append_right (by simp [m0]; omega)]
        simp only [List.singleton_append]
        rw [getElem_cons_sub _ _ _ (by simp [m0]; omega), List.getElem_append_left (by simp [m0, m1]; omega)]; simp [m0, m1]
      · rw [List.getElem_append_right (by simp [m0]; omega)]
        simp only [List.singleton_append]
        rw [getElem_cons_sub _ _ _ (by simp [m0]; omega), List.getElem_append_right (by simp [m0, m1]; omega)]; simp [m0, m1, m2]
    rw [hget i.val (by omega), hget ((i.val + 1) % (2 * k)) (by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 2 * k); omega)]
    have hy0_eq : y0 = u2 := by simp [y0, hord]
    have hx1_eq : x1 = v2 := by simp [x1, hord]
    have hy1_eq : y1 = u1 := by simp [y1, hord]
    have hx2_eq : x2 = v1 := by simp [x2, hord]
    by_cases c0 : i.val + 1 < a0.length
    · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hnext, show i.val < a0.length by omega, c0, ↓reduceDIte]
      exact arcVerts_step_adj hL G hxy hyx (2 * q1 + 1) y0 d0 i.val c0
    · by_cases c1 : i.val + 1 = a0.length
      · have hnext : (i.val + 1) % (2 * k) = a0.length := by rw [c1]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hnext, show i.val < a0.length by omega, lt_irrefl a0.length, ↓reduceDIte]
        have hi_eq : i.val = arcLen (2 * L) (2 * q1 + 1) y0 d0 := by have : a0.length = arcLen (2 * L) (2 * q1 + 1) y0 d0 + 1 := arcVerts_length ..; omega
        simp only [hi_eq]; rw [arcVerts_last (by omega) (by omega) hy0_lt d0, hy0_eq]; exact hadj_u2v
      · by_cases c2 : i.val = a0.length
        · have hnext : (i.val + 1) % (2 * k) = a0.length + 1 := by rw [c2]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hnext]
          simp only [c2, lt_irrefl a0.length, show ¬ (a0.length + 1 < a0.length) by omega,
                     show ¬ (a0.length + 1 = a0.length) by omega,
                     show a0.length + 1 < a0.length + 1 + a1.length by omega, ↓reduceDIte]
          have h0 : a0.length + 1 - a0.length - 1 = 0 := by omega
          simp only [h0]; rw [arcVerts_first (by omega) hx1_lt d1, hx1_eq]; exact hadj_vv2
        · by_cases c3 : i.val + 1 < a0.length + 1 + a1.length
          · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hnext, show ¬ (i.val < a0.length) by omega, show ¬ (i.val = a0.length) by omega,
                       show i.val < a0.length + 1 + a1.length by omega,
                       show ¬ (i.val + 1 < a0.length) by omega, show ¬ (i.val + 1 = a0.length) by omega, c3, ↓reduceDIte]
            have hsub : i.val + 1 - a0.length - 1 = (i.val - a0.length - 1) + 1 := by omega
            simp only [hsub]; exact arcVerts_step_adj hL G hxy hyx x1 y1 d1 (i.val - a0.length - 1) (by change _ < a1.length; omega)
          · by_cases c4 : i.val + 1 = a0.length + 1 + a1.length
            · have hnext : (i.val + 1) % (2 * k) = a0.length + 1 + a1.length := by rw [c4]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hnext, show ¬ (i.val < a0.length) by omega, show ¬ (i.val = a0.length) by omega,
                         show i.val < a0.length + 1 + a1.length by omega,
                         show ¬ (a0.length + 1 + a1.length < a0.length) by omega,
                         show ¬ (a0.length + 1 + a1.length = a0.length) by omega,
                         lt_irrefl (a0.length + 1 + a1.length), ↓reduceDIte]
              have hi_eq : i.val - a0.length - 1 = arcLen (2 * L) x1 y1 d1 := by have : a1.length = arcLen (2 * L) x1 y1 d1 + 1 := arcVerts_length ..; omega
              have h0 : a0.length + 1 + a1.length - a0.length - 1 - a1.length = 0 := by omega
              simp only [hi_eq, h0]; rw [arcVerts_last (by omega) hx1_lt hy1_lt d1, arcVerts_first (by omega) hx2_lt d2, hy1_eq, hx2_eq]
              exact hbridge2
            · by_cases c5 : i.val + 1 < 2 * k
              · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt c5
                simp only [hnext, show ¬ (i.val < a0.length) by omega, show ¬ (i.val = a0.length) by omega,
                           show ¬ (i.val < a0.length + 1 + a1.length) by omega,
                           show ¬ (i.val + 1 < a0.length) by omega, show ¬ (i.val + 1 = a0.length) by omega,
                           show ¬ (i.val + 1 < a0.length + 1 + a1.length) by omega, ↓reduceDIte]
                have hsub : i.val + 1 - a0.length - 1 - a1.length = (i.val - a0.length - 1 - a1.length) + 1 := by omega
                simp only [hsub]; exact arcVerts_step_adj hL G hxy hyx x2 (2 * p1) d2 (i.val - a0.length - 1 - a1.length) (by change _ < a2.length; omega)
              · have h0 : (i.val + 1) % (2 * k) = 0 := by rw [show i.val + 1 = 2 * k by omega]; exact Nat.mod_self _
                simp only [h0, show ¬ (i.val < a0.length) by omega, show ¬ (i.val = a0.length) by omega,
                           show ¬ (i.val < a0.length + 1 + a1.length) by omega, ha0_pos, ↓reduceDIte]
                have hi_eq : i.val - a0.length - 1 - a1.length = arcLen (2 * L) x2 (2 * p1) d2 := by
                  have : a2.length = arcLen (2 * L) x2 (2 * p1) d2 + 1 := arcVerts_length ..; omega
                simp only [hi_eq]; rw [arcVerts_last (by omega) hx2_lt (by omega) d2, arcVerts_first (by omega) (by omega) d0]
                exact hbridge1

/-! ### Part 3: Orbit Checker Soundness (`ckOrbitOk_sound`) -/

def maskOfFinset {L : ℕ} (S : Finset (Fin L)) : ℕ :=
  ((List.range L).filter fun i => decide (∃ h : i < L, (⟨i, h⟩ : Fin L) ∈ S)).foldl
    (fun acc i => acc ||| (1 <<< i)) 0

lemma maskOfFinset_testBit {L : ℕ} (S : Finset (Fin L)) (i : ℕ) :
    (maskOfFinset S).testBit i = decide (∃ h : i < L, (⟨i, h⟩ : Fin L) ∈ S) := by
  unfold maskOfFinset
  rw [foldl_or_testBit_iff]
  simp only [Nat.zero_testBit, Bool.false_or, List.mem_filter, List.mem_range, decide_eq_true_eq]
  by_cases h : ∃ hi : i < L, (⟨i, hi⟩ : Fin L) ∈ S
  · rcases h with ⟨hi, hmem⟩; simp [hi, hmem]
  · simp [h]

lemma killedD1_false {m p q : ℕ} (hm : 5 ≤ m) (hp : p < m + 1) (hq : q < m + 1)
    (G : SimpleGraph (Fin (m + 1 + 1) ⊕ Fin (m + 1)))
    (hxy : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + 1), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + 1 → ¬ (cycleGraph (2 * k) ⊑ G))
    (S : Finset (Fin (m + 1)))
    (hS : ∀ j : Fin (m + 1), j ∈ S ↔ G.Adj (Sum.inl ⟨m + 1, by omega⟩) (Sum.inr j))
    (hk : killedD1 m (m + 1) (maskOfFinset S) p q = true)
    (hchord : G.Adj (Sum.inl ⟨p, by omega⟩) (Sum.inr ⟨q, hq⟩)) :
    False := by
  unfold killedD1 at hk
  have hinS : ∀ x : ℕ, (maskOfFinset S).testBit (x % (m + 1)) = true →
      G.Adj (Sum.inl ⟨m + 1, by omega⟩) (Sum.inr ⟨x % (m + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro x hx; rw [maskOfFinset_testBit, decide_eq_true_eq] at hx
    rcases hx with ⟨_, hmem⟩; exact (hS _).mp hmem
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
  rcases hk with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact check1Bridge_false hm (by omega) hp hq h1.2 G hxy hyx hno hchord
  · exact check1Bridge_false hm (by omega) hp hq h2.2 G hxy hyx hno hchord
  · exact check2Bridge_chord_v_false hm (by omega) hp hq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      h3.2 G hxy hyx hno hchord (hinS (p + 1) h3.1.1.1) (hinS (q + 1) h3.1.1.2)
  · exact check2Bridge_chord_v_false hm (by omega) hp hq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      h4.2 G hxy hyx hno hchord (hinS (p + (m + 1) - 1) h4.1.1.1) (hinS (q + (m + 1) - 2) h4.1.1.2)
  · exact check2Bridge_chord_v_false hm (by omega) hp hq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      h5.2 G hxy hyx hno hchord (hinS p h5.1.1.1) (hinS (q + 2) h5.1.1.2)
  · exact check2Bridge_chord_v_false hm (by omega) hp hq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      h6.2 G hxy hyx hno hchord (hinS (p + (m + 1) - 2) h6.1.1.1) (hinS (q + (m + 1) - 1) h6.1.1.2)

lemma ckKillOk_false {m d c kwit : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d) (hc_lt : c < (m + d) * (m + d))
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (hxy : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (S : Finset (Fin (m + d)))
    (hS : ∀ j : Fin (m + d), j ∈ S ↔ G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr j))
    (hchk : ckKillOk m (m + d) (maskOfFinset S) c kwit = true)
    (hchord : G.Adj (Sum.inl ⟨c / (m + d), by have := Nat.div_lt_of_lt_mul hc_lt; omega⟩)
                    (Sum.inr ⟨c % (m + d), Nat.mod_lt _ (by omega)⟩)) :
    False := by
  let L := m + d
  have hp : c / L < L := Nat.div_lt_of_lt_mul hc_lt
  have hq : c % L < L := Nat.mod_lt _ (by omega)
  unfold ckKillOk at hchk
  by_cases hev : (kwit % 2 == 0) = true
  · rw [if_pos hev] at hchk
    exact check1Bridge_false hm hd hp hq hchk G hxy hyx hno hchord
  · rw [if_neg hev] at hchk
    simp only [Bool.and_eq_true] at hchk
    have hs1 : kwit / 2 % L < L := Nat.mod_lt _ (by omega)
    have hs2 : kwit / 2 / L % L < L := Nat.mod_lt _ (by omega)
    have hv1 : G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨kwit / 2 % L, hs1⟩) := by
      have h := hchk.1.1.1; rw [maskOfFinset_testBit, decide_eq_true_eq] at h
      rcases h with ⟨_, hmem⟩; exact (hS _).mp hmem
    have hv2 : G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨kwit / 2 / L % L, hs2⟩) := by
      have h := hchk.1.1.2; rw [maskOfFinset_testBit, decide_eq_true_eq] at h
      rcases h with ⟨_, hmem⟩; exact (hS _).mp hmem
    exact check2Bridge_chord_v_false hm hd hp hq hs1 hs2 hchk.2 G hxy hyx hno hchord hv1 hv2

lemma ckPairOk_false {m d c1 c2 pwit : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (hc1_lt : c1 < (m + d) * (m + d)) (hc2_lt : c2 < (m + d) * (m + d))
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (hxy : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (S : Finset (Fin (m + d)))
    (hS : ∀ j : Fin (m + d), j ∈ S ↔ G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr j))
    (hchk : ckPairOk m (m + d) (maskOfFinset S) c1 c2 pwit = true)
    (h1 : G.Adj (Sum.inl ⟨c1 / (m + d), by have := Nat.div_lt_of_lt_mul hc1_lt; omega⟩)
                (Sum.inr ⟨c1 % (m + d), Nat.mod_lt _ (by omega)⟩))
    (h2 : G.Adj (Sum.inl ⟨c2 / (m + d), by have := Nat.div_lt_of_lt_mul hc2_lt; omega⟩)
                (Sum.inr ⟨c2 % (m + d), Nat.mod_lt _ (by omega)⟩)) :
    False := by
  let L := m + d
  have hp1 : c1 / L < L := Nat.div_lt_of_lt_mul hc1_lt
  have hq1 : c1 % L < L := Nat.mod_lt _ (by omega)
  have hp2 : c2 / L < L := Nat.div_lt_of_lt_mul hc2_lt
  have hq2 : c2 % L < L := Nat.mod_lt _ (by omega)
  unfold ckPairOk at hchk
  by_cases hev : (pwit % 2 == 0) = true
  · rw [if_pos hev] at hchk
    exact check2Bridge_chord_chord_false hm hd hp1 hq1 hp2 hq2 hchk G hxy hyx hno h1 h2
  · rw [if_neg hev] at hchk
    simp only [Bool.and_eq_true] at hchk
    have hs1 : pwit / 2 % L < L := Nat.mod_lt _ (by omega)
    have hs2 : pwit / 2 / L % L < L := Nat.mod_lt _ (by omega)
    have hv1 : G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨pwit / 2 % L, hs1⟩) := by
      have h := hchk.1.1.1; rw [maskOfFinset_testBit, decide_eq_true_eq] at h
      rcases h with ⟨_, hmem⟩; exact (hS _).mp hmem
    have hv2 : G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨pwit / 2 / L % L, hs2⟩) := by
      have h := hchk.1.1.2; rw [maskOfFinset_testBit, decide_eq_true_eq] at h
      rcases h with ⟨_, hmem⟩; exact (hS _).mp hmem
    exact check3Bridge_false hm hd hp1 hq1 hp2 hq2 hs1 hs2 hchk.2 G hxy hyx hno h1 h2 hv1 hv2

lemma ckPairsList_conflict {m L sm : ℕ} {vs pwits : List ℕ}
    (hchk : ckPairsList m L sm vs pwits = true) :
    ∀ i j : ℕ, (hi : i < vs.length) → (hj : j < vs.length) → i < j →
      ∃ pw, ckPairOk m L sm (vs[i]'hi) (vs[j]'hj) pw = true := by
  induction vs generalizing pwits with
  | nil => intro i j hi; simp at hi
  | cons c cs ih =>
    unfold ckPairsList at hchk
    by_cases hlen : pwits.length < cs.length
    · simp [hlen] at hchk
    · simp only [hlen, ↓reduceIte, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hrow, htail⟩
      intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < cs.length := by simp at hj; omega
          have hmem : (cs[j']'hj', (pwits.take cs.length)[j']'(by simp; omega)) ∈ cs.zip (pwits.take cs.length) := by
            rw [List.mem_iff_getElem]
            refine ⟨j', by simp; omega, by simp⟩
          have hall := List.all_eq_true.mp hrow _ hmem
          exact ⟨(pwits.take cs.length)[j']'(by simp; omega), hall⟩
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact ih htail i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

set_option maxHeartbeats 2000000 in
lemma ckOrbitOk_sound {m d B : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hCC : CrossAndChordEngines)
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (hbip : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hxy : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (kills : List (ℕ × ℕ)) (cliques : List (List ℕ × List ℕ))
    (hchk : ckOrbitOk m d (maskOfFinset (Finset.univ.filter fun j : Fin (m + d) =>
      G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr j))) B kills cliques = true) :
    (Finset.univ.filter fun p : Fin (m + d) × Fin (m + d) =>
      G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ B := by
  let L := m + d
  set S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
  set sm := maskOfFinset S
  have hS : ∀ j : Fin L, j ∈ S ↔ G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j) := by
    intro j; simp [S]
  unfold ckOrbitOk at hchk
  by_cases hfree : (d == 1 && @decide (2 * L + sum1cvD1 L sm ≤ B) (Nat.decLe _ _)) = true
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfree
    rcases hfree with ⟨rfl, hleB⟩
    have h1cv := (hCC.2.2.1 m hm G hbip hxy hyx (hno m (le_refl m) (by omega))).1
    have hsum_eq : (∑ t ∈ Finset.Icc 3 (L - 2),
        alphaCycRuns L (fun p =>
          let q := (p + L - t) % L
          let inS : ℕ → Bool := fun x => decide (⟨x % L, Nat.mod_lt _ (by omega)⟩ ∈ S)
          !( (inS (p + 1) && inS (q + 1)) ||
             (inS (p + L - 1) && inS (q + L - 2)) ||
             (inS p && inS (q + 2)) ||
             (inS (p + L - 2) && inS (q + L - 1)) ))) = sum1cvD1 L sm := by
      unfold sum1cvD1
      have hfn : ∀ x : ℕ, decide ((⟨x % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S) = sm.testBit (x % L) := by
        intro x; rw [maskOfFinset_testBit]
        have hlt : x % L < L := Nat.mod_lt _ (by omega)
        by_cases hm : (⟨x % L, hlt⟩ : Fin L) ∈ S <;> simp [hm, hlt]
      simp_rw [hfn]
      let f : ℕ → ℕ := fun t =>
        alphaCycRuns L (fun p =>
          let q := (p + L - t) % L
          !( (sm.testBit ((p + 1) % L) && sm.testBit ((q + 1) % L)) ||
             (sm.testBit ((p + L - 1) % L) && sm.testBit ((q + L - 2) % L)) ||
             (sm.testBit (p % L) && sm.testBit ((q + 2) % L)) ||
             (sm.testBit ((p + L - 2) % L) && sm.testBit ((q + L - 1) % L)) ))
      change (Finset.Icc 3 (L - 2)).sum f = ((List.range (L - 4)).map fun idx => f (idx + 3)).sum
      have hnd : ((List.range (L - 4)).map (· + 3)).Nodup :=
        List.nodup_range.map (fun _ _ h => by omega)
      have hfs : Finset.Icc 3 (L - 2) = ((List.range (L - 4)).map (· + 3)).toFinset := by
        ext x; simp only [Finset.mem_Icc, List.mem_toFinset, List.mem_map, List.mem_range]
        constructor
        · intro hx; exact ⟨x - 3, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hfs, List.sum_toFinset _ hnd, List.map_map]; rfl
    exact le_trans (hsum_eq ▸ h1cv) hleB
  · rw [if_neg hfree] at hchk
    -- Split hchk into kOk = true and res.1 = true and 2*L + nU - saved <= B
    set kOk := kills.all fun e => @decide (e.1 < L * L) (Nat.decLt _ _) && ckKillOk m L sm e.1 e.2
    have hkOk : kOk = true := by
      by_contra hk
      have hkf : kOk = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.not_false, ↓reduceIte] at hchk
      cases hchk
    simp only [hkOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    set killMask := kills.foldl (fun acc e => acc ||| (1 <<< e.1)) 0
    set stSurv := (List.range L).foldl (fun (st : ℕ × ℕ) p =>
      (List.range L).foldl (fun (st2 : ℕ × ℕ) q =>
        if q == p || q == (p + L - 1) % L then st2
        else
          let c := p * L + q
          if (d == 1 && killedD1 m L sm p q) || killMask.testBit c then st2
          else (st2.1 ||| (1 <<< c), st2.2 + 1)) st) (0, 0)
    set survMask := stSurv.1
    set nU := stSurv.2
    -- Relate survMask and nU to the Finset U of surviving chord indices in Fin (L * L)
    set U : Finset ℕ := (Finset.range (L * L)).filter fun c => survMask.testBit c = true
    have hsurv_spec : ∀ p < L, ∀ q < L,
        survMask.testBit (p * L + q) =
          (!(q == p || q == (p + L - 1) % L) &&
           !((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q))) := by
      -- Prove foldl invariant over List.range L x List.range L
      have hinner : ∀ (ps qs : List ℕ) (st0 : ℕ × ℕ),
          (∀ p ∈ ps, p < L) → (∀ q ∈ qs, q < L) →
          ∀ c : ℕ,
          (ps.foldl (fun (st : ℕ × ℕ) p =>
            qs.foldl (fun (st2 : ℕ × ℕ) q =>
              if q == p || q == (p + L - 1) % L then st2
              else
                let c0 := p * L + q
                if (d == 1 && killedD1 m L sm p q) || killMask.testBit c0 then st2
                else (st2.1 ||| (1 <<< c0), st2.2 + 1)) st) st0).1.testBit c =
          (st0.1.testBit c || decide (∃ p ∈ ps, ∃ q ∈ qs, c = p * L + q ∧
            (q == p || q == (p + L - 1) % L) = false ∧
            ((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q)) = false)) := by
        intro ps
        induction ps with
        | nil => intro qs st0 _ _ c; simp
        | cons p ps ih =>
          intro qs st0 hps hqs c
          rw [List.foldl_cons, ih qs _ (fun x hx => hps x (List.mem_cons_of_mem _ hx)) hqs c]
          have hq_step : ∀ (ql : List ℕ) (st1 : ℕ × ℕ),
              (ql.foldl (fun (st2 : ℕ × ℕ) q =>
                if q == p || q == (p + L - 1) % L then st2
                else
                  let c0 := p * L + q
                  if (d == 1 && killedD1 m L sm p q) || killMask.testBit c0 then st2
                  else (st2.1 ||| (1 <<< c0), st2.2 + 1)) st1).1.testBit c =
              (st1.1.testBit c || decide (∃ q ∈ ql, c = p * L + q ∧
                (q == p || q == (p + L - 1) % L) = false ∧
                ((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q)) = false)) := by
            intro ql; induction ql with
            | nil => intro st1; simp
            | cons q ql ihq =>
              intro st1; rw [List.foldl_cons, ihq]
              by_cases hcyc : (q == p || q == (p + L - 1) % L) = true
              · rw [if_pos hcyc]
                simp only [List.mem_cons, exists_eq_or_imp, hcyc, Bool.true_eq_false, false_and, and_false, false_or]
              · have hcycf : (q == p || q == (p + L - 1) % L) = false := Bool.eq_false_iff.mpr hcyc
                rw [if_neg hcyc]; dsimp only []
                by_cases hkill : ((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q)) = true
                · rw [if_pos hkill]
                  simp only [List.mem_cons, exists_eq_or_imp, hkill, Bool.true_eq_false, and_false, false_or]
                · have hkillf : ((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q)) = false :=
                    Bool.eq_false_iff.mpr hkill
                  rw [if_neg hkill]
                  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, List.mem_cons, exists_eq_or_imp]
                  by_cases hceq : c = p * L + q
                  · subst hceq; simp [hcycf, hkillf]
                  · have htb : (decide (p * L + q ≤ c) && (1 : ℕ).testBit (c - (p * L + q))) = false := by
                      by_cases hle : p * L + q ≤ c
                      · simp only [hle, decide_true, Bool.true_and]
                        rcases Nat.exists_eq_succ_of_ne_zero (by omega : c - (p * L + q) ≠ 0) with ⟨k, hk⟩
                        rw [hk]; simp [Nat.testBit_succ]
                      · simp [hle]
                    simp [htb, hceq]
          rw [hq_step, Bool.or_assoc]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
      intro p hp q hq
      have h := hinner (List.range L) (List.range L) (0, 0) (fun _ h => List.mem_range.mp h) (fun _ h => List.mem_range.mp h) (p * L + q)
      simp only [Nat.zero_testBit, Bool.false_or] at h
      change (stSurv.1.testBit (p * L + q)) = _
      rw [h]
      have huniq : ∀ p' q' : ℕ, p' < L → q' < L → p * L + q = p' * L + q' → p' = p ∧ q' = q := by
        intro p' q' hp' hq' heq
        have hqeq : q = q' := by
          have := congrArg (· % L) heq
          rw [Nat.mul_comm p L, Nat.mul_comm p' L, Nat.mul_add_mod, Nat.mul_add_mod,
              Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at this; exact this
        subst hqeq; exact ⟨by nlinarith, rfl⟩
      by_cases h1 : (q == p || q == (p + L - 1) % L) = false <;>
        by_cases h2 : ((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q)) = false
      · simp only [h1, h2, Bool.not_false, Bool.and_self, decide_eq_true_eq]
        exact ⟨p, List.mem_range.mpr hp, q, List.mem_range.mpr hq, rfl, h1, h2⟩
      · have h2t : ((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q)) = true :=
          Bool.eq_true_of_not_eq_false h2
        simp only [h1, h2t, Bool.not_false, Bool.not_true, Bool.and_false, decide_eq_false_iff_not]
        rintro ⟨p', hp', q', hq', heq, _, h2'⟩
        rcases huniq p' q' (List.mem_range.mp hp') (List.mem_range.mp hq') heq with ⟨rfl, rfl⟩
        exact h2 h2'
      · have h1t : (q == p || q == (p + L - 1) % L) = true := Bool.eq_true_of_not_eq_false h1
        simp only [h1t, Bool.not_true, Bool.false_and, decide_eq_false_iff_not]
        rintro ⟨p', hp', q', hq', heq, h1', _⟩
        rcases huniq p' q' (List.mem_range.mp hp') (List.mem_range.mp hq') heq with ⟨rfl, rfl⟩
        exact h1 h1'
      · have h1t : (q == p || q == (p + L - 1) % L) = true := Bool.eq_true_of_not_eq_false h1
        simp only [h1t, Bool.not_true, Bool.false_and, decide_eq_false_iff_not]
        rintro ⟨p', hp', q', hq', heq, h1', _⟩
        rcases huniq p' q' (List.mem_range.mp hp') (List.mem_range.mp hq') heq with ⟨rfl, rfl⟩
        exact h1 h1'
    have hU_card : U.card = nU := by
      -- Prove stSurv.2 equals card of U by induction on the foldl!
      have hcnt : ∀ (ps : List ℕ) (hp_nd : ps.Nodup) (hp_lt : ∀ p ∈ ps, p < L) (st0 : ℕ × ℕ),
          (∀ p ∈ ps, ∀ q < L, st0.1.testBit (p * L + q) = false) →
          (ps.foldl (fun (st : ℕ × ℕ) p =>
            (List.range L).foldl (fun (st2 : ℕ × ℕ) q =>
              if q == p || q == (p + L - 1) % L then st2
              else
                let c0 := p * L + q
                if (d == 1 && killedD1 m L sm p q) || killMask.testBit c0 then st2
                else (st2.1 ||| (1 <<< c0), st2.2 + 1)) st) st0).2 =
          st0.2 + ((ps.flatMap fun p =>
            (List.range L).filter fun q =>
              !(q == p || q == (p + L - 1) % L) &&
              !((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q))).length) := by
        intro ps; induction ps with
        | nil => intro _ _ st0 _; simp
        | cons p ps ih =>
          intro hp_nd hp_lt st0 hdisj0
          rw [List.foldl_cons]
          have hq_cnt : ∀ (ql : List ℕ) (st1 : ℕ × ℕ),
              (ql.foldl (fun (st2 : ℕ × ℕ) q =>
                if q == p || q == (p + L - 1) % L then st2
                else
                  let c0 := p * L + q
                  if (d == 1 && killedD1 m L sm p q) || killMask.testBit c0 then st2
                  else (st2.1 ||| (1 <<< c0), st2.2 + 1)) st1).2 =
              st1.2 + (ql.filter fun q =>
                !(q == p || q == (p + L - 1) % L) &&
                !((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q))).length := by
            intro ql; induction ql with
            | nil => intro st1; simp
            | cons q ql ihq =>
              intro st1; rw [List.foldl_cons, ihq]
              by_cases h1 : (q == p || q == (p + L - 1) % L) = true
              · rw [if_pos h1]
                simp only [List.filter_cons, h1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              · have h1f : (q == p || q == (p + L - 1) % L) = false := Bool.eq_false_iff.mpr h1
                rw [if_neg h1]; dsimp only []
                by_cases h2 : ((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q)) = true
                · rw [if_pos h2]
                  simp only [List.filter_cons, h1f, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                · have h2f : ((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q)) = false :=
                    Bool.eq_false_iff.mpr h2
                  rw [if_neg h2]
                  simp only [List.filter_cons, h1f, h2f, Bool.not_false, Bool.and_self, ↓reduceIte, List.length_cons]
                  omega
          rw [ih (List.nodup_cons.mp hp_nd).2 (fun x hx => hp_lt x (List.mem_cons_of_mem _ hx))]
          · rw [hq_cnt]; simp [List.flatMap_cons]; omega
          · intro p' hp' q' hq'
            -- st1.1 only sets bits p * L + q, never p' * L + q' since p' != p!
            have hne : p' ≠ p := fun heq => (List.nodup_cons.mp hp_nd).1 (heq ▸ hp')
            have hp_lt' : p' < L := hp_lt p' (List.mem_cons_of_mem _ hp')
            have hq_pres : ∀ (ql : List ℕ) (st1 : ℕ × ℕ),
                (∀ q ∈ ql, q < L) → st1.1.testBit (p' * L + q') = false →
                (ql.foldl (fun (st2 : ℕ × ℕ) q =>
                  if q == p || q == (p + L - 1) % L then st2
                  else
                    let c0 := p * L + q
                    if (d == 1 && killedD1 m L sm p q) || killMask.testBit c0 then st2
                    else (st2.1 ||| (1 <<< c0), st2.2 + 1)) st1).1.testBit (p' * L + q') = false := by
              intro ql; induction ql with
              | nil => intro st1 _ h; exact h
              | cons q ql ihq =>
                intro st1 hql h; rw [List.foldl_cons]; apply ihq _ (fun x hx => hql x (List.mem_cons_of_mem _ hx))
                split_ifs
                · exact h
                · dsimp only []; split_ifs
                  · exact h
                  · simp only [Nat.testBit_or, h, Bool.false_or, Nat.testBit_shiftLeft]
                    have hql0 : q < L := hql q List.mem_cons_self
                    have hne_c : p' * L + q' ≠ p * L + q := by
                      intro heq
                      have hqeq : q' = q := by
                        have := congrArg (· % L) heq
                        rw [Nat.mul_comm p' L, Nat.mul_comm p L, Nat.mul_add_mod, Nat.mul_add_mod,
                            Nat.mod_eq_of_lt hq', Nat.mod_eq_of_lt hql0] at this; exact this
                      subst hqeq; exact hne (by nlinarith)
                    by_cases hle : p * L + q ≤ p' * L + q'
                    · simp only [hle, decide_true, Bool.true_and]
                      rcases Nat.exists_eq_succ_of_ne_zero (by omega : p' * L + q' - (p * L + q) ≠ 0) with ⟨k, hk⟩
                      rw [hk]; simp [Nat.testBit_succ]
                    · simp [hle]
            exact hq_pres (List.range L) st0 (fun _ h => List.mem_range.mp h) (hdisj0 p' (List.mem_cons_of_mem _ hp') q' hq')
      have hcnt0 := hcnt (List.range L) List.nodup_range (fun _ h => List.mem_range.mp h) (0, 0) (fun _ _ _ _ => Nat.zero_testBit _)
      simp only [Nat.zero_add] at hcnt0
      change U.card = stSurv.2
      rw [hcnt0]
      -- Bijection between U and the flatMap list!
      let fl := (List.range L).flatMap fun p =>
        ((List.range L).filter fun q =>
          !(q == p || q == (p + L - 1) % L) &&
          !((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q))).map (fun q => p * L + q)
      have hfl_len : fl.length = ((List.range L).flatMap fun p =>
          (List.range L).filter fun q =>
            !(q == p || q == (p + L - 1) % L) &&
            !((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q))).length := by
        simp [fl, List.length_flatMap]
      rw [← hfl_len]
      have hfl_nd : fl.Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro p _
          refine ((List.nodup_range.filter _).map_on ?_)
          intro a _ b _ hab; omega
        · refine List.nodup_range.imp ?_
          intro p1 p2 hne c hc1 hc2
          simp only [List.mem_map, List.mem_filter, List.mem_range] at hc1 hc2
          rcases hc1 with ⟨q1, ⟨hq1, _⟩, rfl⟩
          rcases hc2 with ⟨q2, ⟨hq2, _⟩, heq⟩
          have hqeq : q2 = q1 := by
            have := congrArg (· % L) heq
            rw [Nat.mul_comm p1 L, Nat.mul_comm p2 L, Nat.mul_add_mod, Nat.mul_add_mod,
                Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at this; exact this
          subst hqeq; exact hne (by nlinarith)
      have hU_eq : U = fl.toFinset := by
        ext c; simp only [U, Finset.mem_filter, Finset.mem_range, List.mem_toFinset, fl, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
        constructor
        · intro ⟨hc_lt, htb⟩
          have hp : c / L < L := Nat.div_lt_of_lt_mul hc_lt
          have hq : c % L < L := Nat.mod_lt _ (by omega)
          have hdiv : c / L * L + c % L = c := by rw [Nat.mul_comm]; exact Nat.div_add_mod c L
          rw [← hdiv, hsurv_spec (c / L) hp (c % L) hq] at htb
          exact ⟨c / L, hp, c % L, ⟨hq, htb⟩, hdiv⟩
        · rintro ⟨p, hp, q, ⟨hq, hcond⟩, rfl⟩
          refine ⟨by nlinarith, ?_⟩
          rw [hsurv_spec p hp q hq]; exact hcond
      rw [hU_eq, List.toFinset_card_of_nodup hfl_nd]
    -- Define the active chord set E_chords ⊆ U
    set E_all := Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)
    set E_cyc := E_all.filter fun p => p.2.val == p.1.val || p.2.val == (p.1.val + L - 1) % L
    set E_non := E_all.filter fun p => !(p.2.val == p.1.val || p.2.val == (p.1.val + L - 1) % L)
    have hE_split : E_all.card = E_cyc.card + E_non.card := by
      have h := Finset.card_filter_add_card_filter_not (s := E_all)
        (p := fun p : Fin L × Fin L => (p.2.val == p.1.val || p.2.val == (p.1.val + L - 1) % L) = true)
      simpa [E_cyc, E_non] using h.symm
    have hE_cyc_le : E_cyc.card ≤ 2 * L := by
      have hsub : E_cyc ⊆ (Finset.univ.image fun i : Fin L => (i, i)) ∪
          (Finset.univ.image fun i : Fin L => (i, (⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L))) := by
        intro p hp
        simp only [E_cyc, Finset.mem_filter, Bool.or_eq_true, beq_iff_eq] at hp
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        rcases hp.2 with h1 | h2
        · left; exact ⟨p.1, Prod.ext rfl (Fin.ext h1.symm)⟩
        · right; exact ⟨p.1, Prod.ext rfl (Fin.ext h2.symm)⟩
      calc E_cyc.card
        _ ≤ ((Finset.univ.image fun i : Fin L => (i, i)) ∪
             (Finset.univ.image fun i : Fin L => (i, (⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)))).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.image fun i : Fin L => (i, i)).card +
            (Finset.univ.image fun i : Fin L => (i, (⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L))).card :=
            Finset.card_union_le _ _
        _ ≤ L + L := by
            have h1 : (Finset.univ.image fun i : Fin L => (i, i)).card ≤ L :=
              Finset.card_image_le.trans (by simp)
            have h2 : (Finset.univ.image fun i : Fin L => (i, (⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L))).card ≤ L :=
              Finset.card_image_le.trans (by simp)
            omega
        _ = 2 * L := by omega
    -- Map E_non injectively into U
    set I : Finset ℕ := E_non.image fun p => p.1.val * L + p.2.val
    have hI_card : I.card = E_non.card := by
      apply Finset.card_image_of_injOn
      intro a _ b _ hab
      dsimp only at hab
      have hq : a.2.val = b.2.val := by
        have := congrArg (· % L) hab
        rw [Nat.mul_comm a.1.val L, Nat.mul_comm b.1.val L, Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt a.2.isLt, Nat.mod_eq_of_lt b.2.isLt] at this; exact this
      have hLpos : 0 < L := by omega
      exact Prod.ext (Fin.ext (by nlinarith)) (Fin.ext hq)
    have hI_sub : I ⊆ U := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
      simp only [E_non, E_all, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hp
      rcases hp with ⟨hadj, hnc⟩
      simp only [U, Finset.mem_filter, Finset.mem_range]
      refine ⟨by nlinarith [p.1.isLt, p.2.isLt], ?_⟩
      rw [hsurv_spec p.1.val p.1.isLt p.2.val p.2.isLt]
      have hnk1 : (d == 1 && killedD1 m L sm p.1.val p.2.val) = false := by
        by_cases h1 : d = 1
        · subst h1; simp only [beq_self_eq_true, Bool.true_and]
          by_contra hk; simp only [Bool.not_eq_false] at hk
          exact killedD1_false hm p.1.isLt p.2.isLt G hxy hyx hno S hS hk hadj
        · simp [h1]
      have hnk2 : killMask.testBit (p.1.val * L + p.2.val) = false := by
        by_contra hk; simp only [Bool.not_eq_false] at hk
        have hkm : killMask.testBit (p.1.val * L + p.2.val) =
            decide (p.1.val * L + p.2.val ∈ kills.map Prod.fst) := by
          have : killMask = (kills.map Prod.fst).foldl (fun acc x => acc ||| (1 <<< x)) 0 := by
            simp [killMask, List.foldl_map]
          rw [this, foldl_or_testBit_iff]; simp
        rw [hkm, decide_eq_true_eq, List.mem_map] at hk
        rcases hk with ⟨e, he_mem, he_eq⟩
        have he_ok := List.all_eq_true.mp hkOk e he_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he_ok
        have hdiv : e.1 / L = p.1.val := by
          rw [he_eq, Nat.mul_comm p.1.val L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2.isLt]; omega
        have hmod : e.1 % L = p.2.val := by
          rw [he_eq, Nat.mul_comm p.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
        have hadj' : G.Adj (Sum.inl ⟨e.1 / L, by have := Nat.div_lt_of_lt_mul he_ok.1; omega⟩)
                           (Sum.inr ⟨e.1 % L, Nat.mod_lt _ (by omega)⟩) := by
          convert hadj using 2 <;> [exact Fin.ext hdiv; exact Fin.ext hmod]
        exact ckKillOk_false hm hd1 he_ok.1 G hxy hyx hno S hS he_ok.2 hadj'
      simp [hnc, hnk1, hnk2]
    -- Now fold over cliques: prove I.card <= U.card - res.2.2!
    have hI_adj : ∀ c ∈ I, ∃ hc : c < L * L,
        G.Adj (Sum.inl ⟨c / L, by have := Nat.div_lt_of_lt_mul hc; omega⟩)
              (Sum.inr ⟨c % L, Nat.mod_lt _ (by omega)⟩) := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨p, hp, rfl⟩
      simp only [E_non, E_all, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hlt : p.1.val * L + p.2.val < L * L := by nlinarith [p.1.isLt, p.2.isLt]
      refine ⟨hlt, ?_⟩
      have hdiv : (p.1.val * L + p.2.val) / L = p.1.val := by
        rw [Nat.mul_comm p.1.val L, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2.isLt]; omega
      have hmod : (p.1.val * L + p.2.val) % L = p.2.val := by
        rw [Nat.mul_comm p.1.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
      convert hp.1 using 2 <;> [exact Fin.ext hdiv; exact Fin.ext hmod]
    have hfold : ∀ (cls : List (List ℕ × List ℕ)) (used0 saved0 : ℕ),
        (∀ c, used0.testBit c = true → c ∈ U) →
        saved0 + (I.filter fun c => used0.testBit c = true).card ≤
          (U.filter fun c => used0.testBit c = true).card →
        let r := cls.foldl (fun (st : Bool × ℕ × ℕ) cl =>
          if !st.1 then st
          else
            let vs := cl.1
            let pwits := cl.2
            if vs.length < 2 then (false, st.2.1, st.2.2)
            else
              let vSt := vs.foldl (fun (vst : Bool × ℕ) c =>
                if !vst.1 then vst
                else if survMask.testBit c && !(vst.2.testBit c) then (true, vst.2 ||| (1 <<< c))
                else (false, vst.2)) (true, st.2.1)
              if !vSt.1 || !ckPairsList m L sm vs pwits then (false, vSt.2, st.2.2)
              else (true, vSt.2, st.2.2 + (vs.length - 1))) (true, used0, saved0)
        r.1 = true →
          r.2.2 + (I.filter fun c => r.2.1.testBit c = true).card ≤
            (U.filter fun c => r.2.1.testBit c = true).card := by
      intro cls; induction cls with
      | nil => intro used0 saved0 _ hinv; dsimp only []; intro _; exact hinv
      | cons cl cls ih =>
        intro used0 saved0 hsub0 hinv0; dsimp only []; intro hok
        rw [List.foldl_cons] at hok ⊢
        set vs := cl.1; set pwits := cl.2
        have hlen2 : ¬ (vs.length < 2) := by
          intro hlt; simp only [Bool.not_true, Bool.false_eq_true, hlt, ↓reduceIte] at hok
          have hfalse : ∀ (l : List (List ℕ × List ℕ)) (u s : ℕ), (l.foldl (fun (st : Bool × ℕ × ℕ) (cl : List ℕ × List ℕ) =>
            if !st.1 then st else
              if cl.1.length < 2 then (false, st.2.1, st.2.2) else
                let vSt := cl.1.foldl (fun (vst : Bool × ℕ) c =>
                  if !vst.1 then vst else if survMask.testBit c && !(vst.2.testBit c) then (true, vst.2 ||| (1 <<< c)) else (false, vst.2)) (true, st.2.1)
                if !vSt.1 || !ckPairsList m L sm cl.1 cl.2 then (false, vSt.2, st.2.2) else (true, vSt.2, st.2.2 + (cl.1.length - 1))) (false, u, s)).1 = false := by
            intro l; induction l with
            | nil => intro _ _; rfl
            | cons _ _ ih' => intro u s; rw [List.foldl_cons]; dsimp only []; exact ih' u s
          rw [hfalse] at hok; cases hok
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlen2] at hok ⊢
        set vSt := vs.foldl (fun (vst : Bool × ℕ) c =>
          if !vst.1 then vst
          else if survMask.testBit c && !(vst.2.testBit c) then (true, vst.2 ||| (1 <<< c))
          else (false, vst.2)) (true, used0)
        have hvok : vSt.1 = true ∧ ckPairsList m L sm vs pwits = true := by
          by_contra hbad
          have hcond : (!vSt.1 || !ckPairsList m L sm vs pwits) = true := by
            cases hv1 : vSt.1 <;> cases hv2 : ckPairsList m L sm vs pwits <;>
              simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.or_false]
            exact absurd ⟨hv1, hv2⟩ hbad
          simp only [hcond, ↓reduceIte] at hok
          have hfalse : ∀ (l : List (List ℕ × List ℕ)) (u s : ℕ), (l.foldl (fun (st : Bool × ℕ × ℕ) (cl : List ℕ × List ℕ) =>
            if !st.1 then st else
              if cl.1.length < 2 then (false, st.2.1, st.2.2) else
                let vSt := cl.1.foldl (fun (vst : Bool × ℕ) c =>
                  if !vst.1 then vst else if survMask.testBit c && !(vst.2.testBit c) then (true, vst.2 ||| (1 <<< c)) else (false, vst.2)) (true, st.2.1)
                if !vSt.1 || !ckPairsList m L sm cl.1 cl.2 then (false, vSt.2, st.2.2) else (true, vSt.2, st.2.2 + (cl.1.length - 1))) (false, u, s)).1 = false := by
            intro l; induction l with
            | nil => intro _ _; rfl
            | cons _ _ ih' => intro u s; rw [List.foldl_cons]; dsimp only []; exact ih' u s
          rw [hfalse] at hok; cases hok
        simp only [hvok.1, hvok.2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        -- Analyze vSt: vs is Nodup, all in U, disjoint from used0, and vSt.2 = used0 ||| mask(vs)!
        have hv_prop : ∀ (l : List ℕ) (u : ℕ),
            let r := l.foldl (fun (vst : Bool × ℕ) c =>
              if !vst.1 then vst
              else if survMask.testBit c && !(vst.2.testBit c) then (true, vst.2 ||| (1 <<< c))
              else (false, vst.2)) (true, u)
            r.1 = true →
              l.Nodup ∧ (∀ c ∈ l, survMask.testBit c = true ∧ u.testBit c = false) ∧
              (∀ c, r.2.testBit c = (u.testBit c || decide (c ∈ l))) := by
          intro l; induction l with
          | nil => intro u; dsimp only []; intro _; simp
          | cons c cs ihv =>
            intro u; dsimp only []; intro hr; rw [List.foldl_cons] at hr ⊢
            have hc_ok : survMask.testBit c = true ∧ u.testBit c = false := by
              by_contra hbad
              have hcond : (survMask.testBit c && !(u.testBit c)) = false := by
                cases h1 : survMask.testBit c <;> cases h2 : u.testBit c <;>
                  simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and]
                exact absurd ⟨h1, h2⟩ hbad
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcond] at hr
              have hf : ∀ (ll : List ℕ) (uu : ℕ), (ll.foldl (fun (vst : Bool × ℕ) x =>
                if !vst.1 then vst else if survMask.testBit x && !(vst.2.testBit x) then (true, vst.2 ||| (1 <<< x)) else (false, vst.2)) (false, uu)).1 = false := by
                intro ll; induction ll with | nil => intro _; rfl | cons _ _ ih' => intro uu; rw [List.foldl_cons]; dsimp only []; exact ih' uu
              rw [hf] at hr; cases hr
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc_ok.1, hc_ok.2, Bool.not_false, Bool.and_self] at hr ⊢
            rcases ihv (u ||| (1 <<< c)) hr with ⟨hnd, hall, hbits⟩
            refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_, ?_⟩
            · intro hmem; have := (hall c hmem).2; simp [Nat.testBit_or, Nat.testBit_shiftLeft] at this
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact hc_ok
              · have hx' := hall x hmem
                refine ⟨hx'.1, ?_⟩
                have := hx'.2; simp [Nat.testBit_or] at this; exact this.1
            · intro x; rw [hbits x]; simp only [Nat.testBit_or, Nat.testBit_shiftLeft, List.mem_cons]
              by_cases hxc : x = c
              · subst hxc; simp
              · have htb : (decide (c ≤ x) && (1 : ℕ).testBit (x - c)) = false := by
                  by_cases hle : c ≤ x
                  · simp only [hle, decide_true, Bool.true_and]
                    rcases Nat.exists_eq_succ_of_ne_zero (by omega : x - c ≠ 0) with ⟨k, hk⟩
                    rw [hk]; simp [Nat.testBit_succ]
                  · simp [hle]
                simp [htb, hxc]
        rcases hv_prop vs used0 hvok.1 with ⟨hvs_nd, hvs_all, hvSt_bits⟩
        -- Every c in vs has c < L * L (since survMask.testBit c = true)!
        have hsurv_lt : ∀ c, survMask.testBit c = true → c < L * L := by
          intro c hc
          -- All bits set in stSurv.1 are p * L + q < L * L!
          have hlt_fold : ∀ (ps : List ℕ) (st0 : ℕ × ℕ),
              (∀ p ∈ ps, p < L) → (∀ x, st0.1.testBit x = true → x < L * L) →
              ∀ x, (ps.foldl (fun (st : ℕ × ℕ) p =>
                (List.range L).foldl (fun (st2 : ℕ × ℕ) q =>
                  if q == p || q == (p + L - 1) % L then st2
                  else
                    let c0 := p * L + q
                    if (d == 1 && killedD1 m L sm p q) || killMask.testBit c0 then st2
                    else (st2.1 ||| (1 <<< c0), st2.2 + 1)) st) st0).1.testBit x = true → x < L * L := by
            intro ps; induction ps with
            | nil => intro st0 _ h0 x hx; exact h0 x hx
            | cons p ps ihp =>
              intro st0 hps h0 x hx; rw [List.foldl_cons] at hx
              apply ihp _ (fun y hy => hps y (List.mem_cons_of_mem _ hy)) _ x hx
              intro y hy
              have hq_lt : ∀ (ql : List ℕ) (st1 : ℕ × ℕ),
                  (∀ q ∈ ql, q < L) → (∀ z, st1.1.testBit z = true → z < L * L) →
                  ∀ z, (ql.foldl (fun (st2 : ℕ × ℕ) q =>
                    if q == p || q == (p + L - 1) % L then st2
                    else
                      let c0 := p * L + q
                      if (d == 1 && killedD1 m L sm p q) || killMask.testBit c0 then st2
                      else (st2.1 ||| (1 <<< c0), st2.2 + 1)) st1).1.testBit z = true → z < L * L := by
                intro ql; induction ql with
                | nil => intro st1 _ h1 z hz; exact h1 z hz
                | cons q ql ihq =>
                  intro st1 hql h1 z hz; rw [List.foldl_cons] at hz
                  apply ihq _ (fun w hw => hql w (List.mem_cons_of_mem _ hw)) _ z hz
                  intro w hw
                  by_cases h1c : (q == p || q == (p + L - 1) % L) = true
                  · rw [if_pos h1c] at hw; exact h1 w hw
                  · rw [if_neg h1c] at hw; dsimp only [] at hw
                    by_cases h2c : ((d == 1 && killedD1 m L sm p q) || killMask.testBit (p * L + q)) = true
                    · rw [if_pos h2c] at hw; exact h1 w hw
                    · rw [if_neg h2c] at hw
                      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hw
                      rcases hw with hw1 | ⟨hle, hw2⟩
                      · exact h1 w hw1
                      · have hp0 : p < L := hps p List.mem_cons_self
                        have hq0 : q < L := hql q List.mem_cons_self
                        by_cases hweq : w = p * L + q
                        · subst hweq; nlinarith
                        · exfalso
                          rcases Nat.exists_eq_succ_of_ne_zero (by omega : w - (p * L + q) ≠ 0) with ⟨k, hk⟩
                          rw [hk] at hw2; simp [Nat.testBit_succ] at hw2
              exact hq_lt (List.range L) st0 (fun _ h => List.mem_range.mp h) h0 y hy
          exact hlt_fold (List.range L) (0, 0) (fun _ h => List.mem_range.mp h) (fun _ h => by simp at h) c hc
        have hvs_in_U : ∀ c ∈ vs, c ∈ U := by
          intro c hc; simp only [U, Finset.mem_filter, Finset.mem_range]
          exact ⟨hsurv_lt c (hvs_all c hc).1, (hvs_all c hc).1⟩
        -- Clique property: (I ∩ vs.toFinset).card ≤ 1!
        have hclq_le1 : (I.filter fun c => decide (c ∈ vs) = true).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro c1 hc1 c2 hc2
          simp only [Finset.mem_filter, decide_eq_true_eq] at hc1 hc2
          by_contra hne
          rcases List.mem_iff_getElem.mp hc1.2 with ⟨i1, hi1, rfl⟩
          rcases List.mem_iff_getElem.mp hc2.2 with ⟨i2, hi2, rfl⟩
          have hne_i : i1 ≠ i2 := fun h => hne (by subst h; rfl)
          rcases hI_adj _ hc1.1 with ⟨hlt1, hadj1⟩
          rcases hI_adj _ hc2.1 with ⟨hlt2, hadj2⟩
          by_cases hlt_i : i1 < i2
          · rcases ckPairsList_conflict hvok.2 i1 i2 hi1 hi2 hlt_i with ⟨pw, hpw⟩
            exact ckPairOk_false hm hd1 hlt1 hlt2 G hxy hyx hno S hS hpw hadj1 hadj2
          · rcases ckPairsList_conflict hvok.2 i2 i1 hi2 hi1 (by omega) with ⟨pw, hpw⟩
            exact ckPairOk_false hm hd1 hlt2 hlt1 G hxy hyx hno S hS hpw hadj2 hadj1
        -- Update invariant from used0 to vSt.2!
        apply ih vSt.2 (saved0 + (vs.length - 1))
        · intro c hc; rw [hvSt_bits c, Bool.or_eq_true, decide_eq_true_eq] at hc
          rcases hc with h1 | h2
          · exact hsub0 c h1
          · exact hvs_in_U c h2
        · have hU_new : (U.filter fun c => vSt.2.testBit c = true) =
              (U.filter fun c => used0.testBit c = true) ∪ vs.toFinset := by
            ext c; simp only [Finset.mem_filter, Finset.mem_union, List.mem_toFinset]
            rw [hvSt_bits c, Bool.or_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨hcU, h1 | h2⟩
              · exact Or.inl ⟨hcU, h1⟩
              · exact Or.inr h2
            · rintro (⟨hcU, h1⟩ | h2)
              · exact ⟨hcU, Or.inl h1⟩
              · exact ⟨hvs_in_U c h2, Or.inr h2⟩
          have hU_disj : Disjoint (U.filter fun c => used0.testBit c = true) vs.toFinset := by
            rw [Finset.disjoint_left]
            intro c hc1 hc2
            simp only [Finset.mem_filter] at hc1
            simp only [List.mem_toFinset] at hc2
            have := (hvs_all c hc2).2; rw [hc1.2] at this; cases this
          have hI_new : (I.filter fun c => vSt.2.testBit c = true) =
              (I.filter fun c => used0.testBit c = true) ∪ (I.filter fun c => decide (c ∈ vs) = true) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_union, decide_eq_true_eq]
            rw [hvSt_bits c, Bool.or_eq_true, decide_eq_true_eq]
            tauto
          have hI_card_new : (I.filter fun c => vSt.2.testBit c = true).card ≤
              (I.filter fun c => used0.testBit c = true).card + 1 := by
            rw [hI_new]
            calc ((I.filter fun c => used0.testBit c = true) ∪ (I.filter fun c => decide (c ∈ vs) = true)).card
              _ ≤ (I.filter fun c => used0.testBit c = true).card + (I.filter fun c => decide (c ∈ vs) = true).card :=
                  Finset.card_union_le _ _
              _ ≤ (I.filter fun c => used0.testBit c = true).card + 1 := by omega
          rw [hU_new, Finset.card_union_of_disjoint hU_disj, List.toFinset_card_of_nodup hvs_nd]
          omega
        · exact hok
    rw [Bool.and_eq_true, decide_eq_true_eq] at hchk
    set r := cliques.foldl (fun (st : Bool × ℕ × ℕ) cl =>
      if !st.1 then st
      else
        let vs := cl.1
        let pwits := cl.2
        if vs.length < 2 then (false, st.2.1, st.2.2)
        else
          let vSt := vs.foldl (fun (vst : Bool × ℕ) c =>
            if !vst.1 then vst
            else if survMask.testBit c && !(vst.2.testBit c) then (true, vst.2 ||| (1 <<< c))
            else (false, vst.2)) (true, st.2.1)
          if !vSt.1 || !ckPairsList m L sm vs pwits then (false, vSt.2, st.2.2)
          else (true, vSt.2, st.2.2 + (vs.length - 1))) (true, 0, 0)
    have hinv_end := hfold cliques 0 0 (fun _ h => by simp at h) (by simp) hchk.1
    change r.2.2 + (I.filter fun c => r.2.1.testBit c = true).card ≤
      (U.filter fun c => r.2.1.testBit c = true).card at hinv_end
    -- Split I into (used) and (unused), and U into (used) and (unused)!
    have hsplit : ∀ T : Finset ℕ,
        (T.filter fun c => r.2.1.testBit c = true).card +
        (T.filter fun c => ¬ (r.2.1.testBit c = true)).card = T.card := by
      intro T
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hI_split := hsplit I
    have hU_split := hsplit U
    have hunused_le : (I.filter fun c => ¬ (r.2.1.testBit c = true)).card ≤
                      (U.filter fun c => ¬ (r.2.1.testBit c = true)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hI_sub)
    have hI_le : I.card ≤ U.card - r.2.2 := by omega
    have hchk2 : 2 * L + nU - r.2.2 ≤ B := hchk.2
    omega

/-! ### Part 4: Dihedral Canonicalization, `{2..d+1}`-Freeness, and `genCanonOrbits` Completeness -/

lemma attS_dfree {m d : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d)
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (hxy : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + d), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (j : Fin (m + d)) (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ d + 1)
    (hj1 : G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr j))
    (hj2 : G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr ⟨(j.val + t) % (m + d), Nat.mod_lt _ (by omega)⟩)) :
    False := by
  let L := m + d
  have hL : 0 < L := by omega
  set k := L - t + 1
  have hk_lo : m ≤ k := by omega
  have hk_hi : k < L := by omega
  set j2 := (j.val + t) % L
  set a := arcVerts (2 * L) (2 * j2 + 1) (2 * j.val + 1) false
  have hal : arcLen (2 * L) (2 * j2 + 1) (2 * j.val + 1) false = 2 * (L - t) := by
    unfold arcLen; simp only [Bool.false_eq_true, ↓reduceIte]
    have hj2_eq : (2 * j.val + 1 + 2 * L - (2 * j2 + 1)) % (2 * L) = 2 * (L - t) := by
      by_cases hwrap : j.val + t < L
      · have hj2v : j2 = j.val + t := Nat.mod_eq_of_lt hwrap
        rw [hj2v, show 2 * j.val + 1 + 2 * L - (2 * (j.val + t) + 1) = 2 * (L - t) by omega]
        exact Nat.mod_eq_of_lt (by omega)
      · have hj2v : j2 = j.val + t - L := by
          dsimp only [j2]
          rw [show j.val + t = (j.val + t - L) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hj2v, show 2 * j.val + 1 + 2 * L - (2 * (j.val + t - L) + 1) = 2 * (L - t) + 2 * L by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hj2_eq
  set vtx : Fin (L + 1) ⊕ Fin L := Sum.inl ⟨L, by omega⟩
  set vs : List (Fin (L + 1) ⊕ Fin L) := vtx :: a.map (cycVert L hL)
  have hvs_len : vs.length = 2 * k := by simp [vs, a, arcVerts_length, hal]; omega
  have hvs_nd : vs.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, (arcVerts_nodup (by omega) false).map_on (fun u hu v hv h =>
      cycVert_inj hL (arcVerts_lt (by omega) false hu) (arcVerts_lt (by omega) false hv) h)⟩
    intro hmem; rcases List.mem_map.mp hmem with ⟨u, _, hu⟩; exact cycVert_ne_v hL u hu
  apply hno k hk_lo hk_hi
  apply cycle_of_list G (2 * k) (by omega) vs hvs_len hvs_nd
  intro i
  by_cases hi0 : i.val = 0
  · have hnext : (i.val + 1) % (2 * k) = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hnext]
    simp only [vs, hi0, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
    rw [arcVerts_first (by omega) (by have := Nat.mod_lt (j.val + t) hL; omega) false,
        cycVert_2q1 hL (Nat.mod_lt _ hL)]
    exact hj2
  · by_cases hlast : i.val = 2 * k - 1
    · have h0 : (i.val + 1) % (2 * k) = 0 := by rw [show i.val + 1 = 2 * k by omega]; exact Nat.mod_self _
      have hi1 : i.val = (2 * (L - t)) + 1 := by omega
      simp only [h0]
      simp only [vs, hi1, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
      simp only [← hal]
      rw [arcVerts_last (by omega) (by have := Nat.mod_lt (j.val + t) hL; omega) (by omega) false,
          cycVert_2q1 hL j.isLt]
      exact hj1.symm
    · have hnext : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [vs, hnext]
      have h1 : vs[i.val]'(by omega) = cycVert L hL (a[i.val - 1]'(by simp [a, arcVerts_length, hal]; omega)) := by
        simp only [vs]; rw [getElem_cons_sub _ _ _ (by omega), List.getElem_map]
      have h2 : vs[i.val + 1]'(by omega) = cycVert L hL (a[(i.val - 1) + 1]'(by simp [a, arcVerts_length, hal]; omega)) := by
        simp only [vs]; rw [getElem_cons_sub _ _ _ (by omega), List.getElem_map]
        congr 2; omega
      rw [h1, h2]
      exact arcVerts_step_adj hL G hxy hyx (2 * j2 + 1) (2 * j.val + 1) false (i.val - 1) (by simp [a, arcVerts_length, hal]; omega)

def rotEquiv (L s : ℕ) (hL : 0 < L) : (Fin (L + 1) ⊕ Fin L) ≃ (Fin (L + 1) ⊕ Fin L) where
  toFun := fun x => match x with
    | Sum.inl i => if h : i.val < L then Sum.inl ⟨(i.val + s) % L, by have := Nat.mod_lt (i.val + s) hL; omega⟩ else Sum.inl ⟨L, by omega⟩
    | Sum.inr j => Sum.inr ⟨(j.val + s) % L, Nat.mod_lt _ hL⟩
  invFun := fun x => match x with
    | Sum.inl i => if h : i.val < L then Sum.inl ⟨(i.val + (L - s % L)) % L, by have := Nat.mod_lt (i.val + (L - s % L)) hL; omega⟩ else Sum.inl ⟨L, by omega⟩
    | Sum.inr j => Sum.inr ⟨(j.val + (L - s % L)) % L, Nat.mod_lt _ hL⟩
  left_inv := by
    have hinv : ∀ a < L, ((a + s) % L + (L - s % L)) % L = a := by
      intro a ha
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hdm := (Nat.div_add_mod s L).symm
      have hr := Nat.mod_lt s hL
      rw [show a + s + (L - s % L) = a + L * (s / L + 1) by rw [Nat.mul_add, mul_one]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    rintro (i | j)
    · by_cases hi : i.val < L
      · simp only [hi, ↓reduceDIte, Nat.mod_lt _ hL]; exact congrArg Sum.inl (Fin.ext (hinv i.val hi))
      · simp only [hi, ↓reduceDIte, lt_irrefl L]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · simp only; exact congrArg Sum.inr (Fin.ext (hinv j.val j.isLt))
  right_inv := by
    have hinv : ∀ a < L, ((a + (L - s % L)) % L + s) % L = a := by
      intro a ha
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hdm := (Nat.div_add_mod s L).symm
      have hr := Nat.mod_lt s hL
      rw [show a + (L - s % L) + s = a + L * (s / L + 1) by rw [Nat.mul_add, mul_one]; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    rintro (i | j)
    · by_cases hi : i.val < L
      · simp only [hi, ↓reduceDIte, Nat.mod_lt _ hL]; exact congrArg Sum.inl (Fin.ext (hinv i.val hi))
      · simp only [hi, ↓reduceDIte, lt_irrefl L]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · simp only; exact congrArg Sum.inr (Fin.ext (hinv j.val j.isLt))

def revEquiv (L : ℕ) (hL : 0 < L) : (Fin (L + 1) ⊕ Fin L) ≃ (Fin (L + 1) ⊕ Fin L) where
  toFun := fun x => match x with
    | Sum.inl i => if h : i.val < L then Sum.inl ⟨(L - i.val) % L, by have := Nat.mod_lt (L - i.val) hL; omega⟩ else Sum.inl ⟨L, by omega⟩
    | Sum.inr j => Sum.inr ⟨L - 1 - j.val, by omega⟩
  invFun := fun x => match x with
    | Sum.inl i => if h : i.val < L then Sum.inl ⟨(L - i.val) % L, by have := Nat.mod_lt (L - i.val) hL; omega⟩ else Sum.inl ⟨L, by omega⟩
    | Sum.inr j => Sum.inr ⟨L - 1 - j.val, by omega⟩
  left_inv := by
    have hinv : ∀ a < L, (L - (L - a) % L) % L = a := by
      intro a ha
      by_cases ha0 : a = 0
      · subst ha0; simp
      · rw [Nat.mod_eq_of_lt (by omega : L - a < L), show L - (L - a) = a by omega, Nat.mod_eq_of_lt ha]
    rintro (i | j)
    · by_cases hi : i.val < L
      · simp only [hi, ↓reduceDIte, Nat.mod_lt _ hL]; exact congrArg Sum.inl (Fin.ext (hinv i.val hi))
      · simp only [hi, ↓reduceDIte, lt_irrefl L]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · simp only; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv := by
    have hinv : ∀ a < L, (L - (L - a) % L) % L = a := by
      intro a ha
      by_cases ha0 : a = 0
      · subst ha0; simp
      · rw [Nat.mod_eq_of_lt (by omega : L - a < L), show L - (L - a) = a by omega, Nat.mod_eq_of_lt ha]
    rintro (i | j)
    · by_cases hi : i.val < L
      · simp only [hi, ↓reduceDIte, Nat.mod_lt _ hL]; exact congrArg Sum.inl (Fin.ext (hinv i.val hi))
      · simp only [hi, ↓reduceDIte, lt_irrefl L]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · simp only; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

lemma rotMask_testBit (L sm s j : ℕ) (hL : 0 < L) :
    (rotMask L sm s).testBit j = decide (∃ i < L, sm.testBit i = true ∧ (i + s) % L = j) := by
  unfold rotMask
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun a i => if sm.testBit i then a ||| (1 <<< ((i + s) % L)) else a) acc).testBit j =
        (acc.testBit j || decide (∃ i ∈ l, sm.testBit i = true ∧ (i + s) % L = j)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons i is ih =>
      intro acc; rw [List.foldl_cons, ih]
      by_cases hb : sm.testBit i = true
      · simp only [hb, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hj : j = (i + s) % L
        · subst hj; simp [hb]
        · have htb : (decide (j ≥ (i + s) % L) && (1 : ℕ).testBit (j - (i + s) % L)) = false := by
            by_cases hle : j ≥ (i + s) % L
            · rcases Nat.exists_eq_succ_of_ne_zero (by omega : j - (i + s) % L ≠ 0) with ⟨k, hk⟩
              simp [hle, hk, Nat.testBit_succ]
            · simp [hle]
          rw [htb]; simp [Ne.symm hj]
      · simp [hb]
  rw [hfold]; simp [List.mem_range]

lemma revMask_testBit (L sm j : ℕ) :
    (revMask L sm).testBit j = decide (∃ i < L, sm.testBit i = true ∧ L - 1 - i = j) := by
  unfold revMask
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun a i => if sm.testBit i then a ||| (1 <<< (L - 1 - i)) else a) acc).testBit j =
        (acc.testBit j || decide (∃ i ∈ l, sm.testBit i = true ∧ L - 1 - i = j)) := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons i is ih =>
      intro acc; rw [List.foldl_cons, ih]
      by_cases hb : sm.testBit i = true
      · simp only [hb, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hj : j = L - 1 - i
        · subst hj; simp [hb]
        · have htb : (decide (j ≥ L - 1 - i) && (1 : ℕ).testBit (j - (L - 1 - i))) = false := by
            by_cases hle : j ≥ L - 1 - i
            · rcases Nat.exists_eq_succ_of_ne_zero (by omega : j - (L - 1 - i) ≠ 0) with ⟨k, hk⟩
              simp [hle, hk, Nat.testBit_succ]
            · simp [hle]
          rw [htb]; simp [Ne.symm hj]
      · simp [hb]
  rw [hfold]; simp [List.mem_range]

lemma rotMask_rotMask (L sm s1 s2 : ℕ) (hL : 0 < L) :
    rotMask L (rotMask L sm s1) s2 = rotMask L sm (s1 + s2) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [rotMask_testBit _ _ _ _ hL, rotMask_testBit _ _ _ _ hL]
  simp only [decide_eq_decide]
  constructor
  · rintro ⟨i, hi, htb, hj⟩
    rw [rotMask_testBit _ _ _ _ hL, decide_eq_true_eq] at htb
    rcases htb with ⟨i0, hi0, htb0, rfl⟩
    refine ⟨i0, hi0, htb0, ?_⟩
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc] at hj; exact hj
  · rintro ⟨i0, hi0, htb0, hj⟩
    refine ⟨(i0 + s1) % L, Nat.mod_lt _ hL, ?_, ?_⟩
    · rw [rotMask_testBit _ _ _ _ hL, decide_eq_true_eq]; exact ⟨i0, hi0, htb0, rfl⟩
    · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]; exact hj

lemma revMask_rotMask (L sm s : ℕ) (hL : 0 < L) :
    revMask L (rotMask L sm s) = rotMask L (revMask L sm) (L - s % L) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [revMask_testBit, rotMask_testBit _ _ _ _ hL]
  simp only [decide_eq_decide]
  have harith : ∀ i < L, L - 1 - (i + s) % L = (L - 1 - i + (L - s % L)) % L := by
    intro i hi
    set r := s % L
    have hr : r < L := Nat.mod_lt s hL
    have h1 : (i + s) % L = (i + r) % L := by
      rw [Nat.add_mod i s L, Nat.add_mod i r L, Nat.mod_eq_of_lt hr]
    rw [h1]
    by_cases hlt : i + r < L
    · rw [Nat.mod_eq_of_lt hlt,
          show L - 1 - i + (L - r) = (L - 1 - (i + r)) + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show i + r = (i + r - L) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show L - 1 - i + (L - r) = L - 1 - (i + r - L) by omega,
          Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro ⟨i, hi, htb, rfl⟩
    rw [rotMask_testBit _ _ _ _ hL, decide_eq_true_eq] at htb
    rcases htb with ⟨i0, hi0, htb0, rfl⟩
    refine ⟨L - 1 - i0, by omega, ?_, (harith i0 hi0).symm⟩
    rw [revMask_testBit, decide_eq_true_eq]; exact ⟨i0, hi0, htb0, rfl⟩
  · rintro ⟨i, hi, htb, rfl⟩
    rw [revMask_testBit, decide_eq_true_eq] at htb
    rcases htb with ⟨i0, hi0, htb0, rfl⟩
    refine ⟨(i0 + s) % L, Nat.mod_lt _ hL, ?_, harith i0 hi0⟩
    rw [rotMask_testBit _ _ _ _ hL, decide_eq_true_eq]; exact ⟨i0, hi0, htb0, rfl⟩

lemma revMask_revMask (L sm : ℕ) (hsm : ∀ i, L ≤ i → sm.testBit i = false) :
    revMask L (revMask L sm) = sm := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [revMask_testBit]
  by_cases hj : j < L
  · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, htb, rfl⟩
      rw [revMask_testBit, decide_eq_true_eq] at htb
      rcases htb with ⟨i0, hi0, htb0, rfl⟩
      have : L - 1 - (L - 1 - i0) = i0 := by omega
      rw [this]; exact htb0
    · intro htb
      refine ⟨L - 1 - j, by omega, ?_, by omega⟩
      rw [revMask_testBit, decide_eq_true_eq]; exact ⟨j, hj, htb, rfl⟩
  · rw [hsm j (by omega)]
    simp only [decide_eq_false_iff_not]; rintro ⟨i, hi, _, rfl⟩; omega

lemma isCanonMask_bit0 {L sm : ℕ} (hL : 0 < L) (hpos : 0 < sm)
    (hbound : ∀ i, L ≤ i → sm.testBit i = false)
    (hcan : isCanonMask L sm = true) : sm.testBit 0 = true := by
  by_contra h0
  simp only [Bool.not_eq_true] at h0
  have hev : sm % 2 = 0 := by
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at h0; omega
  have hle : sm ≤ rotMask L sm (L - 1) := by
    unfold isCanonMask at hcan
    have h := List.all_eq_true.mp hcan (L - 1) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at h; exact h.1
  have hrot_eq : rotMask L sm (L - 1) = sm / 2 := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [rotMask_testBit _ _ _ _ hL, Nat.testBit_div_two]
    by_cases hj : j + 1 < L
    · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨i, hi, htb, heq⟩
        have hi0 : i ≠ 0 := by intro h; subst h; rw [h0] at htb; cases htb
        have : (i + (L - 1)) % L = i - 1 := by
          rw [show i + (L - 1) = (i - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this] at heq; have : i = j + 1 := by omega
        subst this; exact htb
      · intro htb
        refine ⟨j + 1, hj, htb, ?_⟩
        rw [show j + 1 + (L - 1) = j + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [hbound (j + 1) (by omega), decide_eq_false_iff_not]
      rintro ⟨i, hi, htb, heq⟩
      have hi0 : i ≠ 0 := by intro h; subst h; rw [h0] at htb; cases htb
      have : (i + (L - 1)) % L = i - 1 := by
        rw [show i + (L - 1) = (i - 1) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  omega

lemma genDfreeAux_mem (L d W0 : ℕ) (hL : 0 < L) (hdL : d + 1 ≤ L) :
    ∀ (fuel pos sz acc : ℕ) (sm : ℕ),
      pos + fuel ≥ L + 1 →
      pos ≤ L →
      isCanonMask L sm = true →
      (∀ i, L ≤ i → sm.testBit i = false) →
      (∀ i < pos, acc.testBit i = sm.testBit i) →
      (∀ i ≥ pos, acc.testBit i = false) →
      sz = ((List.range pos).filter fun i => sm.testBit i).length →
      W0 = ((List.range L).filter fun i => sm.testBit i).length →
      (∀ i < L, sm.testBit i = true → ∀ t, 2 ≤ t → t ≤ d + 1 → sm.testBit ((i + t) % L) = false) →
      sm ∈ genDfreeAux L d W0 fuel pos sz acc := by
  intro fuel
  induction fuel with
  | zero => intro pos _ _ _ h1 h2; omega
  | succ fuel ih =>
    intro pos sz acc sm hfuel hpos hcan hbd hpre hpost hsz hW0 hdf
    unfold genDfreeAux
    by_cases hszW : sz == W0
    · simp only [hszW, ↓reduceIte]
      simp only [beq_iff_eq] at hszW
      have hrem0 : ∀ i, pos ≤ i → i < L → sm.testBit i = false := by
        -- Since count in [0, pos) equals count in [0, L), all bits in [pos, L) are false!
        have hsplit : (List.range L).filter (fun i => sm.testBit i) =
            (List.range pos).filter (fun i => sm.testBit i) ++
            ((List.range (L - pos)).map (pos + ·)).filter (fun i => sm.testBit i) := by
          rw [← List.filter_append]
          congr 1
          have : L = pos + (L - pos) := by omega
          conv_lhs => rw [this]
          rw [List.range_add]
        have hlen := congrArg List.length hsplit
        simp only [List.length_append] at hlen
        have hnil : (((List.range (L - pos)).map (pos + ·)).filter fun i => sm.testBit i) = [] :=
          List.eq_nil_of_length_eq_zero (by omega)
        intro i hi1 hi2
        by_contra ht; simp only [Bool.not_eq_false] at ht
        have hmem : i ∈ (((List.range (L - pos)).map (pos + ·)).filter fun i => sm.testBit i) := by
          simp only [List.mem_filter, List.mem_map, List.mem_range]
          exact ⟨⟨i - pos, by omega, by omega⟩, ht⟩
        rw [hnil] at hmem; cases hmem
      have heq : acc = sm := by
        apply Nat.eq_of_testBit_eq; intro i
        by_cases h1 : i < pos
        · exact hpre i h1
        · rw [hpost i (by omega)]
          by_cases h2 : i < L
          · exact (hrem0 i (by omega) h2).symm
          · exact (hbd i (by omega)).symm
      subst heq; simp [hcan]
    · simp only [hszW]
      have hlt_L : pos < L := by
        by_contra hge
        have : pos = L := by omega
        subst this; simp [hsz, hW0] at hszW
      have hcnt_le : sz + (L - pos) ≥ W0 := by
        have hsplit : (List.range L).filter (fun i => sm.testBit i) =
            (List.range pos).filter (fun i => sm.testBit i) ++
            ((List.range (L - pos)).map (pos + ·)).filter (fun i => sm.testBit i) := by
          rw [← List.filter_append]; congr 1
          conv_lhs => rw [show L = pos + (L - pos) by omega]
          rw [List.range_add]
        have hlen := congrArg List.length hsplit
        simp only [List.length_append] at hlen
        have hle := List.length_filter_le (p := fun i => sm.testBit i) ((List.range (L - pos)).map (pos + ·))
        simp only [List.length_map, List.length_range] at hle; omega
      have hcond_f : (pos ≥ L || sz + (L - pos) < W0) = false := by simp; omega
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
      by_cases hbit : sm.testBit pos = true
      · -- Check (acc &&& dfreeForbMask L d pos) == 0!
        have hand0 : (acc &&& dfreeForbMask L d pos) = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
          by_cases hi : i < pos
          · rw [hpre i hi]
            by_cases hsi : sm.testBit i = true
            · right
              unfold dfreeForbMask
              have hfl : ∀ (l : List ℕ) (a : ℕ),
                  (l.foldl (fun x j => x ||| (1 <<< ((pos + (j + 2)) % L)) ||| (1 <<< ((pos + L - (j + 2)) % L))) a).testBit i =
                    (a.testBit i || decide (∃ j ∈ l, (pos + (j + 2)) % L = i ∨ (pos + L - (j + 2)) % L = i)) := by
                intro l; induction l with
                | nil => intro a; simp
                | cons j js ihj =>
                  intro a; rw [List.foldl_cons, ihj]
                  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, List.mem_cons]
                  have h1 : (decide (i ≥ (pos + (j + 2)) % L) && (1 : ℕ).testBit (i - (pos + (j + 2)) % L)) =
                      decide ((pos + (j + 2)) % L = i) := by
                    by_cases heq : (pos + (j + 2)) % L = i
                    · subst heq; simp
                    · simp only [heq, decide_false]
                      by_cases hle : i ≥ (pos + (j + 2)) % L
                      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - (pos + (j + 2)) % L ≠ 0) with ⟨k, hk⟩
                        simp [hle, hk, Nat.testBit_succ]
                      · simp [hle]
                  have h2 : (decide (i ≥ (pos + L - (j + 2)) % L) && (1 : ℕ).testBit (i - (pos + L - (j + 2)) % L)) =
                      decide ((pos + L - (j + 2)) % L = i) := by
                    by_cases heq : (pos + L - (j + 2)) % L = i
                    · subst heq; simp
                    · simp only [heq, decide_false]
                      by_cases hle : i ≥ (pos + L - (j + 2)) % L
                      · rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - (pos + L - (j + 2)) % L ≠ 0) with ⟨k, hk⟩
                        simp [hle, hk, Nat.testBit_succ]
                      · simp [hle]
                  rw [h1, h2]
                  cases a.testBit i <;> by_cases c1 : (pos + (j + 2)) % L = i <;>
                    by_cases c2 : (pos + L - (j + 2)) % L = i <;> simp [c1, c2]
              rw [hfl]; simp only [Nat.zero_testBit, Bool.false_or, decide_eq_false_iff_not]
              rintro ⟨j, hj, hmod1 | hmod2⟩
              · rw [List.mem_range] at hj
                have hf := hdf pos hlt_L hbit (j + 2) (by omega) (by omega)
                rw [hmod1, hsi] at hf; cases hf
              · rw [List.mem_range] at hj
                have hf := hdf i (by omega) hsi (j + 2) (by omega) (by omega)
                have hback : (i + (j + 2)) % L = pos := by
                  rw [← hmod2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  by_cases hle : j + 2 ≤ pos + L
                  · rw [show pos + L - (j + 2) + (j + 2) = pos + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_L]
                  · omega
                rw [hback, hbit] at hf; cases hf
            · left; simp [hsi]
          · left; exact hpost i (by omega)
        simp only [hand0, beq_self_eq_true, ↓reduceIte]
        apply List.mem_append_right
        apply ih (pos + 1) (sz + 1) (acc ||| (1 <<< pos)) sm (by omega) (by omega) hcan hbd _ _ _ hW0 hdf
        · intro i hi
          simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hip : i = pos
          · subst hip; simp [hbit]
          · have hlt : i < pos := by omega
            simp [show ¬ (pos ≤ i) by omega, hpre i hlt]
        · intro i hi
          simp only [Nat.testBit_or, Nat.testBit_shiftLeft, hpost i (by omega), Bool.false_or]
          have hpos_le : pos ≤ i := by omega
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - pos ≠ 0) with ⟨k, hk⟩
          simp [hpos_le, hk, Nat.testBit_succ]
        · rw [List.range_succ, List.filter_append]; simp [hbit, hsz]
      · simp only [Bool.not_eq_true] at hbit
        have hmem_b0 : sm ∈ genDfreeAux L d W0 fuel (pos + 1) sz acc := by
          apply ih (pos + 1) sz acc sm (by omega) (by omega) hcan hbd _ _ _ hW0 hdf
          · intro i hi
            by_cases hip : i = pos
            · rw [hip, hpost pos (le_refl pos), hbit]
            · exact hpre i (by omega)
          · intro i hi; exact hpost i (by omega)
          · rw [List.range_succ, List.filter_append]; simp [hbit, hsz]
        split_ifs
        · exact List.mem_append_left _ hmem_b0
        · exact hmem_b0

lemma twoChordCliqueCoverEngine_proof : TwoChordCliqueCoverEngine := by
  intro hCC m d W0 B hm hd1 hd2 hW0 certs hall L G hbip hxy hyx hno S hScard
  have hL : 0 < L := by omega
  set sm0 := maskOfFinset S
  -- Pull back G along an equivalence e ∈ {rotEquiv s, revEquiv ∘ rotEquiv s}
  have hpull_ok : ∀ (e : (Fin (L + 1) ⊕ Fin L) ≃ (Fin (L + 1) ⊕ Fin L)),
      (∀ u v, (G.comap e).Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
      (∀ i : Fin L, (G.comap e).Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
      (∀ i : Fin L, (G.comap e).Adj (Sum.inr i)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) hL; omega⟩)) →
      (∀ p : Fin L × Fin L, ∃ q : Fin L × Fin L,
        e (Sum.inl ⟨p.1.val, by omega⟩) = Sum.inl ⟨q.1.val, by omega⟩ ∧ e (Sum.inr p.2) = Sum.inr q.2) →
      (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin L × Fin L => (G.comap e).Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ∧
      (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G.comap e)) := by
    intro e _ _ _ hpres
    refine ⟨?_, ?_⟩
    · -- Bijection on Fin L × Fin L
      let f : Fin L × Fin L → Fin L × Fin L := fun p => Classical.choose (hpres p)
      have hf : ∀ p, e (Sum.inl ⟨p.1.val, by omega⟩) = Sum.inl ⟨(f p).1.val, by omega⟩ ∧
                     e (Sum.inr p.2) = Sum.inr (f p).2 := fun p => Classical.choose_spec (hpres p)
      symm
      apply Finset.card_bij (fun p _ => f p)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj] at hp ⊢
        rw [(hf p).1, (hf p).2] at hp; exact hp
      · intro a _ b _ hab
        have h1 : e (Sum.inl ⟨a.1.val, by omega⟩) = e (Sum.inl ⟨b.1.val, by omega⟩) := by
          rw [(hf a).1, (hf b).1]; simp [hab]
        have h2 : e (Sum.inr a.2) = e (Sum.inr b.2) := by
          rw [(hf a).2, (hf b).2]; simp [hab]
        have ha1 := congrArg Fin.val (Sum.inl.inj (e.injective h1)); dsimp at ha1
        have ha2 := Sum.inr.inj (e.injective h2)
        exact Prod.ext (Fin.ext ha1) ha2
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp (by
          intro a b hab
          have h1 : e (Sum.inl ⟨a.1.val, by omega⟩) = e (Sum.inl ⟨b.1.val, by omega⟩) := by
            rw [(hf a).1, (hf b).1]; simp [hab]
          have h2 : e (Sum.inr a.2) = e (Sum.inr b.2) := by
            rw [(hf a).2, (hf b).2]; simp [hab]
          exact Prod.ext (Fin.ext (by have := congrArg Fin.val (Sum.inl.inj (e.injective h1)); simpa using this))
                         (Sum.inr.inj (e.injective h2)))
        rcases hbij.2 q with ⟨p, rfl⟩
        refine ⟨p, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.comap_adj]
        rw [(hf p).1, (hf p).2]; exact hq
    · intro k hk1 hk2 ⟨emb⟩
      apply hno k hk1 hk2
      exact ⟨(SimpleGraph.Iso.comap e G).toCopy.comp emb⟩
  -- Build the finite list of 2*L dihedral transforms and pick the minimum mask!
  let cands : List (Bool × ℕ) := (List.range L).map (fun s => (false, s)) ++ (List.range L).map (fun s => (true, s))
  let maskOfCand : Bool × ℕ → ℕ := fun p => if p.1 then rotMask L (revMask L sm0) p.2 else rotMask L sm0 p.2
  have hcands_ne : cands.toFinset.Nonempty := by
    refine ⟨(false, 0), List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_range.mpr hL, rfl⟩))⟩
  obtain ⟨best, hbest_mem, hbest_min⟩ := Finset.exists_min_image cands.toFinset maskOfCand hcands_ne
  set sm := maskOfCand best
  -- Define the equivalence e : (Fin (L+1) ⊕ Fin L) ≃ (Fin (L+1) ⊕ Fin L) realizing sm!
  -- Specifically: if best = (false, s), we want G' = G.comap (rotEquiv L (L - s % L)) so S' = { (j + s) % L | j ∈ S }!
  -- If best = (true, s), we want G' = G.comap ((rotEquiv L (L - s % L)).trans (revEquiv L)) so S' = { (L - 1 - j + s) % L | j ∈ S }!
  let e : (Fin (L + 1) ⊕ Fin L) ≃ (Fin (L + 1) ⊕ Fin L) :=
    if best.1 then (rotEquiv L (L - best.2 % L) hL).trans (revEquiv L hL)
    else rotEquiv L (L - best.2 % L) hL
  set G' := G.comap e
  have hG'_bip : ∀ u v, G'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v huv; simp only [G', SimpleGraph.comap_adj] at huv
    have hlr : ∀ x : Fin (L + 1) ⊕ Fin L, (e x).isLeft = x.isLeft ∧ (e x).isRight = x.isRight := by
      intro x
      have hrot : ∀ (s : ℕ) (y : Fin (L + 1) ⊕ Fin L),
          (rotEquiv L s hL y).isLeft = y.isLeft ∧ (rotEquiv L s hL y).isRight = y.isRight := by
        intro s y; rcases y with i | j
        · by_cases hi : i.val < L
          · have h1 : rotEquiv L s hL (Sum.inl i) = Sum.inl ⟨(i.val + s) % L, by have := Nat.mod_lt (i.val + s) hL; omega⟩ := by
              change (if h : i.val < L then _ else _) = _; rw [dif_pos hi]
            rw [h1]; simp
          · have h1 : rotEquiv L s hL (Sum.inl i) = Sum.inl ⟨L, by omega⟩ := by
              change (if h : i.val < L then _ else _) = _; rw [dif_neg hi]
            rw [h1]; simp
        · have h1 : rotEquiv L s hL (Sum.inr j) = Sum.inr ⟨(j.val + s) % L, Nat.mod_lt _ hL⟩ := rfl
          rw [h1]; simp
      have hrev : ∀ (y : Fin (L + 1) ⊕ Fin L),
          (revEquiv L hL y).isLeft = y.isLeft ∧ (revEquiv L hL y).isRight = y.isRight := by
        intro y; rcases y with i | j
        · by_cases hi : i.val < L
          · have h1 : revEquiv L hL (Sum.inl i) = Sum.inl ⟨(L - i.val) % L, by have := Nat.mod_lt (L - i.val) hL; omega⟩ := by
              change (if h : i.val < L then _ else _) = _; rw [dif_pos hi]
            rw [h1]; simp
          · have h1 : revEquiv L hL (Sum.inl i) = Sum.inl ⟨L, by omega⟩ := by
              change (if h : i.val < L then _ else _) = _; rw [dif_neg hi]
            rw [h1]; simp
        · have h1 : revEquiv L hL (Sum.inr j) = Sum.inr ⟨L - 1 - j.val, by omega⟩ := rfl
          rw [h1]; simp
      dsimp [e]; split_ifs
      · simp only [Equiv.trans_apply, (hrev _).1, (hrev _).2, (hrot _ _).1, (hrot _ _).2, and_self]
      · exact hrot _ _
    have hb := hbip (e u) (e v) huv
    rw [(hlr u).1, (hlr u).2, (hlr v).1, (hlr v).2] at hb; exact hb
  have hG'_xy : ∀ i : Fin L, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i) := by
    intro i; simp only [G', SimpleGraph.comap_adj]
    dsimp [e]; split_ifs
    · have hl : revEquiv L hL (rotEquiv L (L - best.2 % L) hL (Sum.inl ⟨i.val, by omega⟩)) =
          Sum.inl ⟨(L - (i.val + (L - best.2 % L)) % L) % L, by have := Nat.mod_lt (L - (i.val + (L - best.2 % L)) % L) hL; omega⟩ := by
        change revEquiv L hL (if h : i.val < L then _ else _) = _
        rw [dif_pos i.isLt]
        change (if h : (i.val + (L - best.2 % L)) % L < L then _ else _) = _
        rw [dif_pos (Nat.mod_lt _ hL)]
      have hr : revEquiv L hL (rotEquiv L (L - best.2 % L) hL (Sum.inr i)) =
          Sum.inr ⟨L - 1 - (i.val + (L - best.2 % L)) % L, by have := Nat.mod_lt (i.val + (L - best.2 % L)) hL; omega⟩ := rfl
      rw [Equiv.trans_apply, Equiv.trans_apply, hl, hr]
      set a := (i.val + (L - best.2 % L)) % L
      have ha : a < L := Nat.mod_lt _ hL
      have hinst := hyx ⟨L - 1 - a, by omega⟩
      have hmod : (L - 1 - a + 1) % L = (L - a) % L := by congr 1; omega
      have hinst2 : G.Adj (Sum.inl ⟨(L - a) % L, by have := Nat.mod_lt (L - a) hL; omega⟩) (Sum.inr ⟨L - 1 - a, by omega⟩) := by
        convert hinst.symm using 2; exact Fin.ext (by dsimp; exact hmod.symm)
      exact hinst2
    · have hl : rotEquiv L (L - best.2 % L) hL (Sum.inl ⟨i.val, by omega⟩) =
          Sum.inl ⟨(i.val + (L - best.2 % L)) % L, by have := Nat.mod_lt (i.val + (L - best.2 % L)) hL; omega⟩ := by
        change (if h : i.val < L then _ else _) = _; rw [dif_pos i.isLt]
      have hr : rotEquiv L (L - best.2 % L) hL (Sum.inr i) =
          Sum.inr ⟨(i.val + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩ := rfl
      rw [hl, hr]
      exact hxy ⟨(i.val + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩
  have hG'_yx : ∀ i : Fin L, G'.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) hL; omega⟩) := by
    intro i; simp only [G', SimpleGraph.comap_adj]
    dsimp [e]; split_ifs
    · have hr : revEquiv L hL (rotEquiv L (L - best.2 % L) hL (Sum.inr i)) =
          Sum.inr ⟨L - 1 - (i.val + (L - best.2 % L)) % L, by have := Nat.mod_lt (i.val + (L - best.2 % L)) hL; omega⟩ := rfl
      have hl : revEquiv L hL (rotEquiv L (L - best.2 % L) hL (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) hL; omega⟩)) =
          Sum.inl ⟨(L - ((i.val + 1) % L + (L - best.2 % L)) % L) % L, by have := Nat.mod_lt (L - ((i.val + 1) % L + (L - best.2 % L)) % L) hL; omega⟩ := by
        change revEquiv L hL (if h : (i.val + 1) % L < L then _ else _) = _
        rw [dif_pos (Nat.mod_lt _ hL)]
        change (if h : ((i.val + 1) % L + (L - best.2 % L)) % L < L then _ else _) = _
        rw [dif_pos (Nat.mod_lt _ hL)]
      rw [Equiv.trans_apply, Equiv.trans_apply, hr, hl]
      set a := (i.val + (L - best.2 % L)) % L
      have ha : a < L := Nat.mod_lt _ hL
      have hmod : (L - ((i.val + 1) % L + (L - best.2 % L)) % L) % L = L - 1 - a := by
        have hstep : ((i.val + 1) % L + (L - best.2 % L)) % L = (a + 1) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          dsimp [a]; rw [Nat.add_mod ((i.val + (L - best.2 % L)) % L), Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [hstep]
        by_cases hal : a + 1 < L
        · rw [Nat.mod_eq_of_lt hal, show L - (a + 1) = L - 1 - a by omega, Nat.mod_eq_of_lt (by omega)]
        · have haeq : a = L - 1 := by omega
          rw [haeq]; simp [show L - 1 + 1 = L by omega]
      have hinst := hxy ⟨L - 1 - a, by omega⟩
      have hfin : (⟨(L - ((i.val + 1) % L + (L - best.2 % L)) % L) % L, by have := Nat.mod_lt (L - ((i.val + 1) % L + (L - best.2 % L)) % L) hL; omega⟩ : Fin (L + 1)) =
          ⟨L - 1 - a, by omega⟩ := Fin.ext hmod
      rw [hfin]; exact hinst.symm
    · have hr : rotEquiv L (L - best.2 % L) hL (Sum.inr i) =
          Sum.inr ⟨(i.val + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩ := rfl
      have hl : rotEquiv L (L - best.2 % L) hL (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) hL; omega⟩) =
          Sum.inl ⟨((i.val + 1) % L + (L - best.2 % L)) % L, by have := Nat.mod_lt ((i.val + 1) % L + (L - best.2 % L)) hL; omega⟩ := by
        change (if h : (i.val + 1) % L < L then _ else _) = _; rw [dif_pos (Nat.mod_lt _ hL)]
      rw [hr, hl]
      have hmod : ((i.val + 1) % L + (L - best.2 % L)) % L = ((i.val + (L - best.2 % L)) % L + 1) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod ((i.val + (L - best.2 % L)) % L), Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have hinst := hyx ⟨(i.val + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩
      have hfin : (⟨((i.val + 1) % L + (L - best.2 % L)) % L, by have := Nat.mod_lt ((i.val + 1) % L + (L - best.2 % L)) hL; omega⟩ : Fin (L + 1)) =
          ⟨((i.val + (L - best.2 % L)) % L + 1) % L, by have := Nat.mod_lt ((i.val + (L - best.2 % L)) % L + 1) hL; omega⟩ := Fin.ext hmod
      rw [hfin]; exact hinst
  have hG'_pres : ∀ p : Fin L × Fin L, ∃ q : Fin L × Fin L,
      e (Sum.inl ⟨p.1.val, by omega⟩) = Sum.inl ⟨q.1.val, by omega⟩ ∧ e (Sum.inr p.2) = Sum.inr q.2 := by
    intro p; dsimp [e]; split_ifs
    · refine ⟨(⟨(L - (p.1.val + (L - best.2 % L)) % L) % L, Nat.mod_lt _ hL⟩,
               ⟨L - 1 - (p.2.val + (L - best.2 % L)) % L, by have := Nat.mod_lt (p.2.val + (L - best.2 % L)) hL; omega⟩), ?_, ?_⟩
      · rw [Equiv.trans_apply]
        change revEquiv L hL (if h : p.1.val < L then _ else _) = _
        rw [dif_pos p.1.isLt]
        change (if h : (p.1.val + (L - best.2 % L)) % L < L then _ else _) = _
        rw [dif_pos (Nat.mod_lt _ hL)]
      · rfl
    · refine ⟨(⟨(p.1.val + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩,
               ⟨(p.2.val + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩), ?_, ?_⟩
      · change (if h : p.1.val < L then _ else _) = _; rw [dif_pos p.1.isLt]
      · rfl
  rcases hpull_ok e hG'_bip hG'_xy hG'_yx hG'_pres with ⟨heC_eq, hG'_no⟩
  rw [heC_eq]
  set S' : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G'.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
  have hS'_mask : maskOfFinset S' = sm := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [maskOfFinset_testBit]
    dsimp [sm, maskOfCand]
    have hevL : e (Sum.inl ⟨L, by omega⟩) = Sum.inl ⟨L, by omega⟩ := by
      dsimp [e]; split_ifs
      · rw [Equiv.trans_apply]
        change revEquiv L hL (if h : L < L then _ else _) = _
        rw [dif_neg (lt_irrefl L)]
        change (if h : L < L then _ else _) = _
        rw [dif_neg (lt_irrefl L)]
      · change (if h : L < L then _ else _) = _
        rw [dif_neg (lt_irrefl L)]
    by_cases hbest1 : best.1
    · simp only [hbest1, ↓reduceIte, rotMask_testBit _ _ _ _ hL, decide_eq_decide]
      constructor
      · rintro ⟨hj, hmem⟩
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, G', SimpleGraph.comap_adj, hevL] at hmem
        have hr_j : e (Sum.inr ⟨j, hj⟩) = Sum.inr ⟨L - 1 - (j + (L - best.2 % L)) % L, by have := Nat.mod_lt (j + (L - best.2 % L)) hL; omega⟩ := by
          dsimp [e]; rw [if_pos hbest1]; rfl
        rw [hr_j] at hmem
        set a := (j + (L - best.2 % L)) % L
        have ha : a < L := Nat.mod_lt _ hL
        refine ⟨a, ha, ?_, ?_⟩
        · rw [revMask_testBit, decide_eq_true_eq]
          refine ⟨L - 1 - a, by omega, ?_, by omega⟩
          rw [maskOfFinset_testBit, decide_eq_true_eq]
          exact ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
        · dsimp [a]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hdm := (Nat.div_add_mod best.2 L).symm; have hr := Nat.mod_lt best.2 hL
          rw [show j + (L - best.2 % L) + best.2 = j + L * (best.2 / L + 1) by rw [Nat.mul_add, mul_one]; omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      · rintro ⟨i, hi, htb, rfl⟩
        rw [revMask_testBit, decide_eq_true_eq] at htb
        rcases htb with ⟨i0, hi0, htb0, rfl⟩
        rw [maskOfFinset_testBit, decide_eq_true_eq] at htb0
        rcases htb0 with ⟨_, hmem0⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem0
        refine ⟨Nat.mod_lt _ hL, ?_⟩
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, G', SimpleGraph.comap_adj, hevL]
        have hr_k : e (Sum.inr ⟨(L - 1 - i0 + best.2) % L, Nat.mod_lt _ hL⟩) =
            Sum.inr ⟨L - 1 - ((L - 1 - i0 + best.2) % L + (L - best.2 % L)) % L,
              by have := Nat.mod_lt ((L - 1 - i0 + best.2) % L + (L - best.2 % L)) hL; omega⟩ := by
          dsimp [e]; rw [if_pos hbest1]; rfl
        rw [hr_k]
        have hback : ((L - 1 - i0 + best.2) % L + (L - best.2 % L)) % L = L - 1 - i0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hdm := (Nat.div_add_mod best.2 L).symm; have hr := Nat.mod_lt best.2 hL
          rw [show L - 1 - i0 + best.2 + (L - best.2 % L) = (L - 1 - i0) + L * (best.2 / L + 1) by rw [Nat.mul_add, mul_one]; omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        have hfin : (⟨L - 1 - ((L - 1 - i0 + best.2) % L + (L - best.2 % L)) % L, by have := Nat.mod_lt ((L - 1 - i0 + best.2) % L + (L - best.2 % L)) hL; omega⟩ : Fin L) = ⟨i0, hi0⟩ :=
          Fin.ext (by dsimp; rw [hback]; omega)
        rw [hfin]; exact hmem0
    · simp only [hbest1, Bool.false_eq_true, ↓reduceIte, rotMask_testBit _ _ _ _ hL, decide_eq_decide]
      constructor
      · rintro ⟨hj, hmem⟩
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, G', SimpleGraph.comap_adj, hevL] at hmem
        have hr_j : e (Sum.inr ⟨j, hj⟩) = Sum.inr ⟨(j + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩ := by
          dsimp [e]; rw [if_neg (by simp [hbest1])]; rfl
        rw [hr_j] at hmem
        refine ⟨(j + (L - best.2 % L)) % L, Nat.mod_lt _ hL, ?_, ?_⟩
        · rw [maskOfFinset_testBit, decide_eq_true_eq]
          exact ⟨Nat.mod_lt _ hL, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
        · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hdm := (Nat.div_add_mod best.2 L).symm; have hr := Nat.mod_lt best.2 hL
          rw [show j + (L - best.2 % L) + best.2 = j + L * (best.2 / L + 1) by rw [Nat.mul_add, mul_one]; omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
      · rintro ⟨i, hi, htb, rfl⟩
        rw [maskOfFinset_testBit, decide_eq_true_eq] at htb
        rcases htb with ⟨_, hmem0⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem0
        refine ⟨Nat.mod_lt _ hL, ?_⟩
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, G', SimpleGraph.comap_adj, hevL]
        have hr_k : e (Sum.inr ⟨(i + best.2) % L, Nat.mod_lt _ hL⟩) =
            Sum.inr ⟨((i + best.2) % L + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩ := by
          dsimp [e]; rw [if_neg (by simp [hbest1])]; rfl
        rw [hr_k]
        have hback : ((i + best.2) % L + (L - best.2 % L)) % L = i := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hdm := (Nat.div_add_mod best.2 L).symm; have hr := Nat.mod_lt best.2 hL
          rw [show i + best.2 + (L - best.2 % L) = i + L * (best.2 / L + 1) by rw [Nat.mul_add, mul_one]; omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
        have hfin : (⟨((i + best.2) % L + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨i, hi⟩ :=
          Fin.ext hback
        have hmem1 : G.Adj (Sum.inl ⟨L, by omega⟩)
            (Sum.inr ⟨((i + best.2) % L + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩) := by
          rw [hfin]; exact hmem0
        simpa [Nat.mod_lt _ hL] using hmem1
  -- Show sm is canonical, has popcount W0, is {2..d+1}-free, and hence sm ∈ genCanonOrbits L d W0!
  have hsm0_bd : ∀ i, L ≤ i → sm0.testBit i = false := by
    intro i hi; rw [maskOfFinset_testBit, decide_eq_false_iff_not]; rintro ⟨hlt, _⟩; omega
  have hsm_bd : ∀ i, L ≤ i → sm.testBit i = false := by
    intro i hi; rw [← hS'_mask, maskOfFinset_testBit, decide_eq_false_iff_not]; rintro ⟨hlt, _⟩; omega
  have hcan : isCanonMask L sm = true := by
    unfold isCanonMask
    rw [List.all_eq_true]
    intro s hs; rw [List.mem_range] at hs; simp only [decide_eq_true_eq]
    have hrot_mod : ∀ x t, rotMask L x t = rotMask L x (t % L) := by
      intro x t; apply Nat.eq_of_testBit_eq; intro j
      rw [rotMask_testBit _ _ _ _ hL, rotMask_testBit _ _ _ _ hL]
      simp only [decide_eq_decide]
      constructor <;> rintro ⟨i, hi, hb, hj⟩ <;> refine ⟨i, hi, hb, ?_⟩
      · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hj
      · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hj; exact hj
    constructor
    · cases hb : best.1
      · dsimp [sm, maskOfCand]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, rotMask_rotMask _ _ _ _ hL, hrot_mod _ (best.2 + s)]
        simpa [sm, maskOfCand, hb] using hbest_min (false, (best.2 + s) % L) (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ hL), rfl⟩)))
      · dsimp [sm, maskOfCand]
        simp only [hb, ↓reduceIte, rotMask_rotMask _ _ _ _ hL, hrot_mod _ (best.2 + s)]
        simpa [sm, maskOfCand, hb] using hbest_min (true, (best.2 + s) % L) (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ hL), rfl⟩)))
    · cases hb : best.1
      · dsimp [sm, maskOfCand]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, revMask_rotMask _ _ _ hL,
                     rotMask_rotMask _ _ _ _ hL, hrot_mod _ (L - best.2 % L + s)]
        simpa [sm, maskOfCand, hb] using hbest_min (true, (L - best.2 % L + s) % L) (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ hL), rfl⟩)))
      · dsimp [sm, maskOfCand]
        simp only [hb, ↓reduceIte, revMask_rotMask _ _ _ hL, revMask_revMask _ _ hsm0_bd,
                     rotMask_rotMask _ _ _ _ hL, hrot_mod _ (L - best.2 % L + s)]
        simpa [sm, maskOfCand, hb] using hbest_min (false, (L - best.2 % L + s) % L) (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.mod_lt _ hL), rfl⟩)))
  have hS'_card : S'.card = W0 := by
    rw [← hScard]
    -- Bijection between S' and S via e!
    have hevL : e (Sum.inl ⟨L, by omega⟩) = Sum.inl ⟨L, by omega⟩ := by
      dsimp [e]; split_ifs
      · rw [Equiv.trans_apply]
        change revEquiv L hL (if h : L < L then _ else _) = _
        rw [dif_neg (lt_irrefl L)]
        change (if h : L < L then _ else _) = _
        rw [dif_neg (lt_irrefl L)]
      · change (if h : L < L then _ else _) = _
        rw [dif_neg (lt_irrefl L)]
    let g : Fin L → Fin L := fun j =>
      if best.1 then ⟨L - 1 - (j.val + (L - best.2 % L)) % L, by have := Nat.mod_lt (j.val + (L - best.2 % L)) hL; omega⟩
      else ⟨(j.val + (L - best.2 % L)) % L, Nat.mod_lt _ hL⟩
    have hg_eq : ∀ j, e (Sum.inr j) = Sum.inr (g j) := by
      intro j; dsimp [e, g]; split_ifs <;> rfl
    apply Finset.card_bij (fun j _ => g j)
    · intro j hj; simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, G', SimpleGraph.comap_adj, hevL, hg_eq] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    · intro a _ b _ hab
      have h1 : e (Sum.inr a) = e (Sum.inr b) := by rw [hg_eq a, hg_eq b, hab]
      exact Sum.inr.inj (e.injective h1)
    · intro j hj
      have hbij : Function.Bijective g := Finite.injective_iff_bijective.mp (fun a b hab => by
        have h1 : e (Sum.inr a) = e (Sum.inr b) := by rw [hg_eq a, hg_eq b, hab]
        exact Sum.inr.inj (e.injective h1))
      rcases hbij.2 j with ⟨j', rfl⟩
      refine ⟨j', ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, G', SimpleGraph.comap_adj, hevL, hg_eq]; exact hj
  have hW0_len : W0 = ((List.range L).filter fun i => sm.testBit i).length := by
    rw [← hS'_card, ← hS'_mask]
    have hfl_nd : ((List.range L).filter fun i => (maskOfFinset S').testBit i).Nodup := List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hfl_nd]
    apply Finset.card_bij (fun j _ => j.val)
    · intro j hj; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, maskOfFinset_testBit, decide_eq_true_eq]
      exact ⟨j.isLt, j.isLt, hj⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro i hi; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, maskOfFinset_testBit, decide_eq_true_eq] at hi
      rcases hi with ⟨hiL, _, hmem⟩; exact ⟨⟨i, hiL⟩, hmem, rfl⟩
  have hsm_pos : 0 < sm := by
    by_contra h0; have hsm0 : sm = 0 := by omega
    rw [hsm0] at hW0_len
    have : ((List.range L).filter fun i => (0 : ℕ).testBit i) = [] := by
      rw [List.filter_eq_nil_iff]; intro x _; simp
    rw [this] at hW0_len; simp at hW0_len; omega
  have hbit0 : sm.testBit 0 = true := isCanonMask_bit0 hL hsm_pos hsm_bd hcan
  have hsm_dfree : ∀ i < L, sm.testBit i = true → ∀ t, 2 ≤ t → t ≤ d + 1 → sm.testBit ((i + t) % L) = false := by
    intro i hi hbi t ht1 ht2
    by_contra hbt; simp only [Bool.not_eq_false] at hbt
    rw [← hS'_mask, maskOfFinset_testBit, decide_eq_true_eq] at hbi hbt
    rcases hbi with ⟨_, hmem1⟩; rcases hbt with ⟨_, hmem2⟩
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2
    exact attS_dfree hm hd1 G' hG'_xy hG'_yx hG'_no ⟨i, hi⟩ t ht1 ht2 hmem1 hmem2
  have hsm_mem : sm ∈ genCanonOrbits L d W0 := by
    unfold genCanonOrbits
    have hW0_ne : (W0 == 0) = false := by simp; omega
    simp only [hW0_ne]
    apply genDfreeAux_mem L d W0 hL (by omega) (L + 1) 1 1 1 sm (by omega) (by omega) hcan hsm_bd _ _ _ hW0_len hsm_dfree
    · intro i hi; have : i = 0 := by omega
      subst this; simp [hbit0]
    · intro i hi
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0) with ⟨k, hk⟩
      rw [hk]; simp [Nat.testBit_succ]
    · simp [List.range_one, hbit0]
  -- Look up sm in hall!
  unfold ckAllOrbitsOk at hall
  have hsm_ok := List.all_eq_true.mp hall sm hsm_mem
  by_cases hfree : (d == 1 && @decide (2 * L + sum1cvD1 L sm ≤ B) (Nat.decLe _ _)) = true
  · exact ckOrbitOk_sound hm hd1 hd2 hCC G' hG'_bip hG'_xy hG'_yx hG'_no [] [] (by
      change ckOrbitOk m d (maskOfFinset S') B [] [] = true
      rw [hS'_mask]; unfold ckOrbitOk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfree
      rcases hfree with ⟨rfl, hleB⟩
      dsimp only [L] at hleB
      simp [hleB])
  · dsimp only [L] at hfree
    simp only [hfree, Bool.false_eq_true, ↓reduceIte] at hsm_ok
    cases hfind : certs.find? (fun e => e.1 == sm) with
    | none => rw [hfind] at hsm_ok; simp only [Option.elim] at hsm_ok; cases hsm_ok
    | some entry =>
      rw [hfind] at hsm_ok; simp only [Option.elim] at hsm_ok
      exact ckOrbitOk_sound hm hd1 hd2 hCC G' hG'_bip hG'_xy hG'_yx hG'_no entry.2.1 entry.2.2 (by
        change ckOrbitOk m d (maskOfFinset S') B entry.2.1 entry.2.2 = true
        rw [hS'_mask]; exact hsm_ok)

end H4R1H1R1H4R1H1

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 :=
  H4R1H1R1H4R1H1.twoChordCliqueCoverEngine_proof
