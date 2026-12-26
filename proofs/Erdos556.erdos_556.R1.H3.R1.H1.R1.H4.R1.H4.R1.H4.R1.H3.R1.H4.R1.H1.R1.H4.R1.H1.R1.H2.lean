import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1

namespace H4ValidEC_14_15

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



set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_14_1_5_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(307,[],[([83,130,157],[26799,12399,3851]),([98,121],[19471]),([125,216,103],[5641,20041,10601]),([173,115],[10]),([19,70,153],[26791,12391,3723]),([23,69],[28501]),([34,212],[24451]),([61,43],[19921]),([76,44],[5073]),([20,154],[12391]),([75,211],[19471]),([135,104],[5199]),([140,124,38],[2,22171,1951]),([68,120,24],[22653,28051,12]),([53,84],[2373]),([5,136],[26349]),([8,139],[27153]),([90,215],[10]),([195,11],[10]),([188,116,172],[10,2,4301]),([218,118,132,202],[10,10,2,18701,4301,13751]),([146,55,167],[5193,19591,13623]),([170,102,186],[12,4,4301]),([203,117,131,187],[10,10,2,18701,4301,13751]),([178,26,162],[17131,2,2491]),([9,71,165],[12721,12,22653]),([164,86,148],[17251,2,2499]),([220,168],[27121]),([150,149],[2]),([171,41,147],[2043,26351,2491]),([101,166,189],[19471,16899,11941]),([185,56,169],[22173,2,4203]),([204,57,181],[22293,7891,10]),([194,198,27],[2821,12,22081])]),
  (563,[],[([189,131],[10]),([84,38,122],[5071,19473,4173]),([61,212,43],[5521,19921,10473]),([34,70,108],[26821,12303,22331]),([76,66,169],[121,15121,26381]),([20,121,44],[279,21721,20071]),([75,109],[3303]),([19,71,168],[26821,12421,3723]),([24,130,146],[26821,26821,4]),([195,211,58],[4,17223,8671]),([204,132],[10]),([9,173,151],[25471,12,25021]),([99,23],[5071]),([69,85,135],[4,22653,22653]),([39,155,83],[16771,18601,10]),([54,25,139],[28021,4203,4201]),([5,136,105],[279,12,18281]),([90,154,215],[3423,10,21421]),([114,98,172],[2,12,12431]),([52,125,6],[16773,8221,5671]),([141,118],[20071]),([116,147,202],[28631,12,13781]),([140,103,119],[20071,20071,4]),([150,104],[5229]),([217,164,201],[26381,2,19631]),([219,10],[4]),([185,117,163,203],[12,26379,14679,2531,12,10]),([186,56,162],[22203,26379,2523]),([187,133,27],[12,2071,18271]),([12,179],[10])]),
  (1075,[],[([130,146,114],[4,2,19211]),([205,189,179],[2,12,6151]),([133,157,173],[27751,9301,4]),([25,183,71,162],[14071,28501,26851,8673,303,12911]),([85,137,38],[19473,5073,10473]),([202,134],[12]),([34,108,66],[12303,26701,8673]),([61,212,39],[5521,27311,15601]),([76,43,184],[6871,15151,4203]),([75,44,136],[5071,28659,27751]),([19,72,211],[26851,24451,13621]),([20,67],[28471]),([195,11],[10]),([10,26],[4]),([100,24],[5071]),([70,86,150],[4,22653,22653]),([40,170,84],[16771,18601,10]),([55,151,169],[10,12,14551]),([220,194,204],[12,2,3001]),([132,7],[1651]),([117,6],[1651]),([178,57,197],[5253,19651,13623]),([203,12],[20551]),([198,58],[1923]),([199,148,215],[17411,4,13809]),([90,154,166],[27753,2559,16351]),([5,105],[12]),([165,103,119],[5261,5261,4]),([201,147],[8861]),([180,196,104],[4,5261,26251]),([218,118],[10])]),
  (403,[],[([19,153,69],[12391,26761,8673]),([34,60],[10]),([61,212,43],[5521,19921,10473]),([124,215,88],[21361,6961,10569]),([82,156,114],[12399,26769,8769]),([109,75],[20043]),([37,115,68],[26793,28471,8319]),([22,44],[10141]),([106,83],[26221]),([120,157],[3393]),([121,89],[5169]),([23,70],[28471]),([4,67],[15543]),([139,76],[24061]),([8,150],[12]),([135,211],[19591]),([154,86,100,170],[12,12,4,18669,4269,13719]),([173,55],[22263]),([169,87,101,185],[12,12,4,18669,4269,13719]),([214,58,72,198],[10,10,2,18573,4173,13623]),([195,11],[10]),([184,56,168],[10,2,4173]),([199,57,71,183],[10,10,2,18573,4173,13623]),([146,162],[4]),([178,204,26],[10,17131,22291]),([188,41,148],[22261,12,2493]),([189,131,167],[10,7893,19561]),([9,116,165],[12811,12,22743]),([164,171],[2911]),([220,172],[27241]),([194,201,27],[2911,12,22171]),([205,132,179],[22305,12,22741]),([12,103,196],[12811,12,19471])]),
  (1171,[],[([19,72,183],[26851,12451,3723]),([34,60],[10]),([205,189,147],[2,10,2115]),([25,162,170,186],[26851,14161,14161,3909,3909,4]),([22,125,69],[12361,28471,4365]),([82,66,108],[2,10,13623]),([61,212,43],[5521,19921,10473]),([67,83,139],[4,12,8865]),([85,153,173],[10,12459,3459]),([130,114,156],[2,10,13719]),([115,131],[4]),([4,71,76],[11103,12,4801]),([7,116,121],[11103,12,4801]),([37,105],[10]),([52,106],[10]),([40,86],[2371]),([70,117],[12819]),([10,26],[4]),([109,215,88],[5611,20011,10569]),([124,89],[6963]),([154,100],[12]),([169,55],[10]),([151,44],[18303]),([166,134],[5265]),([157,133,218],[20101,5701,14265]),([150,211],[3901]),([165,220],[10]),([75,184],[3453]),([120,187],[3453])]),
  (2195,[],[([19,66],[26671]),([22,125,141],[12361,12361,4]),([82,108,185,201],[10,12489,12489,3489,3489,4]),([67,83],[4]),([26,162],[26881]),([37,68,105],[28471,10,22623]),([34,60,138],[10,12363,3363]),([109,89,215],[20013,5611,4269]),([169,87,101],[12,12,18669]),([124,171,52],[28695,10,5739]),([154,54],[10]),([184,56,70,168],[10,10,2,18573,4173,13623]),([4,72,76],[11133,12,4831]),([106,44,212],[18213,5611,4173]),([61,152],[12939]),([86,40],[5071]),([71,151],[3721]),([199,75],[7083]),([214,58,198],[10,2,4173]),([121,7,117],[10,781,11133]),([139,85,99,155],[12,12,4,18669,4269,13719]),([131,115],[2]),([11,181,205],[12,25531,14731]),([116,132],[4]),([41,25,188],[2,16861,16861])]),
  (787,[],[([19,70,93],[26791,12271,22329]),([34,168,60],[12423,10,7023]),([184,56],[10]),([61,212,37],[5521,27279,15541]),([189,101,173],[22299,2,4329]),([139,88,5],[6991,21393,12]),([195,211,58],[4,17223,8671]),([199,57,71,183],[10,10,2,18573,4173,13623]),([4,68,20],[15573,4,24573]),([76,69,169],[691,15121,12]),([154,90,89],[7023,6991,2]),([109,51,125],[10,4,1149]),([107,140,82,171],[15093,26221,15123,10,2537,12429]),([106,75,38],[18249,12,14229]),([124,84,104],[12,20041,21841]),([214,72,198],[10,2,13623]),([98,114,121],[4,19471,4741]),([136,43],[6991]),([135,44],[5191]),([23,131,115],[26821,26821,2]),([24,130],[26821]),([83,157],[12399]),([9,165],[12]),([150,172],[2943]),([216,164,200],[26379,2,19629]),([162,178],[4]),([194,27,202],[12,2941,14221]),([186,11,132],[20491,12,12871]),([201,163,42],[26379,22173,5221])]),
  (2323,[],[([19,70,93],[26791,12271,10689]),([34,198,60],[12483,10,7083]),([23,114,130],[26791,26791,4]),([26,205,117],[12481,28591,20597]),([86,168,154],[10,10,28247]),([61,44,212],[18123,5521,4173]),([146,100,172,84],[5199,10,5199,12,2,10599]),([131,147,189],[4,12,4397]),([173,149,219],[20133,5731,4397]),([188,116],[10]),([8,136,132],[12,11133,781]),([71,185,202],[12,27249,14649]),([218,187,118],[25531,10,11581]),([41,72,165],[28471,10,22623]),([11,27],[4]),([101,166],[19471]),([56,87],[2373]),([181,89,90],[5289,5289,4]),([169,5],[5733]),([184,104],[7081]),([121,53,140],[12,11821,16773]),([124,98],[12]),([135,203],[3483]),([120,38],[12]),([139,67,123],[10,2,13623]),([4,20],[4])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_14_1_5_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(611,[],[([99,137,53],[19501,5103,13783]),([114,173,136],[12433,19501,24121]),([189,131],[10]),([141,67,109],[5681,18283,2083]),([195,211,73],[4,17253,8701]),([21,154,2],[12421,7351,25921]),([20,45,44],[10533,10081,2]),([61,77,123],[4,15031,12881]),([50,66,34],[4,2,19051]),([76,59,43],[19951,19951,2]),([90,85],[17823]),([91,170],[15121]),([24,70,86],[28501,28501,4]),([35,169],[12423]),([213,197,119],[2,26283,26283]),([54,100,140],[2403,4233,10]),([39,146,155],[26823,14131,22783]),([9,25],[4]),([69,135,151],[22653,13651,4]),([84,156],[12]),([6,165],[26381]),([105,212],[19533]),([168,10,184],[20401,4,27151]),([150,118,217],[5233,19633,14233]),([219,147,133,203],[10,10,2,28183,13783,4333]),([186,132,163,202],[12,26381,4,2533,13783,19631]),([204,164],[12]),([12,179],[10]),([198,56,87],[10,8703,28503]),([162,178],[4]),([180,42,199],[12,2853,14101])]),
  (1123,[],[([205,189,179],[2,12,6151]),([195,211,11],[4,10,12001]),([198,162,43],[8853,1953,28201]),([203,12],[20551]),([100,146,39],[26861,5101,19201]),([25,71,87],[28501,28501,4]),([133,221,196],[16963,19531,7951]),([72,26,197],[18151,13653,16681]),([73,44],[28053]),([61,45,35],[2,12,13233]),([130,188,24],[12,5131,9751]),([218,99,119],[12781,2113,10201]),([132,101,178,204],[5141,2563,12,22681,14261,10]),([202,57],[22233]),([201,147,185],[8861,2,22813]),([10,166,86],[12,12781,181]),([180,2],[19653]),([183,34,59],[9753,11551,10051]),([199,212,148],[16353,17411,8853]),([220,165],[12]),([194,200,118],[2881,5263,12]),([58,77],[27601]),([53,114,82],[2433,18603,24613]),([123,54,157],[4363,27761,16833]),([91,125,109],[15031,14551,2]),([141,7],[5701]),([90,152,66],[28661,17253,13811]),([138,50],[22813]),([213,67,169],[6481,21001,26411])]),
  (2339,[],[([20,66,82],[26701,26701,4]),([125,99,141],[12,4,4301]),([23,69,85],[28501,28501,4]),([185,104,169],[7083,2,27781]),([140,68,172],[10,28697,1241]),([170,102,116,186],[12,12,4,18701,4301,13751]),([188,130,149,219],[10,7083,21481,22741,8341,4397]),([173,147,189],[12,4,4397]),([146,167,55],[19591,5193,13847]),([131,203],[12]),([86,200],[12]),([101,155],[10]),([83,122,52],[3751,18153,13751]),([98,124,202],[10,12491,3491]),([8,132,136],[11133,12,4831]),([38,120,139],[10,14101,2853]),([53,121],[10]),([218,118],[10]),([26,72,205],[28501,12481,27341]),([5,91,87],[12,11133,781]),([41,165,184],[10,14101,2853]),([56,166],[10]),([215,73],[10]),([11,181,199],[12,27151,14551])]),
  (1571,[],[([195,211,11],[4,10,12001]),([198,43,87],[1953,8703,18601]),([202,103,147],[2081,8831,18761]),([205,189,57],[2,22323,2103]),([200,86,104],[10,12,21901]),([20,66,169],[26701,12421,26381]),([155,109,6],[5231,21423,20403]),([50,108,19],[12,4981,9601]),([123,154,38],[12919,1953,10503]),([35,75,70,184],[10,26823,12453,17823,3453,12]),([52,21,2],[4981,1501,7351]),([125,67,141],[10,4,1181]),([61,45,39],[2,27311,13353]),([77,71,59],[753,19953,16051]),([183,34],[9753]),([185,85,90],[10,7053,21873]),([5,84,100],[15603,6573,4]),([170,105,216],[7053,21451,10]),([140,119,156],[20071,4,3423]),([215,73],[10]),([25,44],[21871]),([121,99,53],[26251,12,5103]),([76,54,122],[27311,12881,10]),([91,137],[28661]),([213,179,197],[26403,2,19653]),([98,114],[4]),([187,133],[12]),([150,130,146],[17373,17373,4])]),
  (1219,[],[([205,189,147],[2,10,2115]),([115,54,152],[5133,19531,8865]),([70,86],[4]),([130,151],[19531]),([72,3],[1651]),([61,45,35],[2,12,13233]),([199,12],[20431]),([66,82,50],[4,2,19083]),([157,83,124],[5713,20113,10665]),([73,153,169],[27751,9301,4]),([21,102,44],[26851,10111,28083]),([25,162,101],[26851,28561,8415]),([22,186,125],[12451,12361,5265]),([100,150,26],[22713,28111,12]),([106,43,2],[6931,19533,12]),([91,51],[12]),([105,59,211],[5133,19531,10]),([36,76],[10]),([195,11],[10]),([198,74],[12]),([88,196,212],[3781,13683,4]),([120,156,116,217],[27753,17853,10,12,5701,7501]),([7,166],[26413]),([10,170],[27211]),([40,171],[14161]),([55,71],[4]),([85,69,139],[2,10,2115]),([172,218,133],[21451,7051,10665]),([165,134],[5263]),([183,34,60],[9753,7053,10]),([138,67],[13813]),([77,68,93],[663,4,20563])]),
  (1177,[],[([60,211,23],[19441,14257,11011]),([45,19],[12]),([67,117,186],[26857,12457,3819]),([7,121,114],[12,11011,211]),([82,108],[10]),([18,57,166,182],[26851,12451,12451,3691,3691,4]),([22,6,90,119],[2,10,10,2019,8769,18669]),([3,28,75],[10471,12,2371]),([70,162,173,189],[26857,12457,12457,3915,3915,4]),([130,156],[10]),([109,88,215],[20011,5611,14169]),([115,131],[4]),([52,116,124],[11109,12,4807]),([85,153],[10]),([154,100],[12]),([37,105],[10]),([169,40],[22141]),([120,89],[5167]),([123,187],[3459]),([217,103,201],[10,2,4269]),([157,9,133,218],[5701,20101,5701,10665,2,14265]),([150,26],[12]),([10,56],[12721]),([4,135],[26317]),([25,164],[10]),([55,71],[4]),([165,214],[19657]),([168,220],[20371])]),
  (2201,[],[([60,151],[28687]),([67,141],[12367]),([45,211,19],[3691,12,10891]),([71,162],[26887]),([82,201,108],[12489,10,7089]),([18,121,137],[12361,12361,4]),([7,23],[4]),([109,6,155],[5611,12945,1231]),([22,119,53],[10,28471,17191]),([105,89,215],[18217,3819,4269]),([120,214],[19567]),([124,117,171,37],[787,28695,22141,10,19231,5737]),([52,115,68],[15639,4,18217]),([131,85],[5167]),([123,154],[28695]),([116,188,205],[12,25545,14745]),([86,132,25],[2467,5041,5161]),([169,101],[12]),([187,138,218],[7089,21481,20371]),([172,146],[12]),([202,8,148],[21481,12,6631]),([217,103],[10]),([157,99,173],[10,4,1245]),([39,149,70],[22591,2341,17221]),([130,163],[26895]),([165,27,41,181],[12,12,4,18541,4141,13591])]),
  (4681,[],[([12,196,28],[12,4,1891]),([18,2,50],[2,26641,6391]),([45,19,61],[12,4,4141]),([3,106,59,75],[25381,11161,12,6931,5137,12787]),([60,22,92],[14227,28537,4141]),([66,101,109],[26827,12337,10723]),([6,104,120],[11161,12,12883]),([21,98,5],[26731,2,1531]),([51,123,67],[12,4,13783]),([93,70,140],[27373,12883,4237]),([108,185,36],[28723,10,5767]),([90,25,137],[27373,12883,4141]),([105,73],[5137]),([153,39,53],[10,10,18541]),([138,84,154],[12,4,13687]),([201,118,8],[7111,21511,7561]),([135,151],[4]),([156,115,188],[14329,28729,14233]),([141,157],[4]),([186,132,202],[12,4,13783]),([216,102],[10]),([69,146],[26827]),([114,149],[26923])])]
def ck_14_1_5_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_14_1_5_c0 ++ ck_14_1_5_c1
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_14_1_5_ok : ckAllOrbitsOk 14 1 5 84 ck_14_1_5_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_14_1_6_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(819,[],[([34,168,70],[12423,26821,8673]),([61,212,38],[5521,27281,15571]),([19,44,121],[10051,17381,27721]),([20,69,169],[26791,12421,12]),([76,43],[6871]),([75,154],[3393]),([98,172,130],[12431,26829,8801]),([125,216,103],[5641,20041,10601]),([140,104],[6993]),([135,173],[3423]),([136,5],[19599]),([139,90,215],[6993,21391,10]),([83,131],[26829]),([23,211],[24571]),([24,71],[28471]),([9,165],[12]),([150,219],[10]),([189,56],[22293]),([195,11],[10]),([162,116,181],[5231,19591,13741]),([185,117,163,201],[12,26379,4,2531,13751,19629]),([199,42,58,182],[10501,1953,24903,4,4173,10]),([12,118,196],[12841,12,19501]),([164,197,27],[19623,5221,10]),([178,194,87],[4,5229,17253]),([220,102,204],[22331,2,16899]),([186,147,202],[26349,4,13781]),([205,57],[22323]),([198,180,72],[5973,8673,17253]),([203,183],[6129]),([10,132,184],[12841,27151,22781])]),
  (2355,[],[([23,130],[26791]),([83,202],[12489]),([86,189,205],[12489,12489,4]),([146,172],[10]),([125,104,216],[20043,5641,4301]),([131,147],[4]),([170,116,132],[12,249,4]),([8,136],[12]),([98,121],[19471]),([68,120],[22653]),([101,166],[19471]),([173,149,219],[20133,5731,4397]),([19,198,44],[12481,10051,1923]),([61,212],[5521]),([34,72],[26881]),([26,199],[14101]),([20,211],[7321]),([180,215],[19689]),([135,203],[3483]),([218,118],[10]),([12,163,221],[12931,2,12]),([38,124,140],[4201,16771,4]),([53,139],[12]),([58,194,27],[2583,4981,12]),([195,5],[19689]),([11,87],[12753])]),
  (1587,[],[([195,211,11],[4,10,12001]),([202,43,72],[2073,20529,18571]),([205,189,57],[2,22323,2103]),([34,108,66,122],[12303,26701,17381,8673,16323,13623]),([61,212,38],[5521,27309,15571]),([19,39,71],[3011,26821,28473]),([76,70,184],[721,15151,12]),([20,44,121],[21721,279,27721]),([75,109],[3303]),([125,6,52],[5671,22173,12721]),([114,130,98],[4,2,19179]),([187,105],[11553]),([141,119,131],[20101,761,23701]),([99,136,173],[19471,12459,15121]),([155,103,146],[7021,279,18731]),([140,90],[20103]),([151,169,5],[14551,19629,21421]),([154,104],[7021]),([24,147],[26851]),([25,183],[14071]),([84,188],[12459]),([85,215],[7471]),([150,216],[19631]),([10,180],[12]),([165,220],[10]),([217,179,201],[26411,2,19661]),([117,178,204],[2561,14261,10]),([132,194],[22771]),([198,12,58],[20401,1923,12721])]),
  (2451,[],[([19,70],[26791]),([124,89,215],[6963,21361,4269]),([82,185,201],[12489,12489,4]),([22,44],[10141]),([109,75],[20043]),([131,168,205],[19563,12495,3489]),([184,56],[10]),([61,198,212],[15181,5521,16323]),([26,117],[28591]),([121,202],[15181]),([23,211],[7411]),([86,154],[10]),([71,87],[4]),([169,101],[12]),([146,166],[19561]),([173,149,219],[20133,5731,4397]),([180,218],[19695]),([34,60],[10]),([37,68],[28471]),([106,83],[26221]),([139,67],[10]),([4,72,76],[11133,12,4831]),([199,103],[12]),([214,58],[10]),([12,163,221],[12931,2,12]),([188,41,172],[22261,2,4291])]),
  (3219,[],[([19,72,198],[26851,12481,13623]),([22,117,125,201],[26851,12361,12481,4839,13719,2595]),([82,66,108],[2,10,13623]),([34,60],[10]),([61,44,212],[18123,5521,4173]),([67,83,139],[4,12,8865]),([37,105],[10]),([106,52],[12]),([109,89,215],[20013,5611,4269]),([85,162,204],[26859,12489,13815]),([130,218],[24631]),([172,134],[7053]),([25,211],[24631]),([26,205],[12481]),([11,195],[12]),([180,221],[10]),([154,75],[20133]),([157,120],[20133]),([184,70],[10]),([187,115],[10]),([4,71,76],[11103,12,4801]),([199,103],[12]),([12,58],[12721]),([194,148],[5295])]),
  (3171,[],[([53,114,82],[2433,18603,24641]),([133,194,162],[2593,18763,17431]),([138,77,66],[8411,13811,603]),([50,109,76],[12333,10,24001]),([73,12,44],[8251,28053,22381]),([198,34,2],[9783,25981,24481]),([61,45,152,35],[2,12911,12,27783,13233,22843]),([195,211,119,11],[4,5293,10,26251,12001,16961]),([218,157,146],[1201,6601,763]),([130,189,68],[12493,24641,25991]),([141,125,7,115],[2,5701,12,20433,13393,15633]),([123,59,71],[11431,16963,23701]),([213,67,54],[6481,15601,23263]),([72,26,200],[18151,12,14131]),([199,212,148],[16353,17411,8853]),([58,205,87,221],[4383,18603,16953,20593,4,8251]),([20,40,136],[3043,17413,10]),([90,86,39],[17853,14261,18153]),([21,124,185],[14101,12451,2593]),([91,55,137],[14291,28661,10]),([203,120],[11583]),([166,6,184],[19661,14551,25531])]),
  (2457,[],[([60,211],[19441]),([131,205],[12495]),([18,181,197],[12481,12481,4]),([45,19],[12]),([146,169],[19567]),([173,10,219],[5731,5731,2]),([67,201,89],[12487,10141,2019]),([109,215],[5611]),([82,117],[26887]),([71,202],[14197]),([68,214],[7411]),([8,27,150],[12045,12,22397]),([11,57],[12721]),([26,179,198],[10,14071,22839]),([183,41],[10]),([165,149],[18345]),([180,218],[19695]),([3,22,75],[2949,12,10597]),([105,23,4],[12,3847,7867]),([90,7],[4299]),([135,74],[5167]),([195,43,134],[12,5295,2461]),([12,163,221],[12931,2,12]),([103,194,72],[2589,5077,5287]),([56,132],[12849])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_14_1_6_ok : ckAllOrbitsOk 14 1 6 68 ck_14_1_6_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_14_1_7_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(4915,[],[([34,69],[26791]),([61,38],[27281]),([19,121],[17381]),([20,154],[12391]),([125,90],[20073]),([23,5],[25029]),([12,196],[12]),([9,181,203],[377,25563,14671]),([150,188],[27813]),([162,185],[19599]),([72,180],[22653]),([102,184],[10]),([117,200],[13749]),([132,204],[12]),([42,199],[14101])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_14_1_7_ok : ckAllOrbitsOk 14 1 7 61 ck_14_1_7_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_14_2_5_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(1123,[(1,6),(2,2),(3,5281),(4,5313),(5,5315),(7,1345),(8,5441),(9,5443),(13,0),(14,4),(18,6),(19,2),(20,545),(23,4769),(24,673),(25,705),(28,4929),(29,3105),(30,0),(31,4),(32,4),(35,6),(36,2),(38,4769),(39,673),(40,705),(41,707),(43,4929),(44,833),(45,835),(47,0),(48,0),(49,4),(52,6),(53,2),(54,673),(55,705),(56,707),(57,1355),(59,833),(60,835),(63,3233),(64,7331),(65,0),(66,4),(69,6),(70,2),(71,707),(72,1355),(73,5451),(75,835),(78,3233),(79,7329),(80,7363),(82,0),(83,4),(86,6),(87,2),(88,5451),(89,5453),(93,3233),(94,7329),(95,7361),(98,6817),(99,0),(100,4),(103,6),(104,2),(105,715),(108,4939),(109,3265),(110,7361),(111,7363),(113,6817),(114,2721),(115,2753),(116,0),(117,4),(120,6),(121,2),(123,4939),(124,843),(125,845),(128,3395),(129,2721),(130,2753),(131,2755),(132,3403),(133,0),(134,4),(137,6),(138,2),(139,843),(140,845),(143,3393),(144,7491),(145,2753),(146,2755),(147,3403),(148,7499),(149,7501),(150,0),(151,4),(154,6),(155,2),(158,3393),(159,7489),(162,3403),(163,7499),(164,7501),(167,0),(168,4),(171,6),(172,2),(173,3393),(174,7489),(175,7491),(178,6977),(179,2881),(180,2883),(183,6987),(184,0),(185,4),(188,6),(189,2),(193,6977),(194,2881),(195,2883),(198,6987),(199,2891),(200,2893),(201,0),(202,4),(205,6),(206,2),(209,2881),(210,2883),(214,2891),(215,2893),(218,0),(219,4),(222,6),(223,2),(224,2),(228,1185),(229,1217),(233,1345),(235,0),(236,4),(239,6),(240,6),(241,2),(243,1185),(244,5281),(245,5313),(248,1345),(249,5441),(252,0),(253,4)],[]),
  (2147,[(1,6),(2,2),(3,5281),(4,5313),(5,5315),(8,1377),(9,5473),(10,5475),(13,0),(14,4),(18,6),(19,2),(20,545),(23,4769),(24,673),(25,705),(29,3105),(30,0),(31,4),(32,4),(35,6),(36,2),(38,4769),(39,673),(40,705),(41,707),(44,4961),(45,865),(46,867),(47,0),(48,0),(49,4),(52,6),(53,2),(54,673),(55,705),(56,707),(58,1387),(60,865),(61,867),(63,3233),(64,7331),(65,0),(66,4),(69,6),(70,2),(71,707),(73,1387),(74,5483),(76,867),(78,3233),(79,7329),(80,7363),(82,0),(83,4),(86,6),(87,2),(88,1387),(89,5483),(90,5485),(93,3233),(94,7329),(95,7361),(98,6817),(99,0),(100,4),(103,6),(104,2),(105,715),(109,3265),(110,7361),(111,7363),(113,6817),(114,2721),(115,2753),(116,0),(117,4),(120,6),(121,2),(124,4971),(125,875),(126,877),(129,2721),(130,2753),(131,2755),(133,0),(134,4),(137,6),(138,2),(140,875),(141,877),(144,3427),(145,2753),(146,2755),(148,3435),(149,3437),(150,0),(151,4),(154,6),(155,2),(156,877),(159,3425),(160,7523),(163,3435),(164,7531),(165,7533),(167,0),(168,4),(171,6),(172,2),(174,3425),(175,7521),(178,3435),(179,7531),(180,7533),(184,0),(185,4),(188,6),(189,2),(190,7521),(191,7523),(194,7009),(195,2913),(196,2915),(199,7019),(200,2923),(201,0),(202,4),(205,6),(206,2),(209,7009),(210,2913),(211,2915),(214,7019),(215,2923),(216,2925),(218,0),(219,4),(222,6),(223,2),(224,2),(225,2913),(226,2915),(228,1185),(229,1217),(230,2923),(231,2925),(234,1377),(235,0),(236,4),(239,6),(240,6),(241,2),(243,1185),(244,5281),(245,5313),(249,1377),(250,5473),(252,0),(253,4)],[]),
  (1571,[(1,6),(2,2),(3,5281),(4,5283),(6,1313),(7,5409),(8,5441),(9,5443),(13,0),(14,4),(18,6),(19,2),(20,545),(22,1315),(23,4769),(24,673),(27,4897),(28,801),(29,3105),(30,0),(31,4),(32,4),(35,6),(36,2),(38,4769),(39,673),(40,675),(42,4897),(43,801),(44,833),(45,835),(47,0),(48,0),(49,4),(52,6),(53,2),(54,673),(55,675),(56,1323),(57,1355),(58,801),(59,833),(60,835),(63,3233),(64,7331),(65,0),(66,4),(69,6),(70,2),(71,1323),(72,5419),(73,5451),(74,803),(75,835),(78,3233),(79,7329),(82,0),(83,4),(86,6),(87,2),(88,5451),(93,3233),(94,7329),(95,7331),(98,6817),(99,0),(100,4),(103,6),(104,2),(107,4907),(108,811),(109,843),(112,3363),(113,6817),(114,2721),(115,2723),(116,0),(117,4),(120,6),(121,2),(122,4907),(123,811),(124,843),(127,3361),(128,7459),(129,2721),(130,2723),(131,3371),(132,7467),(133,0),(134,4),(137,6),(138,2),(139,843),(142,3361),(143,7457),(144,7491),(146,3371),(147,7467),(148,7499),(150,0),(151,4),(154,6),(155,2),(157,3361),(158,7457),(159,7489),(162,6945),(163,2849),(164,2851),(166,3411),(167,0),(168,4),(171,6),(172,2),(173,3393),(174,7489),(175,7491),(177,6945),(178,2849),(179,2881),(180,2883),(182,6955),(183,2859),(184,0),(185,4),(188,6),(189,2),(193,2849),(194,2881),(195,2883),(198,2859),(199,2891),(201,0),(202,4),(205,6),(206,2),(209,2881),(210,2883),(214,2891),(218,0),(219,4),(222,6),(223,2),(224,2),(228,1185),(232,1313),(233,1345),(235,0),(236,4),(239,6),(240,6),(241,2),(243,1185),(244,5281),(247,1313),(248,5409),(249,5441),(252,0),(253,4)],[]),
  (2243,[(1,6),(2,2),(3,1217),(4,5313),(5,5345),(6,5347),(8,1377),(9,5473),(10,5475),(13,0),(14,4),(18,6),(19,2),(20,545),(21,5347),(24,4801),(25,705),(26,737),(29,3105),(30,0),(31,4),(32,4),(35,6),(36,2),(39,4801),(40,705),(41,737),(42,739),(44,4961),(45,865),(46,867),(47,0),(48,0),(49,4),(52,6),(53,2),(55,705),(56,737),(57,739),(60,865),(61,867),(64,3267),(65,0),(66,4),(69,6),(70,2),(71,707),(72,739),(74,1389),(76,867),(79,3265),(80,7363),(82,0),(83,4),(86,6),(87,2),(89,1389),(90,5485),(94,3265),(95,7361),(96,7395),(99,0),(100,4),(103,6),(104,2),(105,5485),(106,5487),(109,3265),(110,7361),(111,7393),(114,6849),(115,2753),(116,0),(117,4),(120,6),(121,2),(122,749),(125,3297),(126,7393),(127,7395),(129,6849),(130,2753),(131,2785),(132,2787),(133,0),(134,4),(137,6),(138,2),(140,4973),(141,877),(142,879),(144,3427),(145,2753),(146,2785),(147,2787),(149,3437),(150,0),(151,4),(154,6),(155,2),(156,877),(157,879),(159,3425),(160,7523),(161,2785),(162,2787),(164,3437),(165,7533),(166,7535),(167,0),(168,4),(171,6),(172,2),(174,3425),(175,7521),(179,3437),(180,7533),(181,7535),(184,0),(185,4),(188,6),(189,2),(190,7521),(191,7523),(194,7009),(195,2913),(196,2915),(200,7021),(201,0),(202,4),(205,6),(206,2),(209,7009),(210,2913),(211,2915),(215,7021),(216,2925),(217,2927),(218,0),(219,4),(222,6),(223,2),(224,2),(225,2913),(226,2915),(229,1217),(230,1249),(231,2925),(232,2927),(234,1377),(235,0),(236,4),(239,6),(240,6),(241,2),(244,1217),(245,5313),(246,5345),(249,1377),(250,5473),(252,0),(253,4)],[])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_14_2_5_ok : ckAllOrbitsOk 14 2 5 100 ck_14_2_5_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_14_2_6_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(3171,[(1,6),(2,2),(3,5281),(4,5313),(5,5315),(7,1345),(8,5441),(9,5473),(10,5475),(13,0),(14,4),(18,6),(19,2),(20,545),(23,4769),(24,673),(25,705),(28,4929),(29,3105),(30,0),(31,4),(32,4),(35,6),(36,2),(38,4769),(39,673),(40,705),(41,707),(43,4929),(44,833),(45,865),(46,867),(47,0),(48,0),(49,4),(52,6),(53,2),(54,673),(55,705),(56,707),(57,1355),(58,1387),(59,833),(60,865),(61,867),(63,3233),(64,7331),(65,0),(66,4),(69,6),(70,2),(71,707),(72,1355),(73,5451),(74,5483),(75,835),(76,867),(78,3233),(79,7329),(80,7363),(82,0),(83,4),(86,6),(87,2),(88,5451),(89,5483),(90,5485),(93,3233),(94,7329),(95,7361),(98,6817),(99,0),(100,4),(103,6),(104,2),(105,715),(108,4939),(109,3265),(110,7361),(111,7363),(113,6817),(114,2721),(115,2753),(116,0),(117,4),(120,6),(121,2),(123,4939),(124,843),(125,875),(126,877),(128,3395),(129,2721),(130,2753),(131,2755),(132,3403),(133,0),(134,4),(137,6),(138,2),(139,843),(140,875),(141,877),(143,3393),(144,7491),(145,2753),(146,2755),(147,3403),(148,7499),(149,7501),(150,0),(151,4),(154,6),(155,2),(156,877),(158,3393),(159,7489),(160,7523),(162,3403),(163,7499),(164,7531),(165,7533),(167,0),(168,4),(171,6),(172,2),(173,3393),(174,7489),(175,7521),(178,6977),(179,2881),(180,2883),(183,6987),(184,0),(185,4),(188,6),(189,2),(190,7521),(191,7523),(193,6977),(194,2881),(195,2913),(196,2915),(198,6987),(199,2891),(200,2923),(201,0),(202,4),(205,6),(206,2),(209,2881),(210,2913),(211,2915),(214,2891),(215,2923),(216,2925),(218,0),(219,4),(222,6),(223,2),(224,2),(225,2913),(226,2915),(228,1185),(229,1217),(230,2923),(231,2925),(233,1345),(234,1377),(235,0),(236,4),(239,6),(240,6),(241,2),(243,1185),(244,5281),(245,5313),(248,1345),(249,5441),(250,5473),(252,0),(253,4)],[])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_14_2_6_ok : ckAllOrbitsOk 14 2 6 82 ck_14_2_6_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_4_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(51,[],[([36,115,70],[13987,30369,9859]),([20,47],[11425]),([65,46,242],[22657,6273,16003]),([81,116],[17057]),([80,241],[22145]),([21,71],[32385]),([5,112],[12]),([96,245],[10]),([133,55],[25219]),([224,12],[10]),([138,121],[2]),([155,172],[4]),([189,206],[4]),([184,122],[10]),([201,139],[10]),([218,156],[10]),([235,173],[10]),([200,123],[10]),([217,140],[10]),([234,157],[10]),([216,124],[10]),([233,141],[10]),([104,129],[22145]),([167,25],[25249]),([150,130,24],[8867,25217,2177]),([183,26],[25249]),([199,27],[25249]),([190,11],[12]),([232,125],[10]),([174,10],[12]),([6,72,128],[14465,12,25763]),([149,40,106],[25217,12,2723]),([127,88,131],[19617,3201,10]),([142,8],[12]),([247,110],[10]),([166,146,41],[8867,25249,2179]),([132,56,7,89],[2211,23203,12,9345,2691,14497]),([105,145],[22145]),([158,9],[12]),([165,57,148],[25219,2,4771]),([182,162,42],[8867,25249,2179]),([215,28],[25249]),([143,73,144],[19585,4,25763]),([248,126],[10]),([147,74,161],[12,18561,4257]),([159,90,163],[19617,3201,10]),([249,160],[12]),([181,58,164],[25219,2,4771]),([107,177],[22145]),([198,178,43],[8867,25249,2179]),([175,75,176],[19585,4,25763]),([197,59,180],[25219,2,4771]),([250,91,179],[14497,30849,10]),([108,193],[22145]),([191,76,192],[19585,4,25763]),([251,92,195],[14497,30849,10]),([214,194,44],[8867,25249,2179]),([213,60,196],[25219,2,4771]),([231,29],[25249])]),
  (147,[],[([20,73,147],[30433,14049,4227]),([23,121,133,150],[30433,14049,14049,4329,4329,4]),([87,70,115],[2,10,15491]),([36,64],[10]),([71,88],[4]),([4,72,81],[12515,12,5345]),([39,112],[10]),([7,24],[4]),([55,113],[10]),([65,242,46],[6273,22657,11907]),([129,47],[5859]),([80,148],[3811]),([116,245,94],[6369,22753,12009]),([132,95],[7907]),([128,241],[22241]),([167,105],[10]),([244,62,77,227],[10,10,2,21123,4739,15491]),([224,12],[10]),([164,91,106,181],[12,12,4,21225,4841,15593]),([172,155],[2]),([183,140],[12]),([189,206],[4]),([218,156],[10]),([235,173],[10]),([201,27],[25313]),([228,61,76,211],[10,10,2,21123,4739,15491]),([234,157],[10]),([138,57,162],[5859,22241,15491]),([180,92,107,197],[12,12,4,21225,4841,15593]),([199,122,182],[10,2,15593]),([184,42,165],[25313,8937,4835]),([90,124,198],[32489,16105,4329]),([215,108,123],[10,10,21225]),([217,28],[25313]),([251,174],[10]),([223,230,29],[3297,12,25217]),([247,110,125],[10,10,21225]),([252,13],[4]),([190,11],[12]),([207,60,214],[19585,3297,16099]),([208,109,225],[19683,4,15585]),([212,75,195],[10,2,15491]),([191,59],[19585]),([192,10],[10]),([231,143],[12]),([196,74,179],[10,2,15491])]),
  (275,[],[([20,74,163],[30465,14081,4227]),([24,121,138],[30465,30465,4]),([36,99,64],[13955,10,7811]),([184,122],[10]),([189,172],[2]),([200,123],[10]),([235,173],[10]),([8,145,167],[12,28929,16641]),([65,242,46],[6273,22657,11907]),([180,58,73],[10,10,21123]),([81,131,4],[32521,10,6403]),([88,114,39],[22147,5761,2179]),([72,113,149],[4225,12,17153]),([40,23,89],[2,2689,2689]),([104,87,166],[2,12,14089]),([56,25,71],[31873,21123,21121]),([129,47,5],[20739,4361,19073]),([80,116],[31491]),([54,111,133],[25729,1289,31491]),([128,94],[20745]),([132,96,95],[22787,22787,2]),([148,245],[24321]),([144,241],[22273]),([21,106,164],[7427,14081,10]),([244,62,77,227],[10,10,2,21123,4739,15491]),([224,12],[10]),([246,159,229],[29961,2,22281]),([212,60,75,195],[10,10,2,21123,4739,15491]),([228,61,76,211],[10,10,2,21123,4739,15491]),([206,28],[19489]),([155,178],[22273]),([196,59,179],[10,2,4739]),([160,27],[12]),([9,139],[14593]),([216,124],[10]),([182,199,10],[4,23297,23297]),([248,126],[10]),([175,11],[12]),([176,43,140],[12,19715,32513]),([181,156,198],[29961,4,22281]),([201,107,177],[25353,8961,22145]),([218,44],[25347]),([190,207],[4])]),
  (531,[],[([20,70,99],[30337,13953,4227]),([116,54],[10]),([36,179,64],[14115,10,7971]),([121,138,104],[4,2,21801]),([25,167,184],[14113,14113,4]),([201,139],[10]),([126,109],[2]),([196,59,74],[10,10,21123]),([9,161,75],[12,14465,129]),([212,60,195],[10,2,4739]),([65,39,130,147],[31017,14633,14633,16003,16003,4]),([81,242,46],[24193,7809,11907]),([4,21,72],[4,17699,17699]),([89,40],[5761]),([73,155,165],[12585,12,4393]),([41,24,90],[2,2689,2689]),([57,26,144],[31873,25731,10]),([123,6],[1825]),([87,115,5,182],[10,27937,14121,23169,3881,23841]),([113,55,88],[12,29825,2691]),([114,133,150],[13443,31529,4]),([105,122],[4]),([132,80],[22819]),([145,96,47],[20777,20771,5763]),([129,112,149],[2,13441,31523]),([246,175,229],[29993,2,22313]),([127,110],[2]),([183,10,200],[23329,4,31009]),([148,94,111],[22817,22817,4]),([164,95],[7971]),([247,125],[10]),([160,241],[22305]),([180,92],[12]),([244,62,77,227],[10,10,2,21123,4739,15491]),([224,12],[10]),([198,140],[12]),([217,174],[12]),([172,107],[5929]),([124,197,216],[10,12,16681]),([228,61,76,211],[10,10,2,21123,4739,15491]),([176,28],[12]),([199,11,156],[23329,12,14627])]),
  (1043,[],[([20,70,99],[30337,13953,4227]),([116,54],[10]),([36,195,64],[14147,10,8003]),([138,121],[2]),([218,156],[10]),([26,155,172],[30529,30529,4]),([132,55,115],[10,2,4739]),([212,60,75],[10,10,21123]),([214,126],[12]),([141,124],[2]),([231,109],[10]),([234,157],[10]),([215,108],[10]),([125,142],[4]),([10,177,76],[12,14465,129]),([228,61,211],[10,2,4739]),([65,40,146,163],[31049,14665,14665,16003,16003,4]),([81,242,46],[24193,7809,11907]),([4,21,73],[4,17731,17731]),([87,114,181,198],[22145,14153,14153,17219,17219,4]),([90,184,41],[14153,5761,11073]),([74,91],[4]),([42,160,201],[10,14147,3907]),([58,25,27],[5665,31873,31777]),([189,206],[4]),([122,105],[2]),([161,47,5],[20803,4425,19073]),([196,80],[8003]),([244,62,77,227],[10,10,2,21123,4739,15491]),([224,158,241],[19779,4,15681]),([223,29,251],[12,10,19265]),([106,183,89],[12,2,11081]),([248,139,167],[12609,1345,10]),([148,71,56,131],[10,10,2,31875,15491,4739]),([145,23,165],[10,13441,1347]),([104,39,130],[5763,22147,16003]),([113,6],[10]),([133,123],[841]),([88,140],[30537]),([150,7],[6465]),([129,112,199],[2,17217,10563]),([143,166],[31553])]),
  (99,[],[([155,138],[2]),([172,189],[4]),([201,139],[10]),([218,156],[10]),([235,173],[10]),([217,140],[10]),([234,157],[10]),([150,56,133],[25251,2,4803]),([121,145],[22177]),([184,26],[25281]),([167,105,146],[10,8899,22177]),([200,27],[25281]),([206,12],[12]),([224,78,241],[19619,4,15521]),([233,141],[10]),([190,11],[12]),([13,207],[10]),([53,70,36],[4,2,21665]),([65,48,37],[2,12,15043]),([82,63,71],[22721,707,26817]),([21,116,2],[13985,27841,29377]),([22,47],[24737]),([81,46],[22689]),([96,87],[19619]),([97,242],[24225]),([6,88,128],[14497,12,25795]),([112,132],[3235]),([131,7,148],[23201,4,30881]),([243,127,226],[29891,2,22211]),([72,143,25],[25761,31905,19489]),([147,8,89],[23201,12,14529]),([158,9],[12]),([166,41,123],[25249,12,2755]),([183,58,161],[25283,8897,10]),([122,57,165],[5827,10,16067]),([149,106,162],[12,18627,22177]),([144,73,90],[19619,19619,4]),([163,42,75],[2211,12,32419]),([182,124],[12]),([248,126],[10]),([174,10],[12]),([216,28],[25281]),([159,142],[2]),([249,160],[12]),([179,43,76],[2211,12,32419]),([199,59,177],[25283,8897,10]),([164,178,91],[18595,12,161]),([198,125],[12]),([74,175,107],[25761,14539,19649]),([250,176],[12]),([181,108,194],[12,18627,22177]),([180,44,197],[2211,4,4801]),([191,92,192],[19617,4,25795]),([195,77],[12]),([251,196],[30881])]),
  (291,[],[([184,122,167],[10,2,4875]),([189,172],[2]),([235,173],[10]),([21,70,87],[30369,30369,4]),([24,73,90],[32417,32417,4]),([104,150,55,130],[14091,5795,22177,11011,8867,9995]),([88,105],[4]),([133,246,110],[6401,22785,12043]),([149,111,132],[7939,2,31489]),([5,97,89],[12,12547,769]),([56,129,148],[10,12,16545]),([40,128],[10]),([37,80,164],[10,14083,3843]),([72,25],[31905]),([8,138,145],[12545,12,4353]),([53,115,20],[12,5665,10913]),([165,107,182],[12,4,4875]),([82,62],[22689]),([65,48,47],[2,22689,2]),([81,46,2],[22689,4259,12]),([243,159,226],[29955,2,22275]),([36,63,163],[11425,14083,10497]),([96,241],[22177]),([144,242],[22275]),([245,78],[10]),([224,12],[10]),([181,108,123,198],[12,12,4,21259,4875,15627]),([200,157],[12]),([229,77],[10]),([155,58,183],[5891,10,16131]),([197,109,124,214],[12,12,4,21259,4875,15627]),([216,139,199],[10,2,15627]),([201,59,177],[25347,8961,10]),([218,28],[25345]),([206,92],[19617]),([156,195,43],[22275,5889,10]),([160,74,27],[19619,12,31905]),([179,10,91],[23201,12,14499]),([9,158],[10]),([178,60,196],[12,16547,4771]),([213,125,230],[12,4,15627]),([190,11],[12])]),
  (547,[],[([201,139],[10]),([21,70,180],[30369,14113,29995]),([25,74,91],[32417,32417,4]),([197,75],[10]),([213,76],[10]),([37,116,80],[13987,10,7843]),([53,115,20],[12,5665,10913]),([217,140],[10]),([224,241,78],[4,19619,9889]),([229,77],[10]),([233,141],[10]),([55,22,88,146],[5665,32419,10027,32417,299,15521]),([65,48,40],[2,31019,15139]),([131,24,73],[2209,12,32417]),([82,164,63],[17185,22691,13089]),([121,104,183],[2,12,14123]),([5,90,97],[12579,12,5409]),([9,161,138,155],[12,12577,12577,289,289,4]),([36,2,179],[27811,14115,23841]),([57,130,148],[10,4771,16547]),([81,46],[22689]),([105,56,129],[5795,22177,10]),([41,184,144],[14115,10,7971]),([89,106],[4]),([96,47],[5793]),([133,71,6],[10,6433,9377]),([150,126],[22817]),([145,111,112],[20779,20779,4]),([165,110,127],[7969,7969,4]),([149,166],[4]),([245,93],[10]),([160,242],[22307]),([181,108],[12]),([243,175,226],[29987,2,22307]),([247,125],[10]),([123,26,172,200],[5793,2859,12,2849,16161,10]),([59,211,92],[12,32419,9891]),([176,28],[12]),([195,11,156],[23201,291,14627]),([199,44,216],[2339,4,16161]),([198,215,157],[4,299,12]),([206,12],[12])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_4_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(1059,[],[([133,116,105],[2,12,15179]),([138,155,121],[4,2,21835]),([218,156],[10]),([21,70,87],[30369,30369,4]),([131,184,7],[10571,23201,29507]),([142,125],[2]),([26,75,92],[32417,32417,4]),([140,40],[21827]),([213,76],[10]),([215,172,189],[10059,30027,4]),([229,77],[10]),([234,157],[10]),([37,80,196],[10,14147,3907]),([10,201,177],[28993,12,28481]),([53,115,20],[12,5665,10913]),([56,89,129],[32419,10,4257]),([141,214,233],[10,12,16715]),([208,45,228],[12,3235,16033]),([211,12,29],[23201,2209,4]),([206,109],[5963]),([223,93],[19619]),([232,13],[23361]),([224,241,78],[4,19619,9889]),([216,124,173],[10,12,32587]),([231,143],[12]),([227,210,110],[2,29859,29859]),([235,61,209],[25411,9025,10]),([252,46,212],[25411,30881,4771]),([60,27,2],[5665,1857,8513]),([190,11],[12]),([207,217],[3393]),([250,91],[14497]),([176,127,242],[5963,22339,22179]),([230,191,247],[30027,4,22347]),([192,6,47],[22347,5955,25249]),([81,146,48],[14667,20643,22851]),([36,63,195],[11425,14147,10561]),([65,41],[31051]),([97,180,5],[17217,10,24387]),([160,42],[12]),([82,147,164],[14667,14667,4]),([58,25,107],[5665,2723,2721])]),
  (195,[],[([172,155],[2]),([189,206],[4]),([218,156],[10]),([235,173],[10]),([234,157],[10]),([65,48,37],[2,12,15043]),([70,87,53],[4,2,21699]),([73,3],[1761]),([78,61],[2]),([167,57,150],[25283,2,4835]),([74,162,181],[10,12,16579]),([138,161],[22209]),([184,26],[25281]),([201,27],[25313]),([224,94,241],[19651,4,15553]),([77,210,229],[10,12,16579]),([13,207],[10]),([190,11],[12]),([228,29,46],[11969,2243,4]),([76,194,213],[10,12,16579]),([252,109,208],[14529,12,25827]),([223,93,230],[19649,3297,12]),([12,125,212],[14563,30913,25837]),([75,178,197],[10,12,16579]),([163,105,122],[9923,29891,4]),([227,45,142],[10,29923,2785]),([233,141],[10]),([211,59,108],[10,9923,32451]),([196,43,124],[11971,19693,2753]),([251,28],[14369]),([217,44],[25315]),([174,10],[12]),([192,92,209],[19651,4,15553]),([180,42,107],[11971,12,32449]),([195,123,58],[9955,10,5827]),([200,177],[8929]),([199,182],[2]),([139,179],[22243]),([250,158],[10]),([216,60,193],[25315,8929,10]),([215,198],[2]),([140,183],[10]),([191,91],[19649]),([176,9],[10]),([232,159],[12]),([90,148],[10]),([175,106],[19681]),([160,8],[10]),([164,72],[10]),([249,165],[30913]),([214,225],[18657]),([231,143],[12]),([89,144,166],[25795,12,3299]),([248,62],[25315]),([226,63],[12]),([247,104,128],[14529,12,25827])]),
  (579,[],[([70,87,53],[4,2,21699]),([201,139,184],[10,2,4909]),([75,3],[1825]),([65,48,37],[2,12,15043]),([22,116,104],[14017,30401,16173]),([150,167,122],[4,12,2349]),([25,90,107],[32449,32449,4]),([73,146,56,131],[10,2,10,15661,32045,2349]),([105,147],[4291]),([121,149],[10]),([166,247,126],[24353,7969,12077]),([214,141,231],[12,4,15661]),([6,106,113],[12579,12,5409]),([41,165,144],[16065,10,6851]),([54,71,21],[4,5665,21697]),([38,96,164,181],[10,14115,14115,3875,3875,4]),([57,74],[4]),([9,155,161],[12577,12,4385]),([78,61],[2]),([82,99,132],[4,17091,14637]),([89,26],[31937]),([72,36,98],[21699,23341,12]),([81,64,2],[2,6337,10]),([97,46,63],[22721,22721,4]),([145,127,242],[20781,6433,22209]),([243,175,226],[29987,2,22307]),([160,47],[5921]),([112,182],[3875]),([244,62],[10]),([79,179],[3873]),([180,10,197],[23233,4,30913]),([246,94],[10]),([77,210,229],[10,12,16579]),([198,125,140,215],[12,12,4,21293,4909,15661]),([217,174],[12]),([224,142,241],[19747,4,15649]),([230,93],[10]),([249,157,232],[10,2,15661]),([13,207],[10]),([76,194,213],[10,12,16579]),([228,29],[11969])]),
  (1091,[],[([70,87,53],[4,2,21699]),([218,156],[10]),([76,3],[1857]),([65,48,37],[2,12,15043]),([72,99,116],[23373,2381,4]),([22,91,108],[30529,30529,4]),([26,155,172],[30529,30529,4]),([74,162,181],[10,12,16579]),([78,163,180],[31553,10561,4]),([230,93],[10]),([211,109],[195]),([228,29,46],[11969,2243,4]),([224,241,94],[4,19651,9921]),([77,210,229],[10,12,16579]),([223,157],[19777]),([234,191],[12]),([10,177,197],[12,30913,16577]),([38,133,96],[14019,10,7875]),([214,92],[10]),([13,158,225],[14657,12,4417]),([208,45,233],[12,3395,16193]),([216,12,173],[23361,12,14659]),([212,60],[10]),([206,125],[5965]),([227,79],[12]),([232,190,215],[30029,2,22349]),([141,209,235],[22209,19277,13633]),([252,126,217],[25421,31041,4941]),([61,213],[4803]),([207,242],[22339]),([231,143],[12]),([142,226,251],[22211,19277,13635]),([189,140,27],[5965,5953,5825]),([250,11],[4]),([62,98],[31425]),([147,64],[22851]),([192,7,47],[22349,5955,25281]),([176,2],[22337]),([36,75,131],[30529,14019,25421]),([195,58,107],[10,9923,32451]),([243,57,71],[17729,7361,18765]),([244,21,73],[14369,17729,17731]),([54,82],[10]),([196,81],[27457])]),
  (387,[],[([189,172],[2]),([235,173],[10]),([65,48,163],[2,17153,10499]),([75,58],[2]),([180,73],[10]),([92,109],[4]),([184,122],[10]),([212,60],[10]),([36,53],[4]),([77,94],[4]),([229,29,46],[12001,2275,4]),([224,110,241],[19683,4,15585]),([13,207],[10]),([87,104,245],[4,27905,1761]),([93,76],[2]),([228,61],[10]),([116,54],[10]),([155,177],[22241]),([179,91],[12]),([196,59],[10]),([74,3,20],[1793,21761,4]),([82,72,164],[739,17155,12]),([81,148,38],[17121,12,11011]),([201,139,178],[10,8963,22241]),([200,43,157],[25313,12,2819]),([195,27,124],[25121,227,32513]),([156,193],[22241]),([218,28],[25345]),([190,11],[12]),([197,44,214],[2275,4,16097]),([206,12],[12]),([213,45,230],[2275,4,16097]),([208,125,225],[19715,4,15617]),([252,141],[14593]),([223,231],[3329]),([211,140,194],[9987,2,22241]),([217,174],[12]),([234,191],[12]),([216,158],[12]),([227,79],[12]),([251,192],[12]),([108,181],[10]),([215,123],[10]),([232,159],[12]),([209,198],[26337]),([210,62],[12]),([233,175],[12]),([250,176],[12]),([199,10,107],[23297,10,14561]),([90,37,132],[21763,25359,14049]),([78,115,4],[31457,12,6401]),([99,64,149],[22755,17155,10499]),([70,80,244],[11491,27873,10]),([71,88],[4]),([89,97],[5377]),([98,55],[12]),([106,183,9],[12,9441,23297]),([165,95],[13057])]),
  (1155,[],[([87,104,149],[4,12,10063]),([218,156,201],[10,2,4943]),([23,133,121],[14049,30433,16207]),([71,88,148],[4,12,10063]),([90,73,163],[2,10,10063]),([138,184,57,162],[14159,5859,22241,11075,8931,10063]),([122,139],[4]),([167,248,142],[6465,22849,12111]),([183,143,166],[8003,2,31553]),([74,91],[4]),([231,109],[10]),([26,107,124],[32481,32481,4]),([7,123,129],[12611,12,5441]),([215,157,232],[12,4,15695]),([42,182,160],[16097,10,6883]),([58,75],[4]),([212,60],[10]),([247,110],[10]),([39,112,181,198],[10,14147,14147,3907,3907,4]),([10,172,177],[12609,12,4417]),([106,89,164],[2,10,10063]),([199,141,216],[12,4,4943]),([234,191],[12]),([77,94],[4]),([93,76],[2]),([228,61],[10]),([211,78],[12]),([116,22,95],[6371,22755,25633]),([245,46],[12003]),([224,158,241],[19779,4,15681]),([229,13],[23265]),([128,3,47],[22243,5857,10]),([161,48,242],[20803,6465,10]),([113,2],[4323]),([176,63],[5955]),([65,37],[12]),([55,132,72,147],[12,4,12,4943,21327,10063]),([36,64,195],[10,14147,3907]),([92,4],[1857]),([99,20,79],[6371,22753,10]),([54,82],[10]),([114,62],[22753]),([243,180],[23873]),([97,80,197],[2,17217,10563])]),
  (771,[],[([65,48,179],[2,17185,10531]),([76,59],[2]),([196,74],[10]),([93,110],[4]),([213,91],[10]),([108,125],[4]),([201,139],[10]),([228,61],[10]),([230,29,46],[12033,2307,4]),([224,126,241],[19715,4,15617]),([13,207],[10]),([36,53],[4]),([104,121,246],[4,27937,1793]),([109,92],[2]),([229,77],[10]),([195,140],[259]),([212,60],[10]),([75,3,20],[1825,21793,4]),([197,90],[10]),([70,98,148],[10,19761,17155]),([82,73,180],[771,17187,12]),([81,164,38],[17153,12,11043]),([37,54],[4]),([99,21,71],[25121,12,17667]),([133,96],[22819]),([87,111,149],[11521,12,3843]),([94,5,132],[12,31489,1313]),([116,80],[22787]),([88,105,245],[4,27937,1793]),([107,124],[4]),([78,131,4],[31489,12,6433]),([115,64],[22787]),([72,89,244],[4,27937,1793]),([97,165,39],[17153,12,11043]),([181,95],[13089]),([182,10,199],[23297,4,30977]),([114,56],[12]),([106,113],[5409]),([55,79],[11521]),([243,175,226],[29987,2,22307]),([172,189],[4]),([198,11,28,215],[23297,2305,4,4,30977,16161]),([206,156,234],[19745,10,19249]),([211,44,141],[10,259,32513]),([214,12,157],[23297,19761,14627]),([223,231],[3329]),([227,174,45],[29987,10,5921]),([251,192],[12]),([208,225],[4]),([217,193],[8961]),([218,190],[12]),([235,173],[10]),([252,216],[31009]),([209,200],[26401]),([233,210],[8963])]),
  (153,[],[([64,30,241],[5729,22113,15969]),([48,20],[12]),([71,121,150],[30439,14055,4329]),([87,115],[10]),([19,57,129,146],[30433,14049,14049,4193,4193,4]),([3,80],[12]),([116,6,94,245],[6369,22753,6369,12009,2,16105]),([132,39],[25185]),([112,24,95],[12,20711,25321]),([7,56],[14465]),([4,96],[12]),([23,127],[10]),([55,72],[4]),([128,244],[22247]),([131,247],[23169]),([167,105],[10]),([224,12],[10]),([172,155],[2]),([189,206],[4]),([183,106,166],[10,2,4841]),([138,41,162],[5857,22241,15969]),([218,156],[10]),([235,173],[10]),([234,157],[10]),([144,26,161],[12,4,4705]),([199,107,122,182],[10,10,2,21225,4841,15593]),([8,58],[14433]),([147,74],[12]),([159,10],[12]),([160,27,42,177],[12,12,4,21089,4705,15457]),([174,191],[4]),([249,142],[10]),([163,90,123],[12,19689,32487]),([165,9],[23265]),([184,164],[8935]),([201,75],[25319]),([139,178],[22241]),([215,108,198],[10,2,4841]),([181,91,124],[2281,233,32487]),([200,43],[25313]),([180,197,92],[4,12,2281]),([140,194],[22241]),([217,28],[25313]),([176,175],[2]),([179,76,193],[12,18561,25735]),([192,29,44,209],[12,12,4,21089,4705,15457]),([216,158],[12]),([251,60],[14433]),([195,125,214],[19689,3305,4329]),([231,109],[10])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_4_c2 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(281,[],[([64,30,241],[5729,22113,15969]),([48,113,20],[14599,12,4359]),([72,121,138],[30471,30471,4]),([224,12],[10]),([184,122],[10]),([189,172],[2]),([200,123],[10]),([235,173],[10]),([19,58,145,162],[30465,14081,14081,4193,4193,4]),([3,23,53,98],[3337,12385,28801,21089,4705,15457]),([88,131,167],[10,14089,3849]),([8,25],[4]),([80,7,244],[4871,10,28423]),([24,57,143],[32385,10,25697]),([56,73],[4]),([40,71,148],[21121,19041,12]),([104,87,166],[2,12,14089]),([147,5],[24321]),([106,139,198],[32521,12,15625]),([116,38,99],[25185,2,4737]),([133,110],[22785]),([132,94,111],[22785,22785,4]),([128,95],[20743]),([144,245],[22281]),([96,4],[10]),([112,79,246],[20743,10,4871]),([216,124],[10]),([160,27,42,177],[12,12,4,21089,4705,15457]),([155,178],[22273]),([182,199,10],[4,23297,23297]),([181,108],[12]),([163,75],[12]),([192,29,44,209],[12,12,4,21089,4705,15457]),([201,107,180],[25353,8967,10]),([206,60],[19553]),([208,45,225],[12,4,15457]),([218,28],[25345]),([227,46],[2177]),([13,126,226],[14593,30849,25863]),([223,61,231],[19585,3329,30985]),([248,9],[4]),([176,43,193],[12,4,15457]),([156,91],[5895]),([159,77,229],[5895,22281,12])]),
  (537,[],[([64,23,129],[16167,32551,15969]),([48,241,20],[4193,12,12385]),([224,12],[10]),([73,138,155],[30503,30503,4]),([121,104],[2]),([201,139],[10]),([112,24,5],[12,10,28457]),([89,147,167,184],[10,14121,14121,3881,3881,4]),([126,109],[2]),([198,125],[12]),([217,140],[10]),([123,6],[1825]),([19,59,161,178],[30497,14113,14113,4193,4193,4]),([9,26],[4]),([25,58,8],[32385,2,9313]),([57,74,159],[4,25729,25729]),([41,72,164],[21121,19041,12]),([80,3,30],[10,5761,11905]),([105,122,88],[4,2,21801]),([116,99,38],[2,25185,2177]),([96,4],[10]),([128,247,79],[10,20775,2343]),([150,39,113,133],[6439,22823,2,4193,19073,13441]),([87,115,53,182],[10,27943,14121,10,3881,23847]),([132,95],[22817]),([144,111,94],[20777,20777,2]),([148,54,98,245],[6439,22823,6433,4193,9313,23137]),([160,244],[22311]),([163,249],[23169]),([114,149,246],[31527,23137,6433]),([127,110],[2]),([183,10,200],[23329,4,31009]),([107,156,199],[32553,12,10]),([124,197,216],[10,12,16681]),([172,43,194],[5921,22305,15969]),([176,28,193],[12,4,4705]),([179,76],[12]),([206,60],[19553]),([191,174],[2]),([192,29,44,209],[12,12,4,21089,4705,15457])]),
  (1097,[],[([218,156],[10]),([224,46,241],[12,4,15457]),([138,200,25],[12,5825,11073]),([208,30,45,225],[12,12,4,21089,4705,15457]),([227,79,94,244],[12,12,4,21191,4807,15559]),([48,20,145,2],[12,14663,4193,327,8289,6465]),([64,243,98],[10,32455,1217]),([112,5,78],[10,5831,11975]),([96,23,38,113],[12,12,4,21089,4705,15457]),([115,53,65],[10,5831,4193]),([99,71,148,165],[12,14669,14669,12,333,4]),([163,75,90,180],[12,12,4,21191,4807,15559]),([70,116,133],[14023,14023,4]),([54,108,197],[12615,28999,4295]),([6,128],[12]),([22,80,111],[10,10,21191]),([3,60,177,194],[12609,28993,28993,4193,4193,4]),([19,63,130],[10,14017,3777]),([147,40,55],[10,10,21089]),([179,42,57,162],[10,10,2,21089,4705,15457]),([131,73,88],[12,12,21191]),([74,155,172],[30535,30535,4]),([58,195],[12]),([10,27],[4]),([121,143],[11585]),([160,126],[20813]),([182,105],[10]),([122,150],[10]),([166,123,247],[12,6465,8513]),([106,183,201],[12,29005,16717]),([26,9],[2]),([167,142],[22849]),([176,175],[2]),([144,127,248],[20813,10,4941]),([230,93,213],[10,2,4807])]),
  (2121,[],[([150,133,88],[2,10,2247]),([155,172,138],[4,2,21869]),([224,241,12],[4,10,13665]),([235,218,207],[2,12,7009]),([158,184,201],[31585,10593,4]),([232,189,206],[10093,30061,4]),([144,26,41,161],[12,12,4,21089,4705,15457]),([139,156,74],[4,5831,21863]),([147,40,55,130],[10,10,2,21089,4705,15457]),([227,60,45,210],[10,10,2,31841,15457,4705]),([251,234,108],[2,14529,23405]),([230,93,213],[10,2,4807]),([11,193,28],[12,4,2145]),([27,109,191],[32449,10,14701]),([59,25,178],[20577,4193,15969]),([75,58],[2]),([48,20,2],[12,4193,8289]),([64,98,243],[32455,10,6337]),([70,104,53],[30407,2,1735]),([54,71,116],[4,12,4807]),([163,56,146],[10,2,15457]),([3,80,65],[12,12,31943]),([19,63,113],[10,14017,3777]),([6,23],[4]),([22,111,5],[10,2,15559]),([195,78,244],[8033,24417,16071]),([96,30],[20673]),([112,246],[10]),([211,79],[8033]),([99,73,164,181],[31085,14701,14701,16071,16071,4]),([115,38],[10]),([123,106],[2]),([107,124],[4]),([131,76,196],[19309,2925,4807]),([179,91],[12]),([43,10],[9313])]),
  (2185,[],[([224,241,12],[4,10,13665]),([235,218,207],[2,12,7009]),([227,60,45,210],[10,10,2,31841,15457,4705]),([231,124,143],[10,12,24929]),([87,149,22],[12,5729,10977]),([167,105,8],[10,6497,9441]),([208,225,30],[4,12,2145]),([251,189,198],[10,30945,25967]),([158,191,228],[32623,22247,4455]),([229,61,78],[23271,2279,4]),([233,125,142],[23407,2415,4]),([11,193,28],[12,4,2145]),([27,10],[2]),([192,159,244],[5999,22375,22247]),([176,2],[4449]),([19,63,65,82],[10,13921,13921,3681,3681,4]),([3,129,80],[28897,12,5863]),([48,20,97,114],[12,14567,14567,12,231,4]),([64,178,161],[32615,32615,2]),([112,24,39],[12,12,21089]),([128,6,95],[10,5863,10]),([131,54,90],[10,16239,17767]),([115,72,164],[12,14703,12]),([139,172,182],[30575,10,24943]),([123,140],[4]),([195,58,43],[10,10,31841]),([75,108],[32487]),([184,122,41],[10,6503,20705]),([59,196,214],[12,30951,16615]),([71,99],[10]),([179,76],[12]),([109,223,234],[25825,31087,3425]),([70,132,37],[12,5729,10977]),([55,104],[12519])]),
  (2313,[],[([99,82,37],[2,10,2145]),([104,121,87],[4,2,21767]),([224,241,12],[4,10,13665]),([235,218,173],[2,10,2417]),([96,23,38,113],[12,12,4,21089,4705,15457]),([107,180,90,165],[10,2,10,15729,32113,2417]),([115,98,4],[2,6401,23137]),([227,60,45,210],[10,10,2,31841,15457,4705]),([232,159,174,249],[12,12,4,21361,4977,15729]),([208,225,30],[4,12,2145]),([230,61,78],[23303,2311,4]),([251,234,140],[2,14593,23409]),([88,105,71],[4,2,21767]),([223,158,226],[6001,3169,22273]),([192,10,95],[10,5991,12135]),([176,28,43,193],[12,12,4,21089,4705,15457]),([206,76,93],[5991,5991,4]),([229,111],[12]),([3,65,20],[12,4,2145]),([19,2,53],[2,30305,7265]),([48,25,130],[31079,14599,4705]),([64,178,243],[32615,10,6497]),([128,5,244],[4359,4359,2]),([195,58,145],[10,6001,4193]),([179,91],[12]),([131,73,148],[12,4,2417]),([144,7],[10]),([147,55,40],[10,10,31841]),([112,79,246],[20743,10,4871]),([211,59],[10]),([80,22,97],[12,4,4705]),([109,70],[21863]),([163,63,196],[13057,2929,10593])]),
  (561,[],[([201,139],[10]),([224,12],[10]),([80,47,30],[5761,5761,2]),([89,138,40],[30505,5761,21793]),([208,11],[10]),([48,242,65],[10,4,1153]),([121,183,24],[12,5793,11041]),([64,21,129],[12,14633,297]),([105,184,145],[14123,22145,27425]),([192,10],[10]),([206,92,189],[19617,2,2857]),([217,140],[10]),([233,141],[10]),([36,53,70],[4,30369,4]),([114,81,19],[5801,10913,10]),([130,54,104],[15659,29857,17705]),([39,88,115],[2689,4737,25769]),([20,75,58],[30497,30497,2]),([4,96,241],[12,28321,22177]),([55,6],[9345]),([133,116,99],[2,22825,2]),([149,110,127],[22817,22817,4]),([150,8,247],[6433,6433,2]),([128,5],[4393]),([160,159,246],[2,22315,4393]),([112,26,95],[19243,5801,25385]),([144,111,161],[20777,4,2859]),([57,74],[4]),([25,155,163],[30497,16033,25897]),([9,176],[12]),([73,90],[4]),([165,41,148],[25217,2,4769]),([164,245],[24353]),([178,60],[12]),([123,156,215],[32555,12,15659]),([199,108,216],[2347,4,16169]),([249,142],[10]),([62,13,225],[9345,10,12]),([172,43,198],[5921,22313,19105]),([194,28,61],[2177,12,32385]),([125,174,232,209],[2859,12,22177,10,22305,28449]),([180,175],[6817])]),
  (1073,[],[([138,155,121],[4,2,21835]),([218,156],[10]),([224,12],[10]),([142,167,184],[31553,10561,4]),([130,24,7],[2177,23169,2]),([90,41],[5761]),([80,47,30],[5761,5761,2]),([140,71],[1865]),([133,116,39],[2,25217,2209]),([208,11],[10]),([215,172,189],[10059,30027,4]),([234,157],[10]),([48,242,65],[10,4,1153]),([128,6,25],[10,12,16715]),([64,21,145],[12,14665,329]),([106,201,161],[14155,22145,27457]),([56,89,99],[14505,2379,11593]),([122,139,105],[4,2,21835]),([40,132,149],[4769,19073,4]),([104,70,129,199],[27977,22145,14155,15489,23881,17217]),([150,115],[22857]),([55,19],[21665]),([36,53,75],[4,30529,13641]),([146,54,81],[15691,20809,25257]),([165,110,127],[22849,22849,4]),([20,59,76],[30529,30529,4]),([114,131,166],[4,31561,31561]),([4,96,241],[12,28321,22177]),([181,42,164],[25217,2,4769]),([247,230,175],[2,331,331]),([26,179,9],[16033,2,23169]),([74,177,196],[15521,12,16545]),([10,27,195],[4,30849,16033]),([58,91],[14505]),([194,61],[12]),([200,143],[13121]),([5,112],[12]),([144,248,95],[10,20809,2377]),([160,111],[20809]),([180,245],[24385]),([176,246],[22347]),([141,214,233],[10,12,16715])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_4_c3 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(2193,[],[([224,241,12],[4,10,13665]),([235,218,207],[2,12,7009]),([228,95,110,245],[12,12,4,21225,4841,15593]),([231,124,109,214],[10,10,2,31977,15593,4841]),([48,242,65],[10,4,1153]),([155,217,26],[12,5857,11105]),([208,225,143],[4,5999,29921]),([61,223,30],[25729,31873,5985]),([251,76,234],[14465,2,31081]),([158,189,200],[21359,3937,4463]),([226,77,94],[9857,29825,4]),([233,125,142],[23407,2415,4]),([252,13,229],[4,9065,30945]),([11,193,60],[12,14465,12]),([27,172,191],[30561,10,24929]),([75,92,197],[4,12,4841]),([91,179,42],[10,5761,10]),([123,182,161],[4329,4321,28385]),([139,122,165],[2,22249,10]),([128,6,47],[10,5857,12001]),([112,24],[12]),([192,10,159],[10,5999,10]),([176,28],[12]),([43,74],[21121]),([59,162],[10]),([64,21,38,81],[12,30953,4,4,2281,10]),([80,3],[10]),([71,88,133,150],[4,12,28905,4841,12,4]),([87,70,115],[2,10,9961]),([116,53],[4329]),([132,55],[10]),([196,56],[22383]),([180,107],[12]),([199,147,248],[8041,24417,23169]),([183,140],[12])]),
  (4369,[],[([36,98,19],[12,2,10881]),([48,242,65],[10,4,1153]),([20,79,53,163],[10,30337,14081,20097,3841,29961]),([4,81,57],[12,12545,19209]),([196,93,99,245],[12,20873,6529,24969,12,23169]),([212,60],[10]),([132,89,111,181],[12,22785,14737,24833,12,31617]),([148,71,107],[10,16273,17801]),([8,121,145],[12545,12,4353]),([24,143,125],[10,30593,20353]),([72,149,113],[12,4225,27393]),([88,131,39],[10,5761,10]),([64,21,47,177],[12,20609,14729,24705,393,31617]),([80,3,43],[10,16265,17793]),([128,25,241],[12,4353,8449]),([144,7],[10]),([38,96,129],[10,9993,32521]),([76,213,189],[12,12681,393]),([140,217,235],[12,29073,16785]),([156,139],[2]),([92,75],[2]),([104,166,23],[12,5761,11009]),([87,114],[22145]),([40,73,141],[32385,30593,12681]),([56,157,215],[7561,29065,10]),([200,167,249],[20881,6529,23297]),([216,124],[10]),([42,160,193],[10,10129,32657]),([108,27],[5761]),([112,95,246],[20745,10,4873]),([172,234,91],[12,5897,11145]),([178,147],[32145]),([180,5],[6529]),([116,54,133],[10,4,1289])])]
def ck_15_1_4_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_15_1_4_c0 ++ ck_15_1_4_c1 ++ ck_15_1_4_c2 ++ ck_15_1_4_c3
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_15_1_4_ok : ckAllOrbitsOk 15 1 4 114 ck_15_1_4_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_5_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(307,[],[([88,138,167],[30473,14089,4363]),([104,129],[22145]),([133,246,110],[6401,22785,12043]),([184,122],[10]),([20,74,163],[30465,14081,4227]),([24,73],[32417]),([36,242],[27809]),([65,46],[22657]),([81,47],[5763]),([21,164],[14081]),([80,241],[22145]),([144,111],[5897]),([149,132,40],[2,25217,2209]),([72,128,25],[25763,31905,12]),([56,89],[2691]),([5,145],[29961]),([8,148],[30883]),([96,245],[10]),([189,172],[2]),([200,123,183],[10,2,4875]),([224,12],[10]),([235,173],[10]),([155,58,178],[5891,22273,15491]),([216,124,139,199],[10,10,2,21259,4875,15627]),([181,198,108],[4,12,2315]),([248,126,141,231],[10,10,2,21259,4875,15627]),([201,107,177],[25353,8961,22145]),([218,28],[25345]),([206,76],[19585]),([156,43,182],[5889,22283,4867]),([232,125,140,215],[10,10,2,21259,4875,15627]),([9,179,27],[30849,14369,2209]),([160,75],[19587]),([190,11],[12]),([175,91],[19617]),([250,158],[10]),([176,59,92,195],[19587,19619,3203,2691,16003,10]),([180,44,194],[2211,18595,4739]),([197,214,109],[4,12,2315]),([217,60,193],[25347,8961,10]),([213,196],[2])]),
  (563,[],[([201,139],[10]),([89,40,130],[5761,22147,4739]),([65,242,46],[6273,22657,11907]),([36,74,115],[30497,13987,25387]),([81,70,180],[129,17185,29995]),([21,129,47],[297,24705,22817]),([80,116],[3747]),([20,75,179],[30497,14113,4227]),([25,138,155],[30497,30497,4]),([217,140],[10]),([224,241,62],[4,19587,9857]),([9,184,161],[28961,12,28449]),([105,24],[5761]),([73,90,144],[4,25763,25763]),([41,165,88],[19073,21153,10]),([57,26,148],[31873,4771,4769]),([5,145,112],[297,12,20779]),([96,164,245],[3875,10,24353]),([121,104,183],[2,12,14123]),([55,133,6],[19075,9345,6433]),([150,126],[22817]),([123,156,215],[32555,12,15659]),([149,110,127],[22817,22817,4]),([160,111],[5929]),([247,175,230],[29995,2,22315]),([233,141],[10]),([249,10],[4]),([198,216,125],[16683,12,2347]),([199,11,28],[23329,2337,4]),([172,59,194],[5923,22305,15491]),([197,124,157],[12,297,32555]),([206,92,189],[19617,2,2857]),([176,76,193],[19587,4,4257]),([218,44],[25377]),([213,60,196],[25219,2,4771]),([108,174,232],[2859,16171,10])]),
  (1075,[],[([138,155,121],[4,2,21835]),([218,156],[10]),([142,167,184],[31553,10561,4]),([215,172,189],[10059,30027,4]),([26,75,195],[32417,16001,15491]),([90,146,40],[22147,5763,11907]),([36,115,70],[13987,30369,9859]),([65,242,41],[6273,31051,17729]),([81,46],[7809]),([20,145,47],[19787,11425,22849]),([80,116],[3747]),([21,71],[32385]),([133,55],[25219]),([140,7],[1857]),([224,241,62],[4,19587,9857]),([234,157],[10]),([106,201,161],[14155,22145,27457]),([141,214,233],[10,12,16715]),([10,76,27],[14465,4,20641]),([74,25,91],[20641,4,2689]),([124,173,216],[32587,12,10]),([250,11],[4]),([42,181,89],[19073,21153,10]),([58,160,177],[25731,15489,4]),([96,245,164],[10,31555,1345]),([180,5],[24387]),([122,139,105],[4,2,21835]),([248,110],[12107]),([130,56,149],[131,13443,19075]),([129,112,150],[2,13473,31555]),([165,6],[6467]),([104,131,166],[22179,12,31561]),([128,127,199],[2,3907,10561]),([132,200],[10571]),([143,126],[2]),([176,111],[5961]),([247,191,230],[30027,2,22347])]),
  (403,[],[([20,163,73],[14081,30433,9859]),([36,64],[10]),([65,242,46],[6273,22657,11907]),([132,245,94],[24289,7905,12009]),([87,166,121],[14089,30441,9961]),([116,80],[22787]),([39,122,72],[30467,32385,9449]),([23,47],[11521]),([113,88],[29825]),([128,167],[3843]),([129,95],[5865]),([24,74],[32385]),([4,71],[17667]),([148,81],[27361]),([8,160],[12]),([144,241],[22273]),([164,91,106,181],[12,12,4,21225,4841,15593]),([184,58],[25315]),([180,92,107,197],[12,12,4,21225,4841,15593]),([244,62,77,227],[10,10,2,21123,4739,15491]),([224,12],[10]),([189,172],[2]),([228,61,76,211],[10,10,2,21123,4739,15491]),([235,173],[10]),([196,93,108,213],[12,12,4,21225,4841,15593]),([206,28],[19489]),([212,60,75,195],[10,10,2,21123,4739,15491]),([218,44],[25347]),([155,177],[22241]),([201,178,27],[8963,25313,2177]),([190,11],[12]),([200,43,157],[25313,12,2819]),([217,194,139],[8963,25359,9985]),([156,59,193],[5891,22241,15489]),([216,124],[10]),([183,10,140],[23299,12,14593]),([182,123,9],[233,23265,9441]),([176,175],[2]),([179,198],[3305])]),
  (1171,[],[([20,76,195],[30529,14145,4227]),([36,64],[10]),([218,156,201],[10,2,4943]),([26,172,181,198],[30529,16097,16097,4425,4425,4]),([23,133,73],[14049,32385,4943]),([87,70,115],[2,10,15491]),([65,242,46],[6273,22657,11907]),([71,88,148],[4,12,10063]),([90,163,184],[10,14153,3913]),([138,121,166],[2,10,15593]),([122,139],[4]),([4,75,81],[12611,12,5441]),([7,123,129],[12611,12,5441]),([39,112],[10]),([55,113],[10]),([42,91],[2689]),([74,124],[14569]),([10,27],[4]),([116,245,94],[6369,22753,12009]),([132,95],[7907]),([164,106],[12]),([180,58],[10]),([161,47],[20803]),([177,143],[5967]),([167,142,248],[22849,6465,16207]),([160,241],[4417]),([176,250],[10]),([80,196],[3907]),([128,199],[3907]),([212,109,229],[12,4,15593]),([231,158],[12]),([215,157,232],[12,4,15695]),([228,61,211],[10,2,4739]),([244,62,77,227],[10,10,2,21123,4739,15491])]),
  (2195,[],[([20,77,211],[30561,14177,4227]),([235,218,207],[2,12,7009]),([27,197,189,172],[16097,30561,30561,361,361,2]),([23,133,150],[14049,14049,4]),([87,70,115],[2,10,15491]),([36,147,64],[14051,10,7907]),([71,125,214],[12649,29033,4329]),([39,72,112],[32385,10,25731]),([11,28],[4]),([65,242,46],[6273,22657,11907]),([233,13],[23393]),([164,57],[10]),([91,179,162,42],[10,22147,5761,2,10,2179]),([75,92],[4]),([4,74,88],[17763,7395,18799]),([113,47],[20707]),([81,76],[865]),([244,62,227],[10,2,4739]),([80,148],[3811]),([180,245,94],[6497,22881,12009]),([196,59],[10]),([116,165,182],[14703,14703,4]),([132,55],[10]),([139,122],[2]),([212,109,229],[12,4,15593]),([228,95,110],[12,12,21225]),([129,7,124],[10,865,12643]),([231,143],[12]),([123,161,200],[4321,12,17249]),([43,26,140],[2,2785,2785])]),
  (787,[],[([20,74,99],[30465,13953,25385]),([36,179,64],[14115,10,7971]),([196,59],[10]),([65,242,39],[6273,31017,17665]),([201,107,184],[25353,2,4905]),([148,94,5],[7937,24323,12]),([212,60,75,195],[10,10,2,21123,4739,15491]),([224,241,62],[4,19587,9857]),([228,61,76,211],[10,10,2,21123,4739,15491]),([4,72,21],[17699,4,27939]),([81,73,180],[769,17185,12]),([164,96,95],[7971,7937,2]),([116,54,133],[10,4,1289]),([114,149,87,182],[17155,29825,17187,10,2865,14121]),([113,80,40],[20745,12,16169]),([132,89,111],[12,22785,24833]),([244,77,227],[10,2,15491]),([104,121,129],[4,22145,5377]),([145,46],[7937]),([144,47],[5889]),([24,139,122],[30497,30497,2]),([25,138],[30497]),([88,167],[14089]),([9,176],[12]),([160,183],[3331]),([246,175,229],[29993,2,22313]),([172,189],[4]),([206,234,28],[10,19489,25377]),([198,11,140],[23297,12,14625]),([217,44,174],[25345,12,2851]),([251,156,199],[14625,30977,10]),([10,123,200],[14593,31009,12]),([191,12],[12]),([223,29,231],[12,3329,16161])]),
  (2323,[],[([20,74,99],[30465,13953,12137]),([36,211,64],[14179,10,8035]),([235,218,173],[2,10,2417]),([24,121,138],[30465,30465,4]),([184,201,156],[4,12,2417]),([27,124,141],[32513,32513,4]),([91,164,179],[10,10,21361]),([139,89,106],[20745,20745,4]),([155,183],[10]),([8,145,140],[12,12643,865]),([107,177,199],[22145,12,16641]),([248,126],[10]),([200,249,158],[24417,8033,12145]),([232,159,174],[12,12,21361]),([65,242,46],[6273,22657,11907]),([224,241,12],[4,10,13665]),([75,197,189],[12,12649,361]),([230,77,94],[23305,2313,4]),([43,76,176],[32385,10,25731]),([11,193,215],[12,30977,16641]),([59,28],[31873]),([123,166,181],[10,10,21361]),([251,223,234],[12,2,3425]),([192,47],[5985]),([144,111],[5897]),([81,131,4],[32521,10,6403]),([72,149,39,114],[12,20609,4227,25219,27395,4739]),([88,71],[2])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_5_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(4371,[],[([20,99],[13953]),([24,121,231],[30465,14209,30097]),([28,125,235],[32513,14209,31121]),([36,163,64],[14083,10,7939]),([65,47,227,242],[20611,17281,6273,4739,4739,18563]),([12,189,209],[12673,12,4481]),([92,195,178,43],[10,22147,5761,2,10,2179]),([76,93],[4]),([140,177,107],[4353,20745,29825]),([156,181,199],[22281,10,16649]),([208,175,241],[6033,22401,22273]),([252,190,13],[10,4,9601]),([81,4,73,131],[10,769,32521,12547,1283,10]),([88,114,39],[22147,5761,2179]),([72,149,113],[12,4225,27393]),([228,21,95],[11137,12,10]),([116,54,5],[10,6401,9345]),([129,89,56],[29825,12,5763]),([132,96,245],[22787,6401,10]),([148,71,111],[10,7937,25729]),([196,108],[12]),([212,60,75],[10,10,21123]),([180,58],[10]),([80,77,244],[20355,10,12]),([164,91,213],[12,2961,12]),([230,23],[11137]),([40,167,128],[14083,10,7939])]),
  (1555,[],[([116,99,54],[2,10,2179]),([20,195,75],[14145,30497,9859]),([36,64],[10]),([212,60],[10]),([126,109],[2]),([218,108,201],[25385,2,4937]),([125,213,232],[10,12,16681]),([65,242,40],[6273,31049,17697]),([121,138,55],[4,27977,1833]),([214,156,173],[10025,29993,4]),([189,206],[4]),([224,241,62],[4,19587,9857]),([228,61,76,211],[10,10,2,21123,4739,15491]),([124,70,39],[1865,21827,31873]),([4,73,21],[17731,4,27971]),([81,74,196],[801,17217,12]),([113,88,6,165],[29825,10,17185,27937,12,28963]),([114,133,150],[13443,31529,4]),([87,115,5,198],[10,27937,14153,23169,3913,23873]),([132,80],[22819]),([244,77,227],[10,2,15491]),([164,96,95],[7971,7971,2]),([180,94,111],[8001,8001,4]),([148,90,245],[12,6433,8481]),([160,46],[5923]),([161,47],[5923]),([176,155,250],[19779,10,9505]),([25,183,200],[14145,14145,4]),([26,139],[32545]),([10,184],[28993]),([41,129],[10]),([89,130],[22147]),([145,105],[29825]),([104,112,246],[11555,27937,10])]),
  (611,[],[([105,146,56],[22177,5795,15661]),([121,184,145],[14125,22177,27425]),([201,139],[10]),([150,71,116],[6443,20781,2349]),([217,140,155,200],[10,10,2,21293,4909,15661]),([25,74,91],[32417,32417,4]),([21,70,2],[30369,27841,1697]),([22,48,47],[25251,24737,2]),([65,82,131],[4,17089,14635]),([36,63,179],[11425,14115,10529]),([37,90],[30497]),([53,164,243],[14115,27841,29473]),([81,46],[22689]),([97,181],[17185]),([96,241],[22177]),([57,149,106],[4803,2723,12]),([41,144,165],[10,16065,3267]),([73,180,26],[12,31905,11969]),([9,161],[12]),([89,166],[12]),([6,176],[29995]),([112,242],[22211]),([224,12],[10]),([160,247,126],[22317,5933,12077]),([249,142,157,232],[10,10,2,21293,4909,15661]),([172,59,199],[5923,22315,19139]),([198,125,215],[12,4,4909]),([233,141,156,216],[10,10,2,21293,4909,15661]),([206,28,189],[19489,2,2849]),([78,29,211],[20641,10,4769]),([223,77,229],[19617,3265,12]),([13,207],[10]),([235,109,252],[25387,4,9409]),([208,93,11],[19651,10,9377]),([227,174,45],[29987,10,5921])]),
  (1123,[],[([218,156],[10]),([224,241,78],[4,19619,9889]),([234,172,191],[10,12,25921]),([106,155,41],[30539,5793,21825]),([26,75,92],[32417,32417,4]),([138,200,25],[12,5825,11073]),([65,48,37],[2,12,15043]),([147,70,53],[15691,25933,2]),([248,105,127],[14529,2381,11585]),([56,121,87],[2755,21155,27981]),([150,133,7],[2,6465,23235]),([122,165,57,145],[10,5827,22209,11971,28353,10]),([131,36,63,162],[10947,12993,21325,11425,19789,31555]),([21,2,71],[27841,30401,7361]),([22,91,116],[30529,14017,25419]),([72,167,143],[1355,25761,22851]),([82,180,243],[17217,6305,29505]),([96,46],[5795]),([97,47],[5795]),([81,132,146],[17089,14667,18595]),([166,128,247],[22851,6465,10]),([58,161,107],[10,2723,29857]),([182,201,42],[16715,25249,11075]),([90,160,27],[25795,31937,12]),([74,177,196],[15521,12,16545]),([10,181],[30915]),([112,242],[22211]),([6,192],[30027]),([195,11,212],[23201,4,30881]),([176,126],[5965]),([250,173,207],[10,12,25921]),([140,189,217],[2893,12,10]),([141,190,233,209],[2893,12,22209,10,22337,28481])]),
  (2147,[],[([155,172,138],[4,2,21869]),([235,218,207],[2,12,7009]),([158,184,201],[31585,10593,4]),([147,41,88],[2211,9891,21153]),([150,133,56],[2,25251,2243]),([157,8],[1889]),([232,189,206],[10093,30061,4]),([227,46,93],[2211,9891,21153]),([27,213,76],[16065,32417,10]),([107,161,58],[22177,5795,12]),([224,241,12],[4,10,13665]),([233,13],[23393]),([141,108,7],[5835,1889,8545]),([11,28,196],[4,30913,4801]),([231,61],[25283]),([78,225,47],[4257,31907,12]),([77,208,229],[25763,12,3267]),([228,242,174],[18595,19819,10083]),([230,142,252],[12,13675,19309]),([249,26,127],[14369,2413,12141]),([62,234,246],[4963,19107,18795]),([223,126,173],[5997,19809,21357]),([251,92,192],[14497,12,25795]),([226,63],[12]),([211,2,36],[29537,11107,17601]),([96,70,87],[19619,19619,4]),([97,48,116],[5795,16545,10435]),([53,81],[10]),([243,71,82],[7361,1185,5315]),([22,42],[16747]),([21,132],[14017]),([37,65],[10]),([212,75,193],[10,28321,15521])]),
  (2339,[],[([235,218,173],[2,10,2417]),([229,111,126,246],[12,12,4,21259,4875,15627]),([133,105,70,87],[12,4363,4363,8459,8459,4]),([149,72,183],[10,32625,1387]),([21,73,90],[30465,30465,4]),([197,75],[10]),([181,198,108,123],[4,12,12,2315,9995,21259]),([24,150,138],[14081,30465,267]),([200,249,158],[24417,8033,12145]),([184,201,156],[4,12,2417]),([155,58,178],[5891,22273,10097]),([139,189],[12657]),([91,141,215],[14603,30987,4363]),([107,165,180],[10,10,21361]),([88,55,130],[20643,4257,9995]),([104,132],[10]),([8,140,145],[12643,12,5473]),([40,128,148],[10,16033,3235]),([56,129],[10]),([248,144],[12]),([216,159],[8033]),([232,125],[10]),([27,76,93],[32417,32417,4]),([5,97,92],[12,12643,865]),([43,176,196],[10,16033,3235]),([59,177],[10]),([245,78],[10]),([11,193,212],[12,30881,16545]),([37,20],[2])]),
  (4387,[],[([21,70,87],[30369,30369,4]),([24,150,167],[14081,14081,4]),([104,214,55,130],[14219,5795,22177,11139,27523,9995]),([88,105],[4]),([133,111,246],[22787,6401,4875]),([149,199,72],[32657,10,6539]),([197,109,124],[12,12,21259]),([28,77,231],[32417,16129,30987]),([213,91,73],[10,22417,28561]),([40,89,128],[32417,10,25763]),([56,148,129],[12,10,28321]),([181,96,132],[22915,9617,31491]),([245,78,212],[10,29057,10625]),([5,93,97],[12675,12,5505]),([53,115,20],[12,5665,10913]),([229,80],[13187]),([37,65],[10]),([165,107,122,182],[12,12,4,21259,4875,15627]),([184,25,159],[6531,22913,10]),([243,47],[2211]),([216,139,9,164],[10,24451,8075,9473,25867,30883]),([8,141,145],[12675,12,5505]),([232,140],[10]),([58,217,155],[14211,2819,10]),([248,157,175],[7553,12,24961]),([200,160,249],[22915,6529,10]),([174,223,29],[2961,5889,12])]),
  (1571,[],[([213,76],[10]),([218,201,60],[2,25379,2371]),([224,241,78],[4,19619,9889]),([229,77],[10]),([55,22,2],[5665,1697,8353]),([131,82,20],[9515,6435,10]),([21,70,91],[30369,30497,13643]),([53,115,36],[12,2,10915]),([65,48,40],[2,31019,15139]),([195,11,63],[23201,13121,25411]),([165,116,6],[5931,24355,23203]),([133,71,150],[10,4,1323]),([37,80,74,196],[10,30499,14147,20259,3907,12]),([121,138,145],[4,22177,5409]),([56,89,129],[32419,10,4257]),([130,57,81],[12,9515,23371]),([104,112,139],[11555,30507,26947]),([199,166,127],[5971,13121,7971]),([149,106,246],[12,6433,8481]),([105,146,184],[22177,14123,17217]),([181,164,96],[2,7971,7971]),([245,90],[12577]),([5,92,75],[12609,12609,2]),([26,47],[24865]),([97,180,197],[17217,17217,4]),([25,111],[12107]),([161,46],[7969]),([160,110],[5931]),([243,191,226],[30019,2,22339]),([247,125],[10]),([41,155],[30529]),([10,156,192],[14625,12,25923]),([176,200],[3363]),([124,173,216],[2859,12,10]),([227,190,29],[30019,25121,5921])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_5_c2 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(1219,[],[([218,156,201],[10,2,4943]),([122,57,162],[5827,22209,10063]),([74,91],[4]),([138,161],[22209]),([76,3],[1857]),([65,48,37],[2,12,15043]),([70,87,53],[4,2,21699]),([77,210,229],[10,12,16579]),([167,88,132],[6477,22861,12111]),([78,163,180],[31553,10561,4]),([22,2,241],[27873,27873,2]),([23,133,107],[14049,30529,19277]),([26,181,108],[16097,32449,12]),([38,63],[11489]),([112,46],[5827]),([113,47],[5827]),([97,54],[12]),([224,12],[10]),([228,13],[23233]),([58,123,166],[2755,4835,10]),([128,177,242],[2893,22243,24385]),([7,27],[13645]),([106,172,183],[12621,12,4429]),([10,182],[30947]),([42,160],[10]),([90,73,148],[2,10,2383]),([82,71,99],[707,4,10]),([244,62],[10]),([72,36,147],[21729,10063,14051]),([79,98],[31425]),([81,64,196],[2,17217,10563]),([195,92],[12]),([75,197],[12]),([243,226,143],[2,29923,29923]),([94,29,212],[20673,10,4801]),([176,142,248],[5967,22351,16207]),([234,157,217],[10,2,4943]),([189,60,216],[5955,22349,19171])]),
  (2243,[],[([235,218,207],[2,12,7009]),([77,3],[1889]),([65,48,37],[2,12,15043]),([73,179,132],[10095,2415,32109]),([70,87,53],[4,2,21699]),([78,61],[2]),([228,13],[23233]),([233,189,46],[10095,2403,32097]),([224,241,12],[4,10,13665]),([75,178,197],[10,12,16579]),([123,58,161],[5827,22209,10]),([158,252,225],[19311,22241,9057]),([227,79],[12]),([94,47],[31939]),([27,92,109],[32449,32449,4]),([99,133,71,164],[17123,12,14701,10,21359,365]),([244,74,88],[17761,7393,18799]),([148,64,81],[13027,27361,4]),([212,28,229],[11969,4,16065]),([82,63,72,196],[22721,739,17249,26849,10593,30061]),([163,54],[25967]),([243,143,226],[29923,2,22243]),([22,42,2],[3439,27873,28003]),([36,76,147],[30561,14051,25455]),([97,149,162],[17121,14701,18627]),([98,57],[31085]),([23,104,214],[30433,14177,30063]),([38,108],[30561]),([112,150],[3811]),([113,242],[24257]),([211,59,124],[10,9955,2755]),([231,174,248],[365,4,15727]),([62,247,230],[19139,4835,2])]),
  (1177,[],[([64,241,24],[22113,16199,12513]),([48,20],[12]),([71,124,198],[30535,14151,4329]),([7,129,121],[12,12513,225]),([87,115],[10]),([19,60,177,194],[30529,14145,14145,4193,4193,4]),([23,6,96,127],[2,10,10,2281,9961,21225]),([3,30,80],[11905,12,2689]),([74,172,184,201],[30535,14151,14151,4431,4431,4]),([138,166],[10]),([116,94,245],[22753,6369,16105]),([122,139],[4]),([55,123,132],[12617,12,5447]),([90,163],[10]),([164,106],[12]),([39,112],[10]),([180,42],[25185]),([128,95],[5863]),([131,199],[3913]),([167,9,142,248],[6465,22849,6465,12111,2,16207]),([160,27],[12]),([10,59],[14465]),([4,144],[29927]),([26,175],[10]),([58,75],[4]),([176,244],[22343]),([179,250],[23169]),([215,157,232],[12,4,15695]),([218,156],[10]),([224,12],[10]),([247,110,125,230],[10,10,2,21225,4841,15593]),([231,109,214],[10,2,4841]),([234,191],[12]),([208,45,225],[12,4,15457])]),
  (2201,[],[([64,30,241],[5729,22113,15969]),([48,161,20],[14695,12,4455]),([71,125,214],[30567,14183,4329]),([75,172,189],[30567,30567,4]),([87,150,115],[14057,10,7913]),([224,12],[10]),([235,218,207],[2,12,7009]),([19,210,61,193],[14177,30561,14177,97,2,4193]),([11,28],[4]),([233,13],[23393]),([27,60,10],[32385,2,9313]),([116,6,94,245],[6369,22753,6369,12009,2,16105]),([128,95],[5863]),([112,24,39,129],[12,12,4,21089,4705,15457]),([7,56,146],[14465,30817,15457]),([23,96,127],[10,10,21225]),([3,26,80],[3433,12,12135]),([195,43,191],[10,6785,25697]),([59,76],[4]),([176,159,142],[20847,20847,2]),([192,244],[22375]),([179,107,124],[19689,19689,4]),([251,223,234],[12,2,3425]),([132,182,55],[32623,10,6505]),([196,147,74],[5999,10,12]),([199,122],[10]),([91,164,200],[10,19175,17255]),([180,140],[29927])]),
  (2329,[],[([64,241,25],[22113,16231,12545]),([224,12],[10]),([48,113,20],[14599,12,4359]),([235,218,173],[2,10,2417]),([72,121,138],[30471,30471,4]),([8,124,141],[12641,12641,4]),([75,189,201],[30567,14183,4465]),([155,106,181],[5897,22279,10097]),([139,156],[4]),([184,10,158,249],[6497,22881,6497,12145,2,16241]),([200,123],[10]),([24,143,215],[10,14177,3937]),([91,140,179],[32519,10,25865]),([232,159,174],[12,12,21361]),([107,180,199],[10,12,16647]),([88,23],[5729]),([56,7],[9345]),([104,166,71],[12,5767,11015]),([216,131,145],[13161,27489,18561]),([40,147,183],[12,1383,31593]),([248,126],[10]),([19,61,193,210],[30561,14177,14177,4193,4193,4]),([11,28],[4]),([27,191,60],[10,32385,19553]),([59,76],[4]),([43,176],[10]),([80,3,30],[10,5761,11905]),([230,13],[23297]),([160,5,79],[22281,5895,10]),([96,4],[10])]),
  (2249,[],[([115,78,244],[7873,24257,16071]),([224,241,12],[4,10,13665]),([112,2,30],[22209,5825,11873]),([48,20,161,178],[12,14695,14695,359,359,4]),([64,63],[2]),([96,79,23],[20711,12,19143]),([99,164,71],[14701,12,4461]),([123,172,189],[30573,30573,4]),([227,45,60,210],[10,10,2,21089,4705,15457]),([235,218,207],[2,12,7009]),([19,56,65,146],[30401,13921,14049,5345,15457,2791]),([195,43,58],[10,10,21089]),([3,193,61],[29025,12641,97]),([179,76,91,196],[12,12,4,21191,4807,15559]),([131,54,74],[10,16237,3439]),([147,55],[10]),([163,41],[10]),([243,46,226],[10,2,4705]),([211,93,228],[12,4,15559]),([59,213,108],[30919,14567,9927]),([75,109],[32455]),([70,104,149],[30407,14055,15559]),([22,80],[10]),([6,26,128],[3439,12,12141]),([11,28],[4]),([139,122],[2]),([155,138,217],[2,12,14191])])]
def ck_15_1_5_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_15_1_5_c0 ++ ck_15_1_5_c1 ++ ck_15_1_5_c2
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_15_1_5_ok : ckAllOrbitsOk 15 1 5 104 ck_15_1_5_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_6_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(819,[],[([36,179,74],[14115,30497,9859]),([65,242,40],[6273,31019,17697]),([20,47,129],[11425,19755,31521]),([21,73,180],[30465,14113,12]),([81,46],[7809]),([80,164],[3843]),([104,183,138],[14123,30505,9995]),([133,246,110],[6401,22785,12043]),([149,111],[7939]),([144,184],[3875]),([145,5],[22281]),([148,96,245],[7939,24321,10]),([88,139],[30505]),([24,241],[27937]),([25,75],[32385]),([9,176],[12]),([160,249],[10]),([201,59],[25347]),([224,12],[10]),([206,189,28],[2,19489,5921]),([172,123,193],[5931,22273,15617]),([235,207,29],[12,25377,19489]),([10,140,192],[14593,12,25891]),([191,92,174],[19617,2,2857]),([251,156,195],[14625,30849,22275]),([218,194,44],[8995,25377,2179]),([217,108,198],[25353,8971,4875]),([197,124,214,109],[12,4,12,15627,32011,2315]),([200,60,210,45],[2339,18723,2339,15491,31875,2179]),([234,125,209],[25387,8993,22177]),([173,190],[4]),([199,11,93],[23329,2313,14497]),([196,141,213],[19723,4,4393]),([233,61,216],[25347,2,4899]),([212,225],[18593]),([229,126,77],[12,10,9481])]),
  (2355,[],[([24,141,215],[30561,14177,4363]),([88,138],[30473]),([91,189,201,218],[30569,14185,14185,4465,4465,4]),([155,183],[10]),([139,156],[4]),([8,140,145],[12643,12,5473]),([104,129],[22145]),([72,128],[25763]),([107,177],[22145]),([40,132,149],[4769,19073,4]),([56,148],[12]),([133,246,110],[6401,22785,12043]),([181,111],[22883]),([184,249,158],[6497,22881,12145]),([200,123],[10]),([232,159,174],[12,12,21361]),([216,173,233],[12,4,15729]),([235,207],[12]),([248,126,231],[10,2,4875]),([20,77,47],[30561,11425,31875]),([21,76],[30561]),([27,211],[16001]),([36,242],[27809]),([65,46],[22657]),([81,212],[17249]),([80,241],[22145]),([144,245],[22281]),([192,251],[10]),([224,12],[10]),([197,180,43],[2,25217,2209]),([75,176,28],[25763,31905,12])]),
  (4403,[],[([88,167],[14089]),([24,73,163],[32417,16001,15491]),([36,77,227,242],[30593,14211,27809,15491,15491,18563]),([65,43,178],[31115,14729,4739]),([20,47,177],[11425,19851,31617]),([81,164],[17153]),([21,228,241],[14209,8321,18593]),([28,189],[30593]),([92,231],[16137]),([104,129],[22145]),([133,111,246],[22787,6401,4875]),([208,235,245],[3459,22409,18825]),([197,124,141],[12,265,4]),([12,29],[4]),([252,190,13],[10,4,9601]),([40,89,128],[2689,10,25763]),([62,93,159],[21155,2819,2825]),([126,223,224],[2955,25859,4]),([76,27,209],[20641,15521,12]),([250,91,201],[14497,1409,1419]),([144,139,199,248],[15235,31619,10,15627,28033,6529]),([156,107,182],[5897,22283,4875]),([140,181,217],[4361,12,17289]),([108,157,193],[2825,22145,22273]),([72,25],[31905])]),
  (1587,[],[([218,201,60],[2,25379,2371]),([224,241,62],[4,19587,9857]),([36,115,70,130],[13987,30369,19755,9859,18563,15491]),([65,242,40],[6273,31049,17697]),([20,41,75],[3403,30497,32387]),([81,74,196],[801,17217,12]),([21,47,129],[24705,297,31521]),([80,46,145],[5763,32585,31521]),([121,138,55,104],[4,27977,2,1833,21801,2723]),([133,116,6,105],[2,6433,12,23203,15179,17731]),([164,96,245],[7971,24353,10]),([161,112,5],[5931,22313,10]),([89,156,139],[30537,30537,2]),([90,111],[24865]),([25,180,155],[16033,30497,19787]),([26,76,195],[32385,16001,4227]),([160,127,110],[5931,5931,2]),([165,184],[16681]),([149,200],[17225]),([10,192],[12]),([150,126],[22817]),([176,246],[22347]),([199,11,216],[23329,4,31009]),([247,191,230],[30027,2,22347]),([124,231,157],[12,32555,10027]),([13,142,225],[14625,12,4385]),([215,232,12,29],[4,23329,2337,23329,12097,4]),([228,61,208],[10,6819,25731]),([125,190,233,209],[2891,16203,22177,10,22337,28481])]),
  (4659,[],[([25,138,155],[30497,30497,4]),([92,235,141],[14217,32553,23443]),([89,40,130],[5761,22147,4739]),([65,47,227,242],[22689,17281,6273,4739,4739,18563]),([36,115,70],[13987,30369,9859]),([20,129],[19755]),([81,77],[897]),([21,228,241],[14209,8321,18593]),([80,116],[3747]),([28,218],[14209]),([172,123,198],[5931,22313,10131]),([156,173],[4]),([201,175,250],[22915,6529,5011]),([217,140],[10]),([9,157,164,200],[12675,30883,1411,24971,10,31627]),([108,216,193],[16169,22145,28449]),([124,197],[10]),([249,142],[10]),([247,24,111],[14369,2347,12075]),([41,148,165],[4769,19073,4]),([57,161,88],[15489,21155,9889]),([73,232,144],[29065,25763,8067]),([105,133],[10]),([233,160],[8067]),([121,104,183],[2,12,14123]),([150,55,127],[6441,22819,25729])]),
  (3123,[],[([142,125],[2]),([231,143],[12]),([235,218,61],[2,25411,2403]),([133,116,55],[2,25219,2211]),([138,155,56],[4,28009,1865]),([224,241,12],[4,10,13665]),([232,46,77],[2371,23369,21121]),([141,40,71],[21859,1897,21121]),([36,115,70],[13987,30369,9859]),([65,242,41],[6273,31081,17729]),([20,42,76],[3435,30529,32387]),([81,75,212],[833,17249,12]),([21,47,145],[24705,329,31553]),([80,161],[32617]),([180,245,6],[24385,24385,4]),([177,196,5],[16545,22345,24385]),([96,26],[16233]),([91,173,111],[32585,24897,32075]),([90,200,146],[14185,22147,27489]),([27,172,211],[30561,16001,15683]),([176,7,201],[22347,3395,23905]),([181,110,127],[8001,8001,4]),([11,156],[14657]),([192,217],[3395]),([106,112,246],[11619,28001,10]),([165,122],[12]),([248,139,167],[12609,1345,10]),([150,129],[8865]),([105,140,157],[30571,30571,4]),([130,104,215],[29857,17251,14187]),([128,247,121],[10,15171,17729])]),
  (2451,[],[([20,77,211],[30561,14177,4227]),([132,245,94],[24289,7905,12009]),([87,125,197,214],[30569,14185,14185,4329,4329,4]),([23,47],[11521]),([65,46,242],[22657,6273,16003]),([116,80],[22787]),([128,124],[20323]),([27,189,218],[30561,14177,4465]),([139,179],[22243]),([129,95],[5865]),([155,177],[22241]),([196,59,74],[10,10,21123]),([24,215],[14177]),([91,164],[10]),([75,92],[4]),([180,107],[12]),([36,64],[10]),([39,72],[32385]),([113,88],[29825]),([148,71],[10]),([4,76,81],[12643,12,5473]),([212,109,229],[12,4,15593]),([228,61],[10]),([244,62,227],[10,2,4739]),([184,249,158],[6497,22881,12145]),([235,173],[10]),([192,159,241],[5999,22369,22241]),([200,43,183],[25313,2,4865]),([123,176,28],[25859,32001,12])]),
  (4499,[],[([20,73,163],[30433,14081,15491]),([132,95,245],[7907,24289,4841]),([196,93,108,213],[12,12,4,21225,4841,15593]),([212,60,75,195],[10,10,2,21123,4739,15491]),([36,227,64],[14211,10,8067]),([65,47,242],[20611,6273,4739]),([87,121,166,181],[30441,14089,19857,15593,15593,18665]),([116,80],[22787]),([148,71,91],[10,16271,3473]),([164,72,81],[10,27393,5345]),([4,77],[12675]),([228,76],[10]),([244,62],[10]),([180,58],[10]),([23,230,241],[14209,27905,18657]),([39,88,125],[2689,30593,30601]),([113,43,178],[31121,14735,4739]),([129,167],[17153]),([24,177],[399]),([128,231],[3971]),([28,189],[30593]),([92,235],[14217]),([12,29],[4]),([174,141,9],[5903,1921,8577]),([223,110,224],[6025,4,25827]),([250,27,159],[14369,2449,12177])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_6_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(3219,[],[([20,211,76],[14177,30529,9859]),([23,214,124,133],[14177,30529,14049,9961,5999,5481]),([87,70,115],[2,10,15491]),([36,64],[10]),([65,242,46],[6273,22657,11907]),([71,88,148],[4,12,10063]),([39,112],[10]),([113,47],[20707]),([116,245,94],[6369,22753,12009]),([180,95],[8003]),([132,55],[10]),([164,80],[22883]),([196,74],[10]),([228,61],[10]),([81,75,4],[833,10,8515]),([212,109,229],[12,4,15593]),([90,217,172],[14185,30537,10063]),([138,173,248],[30575,28001,15695]),([26,143],[12143]),([177,218],[17249]),([183,142],[8001]),([176,241],[22337]),([231,158],[12]),([27,77],[32385]),([11,125],[14561]),([192,251],[10]),([167,128],[22883]),([199,122],[10]),([7,123,129],[12611,12,5441]),([42,91],[2689])]),
  (9363,[],[([20,70],[30337]),([29,229],[16097]),([13,225],[12]),([36,64],[10]),([65,115],[14569]),([224,94],[6057]),([212,76,109],[4533,12,14569]),([228,211,61],[2,10,2179]),([77,232],[31049]),([93,196],[10]),([26,124,181],[32481,16097,4329]),([87,121,133],[30441,14057,4329]),([23,73],[32385]),([39,88],[2689]),([71,148],[12]),([80,163,244],[31555,10,6465]),([81,4],[10]),([113,55],[12]),([90,172,184],[30537,14153,4431]),([74,91],[4]),([138,166],[10]),([116,214],[14767]),([164,106],[12]),([180,58],[10]),([161,139],[29921]),([42,160],[10]),([122,199],[12]),([128,247],[10])]),
  (4883,[],[([20,75,99],[30497,13953,12169]),([156,195,235],[22275,14225,3977]),([36,227,64],[14211,10,8067]),([65,39,114],[31017,14601,4739]),([172,107,197],[5929,22281,10131]),([201,122,167],[6545,20883,2451]),([28,232,125],[16161,32513,10]),([92,141],[32553]),([76,93,215],[4,31017,4905]),([25,5,47],[8969,24833,25217]),([145,95,96],[5897,5897,4]),([148,111],[7937]),([212,60],[10]),([24,231,121],[14209,30465,22417]),([88,113],[22145]),([144,241],[22273]),([196,108],[12]),([116,54,21],[10,6403,5665]),([133,110],[22785]),([182,87,104],[11049,26003,4]),([132,89,245],[12,6401,8449]),([228,73,80],[22417,8067,24835]),([40,149],[19073]),([129,242],[6401]),([164,72],[10]),([180,81],[27425]),([4,77],[12675]),([244,62],[10]),([126,13],[9473])]),
  (4707,[],[([25,74,155,164],[32417,30497,16065,14635,2451,25899]),([105,146,56],[22177,5795,15661]),([121,232,145],[14221,22177,27521]),([108,194,218,59],[22177,14219,5795,13603,15763,11139]),([172,200,235],[10,14227,3987]),([156,173],[4]),([201,175,250],[22915,6529,5011]),([217,140],[10]),([9,157,161],[12675,12,5505]),([89,144],[25795]),([73,131],[10]),([124,193],[22177]),([41,149,166],[4801,19105,4]),([57,165],[16067]),([233,160],[8067]),([249,142],[10]),([150,71,116],[6443,20781,2349]),([198,127,247],[22915,6529,4909]),([214,197,44],[2,25249,2241]),([28,229,77],[16065,32417,10]),([92,192,29],[25795,31937,12]),([60,109,212],[2723,12,10]),([12,209,93],[12,14529,193]),([76,179],[10]),([22,2,241],[8353,8353,2])]),
  (3171,[],[([224,241,12],[4,10,13665]),([227,46,93],[2211,9891,21153]),([232,126,173],[2381,10061,21323]),([235,218,61],[2,25411,2403]),([56,121,87],[2755,21155,28011]),([147,82,70],[9547,15691,675]),([53,116,81],[14019,10,27297]),([78,225,13,47],[4257,9377,31907,10,12,25443]),([77,208,229],[25763,12,3267]),([228,242,158],[18595,19787,10051]),([141,234,172,206],[16237,21325,2925,10,12,25921]),([223,233,246],[3393,22379,18763]),([62,207,247],[2915,19139,22379]),([142,226,251],[22211,19277,13635]),([230,213,157],[2,10059,19789]),([252,217,231],[31041,9069,18765]),([211,36,2],[11107,29537,27841]),([65,48,162,37],[2,14667,12,31587,15043,25965]),([212,21,71],[11105,22381,30401]),([76,63,11],[18273,9377,19267]),([243,58,75],[17761,7489,4]),([131,57,167],[4941,31563,19139]),([248,138,155],[17761,7489,4]),([150,133,7,122],[2,6465,12,23235,15213,17763]),([192,6,92],[22347,19651,12641])]),
  (4899,[],[([149,111,70],[7939,22283,19617]),([133,105,246],[12,6401,8449]),([156,194,59],[22273,5891,15763]),([172,235,193],[14227,22273,27521]),([104,130,214,55],[22177,14219,5795,17283,15627,11139]),([201,91,175,74],[6539,22915,6539,25761,2,19617]),([21,73,228],[30465,14209,30097]),([197,109,124],[12,12,21259]),([213,76],[10]),([28,77,231],[32417,16129,30987]),([92,141],[14635]),([108,181,196],[10,10,21395]),([88,96,165],[11555,12,3843]),([24,2,164],[27937,16033,23841]),([25,47,48],[24833,25347,4]),([145,232,242],[17281,24321,18723]),([144,63,241],[5891,22273,10]),([81,53],[12]),([208,249],[22417]),([5,97,89],[12,12547,769]),([40,20],[6955]),([80,37],[12]),([129,56,148],[12,16545,12]),([229,126],[12]),([243,82,212],[1185,23937,17281])]),
  (2457,[],[([64,30,241],[5729,22113,15969]),([48,20],[12]),([139,189,218],[30575,14191,4465]),([155,180],[22247]),([19,61,193,210],[30561,14177,14177,4193,4193,4]),([184,10,158,249],[6497,22881,6497,12145,2,16241]),([224,12],[10]),([235,173],[10]),([71,125,95],[30567,11521,31977]),([72,124],[30567]),([75,214],[16103]),([87,245],[27905]),([116,94],[22753]),([128,244],[22247]),([131,215],[3945]),([8,28,160],[13679,12,25457]),([11,60],[14465]),([27,191],[10]),([195,43],[10]),([176,159],[20847]),([192,248],[22383]),([3,23,80],[3337,12,12039]),([112,24,4],[12,4359,8935]),([96,7],[4873]),([144,79],[5863]),([200,183,91],[2,25319,2311]),([123,179,76],[25865,32007,12]),([107,140],[2793]),([59,196],[12]),([147,143],[6785]),([56,199],[29033]),([251,234,174],[2,10,2417])]),
  (4889,[],[([64,23,113],[16167,32519,4705]),([48,241,20],[4193,12,12385]),([156,197,107],[22279,5897,15763]),([172,235,196],[14227,22279,27527]),([19,53,98],[30305,13953,15457]),([201,11,250],[6529,6529,2]),([76,232,125],[16167,32519,10]),([144,244,5],[22279,22279,4]),([147,141,95],[20361,7937,32009]),([73,99,122,167],[25353,32519,14119,26921,10537,2451]),([72,121,231],[30471,14215,30097]),([132,104],[12]),([148,111,215],[7937,17287,10625]),([88,116],[10]),([38,87],[2689]),([182,124],[12]),([133,110],[22785]),([211,44,207],[10,6785,25697]),([208,175,245],[6033,22409,22311]),([192,29,209],[12,4,4705]),([9,176],[12]),([28,61,226],[32385,15969,15457]),([12,224],[12]),([3,24,80],[3369,12,12071]),([112,79,246],[20743,10,4871])])]
def ck_15_1_6_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_15_1_6_c0 ++ ck_15_1_6_c1
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_15_1_6_ok : ckAllOrbitsOk 15 1 6 86 ck_15_1_6_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_7_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(4915,[],[([156,235],[14225]),([201,175,250],[22915,6529,5011]),([92,141,231],[32553,16137,15627]),([104,129],[22145]),([133,111,246],[22817,6401,4875]),([149,40],[25217]),([20,227,47],[14209,11425,2179]),([65,242],[6273]),([36,73],[30465]),([28,77,232],[32417,16161,31019]),([81,164],[17153]),([21,228,241],[14209,8321,18593]),([144,245],[22281]),([24,5],[28457]),([25,96],[25353]),([208,249],[22417]),([172,193],[22273])]),
  (6451,[],[([24,141,231],[30561,14209,15627]),([133,111,246],[22787,6401,4875]),([200,159,249],[8035,24417,4977]),([155,189,234],[30577,14225,15729]),([91,96,245],[11651,28033,10]),([104,129],[22145]),([184,144],[22915]),([197,43],[25217]),([65,47,227,242],[22689,17281,6273,4739,4739,18563]),([36,76],[30561]),([20,77,241],[30561,27809,15489]),([27,5,212],[28553,16033,29025])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_15_1_7_ok : ckAllOrbitsOk 15 1 7 82 ck_15_1_7_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_15_1_8_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(13107,[],[([13,228],[30883]),([36,73],[30465]),([65,40],[31019]),([81,77],[897]),([104,129],[22145]),([20,44],[3499]),([21,164],[14081]),([80,193],[32681]),([172,197],[22281]),([201,160],[22947]),([156,9],[28067]),([157,108],[5897]),([133,96],[22819]),([24,5],[28457]),([25,141],[30593]),([28,232],[16161])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_15_1_8_ok : ckAllOrbitsOk 15 1 8 64 ck_15_1_8_certs = true := by decide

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

lemma validEC_chordBound (hCC : CrossAndChordEngines) (m : ℕ) (hm : 5 ≤ m) :
    ValidECBound chordBound m := by
  intro d hd1 hd_hi
  dsimp only
  intro G hbip hxy hyx hmid
  unfold chordBound
  by_cases h1 : d = 1
  · subst h1
    refine Nat.le_min.mpr ⟨?_, ?_⟩
    · let G0 : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1)) :=
        G.comap (Sum.map (fun i : Fin (m + 1) => (⟨i.val, by omega⟩ : Fin (m + 1 + 1))) id)
      exact hCC.2.1 m 1 hm (by omega) G0
        (fun u v huv => by have hb := hbip _ _ huv; cases u <;> cases v <;> simp at hb ⊢)
        (fun i => hxy i) (fun i => hyx i)
        (fun k hk1 hk2 ⟨emb⟩ => hmid k hk1 hk2 ⟨{
          toHom := {
            toFun := Sum.map (fun i : Fin (m + 1) => (⟨i.val, by omega⟩ : Fin (m + 1 + 1))) id ∘ emb.toHom.toFun
            map_rel' := fun h => emb.toHom.map_rel' h }
          injective' := (Function.Injective.sumMap (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) Function.injective_id).comp emb.injective' }⟩)
    · exact (hCC.2.2.1 m hm G hbip hxy hyx (hmid m (le_refl m) (by omega))).2
  · by_cases h2 : d = 2
    · subst h2
      refine Nat.le_min.mpr ⟨?_, ?_⟩
      · let G0 : SimpleGraph (Fin (m + 2) ⊕ Fin (m + 2)) :=
          G.comap (Sum.map (fun i : Fin (m + 2) => (⟨i.val, by omega⟩ : Fin (m + 2 + 1))) id)
        exact hCC.2.1 m 2 hm (by omega) G0
          (fun u v huv => by have hb := hbip _ _ huv; cases u <;> cases v <;> simp at hb ⊢)
          (fun i => hxy i) (fun i => hyx i)
          (fun k hk1 hk2 ⟨emb⟩ => hmid k hk1 hk2 ⟨{
            toHom := {
              toFun := Sum.map (fun i : Fin (m + 2) => (⟨i.val, by omega⟩ : Fin (m + 2 + 1))) id ∘ emb.toHom.toFun
              map_rel' := fun h => emb.toHom.map_rel' h }
            injective' := (Function.Injective.sumMap (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) Function.injective_id).comp emb.injective' }⟩)
      · exact hCC.2.2.2.1 m hm G hbip hxy hyx (hmid m (le_refl m) (by omega)) (hmid (m + 1) (by omega) (by omega))
    · simp only [h1, h2, ↓reduceIte]
      let G0 : SimpleGraph (Fin (m + d) ⊕ Fin (m + d)) :=
        G.comap (Sum.map (fun i : Fin (m + d) => (⟨i.val, by omega⟩ : Fin (m + d + 1))) id)
      exact hCC.2.1 m d hm hd1 G0
        (fun u v huv => by have hb := hbip _ _ huv; cases u <;> cases v <;> simp at hb ⊢)
        (fun i => hxy i) (fun i => hyx i)
        (fun k hk1 hk2 ⟨emb⟩ => hmid k hk1 hk2 ⟨{
          toHom := {
            toFun := Sum.map (fun i : Fin (m + d) => (⟨i.val, by omega⟩ : Fin (m + d + 1))) id ∘ emb.toHom.toFun
            map_rel' := fun h => emb.toHom.map_rel' h }
          injective' := (Function.Injective.sumMap (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)) Function.injective_id).comp emb.injective' }⟩)

set_option maxHeartbeats 1000000 in
lemma validEC_sub (hCC : CrossAndChordEngines) (hCK : TwoChordCliqueCoverEngine)
    (m : ℕ) (hm1 : 14 ≤ m) (hm2 : m ≤ 15) :
    ValidECBound eC14_20 m ∧ (∀ d W, 1 ≤ d → d ≤ 2 * m - 2 → W ≤ dCSharp m d → eC14_20 m d W ≤ eCSharp m d) := by
  refine ⟨?_, ?_⟩
  · intro d hd1 hd_hi
    dsimp only
    intro G hbip hxy hyx hmid
    have hcb := validEC_chordBound hCC m (by omega) d hd1 hd_hi G hbip hxy hyx hmid
    set S : Finset (Fin (m + d)) := Finset.univ.filter fun j : Fin (m + d) => G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr j)
    change (Finset.univ.filter fun p : Fin (m + d) × Fin (m + d) => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ eC14_20 m d S.card
    by_cases hd2 : d ≤ 2
    · interval_cases m <;> interval_cases d
      · by_cases hw0 : S.card = 5
        · rw [hw0]; have heq : eC14_20 14 1 5 = 84 := by decide
          rw [heq]; exact hCK hCC 14 1 5 84 (by omega) (by omega) (by omega) (by omega) ck_14_1_5_certs ck_14_1_5_ok G hbip hxy hyx hmid hw0
        · by_cases hw1 : S.card = 6
          · rw [hw1]; have heq : eC14_20 14 1 6 = 68 := by decide
            rw [heq]; exact hCK hCC 14 1 6 68 (by omega) (by omega) (by omega) (by omega) ck_14_1_6_certs ck_14_1_6_ok G hbip hxy hyx hmid hw1
          · by_cases hw2 : S.card = 7
            · rw [hw2]; have heq : eC14_20 14 1 7 = 61 := by decide
              rw [heq]; exact hCK hCC 14 1 7 61 (by omega) (by omega) (by omega) (by omega) ck_14_1_7_certs ck_14_1_7_ok G hbip hxy hyx hmid hw2
            · have hne : eC14_20 14 1 S.card = chordBound 14 1 S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
              rw [hne]; exact hcb
      · by_cases hw0 : S.card = 5
        · rw [hw0]; have heq : eC14_20 14 2 5 = 100 := by decide
          rw [heq]; exact hCK hCC 14 2 5 100 (by omega) (by omega) (by omega) (by omega) ck_14_2_5_certs ck_14_2_5_ok G hbip hxy hyx hmid hw0
        · by_cases hw1 : S.card = 6
          · rw [hw1]; have heq : eC14_20 14 2 6 = 82 := by decide
            rw [heq]; exact hCK hCC 14 2 6 82 (by omega) (by omega) (by omega) (by omega) ck_14_2_6_certs ck_14_2_6_ok G hbip hxy hyx hmid hw1
          · have hne : eC14_20 14 2 S.card = chordBound 14 2 S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
            rw [hne]; exact hcb
      · by_cases hw0 : S.card = 4
        · rw [hw0]; have heq : eC14_20 15 1 4 = 114 := by decide
          rw [heq]; exact hCK hCC 15 1 4 114 (by omega) (by omega) (by omega) (by omega) ck_15_1_4_certs ck_15_1_4_ok G hbip hxy hyx hmid hw0
        · by_cases hw1 : S.card = 5
          · rw [hw1]; have heq : eC14_20 15 1 5 = 104 := by decide
            rw [heq]; exact hCK hCC 15 1 5 104 (by omega) (by omega) (by omega) (by omega) ck_15_1_5_certs ck_15_1_5_ok G hbip hxy hyx hmid hw1
          · by_cases hw2 : S.card = 6
            · rw [hw2]; have heq : eC14_20 15 1 6 = 86 := by decide
              rw [heq]; exact hCK hCC 15 1 6 86 (by omega) (by omega) (by omega) (by omega) ck_15_1_6_certs ck_15_1_6_ok G hbip hxy hyx hmid hw2
            · by_cases hw3 : S.card = 7
              · rw [hw3]; have heq : eC14_20 15 1 7 = 82 := by decide
                rw [heq]; exact hCK hCC 15 1 7 82 (by omega) (by omega) (by omega) (by omega) ck_15_1_7_certs ck_15_1_7_ok G hbip hxy hyx hmid hw3
              · by_cases hw4 : S.card = 8
                · rw [hw4]; have heq : eC14_20 15 1 8 = 64 := by decide
                  rw [heq]; exact hCK hCC 15 1 8 64 (by omega) (by omega) (by omega) (by omega) ck_15_1_8_certs ck_15_1_8_ok G hbip hxy hyx hmid hw4
                · have hne : eC14_20 15 1 S.card = chordBound 15 1 S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
                  rw [hne]; exact hcb
      · have hne : eC14_20 15 2 S.card = chordBound 15 2 S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
        rw [hne]; exact hcb
    · have hne : eC14_20 m d S.card = chordBound m d S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
      rw [hne]; exact hcb
  · intro d W _ _ _
    unfold eC14_20
    by_cases hc : m = 14 ∧ d = 1 ∧ W = 5
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 14 ∧ d = 1 ∧ W = 6
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 14 ∧ d = 1 ∧ W = 7
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 14 ∧ d = 2 ∧ W = 5
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 14 ∧ d = 2 ∧ W = 6
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 15 ∧ d = 1 ∧ W = 4
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 15 ∧ d = 1 ∧ W = 5
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 15 ∧ d = 1 ∧ W = 6
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 15 ∧ d = 1 ∧ W = 7
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 15 ∧ d = 1 ∧ W = 8
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 16 ∧ d = 1 ∧ W = 5
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 16 ∧ d = 1 ∧ W = 6
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 16 ∧ d = 1 ∧ W = 7
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 16 ∧ d = 1 ∧ W = 8
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 17 ∧ d = 1 ∧ W = 5
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 17 ∧ d = 1 ∧ W = 6
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 17 ∧ d = 1 ∧ W = 7
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 17 ∧ d = 1 ∧ W = 8
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 18 ∧ d = 1 ∧ W = 8
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 18 ∧ d = 1 ∧ W = 9
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 19 ∧ d = 1 ∧ W = 6
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 19 ∧ d = 1 ∧ W = 7
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 19 ∧ d = 1 ∧ W = 8
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 19 ∧ d = 1 ∧ W = 9
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 19 ∧ d = 1 ∧ W = 10
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 20 ∧ d = 1 ∧ W = 10
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    unfold chordBound
    by_cases h1 : d = 1
    · simp only [h1, ↓reduceIte]; exact Nat.min_le_left _ _
    · by_cases h2 : d = 2
      · simp only [h2, ↓reduceIte]; exact Nat.min_le_left _ _
      · simp only [h1, h2, ↓reduceIte]; exact le_refl _

end H4ValidEC_14_15

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 :=
  H4ValidEC_14_15.validEC_sub
