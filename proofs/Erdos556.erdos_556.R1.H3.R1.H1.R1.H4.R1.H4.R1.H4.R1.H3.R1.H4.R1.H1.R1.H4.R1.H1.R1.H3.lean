import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1

namespace H4ValidEC_16_17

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
def ck_16_1_5_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(563,[],[([213,147],[10]),([218,200],[2]),([267,201],[10]),([230,148],[10]),([247,149],[10]),([94,42,138],[6495,24993,5341]),([69,274,49],[7073,25569,13433]),([38,78,122],[34409,15779,28639]),([86,74,191],[137,19381,33841]),([22,137,50],[315,27881,25739]),([85,123],[4219]),([21,79,190],[34409,15913,4763]),([26,146,164],[34409,34409,4]),([255,273,66],[4,22103,11119]),([9,195,171],[32675,12,32097]),([111,25],[6495]),([77,95,153],[4,29073,29073]),([43,175,93],[21523,23869,10]),([60,27,157],[35973,5375,5373]),([5,154,119],[315,12,23437]),([102,174,277],[4355,10,27473]),([128,110,194],[2,12,15923]),([58,141,6],[21525,10541,7243]),([159,134],[25739]),([130,165,228],[36731,12,17657]),([158,117,135],[25739,25739,4]),([170,118],[6673]),([279,186,261],[33841,2,25171]),([264,150],[10]),([281,10],[4]),([182,62,206],[6667,25161,17479]),([210,229,132],[18813,12,2629]),([211,11,29],[26317,2619,4]),([209,131,166],[12,315,36731]),([231,205,63],[10133,28631,12]),([187,207,80],[3607,22103,139]),([219,12],[12]),([249,30],[28629])]),
  (8739,[],[([22,74,191],[34273,15913,33841]),([26,78,195],[36585,15913,34997]),([30,82,263],[36585,18225,34997]),([56,122,21],[12,6393,12309]),([39,123,85],[15779,10,8843]),([226,116,119,278],[12,25877,7379,28189,12,10]),([243,6,97],[27611,10,20095]),([158,112,135,210],[12,25739,16645,28051,12,35701]),([175,93,118],[10,8979,13023]),([141,75,23],[10,7245,23291]),([58,110,176],[3063,15915,12]),([130,248,165],[16059,36731,27627]),([283,29,50],[16219,2757,13159]),([139,77,25],[12,2483,23291]),([128,146,42],[4,6531,24583]),([94,59,137],[23293,4795,10]),([111,150,155],[34555,25025,6225]),([159,211,229],[16645,16645,4]),([43,95,153],[36585,10,29073]),([62,27,2],[6393,2041,9555]),([9,246,171],[32813,12,31077]),([194,131,231],[5663,35719,21703]),([279,186],[33841]),([213,10,147],[7379,10,16491]),([247,187,282],[9115,27609,10])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_16_1_5_ok : ckAllOrbitsOk 16 1 5 134 ck_16_1_5_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_16_1_6_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(819,[],[([218,200],[2]),([267,201],[10]),([38,190,78],[15915,34409,11121]),([69,274,42],[7073,34997,19959]),([21,50,137],[12887,22281,35565]),([22,77,191],[34375,15913,12]),([86,49],[8807]),([85,174],[4321]),([110,194,146],[15923,34417,11265]),([141,278,117],[7209,25705,13577]),([158,118],[8945]),([153,195],[4355]),([154,5],[25135]),([157,102,277],[8945,27439,10]),([93,147],[34417]),([25,273],[31519]),([26,79],[36551]),([9,187],[12]),([170,281],[10]),([213,62],[28597]),([255,13],[10]),([236,30],[21999]),([249,47],[28631]),([182,130,205],[6675,25127,17613]),([219,12],[12]),([266,31],[28629]),([231,206,29],[10135,28595,2449]),([10,148,204],[16457,12,29209]),([203,207,80],[3605,22101,139]),([283,211,97],[34953,16355,2627]),([209,131,227,115],[12,4,12,17623,36119,2595]),([230,46,184],[28595,12,3199]),([212,63,11,98],[2621,26319,2627,10541,3029,16355]),([208,149,114,228],[22247,12,3751,23401,4907,12]),([210,132,165],[12,33805,24015]),([183,222],[25127]),([248,223,64],[10135,28631,139])]),
  (4403,[],[([93,150,245],[34519,16023,4907]),([25,77,173],[36585,18055,17479]),([110,177,137],[15889,24991,30907]),([267,249,237],[2,12,7923]),([38,82,241],[34513,16017,4763]),([21,50,188],[12887,22383,35667]),([29,218,81],[34511,36585,10823]),([97,45,189],[6495,24993,5341]),([69,49,274],[25569,7073,18057]),([86,174],[19347]),([22,242],[16015]),([85,273],[24991]),([265,14],[26419]),([141,278,117],[7209,25705,13577]),([255,13],[10]),([263,149,133],[10,10,36119]),([42,94,136],[3027,10,29073]),([12,200,222],[14281,12,5033]),([209,131,166],[12,33805,3173]),([76,147,26,211],[20071,36007,1575,23393,17623,1567]),([8,154],[12]),([59,140,158],[5375,21525,4]),([165,113,193],[6639,25137,5485])]),
  (1587,[],[([231,213,63],[2,28631,2655]),([255,273,66],[4,22103,11119]),([38,122,74,138],[15779,34273,22281,11121,20947,17479]),([69,274,42],[7073,35029,19959]),([21,43,79],[3819,34409,36553]),([86,78,208],[885,19415,12]),([22,50,137],[27881,315,35565]),([85,49,154],[6497,36763,35565]),([128,146,58,110],[4,31561,2,2049,24591,3063]),([141,123,6,111],[2,7243,12,26183,17113,19995]),([174,102,277],[8979,27473,10]),([171,119,5],[6675,25169,10]),([94,165,147],[34451,34451,2]),([95,118],[28051]),([26,191,164],[18089,34409,22315]),([27,80,207],[36551,18055,4763]),([170,135,117],[6675,6675,2]),([175,195],[18811]),([158,212],[19423]),([10,204],[12]),([159,134],[25739]),([187,278],[25205]),([211,11,229],[26317,4,34987]),([279,203,261],[33875,2,25205]),([131,245,166],[12,36731,11299]),([236,218,30],[2,21999,6699]),([200,222],[25161]),([228,246,12,98],[4,26317,2627,26317,13643,16357]),([148,183,220],[16543,29207,29241])]),
  (4659,[],[([267,249,201],[2,10,2739]),([26,146,164],[34409,34409,4]),([97,149,167],[36729,36729,4]),([94,42,138],[6495,24993,5341]),([69,49,241],[25569,19483,5341]),([38,122,74],[15779,34273,11121]),([21,50,82],[12887,34511,23837]),([86,81],[987]),([22,123,137],[15777,315,20979]),([85,242],[4457]),([29,218,231],[34511,16015,5051]),([182,130,210],[6675,25169,11409]),([165,183],[4]),([213,282,185],[7345,25841,13721]),([230,186,212],[9081,2,35667]),([262,14],[26317]),([264,150],[10]),([9,166,171],[14283,12,6189]),([114,229,205],[18233,24991,32097]),([131,209],[10]),([281,151],[10]),([77,154,175],[4795,12,15165]),([60,174,25],[12,6393,13465])]),
  (8755,[],[([26,78,190],[36585,18055,17479]),([30,82,258],[36585,18055,17479]),([38,74,122,138],[34273,15779,22281,17479,17479,20947]),([69,274,42],[7073,34997,19959]),([21,50,137],[12887,22281,35565]),([86,191,206],[19381,36865,20981]),([94,146,263],[34417,16057,33985]),([22,259,273],[16049,9385,20979]),([85,46],[18369]),([98,150,267],[36729,16057,35141]),([13,218,239],[14315,12,5067]),([111,195,154],[15923,24991,30941]),([128,194,25],[12,6529,12445]),([43,95,93],[3027,23869,23299]),([130,27,6],[6529,2041,10143]),([158,119,118],[25741,25741,2]),([238,203,277],[6819,25305,25169]),([279,246,159],[27031,1463,31085]),([58,110,123],[3063,5375,13033]),([141,102],[25741]),([151,278,14],[17657,10711,15481])]),
  (3123,[],[([151,133],[2]),([141,123,58],[2,28461,2485]),([146,164,59],[4,31595,2083]),([150,244,264],[10,12,18847]),([245,183,201],[11333,33875,4]),([249,231,64],[2,28665,2689]),([255,273,66],[4,22103,11119]),([149,42,75],[24653,2117,23835]),([38,122,74],[15779,34273,11121]),([69,274,43],[7073,35063,19993]),([21,44,80],[3853,34443,36553]),([22,50,154],[27881,349,35599]),([85,79,171],[22885,36797,4761]),([86,49],[8807]),([191,277,6],[27507,27507,4]),([188,208,5],[18667,25203,27507]),([102,27],[18301]),([96,212,182],[18267,34485,12]),([95,155,213],[24993,15955,11943]),([187,7,118],[25205,6707,10]),([192,117,135],[9011,9011,4]),([112,119,278],[13093,31587,10]),([175,129],[12]),([28,81,224],[36551,18055,4763]),([11,165],[16525]),([204,225],[3641]),([137,110,228],[33661,19449,15991]),([138,177,111],[35607,33697,10]),([159,147,229],[929,19459,12])]),
  (4499,[],[([21,77,173],[34341,15879,17479]),([140,277,100],[27405,8909,13541]),([208,226,98,114],[4,12,12,2559,11229,23945]),([225,79,207,63],[10,2,10,17479,35975,2451]),([267,249,237],[2,12,7923]),([38,241,68],[16017,10,9081]),([69,274,49],[7073,25569,13433]),([259,81,65],[10,10,35975]),([4,75,93],[19927,8333,4]),([123,96,192],[35105,16607,5449]),([157,85],[8911]),([92,128,176],[34349,15887,17587]),([174,76,86],[10,30907,6019]),([191,61],[10]),([276,66,82,258],[10,10,2,23837,5341,17479]),([41,244,132],[16017,34511,11229]),([29,200,218],[34511,34511,4]),([148,45,189],[6597,25095,5341]),([120,50],[25705]),([97,133],[36661])]),
  (3219,[],[([21,224,80],[15981,34443,11121]),([24,227,131,141],[15981,34443,15845,11229,6747,6163]),([92,74,122],[2,10,17479]),([38,68],[10]),([69,274,49],[7073,25569,13433]),([75,93,157],[4,12,11337]),([41,119],[10]),([120,50],[23361]),([123,277,100],[7175,25671,13541]),([191,101],[9013]),([140,58],[10]),([174,85],[25809]),([208,78],[10]),([86,79,4],[919,10,9591]),([95,230,182],[15989,34451,11337]),([146,183],[34491]),([27,152],[13683]),([188,231],[19449]),([194,151,280],[9011,27507,18273]),([187,273],[25195]),([28,81],[36551]),([11,132],[16423]),([204,283],[10]),([177,136],[25809]),([211,129],[10]),([7,130,137],[14215,12,6121]),([44,96],[3027]),([171,147],[33763])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_16_1_6_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(6291,[],[([21,81,156],[34477,15845,28745]),([208,277,74,101],[27541,25237,9047,16321,2559,29037]),([259,65,241],[10,2,5341]),([38,68],[10]),([24,132,141,159],[34477,15845,15845,6197,28745,4]),([92,244,122],[16023,10,9087]),([75,93],[4]),([123,95,175],[35103,16573,5449]),([140,58],[10]),([41,76,119],[36551,10,29039]),([174,60],[10]),([191,85],[25843]),([225,79],[10]),([4,80,86],[14249,12,6155]),([157,96],[18341]),([242,100,116,260],[12,12,4,23945,5449,17587]),([262,152],[12]),([276,66,82,258],[10,10,2,23837,5341,17479]),([69,274,44],[7073,35097,20027]),([120,49],[25671]),([211,151,8],[9045,27543,12]),([264,14],[26385])]),
  (4883,[],[([21,79,105],[34409,15743,13711]),([165,249,207],[16031,25129,9087]),([267,201],[10]),([38,241,68],[16017,10,9081]),([69,274,41],[7073,34995,19925]),([182,113,209],[6673,25135,11409]),([213,129,177],[7361,23547,2739]),([259,81,65],[10,10,35975]),([157,100,5],[8943,27441,12]),([225,102,101],[9081,9081,2]),([26,228,246],[16015,16015,4]),([154,149,49],[987,8943,36111]),([29,132,150],[36687,36687,4]),([97,218,245],[34519,18199,29327]),([25,50],[13023]),([80,98],[4]),([153,118,128],[6639,22239,30329]),([208,114],[12]),([93,120],[24991]),([261,14],[26283]),([42,77,22],[36551,32105,24549]),([123,57,141],[10,4,1437]),([137,85],[23435])]),
  (8979,[],[([21,78,105],[34375,15743,28637]),([38,68,190],[10,15915,4355]),([69,41,224,121],[34995,16635,16465,22423,5341,10863]),([157,102,101],[8945,8945,2]),([242,80,5],[10,27611,31655]),([225,99,118],[12,25875,28187]),([166,114,205],[6639,25127,24991]),([202,167,10],[6681,2177,9691]),([259,77,22],[25313,12581,24549]),([4,76,94],[19961,8367,4]),([208,62],[10]),([86,50,82,274],[6497,1021,27303,23837,5341,17479]),([276,66,258],[10,2,5341]),([174,97,243],[18377,3349,12]),([191,113,226],[12,36875,11443]),([123,57,141],[10,4,1437]),([140,85],[25741]),([120,158,42],[19347,12,28459]),([193,92],[12453]),([261,115,150],[10,11263,36695]),([30,245,218],[18225,34545,22423])]),
  (6419,[],[([21,81,105],[34477,15743,28739]),([38,241,68],[16017,10,9081]),([212,169,128],[9047,25245,22237]),([195,281,165],[7311,12,14247]),([259,65],[10]),([263,133],[10]),([69,274,49],[7073,25569,13433]),([164,248,200],[16031,34493,11373]),([25,131,149],[34477,34477,4]),([205,102,50],[6741,6735,6497]),([28,201,101],[34511,13711,36219]),([208,100,5],[9045,27543,12]),([261,150,168],[11263,33805,4]),([29,82,273],[36551,9623,17477]),([204,228,118],[3743,6741,14859]),([12,132,249],[16457,32777,35105]),([221,245],[3743]),([8,154,148],[12,14249,953]),([137,59,94,158],[12,33661,15165,3029,21525,2703]),([147,153,229],[13127,12,4423]),([280,134,211],[10,32743,11935])]),
  (4707,[],[([267,249,201],[2,10,2739]),([26,78,164,174],[36585,34409,18123,16501,2739,29217]),([111,155,59],[25025,6531,17659]),([128,246,154],[16027,25025,31043]),([60,166,175],[34513,18125,28165]),([43,158,176],[5407,21557,4]),([264,186,202,282],[12,12,4,24125,5629,17767]),([213,231,183],[4,12,2739]),([9,167],[14281]),([94,153,171],[29107,17545,4]),([77,139],[10]),([114,62,206],[6531,25025,11409]),([182,212],[10]),([165,218],[14299]),([131,205],[25025]),([230,148],[10]),([247,185,265],[12,4,5629]),([281,151,263],[10,2,5521]),([159,75,123],[7253,23439,2631]),([210,279,134],[7345,25841,13613]),([258,49,99],[2485,11155,23869])]),
  (8803,[],[([111,155,59],[25025,6531,17659]),([128,195,154],[15925,25025,30941]),([26,192,78],[18123,36585,10]),([159,135,263,279],[25741,19527,7243,5521,5521,21127]),([30,242,218],[18123,34545,22417]),([115,205,63],[25025,6531,12]),([60,167,112,174],[34547,3063,12,24729,28197,10]),([43,153,95],[10,36585,22137]),([94,165,27,229],[20107,36041,1611,23427,17659,1601]),([176,158,75,123],[2,27483,6677,4943,23437,2631]),([9,191,171],[34851,12,31961]),([77,139],[10]),([56,74,38],[4,2,24447]),([83,14,50],[10575,36009,28765]),([275,82,87],[8535,1327,6225]),([22,2,46],[31417,3923,20097]),([23,99,223],[34545,453,4797]),([69,51,39],[2,12,16969]),([86,67,206],[25603,16637,35701])]),
  (3171,[],[([249,231,64],[2,28665,2689]),([255,273,83],[4,22137,11153]),([59,128,92],[3097,23871,31597]),([156,87,74],[10755,17691,751]),([56,123,86],[15813,10,30805]),([159,141,7,129],[2,7277,12,26217,17149,20029]),([69,51,172,39],[2,16535,12,35635,16969,29287]),([146,164,43,76],[4,6565,31597,24617,2085,23871]),([139,38,79,2],[12345,21739,33151,34443,31417,2075]),([60,154,112],[10,3063,33695]),([155,140,176],[29651,15201,35609]),([177,165,136],[965,25809,20607]),([229,12,152],[26351,14825,28709]),([224,97,183],[11155,343,16569]),([22,208,44],[15947,3855,13467]),([23,96,75],[34443,36585,10179]),([102,171,49,67],[36799,6531,6531,25773,25773,4]),([103,50],[6531]),([61,182,113],[34479,3063,23505]),([193,134],[9011]),([192,119,278],[9013,27507,10]),([27,209,6],[18123,32175,27507]),([188,135,274],[6711,27507,25059]),([187,213],[3811]),([280,220,262],[33911,2,25241])]),
  (9315,[],[([27,164,182,191],[34443,34443,18123,4,29251,29251]),([231,201,79],[12,7389,9701]),([248,203,230],[9115,2,35701]),([115,223,249,63],[25025,16059,6531,15371,17803,12583]),([200,228,148],[25205,6711,17803]),([183,265],[12]),([10,184,188],[14317,12,6223]),([149,247,222],[12,25059,32131]),([132,267,167],[16061,36767,26473]),([282,168],[10]),([30,264,82],[18259,36585,26361]),([112,154,60],[25025,6531,12]),([44,193,26],[21557,2,28493]),([95,43],[23291]),([78,192,170],[12,29073,7721]),([61,155,111],[10,23905,33695]),([129,159],[10]),([280,50],[2655]),([146,128,212],[2,12,15959]),([156,87,74],[10755,17691,751]),([59,2],[1939]),([177,76,152],[7287,25775,29071])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_16_1_6_c2 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(4899,[],[([158,118,74],[8945,25137,22135]),([141,278,111],[7209,12,14145]),([165,206,62],[25127,6633,17767]),([182,249,205],[16033,25127,31043]),([267,201],[10]),([260,82],[10]),([110,227,138,58],[16025,25025,6531,31045,12549,17623]),([213,96,186,78],[7355,25843,7355,29071,2,22135]),([22,99,81],[34511,34511,2]),([209,115,131],[12,12,23981]),([226,77],[25279]),([26,2,273],[9521,9521,2]),([25,50,51],[13023,13603,4]),([29,245,149,218],[18191,36721,34511,11265,419,16611]),([97,150],[16467]),([114,192,208],[10,10,24125]),([93,102,175],[13025,12,4321]),([154,49,67],[8943,8943,4]),([153,117,246],[6641,4457,5519]),([258,14],[26181]),([86,56,174],[12,19347,15915])]),
  (4505,[],[([68,32,273],[6461,24957,18021]),([255,13],[10]),([51,188,21],[16599,12,5039]),([136,277,100],[25101,6605,13541]),([267,249,237],[2,12,7923]),([20,65,222,240],[34511,16015,16015,4727,4727,4]),([123,96,176,192],[35105,19353,16607,5449,5449,21055]),([148,200,218],[34525,34525,4]),([80,244,132],[18163,36693,11229]),([92,128],[34381]),([140,177],[19353]),([75,101,133],[12989,34517,23945]),([76,191],[423]),([139,245],[4463]),([265,14],[26419]),([12,30],[4]),([29,64,11],[36551,2,10507]),([119,28,3],[35105,29181,7931]),([165,79],[6603]),([182,248,147],[12,6645,12561]),([97,149,207],[3135,10,29181]),([63,220,81],[29037,4,22101]),([131,208,229],[4903,12,15273])]),
  (4889,[],[([68,24,120],[18231,36693,5305]),([51,273,21],[4727,12,13975]),([255,13],[10]),([165,209,113],[25133,6639,17767]),([182,249,208],[16033,25133,31049]),([267,201],[10]),([20,65,222,240],[34511,16015,16015,4727,4727,4]),([213,11,185,282],[7345,25841,7345,13721,2,18345]),([261,32,14],[2585,26283,2]),([153,5,100],[25133,6639,10]),([3,25,85],[3783,12,13607]),([119,278,84],[10,23399,2591]),([136,26,4],[12,4937,10105]),([80,218,132],[34517,36693,10829]),([102,277,8],[10,5517,18811]),([114,166,212],[3171,5517,10]),([230,129,177],[27591,6785,2739]),([148,207,30],[29215,36143,2449]),([97,228,150],[18197,36695,12]),([12,64,245],[16321,34953,34993])])]
def ck_16_1_6_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_16_1_6_c0 ++ ck_16_1_6_c1 ++ ck_16_1_6_c2
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_16_1_6_ok : ckAllOrbitsOk 16 1 6 120 ck_16_1_6_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_16_1_7_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(4915,[],[([165,218,249],[34527,16031,5051]),([182,205],[25127]),([213,282,185],[7345,25841,13721]),([267,201],[10]),([97,245,149],[18199,36729,11265]),([110,150,278],[34521,31519,17623]),([141,102],[25741]),([93,5],[31521]),([26,118,273],[28605,9521,24991]),([25,50],[13023]),([21,82,241],[34511,16015,4763]),([29,81,246],[36585,18225,34997]),([38,77],[34375]),([69,274,42],[7073,34997,19959]),([94,137],[24991])]),
  (9011,[],[([38,82,258,274],[34545,16051,31383,17479,17479,20947]),([69,206,46,190],[16635,35133,19381,2451,29617,5341]),([21,50,137],[12887,22281,35565]),([86,77,191],[851,19381,12]),([22,78,42],[34409,18811,23259]),([85,259,273],[4491,24991,20979]),([30,150,262],[36721,18191,17623]),([98,205],[24991]),([110,146,194,210],[34417,15923,22425,17623,17623,21091]),([25,174,5],[18089,32105,27439]),([26,118,263],[28605,16049,5519]),([154,102],[6639])]),
  (6451,[],[([25,245,149],[16015,34477,11265]),([93,150],[34519]),([110,137],[24991]),([141,278,117],[7209,25705,13577]),([212,281,168],[27541,9045,13685]),([164,248,200],[16031,34493,11373]),([263,169,185],[12,12,24089]),([195,153],[25843]),([209,118,188],[9047,9963,36799]),([96,277,102],[31621,13127,12]),([208,5],[27543]),([97,45,201],[6495,36797,34513]),([69,49,241],[25569,19483,5341])]),
  (9779,[],[([183,227,131],[25169,6675,17803]),([200,267,222],[16069,25161,31077]),([231,147,195],[7397,23583,2775]),([98,264,150],[18267,36729,10]),([30,82,258],[36585,18055,17479]),([38,122,74,138],[15779,34273,22281,11121,20947,17479]),([69,274,42],[7073,35029,19959]),([21,50,137],[12887,22281,35565]),([86,78,259],[885,19517,33985]),([22,43,191],[18845,15913,18091]),([85,123],[4219]),([94,263,118],[16057,13057,2629])]),
  (12691,[],[([21,82,173],[34511,15879,28781]),([225,101,77],[9081,25277,22815]),([140,96,192],[18375,36837,5449]),([38,68,258],[10,16051,4491]),([69,45,189],[35131,16601,5341]),([123,277,93],[7175,12,14111]),([92,133,176],[34519,15887,28781]),([208,76,85],[5081,25877,27985]),([242,80],[10]),([191,75,97],[29325,12,3927]),([157,86],[30873]),([4,81],[14283])]),
  (9827,[],[([183,223,63],[25161,6667,17803]),([115,167,263],[36765,18235,17659]),([200,267,222],[16069,25161,31077]),([231,79,191],[7389,25887,2775]),([128,59,75,155],[6565,31563,25059,21127,11301,11301]),([159,135,279],[25773,7243,5521]),([111,123,6],[13067,31555,26215]),([176,60,154],[28495,9997,10]),([112,119,43],[28053,6529,18271]),([175,264,278],[4501,27473,21159]),([27,2,273],[9555,9555,2])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_16_1_7_ok : ckAllOrbitsOk 16 1 7 110 ck_16_1_7_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_16_1_8_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(13107,[],[([38,82,258,274],[34545,16051,31383,17479,17479,20947]),([69,42],[34997]),([21,50,137],[12887,22281,35565]),([110,150,262,278],[34553,16059,31519,17623,17623,21091]),([141,102],[25741]),([158,263,118],[19525,8945,2629]),([93,5],[31521]),([154,77,149],[171,987,14289])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_16_1_8_ok : ckAllOrbitsOk 16 1 8 92 ck_16_1_8_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
lemma ck_17_1_5_ok : ckAllOrbitsOk 17 1 5 156 [] = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_17_1_6_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(819,[],[([230,211],[2]),([249,268],[4]),([282,212],[10]),([301,231],[10]),([300,213],[10]),([40,201,82],[17823,38557,12459]),([73,308,44],[7921,39215,22357]),([22,53,145],[14437,24959,39853]),([23,81,202],[38521,17821,12]),([91,52],[9865]),([90,184],[4827]),([116,205,154],[17831,38565,12611]),([149,312,124],[8065,28801,15203]),([167,125],[10011]),([162,206],[4863]),([163,5],[28161]),([166,108,311],[10011,30745,10]),([98,155],[38565]),([26,307],[35317]),([27,83],[40969]),([9,198],[12]),([180,315],[10]),([225,65],[32043]),([288,14],[10]),([263,31],[32077]),([250,13],[12]),([281,32],[32077]),([192,137,217],[7463,28153,19729]),([232,12],[12]),([299,33],[32077]),([244,218,30],[11343,32041,2737]),([10,156,216],[18433,12,32727]),([215,219,84],[4033,24769,147]),([317,223,102],[39169,18325,2925]),([221,138,240,121],[12,4,12,19739,40475,2891]),([243,48,194],[32041,12,3567]),([222,241,120,139],[4,2891,12,10,2891,4]),([193,66,235],[7455,28153,19585]),([224,236,49],[23655,2919,2739]),([262,67,174],[32079,32093,26895]),([261,157,239],[10,11313,5517]),([220,11,103],[29343,12,18325]),([233,85,234],[24769,4,32583]),([318,175,237],[18469,39025,28155]),([242,254,50],[23655,2919,2739]),([238,158,253],[24923,23509,5509]),([251,255,86],[4033,24769,147]),([319,259,104],[39169,18325,2925])]),
  (4403,[],[([98,158,259],[38673,17937,5483]),([26,81,183],[41005,20233,19587]),([116,187,145],[17795,28009,34633]),([282,212],[10]),([40,255,85],[17931,38665,12459]),([22,53,199],[14437,25067,39961]),([23,47,184],[21177,17785,6015]),([73,52,308],[28657,7921,20235]),([90,256],[4971]),([91,200],[41265]),([102,211,230],[38673,38673,4]),([30,86],[40969]),([149,312,124],[8065,28801,15203]),([278,140,157],[10,10,26867]),([44,99,144],[3385,10,32583]),([296,141,277],[10,2,6131]),([300,213],[10]),([12,263,235],[36721,12,36073]),([221,138,175],[12,37881,3539]),([80,155,27,223],[22475,40357,1739,26209,19739,1731]),([8,163],[12]),([62,148,167],[6015,24123,4]),([174,119,204],[7425,28163,6131]),([156,203,243],[5481,12,21825]),([120,29],[7273]),([84,103,216],[4,32583,32583]),([48,239,101],[24121,26749,10]),([66,31,220],[40321,6015,6013]),([192,173,262],[2,12,17945]),([64,197,225],[32545,1737,39963]),([136,9,206],[11953,12,1729]),([224,180,179],[28947,28947,2]),([242,178],[10153])]),
  (8499,[],[([98,154,187],[38529,17793,5483]),([206,136],[10]),([211,230,192],[4,2,27701]),([301,282,269],[2,12,8893]),([116,277,145],[17975,28009,34813]),([26,183,81],[20233,41005,12459]),([214,244,263],[39997,13429,4]),([296,158,141],[10,10,40475]),([298,249,268],[12797,38069,4]),([31,273,86,159],[20233,41005,41113,12459,291,18443]),([40,82,218],[38523,25103,19587]),([103,47],[7275]),([73,308,48],[7921,39359,22501]),([22,53,87],[14437,38701,26715]),([91,52,274],[9865,21853,6015]),([23,184],[17785]),([90,217],[41301]),([13,32],[4]),([44,99,144],[3385,10,32583]),([85,30,104],[26101,4,3385]),([149,119,222,241],[39365,18629,18629,20387,20387,4]),([175,120],[7425]),([157,176],[4]),([80,27,156],[40357,22511,22503]),([8,163],[12]),([62,148,167],[6015,24123,4]),([121,261,102],[24273,2,32049]),([49,234,256],[10,20269,4071]),([67,238,253],[6015,19585,23509]),([139,235,257],[28045,19737,16993]),([5,166],[36579]),([108,221],[39999]),([239,312,124],[8245,28981,15203])]),
  (1587,[],[([249,230],[2]),([301,231],[10]),([244,225,66],[2,32079,2955]),([288,307,70],[4,24771,12457]),([40,129,78,146],[17679,38413,24959,12459,23475,19587]),([73,308,44],[7921,39249,22357]),([22,45,83],[4259,38557,40971]),([91,82,220],[973,21745,12]),([23,53,145],[31249,333,39853]),([90,52,163],[7275,41193,39853]),([135,154,61,116],[4,35361,2,2277,27549,3423]),([149,130,6,117],[2,8101,12,29343,19163,22395]),([184,108,311],[10047,30781,10]),([181,126,5],[7463,28197,10]),([99,174,155],[38601,38601,2]),([100,125],[31429]),([27,202,173],[20269,38557,24995]),([28,84,219],[40969,20233,5331]),([180,143,124],[7463,7463,2]),([185,206],[21069]),([167,224],[21753]),([10,216],[12]),([168,142],[28837]),([198,312],[28235]),([223,11,242],[29485,4,39205]),([313,215,294],[37955,2,28235]),([138,259,175],[12,41159,12647]),([211,235],[28189]),([241,260,12,31],[4,29485,2917,29485,15265,4]),([250,13],[12]),([282,32],[32113]),([268,14],[12]),([156,236,49],[19767,40503,2739]),([263,139,239],[32123,11385,10]),([262,121,213],[32085,12,3611]),([240,157,176],[12,335,4]),([300,33],[32113]),([316,51,290],[32079,11343,20235]),([317,123,298],[32123,2,24309]),([232,105],[7497]),([295,195,214,276],[12683,37955,2,4,28197,28235])]),
  (4659,[],[([282,212,263],[10,2,6283]),([27,154,173],[38557,38557,4]),([102,157,176],[41157,41157,4]),([99,44,146],[7273,28011,5979]),([73,308,52],[7921,28657,15051]),([40,85,129],[38665,17679,32195]),([91,78,256],[145,21817,38027]),([23,145,53],[333,31249,28837]),([90,130],[4719]),([22,86,255],[38665,17929,5331]),([30,230,244],[38665,17929,5635]),([192,137,222],[7463,28197,12763]),([174,193],[4]),([225,316,196],[8209,28945,15355]),([243,197,224],[10155,2,39961]),([297,159],[10]),([9,175,181],[15987,12,6913]),([120,242,217],[20421,28009,35965]),([138,221],[10]),([279,213,298],[12,4,19891]),([300,251],[12]),([81,163,185],[5365,12,16993]),([63,184,26],[12,7165,15085]),([45,260,162],[17931,10,10155]),([117,98],[2]),([135,116,205],[2,12,17831]),([261,195,280],[12,4,6283]),([315,160],[10]),([12,31],[4]),([84,216,103],[32583,4,24807]),([48,220,239],[6013,24121,4]),([156,235],[19765]),([66,238],[12]),([5,126],[12]),([61,149,6],[24123,11809,8101])]),
  (8755,[],[([301,282,269],[2,12,8893]),([297,176,197],[10,12,31573]),([288,307,14],[4,10,17317]),([27,82,201],[41005,20233,19587]),([40,129,78,146],[17679,38413,24959,12459,23475,19587]),([22,53,87],[14437,38701,26715]),([73,308,44],[7921,39215,22357]),([91,52,86],[9865,1117,26715]),([23,48,145],[21213,333,29647]),([90,202,217],[4863,41301,23509]),([99,154,278],[38565,17973,38071]),([103,158,177],[41157,41157,4]),([31,249,230],[38701,38701,2]),([295,15],[29485]),([299,124],[3071]),([117,206,163],[17831,28009,34669]),([135,205,26],[12,7309,13933]),([45,100,98],[3385,26749,26109]),([137,28,6],[7309,2269,11351]),([225,155,10],[10,8245,11989]),([167,126,125],[28839,28839,2]),([313,260,168],[30277,1621,34821]),([61,116,130],[3423,6015,14591]),([149,108],[28839]),([277,296,32],[4,31933,15229]),([13,253,273],[12,39025,20881]),([141,104,268,300],[7317,3719,20567,32581,20565,10]),([319,232],[10]),([213,262,317],[10,12,30925]),([9,174,184],[22503,39063,14735])]),
  (3123,[],[([160,141],[2]),([149,130,61],[2,31899,2775]),([154,173,62],[4,35397,2313]),([158,258,279],[10,12,21107]),([159,276,297],[10,12,21107]),([259,193,212],[12683,37955,4]),([263,244,67],[2,32115,2991]),([288,307,70],[4,24771,12457]),([157,44,79],[27615,2349,26713]),([40,129,78],[17679,38413,12459]),([73,308,45],[7921,39285,22393]),([22,46,84],[4295,38593,40971]),([23,53,163],[31249,369,39889]),([90,83,181],[25635,41229,5329]),([91,52],[9865]),([202,311,6],[30817,30817,4]),([199,220,5],[20917,28233,30817]),([108,28],[20493]),([101,224,192],[20457,38637,12]),([100,164,225],[28011,17865,13365]),([198,7,125],[28235,7497,10]),([203,124,143],[10081,10081,4]),([118,126,312],[14655,35389,10]),([185,136],[12]),([29,85,237],[40969,20233,5331]),([11,174],[18505]),([216,238],[4071]),([145,116,241],[37729,21781,17903]),([146,187,117],[39897,37767,10]),([168,155,242],[1019,21791,12]),([144,313,135],[10,19155,22393]),([147,186],[39897]),([148,167],[4]),([161,142],[2]),([314,156],[15949]),([139,194,243],[41195,6203,10]),([260,177,32],[12,2953,26281]),([268,104,249],[24805,2,3645]),([230,253],[28225]),([277,50,195],[31935,371,41185]),([296,15],[29521])]),
  (9267,[],[([154,173,135],[4,2,27587]),([301,282,231],[2,10,3081]),([28,206,192],[17857,38593,20577]),([244,263,212],[4,12,3081]),([103,176,195],[41193,41193,4]),([157,240,138,223],[10,2,10,19929,40665,3081]),([193,241],[5555]),([211,243],[10]),([262,317,214],[30925,10189,15393]),([160,141],[2]),([295,249,268],[12791,38063,4]),([298,215,194],[12,10,25741]),([10,261,199],[36759,12,34813]),([121,260,279],[20459,20459,4]),([31,273,86],[20233,41005,12459]),([100,164,44],[28011,7275,15051]),([139,158],[4]),([316,178],[10]),([40,129,78],[17679,38413,12459]),([73,308,45],[7921,39251,22393]),([91,52,274],[9865,21853,6015]),([90,53,163],[7273,41193,39889]),([22,87,307],[38701,35173,19585]),([23,79],[40969]),([296,15],[29521]),([82,203,27],[12,26101,31897]),([46,180,202],[10,20269,4071]),([64,99],[26751]),([118,167],[10]),([280,184],[16679]),([159,7],[2413]),([288,14],[10]),([13,32],[4]),([49,104,234],[3385,10,32583])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_17_1_6_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(6195,[],[([149,130,61],[2,31899,2775]),([159,140],[2]),([278,157],[10]),([178,224,243],[4933,13393,4]),([173,192,63],[4,35433,2349]),([282,68,263],[32151,2,6267]),([177,158],[2]),([296,141],[10]),([277,212,231],[12719,37991,4]),([288,307,70],[4,24771,12457]),([116,259,145],[17939,28009,34777]),([249,268],[4]),([40,129,78],[17679,38413,12459]),([73,308,46],[7921,39321,22429]),([22,47,85],[4331,38629,40971]),([23,53,181],[31249,405,39925]),([90,84,199],[25671,41265,5329]),([91,45,182],[20493,41229,20235]),([220,79,5],[28271,30855,11809]),([101,311,6],[35425,35425,4]),([102,108],[31503]),([217,125,52],[7535,10117,7309]),([29,238,193],[20269,38665,25031]),([216,7,312],[28271,28271,2]),([221,124,143],[10117,10117,4]),([203,137,244],[12,21789,17939]),([119,126],[14691]),([30,255,86],[20233,40969,147]),([12,211],[15985]),([234,256],[4071]),([315,160,242],[10,36721,13393]),([297,15],[29557]),([176,117,26],[27659,2379,7273]),([168,98,136],[10,12,22439]),([146,62,205,165],[147,39933,4,1701,20235,28917]),([206,162],[28947]),([179,156,260],[25669,4969,12]),([154,166,8],[14663,35425,29343]),([155,80,174],[35435,4,9479]),([314,142],[10]),([161,175],[34129])]),
  (4499,[],[([22,81,183],[38485,17785,19587]),([148,311,106],[30709,9973,15165]),([220,239,103,120],[4,12,12,2853,12573,26829]),([238,83,219,66],[10,2,10,19587,40323,2739]),([282,212],[10]),([40,255,72],[17931,10,10155]),([73,308,52],[7921,28657,15051]),([274,68,85],[10,10,26715]),([4,79,98],[22323,9327,4]),([130,101,203],[39329,18591,6093]),([166,90],[9975]),([97,135,186],[38493,17793,19701]),([184,80,91],[10,34633,6733]),([202,64],[10]),([310,70,87,291],[10,10,2,26715,5979,19587]),([43,258,139],[17931,38665,12573]),([127,47,200],[39329,18591,5979]),([145,53],[7383]),([25,107],[15201]),([26,187,199],[17785,447,23617]),([144,259],[4971]),([156,211,230],[38679,38679,4]),([102,140],[41085]),([30,86],[40969]),([84,256],[12]),([292,69,273],[10,2,5979]),([288,307,124],[4,24879,12565]),([300,213],[10]),([12,263,235],[36721,12,36073]),([174,29],[7381]),([138,157,216],[4,32691,32691]),([48,242,155],[24229,26857,10]),([192,173,262],[2,12,17945])]),
  (8595,[],[([211,230,192],[4,2,27701]),([301,282,269],[2,12,8893]),([22,183,81],[17785,38485,12459]),([202,102,119,221],[12,12,4,26829,6093,19701]),([148,311,106],[30709,9973,15165]),([130,90],[28803]),([214,244,263],[39997,13429,4]),([238,257,104,121],[4,12,12,2853,12573,26829]),([97,186,135],[17793,38493,12573]),([256,237,84,67],[2,10,10,12459,2739,40323]),([166,72,91],[16455,34597,4]),([40,273,86],[17967,38701,12459]),([292,107,124],[12,12,26829]),([184,101,118,203],[12,12,4,26829,6093,19701]),([274,123,293],[12,4,19701]),([4,79,98],[22323,9327,4]),([310,70,87,291],[10,10,2,26715,5979,19587]),([31,276,140,249],[20341,41113,38701,12573,477,18629]),([157,218,47],[28119,7383,15051]),([73,308,52],[7921,28657,15051]),([43,80,136],[40969,38523,18405]),([127,48],[39365]),([85,141],[18405]),([25,53,217],[14545,25109,39997]),([103,220],[10]),([145,187],[21673]),([144,277],[5007]),([26,82],[40969]),([206,64],[32007])]),
  (3219,[],[([22,237,84],[17893,38593,12459]),([25,240,138,149],[17893,38593,17749,12573,7539,6885]),([97,78,129],[2,10,19587]),([40,72],[10]),([73,308,52],[7921,28657,15051]),([79,98,166],[4,12,12687]),([43,126],[10]),([127,53],[26175]),([130,311,106],[8029,28765,15165]),([202,107],[10083]),([148,61],[10]),([184,90],[28911]),([220,82],[10]),([91,83,4],[1009,10,10731]),([100,243,192],[17901,38601,12687]),([154,193],[38643]),([28,161],[15315]),([199,244],[21781]),([205,160,314],[10081,30817,20463]),([198,307],[28225]),([29,85],[40969]),([11,139],[18397]),([216,317],[10]),([187,144],[28911]),([223,136],[10]),([7,137,145],[15915,12,6841]),([46,101],[3385]),([181,155],[37837]),([238,104,121,257],[12,12,4,26829,6093,19701]),([241,158,175,260],[12,12,4,26943,6207,19815]),([259,159,176,278],[12,12,4,26943,6207,19815]),([263,67],[32115]),([256,105,122,275],[12,12,4,26829,6093,19701]),([277,177,296],[12,4,19815]),([310,70,87,291],[10,10,2,26715,5979,19587]),([313,124,141,294],[10,10,2,26829,6093,19701])]),
  (6291,[],[([22,85,165],[38629,17749,32199]),([220,311,78,107],[30853,28269,10119,18289,2853,32545]),([292,69,86,273],[10,10,2,26715,5979,19587]),([40,72,255],[10,17931,4971]),([274,106,123,293],[12,12,4,26829,6093,19701]),([130,98,149],[12,4,6093]),([25,139,168],[38629,17749,32199]),([97,258,129],[17937,10,10161]),([79,140],[15993]),([43,80,126],[40969,10,32547]),([202,90],[28947]),([184,63],[10]),([238,83],[10]),([4,84,91],[15951,12,6877]),([148,100,185],[20535,41235,6093]),([166,101],[20535]),([256,105,122,275],[12,12,4,26829,6093,19701]),([277,160],[12]),([295,161],[12]),([223,162,314],[10119,30853,10]),([310,70,87,291],[10,10,2,26715,5979,19587]),([73,308,46],[7921,39321,22429]),([127,52],[28765]),([288,307,124],[4,24879,12565]),([7,137,26],[22467,4,35427]),([61,138,145],[38631,19585,6877]),([241,8],[30853]),([259,144],[10155]),([187,117,206],[10,4,1707]),([205,179,156],[28909,12,25669]),([313,141,294],[10,2,19701])]),
  (4883,[],[([22,83,111],[38557,17641,15345]),([174,263,219],[17945,28155,10161]),([282,212],[10]),([40,255,72],[17931,10,10155]),([73,308,43],[7921,39213,22321]),([192,119,221],[7461,28161,12763]),([225,136,187],[8225,26371,3043]),([274,68,85],[10,10,26715]),([166,106,5],[10009,30747,12]),([238,108,107],[10155,10155,2]),([27,241,260],[17929,17929,4]),([163,135,157],[289,1081,17297]),([26,139,158],[38665,38665,4]),([30,230,259],[38665,20377,32851]),([102,202],[10]),([84,103],[4]),([220,125,239],[28945,4,4971]),([98,127],[28009]),([162,52,311],[7419,28161,24121]),([184,80,23],[10,13897,35319]),([44,81,90],[40969,15237,31395]),([130,60,149],[10,4,1593]),([148,99],[12]),([4,86],[15985]),([91,53],[7275]),([145,116],[37729]),([256,105],[12]),([292,69,273],[10,2,5979]),([128,97,167,204],[37729,21675,21711,12,17829,3581]),([310,70,87,291],[10,10,2,26715,5979,19587]),([312,293,197],[2,37917,37917]),([12,31],[4]),([48,175,216],[3529,10,32727])]),
  (8979,[],[([301,282,269],[2,12,8893]),([22,82,111],[38521,17641,32085]),([40,273,72],[17967,10,10191]),([292,86,69],[10,10,40323]),([288,307,14],[4,10,17317]),([73,43,237,128],[39213,18621,18441,25109,5979,12149]),([175,120,217],[7425,28153,28009]),([166,108,107],[10011,10011,2]),([256,84,5],[10,30927,35461]),([238,125,106,257],[28981,28981,4,2,5007,13429]),([274,81,23],[28349,14077,27505]),([4,80,99],[22359,9363,4]),([91,308,52],[30601,9865,15051]),([184,311,102],[30781,20573,22501]),([148,90],[28839]),([202,119,239],[12,41311,12799]),([130,60,149],[10,4,1593]),([220,65,201],[10,2,5979]),([310,70,87,291],[10,10,2,26715,5979,19587]),([294,249,196],[12789,37917,40661]),([299,15],[29629]),([31,259,159],[20413,41113,12]),([103,48,158],[7273,41157,41115]),([85,104,277],[4,39177,20421]),([127,167,44],[21673,12,31897]),([204,10],[29449]),([97,137,221],[38565,25109,19737]),([276,32,295],[31897,4,20377]),([98,135,154],[38529,38529,4])]),
  (6419,[],[([22,85,111],[38629,17641,32193]),([40,255,72],[17931,10,10155]),([224,179,135],[10119,28277,24913]),([206,315,174],[8173,12,15949]),([274,68],[10]),([296,141],[10]),([73,308,52],[7921,28657,15051]),([173,262,211],[17945,38645,12725]),([26,138,157],[38629,38629,4]),([278,178,195,297],[12,12,4,26981,6245,19853]),([217,108,53],[7533,7527,7275]),([29,5,241],[36081,20377,30241]),([220,106,125],[10117,10117,4]),([216,263],[4971]),([282,122],[32157]),([101,79,147,184],[8873,29609,10,19587,25037,18557]),([91,84,4],[1045,10,10767]),([238,83,23,107],[10,14005,10117,35427,14689,10]),([256,90],[10155]),([130,60,149],[10,4,1593]),([292,69,86,273],[10,10,2,26715,5979,19587]),([30,139,158],[41113,41113,4]),([98,43,128],[7273,28011,5979]),([80,167,99],[12,4,6245]),([145,62],[12]),([166,118,203],[20501,41273,12725]),([148,116],[12]),([202,102,311],[12,8173,10765]),([12,212,252],[18541,12,32835]),([234,259],[4179]),([8,163,156],[12,15951,1045])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_17_1_6_c2 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(12563,[],[([22,86,111],[38665,17641,32229]),([292,69,273],[10,2,5979]),([40,183,72],[17787,10,10011]),([238,106,5],[10153,30891,12]),([296,158,179],[10,12,31573]),([301,282,123],[2,32193,3069]),([26,135,259],[38521,17929,38033]),([242,9,178],[30891,10153,10]),([294,52,87],[2883,29457,26713]),([298,15],[29593]),([73,47,200],[39357,18585,5979]),([288,307,14],[4,10,17317]),([274,81,23,107],[28349,14077,10189,27505,31393,10]),([256,84,90],[10,10155,14727]),([91,4,85],[10,1081,15987]),([130,60,149],[10,4,1593]),([204,167,101,79],[26369,2889,8217,6317,30753,8873]),([184,118,221],[12,41273,12761]),([202,147,102],[12113,12,39365]),([310,125,99],[12,9361,25561]),([220,103,108,311],[12,28947,8209,31539,10801,10]),([148,120,203],[39365,18593,10]),([166,62],[10]),([116,186,25],[12,7273,13897]),([145,53,308],[26211,8065,5979]),([235,139,230],[289,433,18593]),([234,197,211],[7577,25059,34129]),([30,180,212],[15389,38701,34167])]),
  (9747,[],[([130,111,60],[2,10,2739]),([22,87,273],[38701,17965,5331]),([301,282,231],[2,10,3081]),([193,120,240],[7461,28197,489]),([40,72],[10]),([139,239,222],[10,10,40665]),([211,235],[28189]),([292,86,69],[10,10,40323]),([142,123],[2]),([295,15],[29485]),([73,44,146,237],[39249,18477,18621,5979,25111,18631]),([135,154,61],[4,35361,2277]),([141,78,43],[2421,27687,40321]),([184,6,107],[30781,10047,10]),([127,276,23],[21853,10,37407]),([148,129,5],[2,8101,29305]),([256,67,84],[10,10,26715]),([244,155,205],[8263,28999,15393]),([274,82,90],[28351,10191,31431]),([91,308,52],[30601,9865,15051]),([4,81,100],[22395,9399,4]),([220,103],[12]),([166,106,125,185],[28837,28837,4,4,13285,4863]),([202,104,108,311],[24463,10083,30817,31575,10837,10]),([238,121],[12]),([310,70,291],[10,2,5979]),([181,206,176],[21061,1117,24463]),([28,260,279],[17965,17965,4]),([180,53],[7453]),([163,259,278],[21853,21853,4])]),
  (4707,[],[([282,212,263],[10,2,6283]),([27,82,173,184],[41005,38557,20305,18479,3043,32735]),([117,164,62],[28045,7311,19777]),([135,260,163],[17941,28045,34777]),([63,175,185],[38667,20307,31549]),([45,167,186],[6049,24157,4]),([279,196,213,298],[12,12,4,27019,6283,19891]),([225,193,244],[12,4,6283]),([9,176],[15985]),([99,162,181],[32619,19657,4]),([81,147],[10]),([120,65,218],[7311,28045,12763]),([192,224],[10]),([174,230],[16003]),([138,217],[28045]),([243,197,316],[10155,30889,6283]),([261,195,280],[12,4,6283]),([297,159,278],[10,2,6169]),([300,251],[12]),([315,160,177,296],[10,10,2,26905,6169,19777]),([168,79,130],[8111,26257,2929]),([222,313,142],[8209,28945,15241]),([30,85,104],[41005,41005,4]),([23,78,2],[38413,35209,2125]),([24,54,53],[31935,31285,2]),([73,92,201],[4,21709,18587]),([40,71,255],[14437,17931,13393]),([41,103],[38665]),([59,238,309],[17931,35209,37369]),([91,52],[28693]),([109,257],[21817]),([108,307],[28045])]),
  (8803,[],[([301,282,269],[2,12,8893]),([117,164,62],[28045,7311,19777]),([135,278,163],[17977,28045,34813]),([297,176,159],[10,10,40513]),([27,206,82],[17821,41005,29495]),([63,118,167],[3423,6051,10]),([168,79,130],[8111,26257,2929]),([288,307,14],[4,10,17317]),([45,162,100],[10,41005,24807]),([186,242,99],[41311,10,8257]),([81,202,174,28],[12,22511,40357,24959,15121,26245]),([9,203,181],[39097,12,35857]),([121,230,48],[38711,7309,27685]),([31,86,105],[41005,41005,4]),([23,78,2],[38413,35209,2125]),([291,177,52],[12639,2775,40501]),([299,249,142],[12799,3073,40655]),([24,236,104],[479,38701,183]),([59,147,40],[24961,2,13827]),([73,54,41],[2,12,19011]),([91,71,218],[28693,18623,39997]),([201,66,244],[6319,40007,24303]),([109,275,184],[21853,21709,7615]),([108,53,217],[7309,41303,39997]),([193,138,223],[7463,28201,6169]),([175,222,262],[5519,12,21863]),([65,92],[29639]),([219,30,85],[2773,12,41005]),([139,194,120],[3575,2,7463])]),
  (3171,[],[([263,244,67],[2,32115,2991]),([288,307,88],[4,24807,12493]),([62,135,97],[3459,26751,35399]),([165,92,78],[12035,19811,831]),([59,130,91],[17715,10,34525]),([168,149,7,136],[2,8137,12,29379,19201,22431]),([73,54,182,41],[2,18515,12,39927,19011,32809]),([154,173,45,80],[4,7347,35399,27577,2315,26751]),([147,40,83,2],[13827,24349,37153,38593,35209,2305]),([63,163,118],[10,3423,37765]),([164,148,186],[33231,17031,39899]),([187,174,144],[1057,28911,23079]),([242,12,161],[29521,16597,32161]),([237,102,193],[12495,363,18551]),([23,220,46],[17857,4297,15087]),([24,101,79],[38593,41005,11389]),([108,181,52,71],[41231,7311,7311,28873,28873,4]),([109,53],[7311]),([64,192,119],[38631,3423,26327]),([204,142],[10081]),([203,126,312],[10083,30817,10]),([28,221,6],[20305,36047,30817]),([199,143,308],[7501,30817,28081]),([198,225],[4251]),([314,233,295],[37993,2,28273]),([309,69],[10]),([29,84,103],[41005,41005,4]),([11,234],[12]),([216,238],[4071]),([157,212,243],[3613,6205,32817]),([268,32,249],[24661,2,3637]),([230,253],[28225]),([260,279,13,122],[4,29521,2963,29521,15311,18363]),([255,50,87],[2775,12,41007]),([239,175,194,254],[24997,24997,23547,4,19803,5545])]),
  (9315,[],[([301,282,231],[2,10,3081]),([298,215,232,317],[12,12,4,27057,6321,19929]),([288,307,14],[4,10,17317]),([28,173,192,202],[38593,38593,20305,4,32771,32771]),([244,212,83],[12,8255,10847]),([262,175],[10]),([121,263,66,236],[17975,7311,28045,14079,11379,12801]),([193,156,241],[26293,5555,12801]),([211,243],[10]),([157,194,235],[41197,28081,5545]),([10,261,195],[36759,16021,12]),([139,176,249],[41197,38713,18633]),([316,178],[10]),([118,163,63],[28045,7311,12]),([291,52,105],[2775,12495,26749]),([296,15],[29521]),([31,279,86],[20449,41005,29531]),([46,204,27],[24157,2,31933]),([100,180,199],[32619,19657,4]),([82,203,45],[12,26103,15123]),([64,164,117],[10,26787,37765]),([136,168],[10]),([280,214,299],[12,4,6321]),([154,135,224],[2,12,17869]),([165,92,78],[12035,19811,831]),([62,2],[2161]),([103,234,32],[32619,40393,12]),([85,253,104],[19621,4,217]),([13,256,122],[39097,18363,12]),([67,239,258],[6051,24159,4])]),
  (17507,[],[([28,202,173],[20305,38593,24995]),([118,182,163],[28045,28045,2]),([32,274,177,301],[20305,41185,18001,24995,4403,39405]),([122,249,49],[38747,7309,27721]),([88,15,53],[11845,40359,32257]),([318,31,215,281],[18181,3117,36793,15429,24337,13467]),([314,27,143],[18181,2965,15277]),([154,224,45],[12,7347,13971]),([73,54,41],[2,12,19011]),([242,139,117],[2965,8293,8949]),([62,135,97],[3459,26751,35365]),([165,92,78],[12035,19811,831]),([59,130,91],[17715,10,34525]),([168,149,7,296],[2,8137,21899,29379,13477,30313]),([156,193,119,259],[41197,7355,12837,26291,19811,525]),([237,63,79],[32925,19957,23701]),([309,83,67],[9433,22537,33573]),([147,40,71,87],[13827,16417,24493,14437,38737,34201]),([80,187,161,279],[1667,32581,30323,28875,21899,13465]),([136,185,164],[10,28083,35859]),([64,101,181],[41007,10,5365]),([219,29,2],[31789,37297,10729]),([109,308,105],[30637,1153,12495]),([291,68,123],[10,12531,3423]),([108,235,221],[41339,4899,33265]),([24,293,307],[18001,10549,23545])]),
  (6243,[],[([178,159],[2]),([165,98,45],[12495,2775,40357]),([168,149,62],[2,31935,2811]),([176,8],[2377]),([173,192,81],[4,35435,2351]),([177,277,298],[10,12,21145]),([278,212,231],[12721,37993,4]),([282,263,68],[2,32151,3027]),([288,307,88],[4,24807,12493]),([249,158,281],[7573,10,20533]),([297,52,33],[2991,15301,2]),([15,196,289],[18541,12,5581]),([291,272,123,142],[2,12531,37803,37765,37803,4]),([296,250,51],[38029,31971,7561]),([273,14,105],[29341,12,18361]),([279,104,213],[29567,12,18587]),([320,270],[12]),([301,271,69],[11449,32187,12]),([87,287,293],[32581,12,4105]),([292,53],[2775]),([268,141,300],[7573,10,24383]),([86,275,13],[12,11845,29377]),([195,274,290],[32807,19839,23511]),([269,194],[25021]),([276,211],[12719]),([255,40,2],[14043,37369,35209]),([295,251,314],[38029,4,28309]),([252,12,143],[10,7573,32159]),([294,160,318],[12,17255,24385]),([319,70],[32187]),([299,280],[2]),([315,174,206,244],[15949,1693,30241,10,12,21829]),([73,54,200,41],[2,18551,12,39963,19011,32845]),([63,163,136],[10,3459,37801]),([135,167,260,7],[10,17941,35389,4981,29377,37369]),([164,97,186],[12495,17031,1703])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_17_1_6_c3 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(4899,[],[([167,125,78],[10011,28163,24805]),([149,312,117],[8065,12,15841]),([174,218,65],[28153,7419,19891]),([192,263,217],[17947,28153,34777]),([282,212],[10]),([293,87],[10]),([116,240,146,61],[17939,28045,7311,34779,14043,19739]),([225,101,197,82],[8219,28947,8219,32581,2,24805]),([23,104,85],[38665,38665,2]),([221,121,138],[12,12,26867]),([239,81],[28313]),([27,2,307],[10657,10657,2]),([26,54,53],[15231,14581,2]),([30,259,157,230],[20377,41149,38665,12611,443,18595]),([102,158],[18443]),([120,203,220],[10,10,27019]),([98,108,185],[14583,12,4827]),([163,71,52],[10009,10009,2]),([162,124],[7427]),([91,59,184],[12,21673,17823]),([275,141,294],[12,4,19739]),([288,14],[10]),([300,213,281],[10,2,6283]),([5,109,99],[12,15843,937]),([44,90,308],[29495,35317,5367]),([145,62,22],[12,32735,35319]),([40,86],[38667]),([129,92,73],[11963,34525,2]),([201,84],[12]),([41,103],[38665]),([166,88,311],[16489,30745,12]),([257,123,140,276],[12,12,4,26867,6131,19739])]),
  (8995,[],[([301,282,269],[2,12,8893]),([167,125,78],[10011,28163,24805]),([293,142,312],[12,4,19739]),([149,222,117],[18629,12,5669]),([288,307,14],[4,10,17317]),([116,146,258,61],[28045,17975,7311,21855,19739,14079]),([175,230,48],[38717,7417,27685]),([23,81,100],[38521,38521,4]),([239,122,139],[12,12,26867]),([257,102,82],[10,28351,36127]),([31,86,277,159],[41005,20377,41113,39179,18443,299]),([291,249,52],[12783,2775,40645]),([299,105,124],[29639,3071,4]),([103,217,66],[5365,26103,12]),([121,158,236],[41159,28045,5475]),([26,184,154,205],[20269,38521,17821,24959,4187,19739]),([27,53,54],[31393,32043,4]),([162,2],[28153]),([163,218,71],[41309,10009,28981]),([91,59],[12]),([73,92,129],[4,21565,18443]),([40,62],[4223]),([201,10],[29341]),([44,108,99],[15239,41005,25563]),([145,90,308],[11999,8065,5367]),([221,83,166],[10,26405,3077]),([98,120,185],[4375,12,15389]),([203,22,109],[37263,34669,12]),([275,141,294],[12,4,19739])]),
  (12579,[],[([293,125,142,312],[12,12,4,26867,6131,19739]),([239,78,97],[28307,28307,4]),([149,168,117],[4,12,2891]),([167,119,148],[20573,2,29609]),([26,158,187],[38665,17785,32237]),([116,146,61],[28045,7311,19739]),([98,159,277],[16031,36767,5483]),([296,141],[10]),([44,99,144],[41005,10,32583]),([62,166,145],[12,10,35821]),([203,82],[10]),([221,81],[5633]),([201,238,47],[18637,2775,15087]),([288,307,14],[4,10,17317]),([301,282,69],[2,32187,3063]),([23,85,104],[38665,38665,4]),([59,129,22],[12,7165,13789]),([257,90,109],[16635,34777,4]),([185,102,108],[6317,10011,14727]),([275,124,294],[12,4,6131]),([291,52,105],[2775,12495,26749]),([298,178,231],[3041,12761,27053]),([311,88,256],[10,36757,13429]),([5,103,184],[15987,36577,32201]),([41,73],[10]),([242,180,179],[10155,10155,2]),([8,156,27],[22503,4,35463]),([80,157,163],[15995,19621,6913]),([260,9],[30889]),([278,162],[10191]),([206,136,225],[10,4,1745])]),
  (9763,[],[([301,282,231],[2,10,3081]),([193,66,236],[7455,28189,12801]),([211,138,240],[7499,28199,12801]),([293,104,125],[10,12,31573]),([185,6,124],[30783,10045,10]),([149,79,24],[10,8103,26101]),([61,116,130],[3423,6015,14591]),([244,215,102,83],[28983,8255,8255,24805,24805,2]),([23,78,202],[38413,17821,37919]),([257,126,312],[10191,30925,10]),([167,143,118],[28837,12,25597]),([239,82],[5671]),([59,129,22],[12,7165,13789]),([147,184,44],[18523,2775,15087]),([41,86,90],[38703,10,31575]),([203,108,99],[10047,10,19155]),([275,109,100],[34813,28351,973]),([221,238,121],[27057,12,12]),([5,256,105],[36759,16021,12]),([311,88],[10]),([288,307,14],[4,10,17317]),([291,249,52],[12783,2775,40645]),([295,15],[29485]),([31,177,158],[41149,41149,2]),([103,258,176],[12,18515,371]),([27,155,206],[38593,17821,3081]),([28,53,54],[31429,32079,4]),([73,2,45],[7957,39251,22395]),([180,260,279],[5007,5007,4]),([181,71],[10045])]),
  (17955,[],[([23,78,101],[38413,38557,17219]),([147,184,44],[18523,2775,15087]),([59,129,22],[12,7165,13789]),([185,130,6],[7463,30783,29343]),([61,24,2],[7165,2125,10549]),([149,79,168],[10,4,1631]),([232,287,33],[3765,7489,12]),([318,31,53],[18181,3099,14761]),([88,15,307],[11845,19621,11521]),([288,125,11],[7643,28389,24311]),([160,123,278],[26255,13465,6203]),([32,87,296],[41005,20413,39215]),([291,68,105],[10,12495,41007]),([320,177,301,270],[18469,2,12,39405,32763,8931]),([14,271,159,297],[12,18469,39241,325,21097,12]),([73,54,45],[2,39251,19155]),([41,90,82,220],[10,38559,17859,25599,4899,12]),([257,276,143],[4,29017,10227]),([104,249,49],[16067,26101,27721]),([194,235,67],[28189,7455,12]),([122,103,236],[2,28047,5365]),([275,83,256],[28389,2,523]),([219,71,254,274],[16561,27093,3765,40035,13465,20919]),([28,126,155],[32087,41149,34059]),([27,154,173],[38557,38557,4]),([181,225,202],[21745,20917,8795]),([180,206],[4215]),([293,100,108],[28387,10227,31431])]),
  (9411,[],[([301,282,231],[2,10,3081]),([87,3],[2413]),([292,15],[29377]),([28,101,192,203],[41041,38593,20341,18517,3081,32773]),([82,63,165,182],[2,10,10,2967,12687,26943]),([136,195,279],[38713,17977,5559]),([154,181],[28081]),([73,54,41],[2,12,19011]),([139,66,236,263],[7347,28081,17977,12801,17967,17211]),([211,237],[28227]),([85,104],[4]),([193,212],[4]),([244,317,214],[8245,28981,15393]),([262,243,175],[2,10,2967]),([10,194,199],[16023,12,6949]),([118,180],[32655]),([157,235],[28081]),([298,215,232],[12,12,27057]),([46,186,205],[6085,24193,4]),([280,198],[10191]),([316,178,297],[10,2,6207]),([64,83,202,219],[4,12,12,3081,12801,27057]),([100,81,166,183],[2,10,10,2967,12687,26943]),([288,307,14],[4,10,17317]),([78,97,59],[4,2,27435]),([88,69],[2]),([187,98,148],[8149,28885,15279]),([241,314,160],[8245,28981,15279]),([204,149,7],[7501,30819,29413]),([24,256,2],[17965,35245,37405])]),
  (12483,[],[([82,63],[2]),([87,3],[2413]),([73,54,41],[2,12,19011]),([183,83],[12]),([187,168,155],[2,12,19239]),([196,177],[2]),([292,15],[29377]),([297,197],[12]),([298,52,123],[3027,29605,26785]),([288,307,14],[4,10,17317]),([301,282,69],[2,32187,3063]),([78,97,59],[4,2,27435]),([81,40],[27471]),([88,148,219],[13213,39961,27013]),([184,9,262],[29377,13441,30241]),([192,211,100],[4,35473,2389]),([195,46,117],[27687,2425,26785]),([291,160,231],[37839,12747,27013]),([273,72,2],[10191,37405,10]),([201,60,79],[32847,19885,4]),([111,149,84,310],[21639,39363,7993,6315,37189,35461]),([202,47],[2811]),([86,71,92],[23149,6951,39745]),([274,91,80],[34813,28347,901]),([85,66,165],[2,32199,3075]),([106,289,53],[5401,40395,12]),([293,308,214],[23547,25069,12747]),([105,270,294],[32619,12,4143]),([166,89,103],[16453,24423,34129]),([225,263,193,316],[21867,12,8209,10,37405,10801]),([64,205,181],[24195,10,11233]),([182,279,116,154],[21855,12531,37837,37417,14091,22477]),([206,194,162],[1131,28947,23151]),([99,186,179,224],[12,32617,1741,8677,39975,39997])]),
  (9795,[],[([78,97,59],[4,2,27435]),([186,313,142],[30781,10045,15241]),([168,126],[28875]),([301,282,231],[2,10,3081]),([193,66,236],[7455,28189,12801]),([85,104],[4]),([211,235],[28189]),([87,3],[2413]),([292,15],[29377]),([294,143,122],[12,10,25741]),([73,54,41],[2,12,19011]),([135,259,164,62],[17977,28081,7347,34815,14079,19777]),([244,120,101,202],[8257,8257,28993,2,15393,15393]),([28,2,307],[10693,10693,2]),([27,177,53],[38701,14617,40503]),([240,140,157],[12,12,26905]),([258,130,203],[7609,7615,3577]),([24,275,100],[17965,38557,28351]),([180,52,71],[7455,7455,4]),([181,176],[1117]),([31,249,278],[38701,20413,5665]),([121,237],[5403]),([139,222,239],[10,10,27057]),([109,60],[12]),([117,136,6],[4,35355,2271]),([204,127,23],[34669,37263,10]),([45,108,308],[29533,35353,5403]),([163,63,118],[12,217,41043]),([276,159,295],[12,4,19777]),([42,123,185],[38703,17821,32239]),([312,106,257],[10,36757,13429])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_17_1_6_c4 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(4505,[],[([72,34,307],[7237,27973,20197]),([288,14],[10]),([54,199,22],[18583,12,5623]),([144,311,106],[28125,7389,15165]),([282,212],[10]),([21,68,235,254],[38665,17929,17929,5293,5293,4]),([130,101,186,203],[39329,21679,18591,6093,6093,23589]),([97,258,139],[17937,38671,12573]),([148,135,259],[259,21823,38033]),([79,107,202],[14545,25073,39961]),([80,187],[17791]),([147,310],[30709]),([156,211,230],[38679,38679,4]),([84,140],[41083]),([12,67,263],[18289,36721,39321]),([30,11],[2]),([126,29,3],[39329,32697,8865]),([174,83],[7387]),([192,262,155],[12,7431,14055]),([102,157,219],[3499,10,32697]),([237,48,233],[10,8569,32509]),([66,31],[40321]),([138,220,242],[5479,12,17107]),([120,223,85],[6129,40435,2887]),([238,62,183],[28311,7577,12]),([8,63,182],[18289,38989,19549]),([224,178,197],[28945,28945,4]),([173,46],[7417]),([118,206,9],[24237,11917,8209]),([225,196],[28945]),([216,179],[26367]),([234,314],[28311]),([241,165],[10161]),([25,89,90],[15199,15199,4]),([162,4],[28123]),([180,161],[7431])]),
  (8985,[],[([288,307,14],[4,10,17317]),([72,25,127],[20419,41119,5941]),([301,282,269],[2,12,8893]),([54,217,22],[18619,12,5659]),([21,64,110],[38521,17641,32085]),([162,34,5],[7417,28159,24121]),([175,230,102],[38717,7423,27691]),([85,249,140],[38707,41119,12149]),([294,106,159],[2889,12609,26863]),([299,15],[29629]),([126,26,3],[12,32697,8757]),([144,27,4],[12,5515,11311]),([211,281,30],[12,7453,14077]),([90,32,253,89],[24451,3715,2,5941,32227,7603]),([108,311,8],[10,6165,21069]),([180,12,125,310],[6317,7461,28195,15381,36115,10]),([198,9,107],[10,7461,32047]),([216,179,10],[26405,10,12]),([270,289,51],[4,12,12421]),([234,215,196],[26407,26407,2]),([252,251,316],[2,28351,5669]),([214,320,292],[24463,28195,11491]),([290,69,52],[12421,2701,40285]),([291,68,272],[10,2,19549]),([13,259,278],[39205,39205,4]),([31,158],[41149]),([142,123],[2]),([255,49],[10]),([297,176,197],[10,12,31573]),([67,277,86],[39175,4,15235])]),
  (9753,[],[([288,307,14],[4,10,17317]),([72,145,25],[41155,20419,15013]),([54,22],[12]),([301,282,231],[2,10,3081]),([193,120,239],[7461,28195,12801]),([139,158],[4]),([211,238],[28195]),([126,26,5],[12,10,35973]),([21,69,253,272],[38701,17965,17965,5293,5293,4]),([141,6],[2413]),([180,34,107],[7453,7459,3349]),([295,15],[29485]),([144,27,3],[12,32733,8793]),([244,12,214,317],[8245,28981,8245,15393,2,20577]),([294,249,268],[12789,38061,4]),([85,259,176],[20419,41191,12]),([142,205,240],[13321,39997,27055]),([135,154,43],[4,35359,2275]),([81,155,206],[38599,17827,3081]),([82,59,310],[10699,10693,11773]),([183,60,110],[28197,7461,5293]),([262,243,49],[2,32077,2953]),([121,194,260],[3573,20421,10]),([103,237,261],[10,20455,4257]),([175,86,251],[40543,32761,32545]),([255,177],[24957]),([31,68,278],[40969,20413,39247]),([13,32],[4]),([67,256,279],[12,39247,21103]),([157,138,223],[2,10,3081]),([90,28,9],[24307,6199,2])]),
  (9009,[],[([288,307,14],[4,10,17317]),([301,282,269],[2,12,8893]),([90,53,34],[7273,7273,2]),([162,312,124],[28163,7427,15203]),([290,249,196],[12781,37909,40661]),([299,15],[29629]),([175,120,217],[7425,28153,28009]),([103,277,158],[20385,41157,12611]),([149,60,43,111],[8073,31897,28845,33347,2891,2891]),([116,205,154,222],[17831,38565,25111,12611,23627,19739]),([167,44],[31897]),([98,125,159],[14581,38709,26867]),([99,59,145],[10665,28009,12609]),([166,206,221],[4871,41309,23661]),([54,308,73],[10,4,1441]),([69,32,289],[26065,19585,12]),([70,107,183],[18333,13285,4861]),([214,251,293],[41311,28197,5661]),([22,63,48],[38521,4367,33533]),([72,23],[12]),([26,5,81],[35973,41005,15841]),([40,128,21],[24923,2,13789]),([144,4,30],[32735,39367,4367]),([65,230,10],[9549,11809,2413]),([193,102],[7425]),([211,281,174],[12,7469,14093]),([218,64,91],[19927,26397,32085]),([243,316,201],[8245,28989,39025]),([244,12,317],[8245,8245,2]),([137,192,82],[3575,11961,35471])])]
def ck_17_1_6_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_17_1_6_c0 ++ ck_17_1_6_c1 ++ ck_17_1_6_c2 ++ ck_17_1_6_c3 ++ ck_17_1_6_c4
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_17_1_6_ok : ckAllOrbitsOk 17 1 6 134 ck_17_1_6_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_17_1_7_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(9011,[],[([301,282,269],[2,12,8893]),([288,307,14],[4,10,17317]),([40,201,82,218],[17823,38557,25103,12459,23475,19587]),([73,308,44],[7921,39215,22357]),([22,53,87],[14437,38701,26715]),([91,52,86],[9865,1117,26715]),([299,249,124],[12799,3071,40653]),([175,120,217],[7425,28153,28009]),([23,81,145],[38521,333,5329]),([90,48,202],[20565,4863,6015]),([103,277,158],[20385,41157,12611]),([31,159,273],[41113,20233,5475]),([116,154,205,222],[38565,17831,25111,19739,19739,23627]),([149,125,312],[28837,8065,6131]),([167,206],[21717]),([26,184,5],[20269,35973,30745]),([27,108],[32049]),([163,278],[21853]),([162,311],[28161]),([98,221],[25111])]),
  (6451,[],[([26,259,157],[17929,38629,12611]),([98,158],[38673]),([116,145],[28009]),([149,312,124],[8065,28801,15203]),([224,315,178],[30853,10117,15317]),([173,262,211],[17945,38645,12725]),([278,195,297],[12,4,19853]),([206,162],[28947]),([221,125,199],[10119,11161,41231]),([101,108,311],[14691,35425,10]),([220,5],[30855]),([102,47,212],[7273,41229,38667]),([73,308,52],[7921,28657,15051]),([40,255,85],[17931,38665,12459]),([22,53],[14437]),([91,84,256],[1045,21817,12]),([23,238],[17893]),([90,307],[28009]),([29,179],[15353]),([216,263],[4971]),([30,86],[40969]),([12,252],[12]),([234,318],[10]),([296,141,277],[10,2,6131])]),
  (12595,[],[([98,158,187],[38673,17793,32237]),([26,81,183],[41005,20233,19587]),([116,277,145],[17975,28009,34813]),([296,141],[10]),([149,312,119],[8065,39365,22465]),([40,87,273],[38703,17967,5331]),([73,308,47],[7921,39357,22465]),([22,48,86],[4367,38665,40971]),([301,282,69],[2,32187,3063]),([91,274,52],[21853,9865,2775]),([288,307,14],[4,10,17317]),([23,53,199],[31249,441,39961]),([90,85,217],[25707,41301,5329]),([239,184,211],[7577,441,34139]),([238,108,311],[10155,30889,10]),([242,178,9],[10153,30891,12]),([298,124,159],[3035,29609,26865]),([44,99,144],[3385,10,32583])]),
  (9779,[],[([193,240,138],[28197,7463,19929]),([301,282,231],[2,10,3081]),([211,235],[28189]),([244,155,206],[8263,26409,3081]),([103,249,158],[38709,41157,12151]),([288,307,14],[4,10,17317]),([295,52,87],[2919,29493,26713]),([40,129,78,146],[17679,38413,24959,12459,23475,19587]),([73,308,44],[7921,39249,22357]),([22,53,145],[14437,24959,39853]),([91,82,274],[973,21853,38071]),([23,45,202],[21105,17821,20271]),([90,86],[25743]),([31,177,260],[41149,20449,10]),([27,126,5],[15275,36009,10]),([28,6],[11351]),([181,154,176],[325,1117,17335]),([99,108,130],[14619,15275,4071]),([100,125,163],[31429,28009,41159])]),
  (17971,[],[([232,195,11],[7507,2449,10873]),([318,31,53],[18181,3099,14761]),([73,44,129,146],[39249,21565,18477,5979,5979,23475]),([40,87,291,308],[38737,18003,35173,19587,19587,23475]),([32,278,249],[20449,38737,25147]),([91,78,202],[145,21709,36657]),([22,49,83,219],[4403,38557,17857,26715,5979,19587]),([104,159,297],[41157,20457,12]),([194,258,235],[28197,28189,11197]),([23,82,45],[38557,21105,26065]),([90,130,145],[4719,41157,23509]),([138,173,193],[26903,3575,18523]),([223,116,6],[13979,37297,35353]),([149,61,168],[31899,4,1629]),([135,154,163],[4,28045,6805]),([241,158,103],[12,2925,26253]),([230,121,262],[7499,10,24309])]),
  (12851,[],[([243,197,154],[10155,28315,24949]),([225,316,193],[8209,12,15985]),([297,159],[10]),([192,281,222],[17983,28197,34823]),([27,157,176],[38665,38665,4]),([99,44,146],[7273,28011,5979]),([73,308,48],[7921,39359,22501]),([40,129,78],[17679,38413,12459]),([22,53,87],[14437,38701,26715]),([91,52,86],[9865,1117,26715]),([288,307,14],[4,10,17317]),([23,85,217],[38665,477,5329]),([90,130,145],[4719,41157,23509]),([295,124,177],[2927,12647,26901]),([301,282,69],[2,32187,3063]),([238,6,260],[30889,4223,30277]),([239,126,125],[10155,10155,2]),([235,256,5],[20917,28305,30889])]),
  (12691,[],[([22,86,183],[38665,17785,32237]),([238,107,81],[10155,28311,25561]),([148,101,203],[20571,41271,6093]),([292,69,273],[10,2,5979]),([40,72],[10]),([73,308,47],[7921,39357,22465]),([130,311,98],[8029,12,15805]),([97,140,186],[38673,17793,32237]),([202,79,90],[32849,28947,14547]),([220,80,103],[5667,12,17295]),([256,84],[10]),([4,85,91],[15987,12,6913]),([166,102],[20571]),([184,118],[12]),([274,106,123,293],[12,12,4,26829,6093,19701]),([310,70,87,291],[10,10,2,26715,5979,19587]),([43,135,200],[38521,25073,19695]),([127,52,276],[28765,21853,6087])]),
  (9827,[],[([193,236,66],[28189,7455,19929]),([301,282,231],[2,10,3081]),([211,235],[28189]),([121,278,176,249],[20423,41195,38711,12649,481,18633]),([244,83,202],[8255,28993,3081]),([135,62,79,164],[7347,35363,28081,23665,12649,12649]),([168,313,142],[8101,28837,15241]),([186,63,130],[31935,7465,2965]),([117,177,143],[38711,14617,40513]),([291,52,105],[2775,12495,26749]),([31,279,86],[20449,41005,29531]),([139,194,239],[3575,10,32773]),([28,53,6],[31429,11351,24157]),([118,126,45],[31431,7309,20461]),([185,78],[28199]),([23,2,82],[35209,38557,9397]),([27,54],[15267]),([91,59],[12]),([181,71],[10045])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_17_1_7_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(19555,[],[([212,259,67],[28235,7491,31971]),([230,301,253],[18023,28225,34849]),([122,254,195],[28045,41231,363]),([263,174,157,225],[8301,32125,26447,33575,3119,3119]),([62,135,97],[3459,26751,35399]),([165,92,78],[12035,19811,831]),([158,213,258,279],[3613,10,12,28235,10,21107]),([140,177,298],[41197,20497,12]),([32,297,87],[20449,41005,29531]),([104,252,33],[32619,40393,12]),([194,257,123],[32809,40583,12]),([176,242],[10]),([86,271,105],[19621,4,217]),([14,274,293],[39097,39097,4]),([320,15,250],[4,10,18649]),([50,262,276],[6229,24157,23735]),([68,275],[20307]),([281,84,220],[30971,10237,3119])])]
def ck_17_1_7_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_17_1_7_c0 ++ ck_17_1_7_c1
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_17_1_7_ok : ckAllOrbitsOk 17 1 7 128 ck_17_1_7_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_17_1_8_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(13107,[],[([40,87,273],[38703,17967,5331]),([73,308,44],[7921,39215,22357]),([22,48,86],[4367,38665,40971]),([116,277,145],[17975,28009,34813]),([149,312,120],[8065,39367,22501]),([167,124,158],[10009,1125,26867]),([98,108,221],[14583,25111,39999]),([192,281,217],[17983,28153,34813]),([225,316,196],[8209,28945,15355]),([243,197],[10155]),([99,157,278],[38673,17973,12]),([166,5],[30747]),([27,125,307],[32051,10657,28009]),([26,53,159],[14581,38701,26859])]),
  (25395,[],[([40,201,82,218],[17823,38557,25103,12459,23475,19587]),([73,308,53,291],[7921,28693,21889,2739,33195,5979]),([22,49,87],[4403,38701,40971]),([91,81,202],[937,21709,12]),([116,205,154,222],[17831,38565,25111,12611,23627,19739]),([149,312,125,295],[8065,28837,21897,2891,33347,6131]),([214,287,249],[3763,27055,25129]),([317,244,230],[1765,9541,1135]),([26,108,48],[15237,4375,20567]),([145,5,99],[5481,37729,15843]),([98,121,159],[4411,38709,41123])]),
  (26163,[],[([40,129,78,146],[17679,38413,24959,12459,23475,19587]),([73,308,53,291],[7921,28693,21889,2739,33195,5979]),([22,49,87],[4403,38701,40971]),([91,82,44],[973,20457,26067]),([211,300,249,317],[18021,38755,35497,12801,23817,19929]),([244,155,138,206],[8263,32087,29035,33537,3081,3081]),([193,202,10],[14771,35499,29343]),([262,235,121],[11341,32085,37729]),([23,145,45],[333,21105,12]),([90,292,86],[5043,25743,10]),([160,15,125,307],[11989,40511,19765,32265,11521,28009])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_17_1_8_ok : ckAllOrbitsOk 17 1 8 111 ck_17_1_8_certs = true := by decide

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
    (m : ℕ) (hm1 : 16 ≤ m) (hm2 : m ≤ 17) :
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
        · rw [hw0]; have heq : eC14_20 16 1 5 = 134 := by decide
          rw [heq]; exact hCK hCC 16 1 5 134 (by omega) (by omega) (by omega) (by omega) ck_16_1_5_certs ck_16_1_5_ok G hbip hxy hyx hmid hw0
        · by_cases hw1 : S.card = 6
          · rw [hw1]; have heq : eC14_20 16 1 6 = 120 := by decide
            rw [heq]; exact hCK hCC 16 1 6 120 (by omega) (by omega) (by omega) (by omega) ck_16_1_6_certs ck_16_1_6_ok G hbip hxy hyx hmid hw1
          · by_cases hw2 : S.card = 7
            · rw [hw2]; have heq : eC14_20 16 1 7 = 110 := by decide
              rw [heq]; exact hCK hCC 16 1 7 110 (by omega) (by omega) (by omega) (by omega) ck_16_1_7_certs ck_16_1_7_ok G hbip hxy hyx hmid hw2
            · by_cases hw3 : S.card = 8
              · rw [hw3]; have heq : eC14_20 16 1 8 = 92 := by decide
                rw [heq]; exact hCK hCC 16 1 8 92 (by omega) (by omega) (by omega) (by omega) ck_16_1_8_certs ck_16_1_8_ok G hbip hxy hyx hmid hw3
              · have hne : eC14_20 16 1 S.card = chordBound 16 1 S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
                rw [hne]; exact hcb
      · have hne : eC14_20 16 2 S.card = chordBound 16 2 S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
        rw [hne]; exact hcb
      · by_cases hw0 : S.card = 5
        · rw [hw0]; have heq : eC14_20 17 1 5 = 156 := by decide
          rw [heq]; exact hCK hCC 17 1 5 156 (by omega) (by omega) (by omega) (by omega) [] ck_17_1_5_ok G hbip hxy hyx hmid hw0
        · by_cases hw1 : S.card = 6
          · rw [hw1]; have heq : eC14_20 17 1 6 = 134 := by decide
            rw [heq]; exact hCK hCC 17 1 6 134 (by omega) (by omega) (by omega) (by omega) ck_17_1_6_certs ck_17_1_6_ok G hbip hxy hyx hmid hw1
          · by_cases hw2 : S.card = 7
            · rw [hw2]; have heq : eC14_20 17 1 7 = 128 := by decide
              rw [heq]; exact hCK hCC 17 1 7 128 (by omega) (by omega) (by omega) (by omega) ck_17_1_7_certs ck_17_1_7_ok G hbip hxy hyx hmid hw2
            · by_cases hw3 : S.card = 8
              · rw [hw3]; have heq : eC14_20 17 1 8 = 111 := by decide
                rw [heq]; exact hCK hCC 17 1 8 111 (by omega) (by omega) (by omega) (by omega) ck_17_1_8_certs ck_17_1_8_ok G hbip hxy hyx hmid hw3
              · have hne : eC14_20 17 1 S.card = chordBound 17 1 S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
                rw [hne]; exact hcb
      · have hne : eC14_20 17 2 S.card = chordBound 17 2 S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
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

end H4ValidEC_16_17

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 :=
  H4ValidEC_16_17.validEC_sub
