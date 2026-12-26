import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1

namespace H4ValidEC_19_Rest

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
def ck_19_1_7_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(4915,[],[([192,254,291],[47697,22097,6899]),([212,241],[34721]),([249,390,218],[10081,35681,18899]),([312,234],[10]),([112,287,173],[25129,50769,15531]),([128,161],[34561]),([165,386,138],[9921,35521,18731]),([185,48],[39361]),([24,94,283],[47681,22081,6563]),([44,89],[47521]),([81,382,58],[9761,35361,18563]),([32,93,174],[50601,50721,22769]),([101,59],[8963]),([25,204],[21921]),([100,284],[6083]),([28,381,5],[43561,44369,20961]),([29,120],[39529]),([108,139],[17961]),([181,288],[26881]),([109,385],[13121]),([260,219],[9297]),([317,296],[2]),([332,235,311],[10,2,7699]),([375,297],[10]),([132,193,244],[4329,10,40371]),([245,152,268],[12,25969,12]),([9,248,33],[2083,21297,3561]),([200,261],[4497]),([12,113],[22603]),([92,240],[40203]),([172,265],[24369]),([52,264],[25001]),([72,269],[29923]),([352,236,255,331],[10,10,2,33299,7699,24499]),([360,16],[10]),([392,238,257,371],[10,10,2,33299,7699,24499]),([372,237,256,351],[10,10,2,33299,7699,24499]),([309,330,216],[4,12,3699]),([338,36],[30441]),([354,56],[39683]),([275,74,302],[9283,34881,24163]),([318,15],[12]),([333,215,301],[39697,14081,34721]),([310,154,35],[39571,3681,49921]),([280,303,95],[4963,30563,163]),([13,175,300],[22721,12,40363]),([299,307,115],[5121,30601,3569]),([394,195],[22761]),([305,155,326,136],[12,4,12,24331,49931,3531])]),
  (9011,[],[([333,255],[10]),([353,256],[10]),([373,257],[10]),([360,381,78],[4,30563,15361]),([44,223,90,242],[21963,47561,30931,15363,28963,24163]),([81,382,48],[9761,48371,27561]),([24,59,161],[17801,30771,49161]),([101,89,224],[1121,26761,12]),([25,52,94],[26129,47721,50563]),([100,58],[8963]),([128,227,170,246],[21971,47569,30939,15531,29131,24331]),([165,386,132],[9921,48539,27721]),([185,138],[12321]),([193,254,275],[47737,47737,4]),([113,174,307],[50769,25129,24331]),([28,204,5],[25001,44369,37921]),([181,120],[9129]),([29,228,241],[21961,537,29161]),([180,139],[9129]),([108,175],[47729]),([109,245],[537]),([184,308],[6131]),([33,95,303],[50561,24961,6563]),([212,220,71],[18123,9163,30563]),([151,270,239,32],[2137,40321,49921,35723,39521,30441]),([249,10,311],[10121,26937,37321]),([233,112],[9169]),([269,218],[35721]),([213,312,261],[22139,34721,42921]),([265,153,194],[12,46729,4331]),([133,289,192],[29929,33169,10]),([391,299,370],[46939,2,34939]),([9,268,34],[2123,21337,3561]),([200,288,389],[6123,10,38121]),([13,281,304],[12,48201,25801]),([93,114,260],[4,40203,40203]),([173,264,285],[40371,24369,4]),([53,284],[25001]),([235,276,351],[50939,12,24539]),([280,219,385],[9337,34929,34729]),([393,14],[4]),([330,296,75],[46937,39563,9323]),([329,236,297,352],[12,46937,26137,4539,12,10])]),
  (17203,[],[([254,275,233],[4,2,34179]),([354,276],[10]),([258,291,312],[49361,16561,4]),([351,296,317],[15779,46979,4]),([374,277],[10]),([257,350,373],[10,12,26179]),([249,228,71],[2,39523,3563]),([360,381,78],[4,30563,15361]),([256,52,91],[34163,2969,32961]),([44,95,223],[47761,21963,39779]),([81,382,48],[9761,48371,27561]),([24,59,161],[17801,30771,49161]),([25,89,224],[47521,21961,12]),([101,90,324],[1161,26961,46979]),([100,53],[25369]),([34,175,323],[50761,24961,24323]),([114,176,327],[50729,25129,6731]),([128,171,227],[47571,21971,6731]),([28,204,5],[25001,44369,37921]),([29,120,261],[39529,577,50971]),([108,139,265],[17961,30979,49361]),([109,170,328],[47569,22169,46979]),([181,58],[12321]),([184,133],[25377]),([180,138,386],[9131,34731,25131]),([165,132,266],[48577,22977,25131]),([194,262],[34723]),([214,333,281],[22179,34721,42961]),([285,154,195],[12,46729,4331]),([14,96,35],[22561,4,32201]),([94,33,115],[32201,4,4161]),([304,280,54],[10603,18601,12]),([174,113,301],[32369,24361,24201]),([305,74,193],[39363,15569,33163]),([284,134,308],[12,5171,25169]),([9,220],[12]),([200,288,389],[49363,10,10161]),([234,255,213],[4,2,34179]),([392,218],[18979]),([289,11,219],[10161,35763,10])]),
  (6451,[],[([28,287,173],[22081,47641,15531]),([108,174],[47689]),([128,161],[34561]),([165,386,138],[9921,35521,18731]),([248,389,198],[38041,12441,18857]),([191,290,233],[22097,47657,15657]),([228,180],[35683]),([245,139,221],[12443,13761,50851]),([111,120,385],[18083,43681,10]),([244,5],[38043]),([112,51,234],[8961,50849,47683]),([81,382,58],[9761,35361,18563]),([44,283,93],[22083,47681,15363]),([24,59],[17801]),([101,92,284],[1241,26881,12]),([25,264],[22041]),([100,381],[34561]),([31,199],[18897]),([240,291],[6083]),([32,94],[50561]),([12,280],[12]),([260,392],[10]),([131,164,192],[36497,4329,42051]),([225,172,184],[329,32497,38851]),([8,171],[27683]),([48,160],[10]),([68,181],[24161]),([88,185],[12]),([288,195,214,309],[12,12,4,33257,7657,24457]),([388,158,177,367],[10,10,2,33131,7531,24331]),([308,196,215,329],[12,12,4,33257,7657,24457]),([312,74],[39643]),([317,296],[2]),([360,16],[10]),([368,157,176,347],[10,10,2,33131,7531,24331]),([375,297],[10]),([328,197,216,349],[12,12,4,33257,7657,24457]),([348,156,175,327],[10,10,2,33131,7531,24331]),([338,36],[30441]),([354,56],[39683]),([318,15],[12]),([374,37],[39681]),([275,154,301],[9291,34841,24321]),([333,302,35],[14083,39641,3361]),([305,155,326,136],[12,4,12,24331,49931,3531])]),
  (35123,[],[([28,177,347],[47801,22201,6731]),([108,170],[47529]),([375,354,339],[2,12,11001]),([128,267,161],[22051,34561,42841]),([111,350,237,329],[22209,47809,22209,457,2,6857]),([191,227,249,270],[10,22057,22057,6057,6057,4]),([171,192],[4]),([31,92,263],[50601,24961,24163]),([131,172,221],[50729,34561,6721]),([44,97,343],[47803,22203,6563]),([24,59,281],[17801,31011,49401]),([35,317,96],[47801,50601,15011]),([115,54,282],[8961,34563,7363]),([81,58,382],[35361,9761,24963]),([101,264],[26841]),([25,344],[22201]),([100,381],[34561]),([48,176,184],[47801,25001,39011]),([8,174,307],[27803,2203,24331]),([88,160,181],[40203,24201,4]),([68,164,185],[7403,29763,4]),([165,386,138],[9921,35521,18731]),([225,139],[35643]),([288,153],[10]),([180,268],[6043]),([388,158,367],[10,2,7531]),([195,134,286],[9129,34731,7531]),([175,196],[4]),([308,389,198],[10201,35801,18857]),([328,155],[10]),([228,289,310],[23023,23023,4]),([248,151],[10]),([348,217,369],[12,4,24457])]),
  (12595,[],[([108,174,207],[47689,21929,39737]),([28,89,203],[50601,24961,24163]),([128,307,161],[22131,34561,42921]),([328,155],[10]),([165,386,131],[9921,48537,27681]),([44,303,94],[22123,47721,15363]),([81,382,51],[9761,48529,27681]),([24,59,221],[17801,30891,49281]),([101,93,304],[1281,26921,12]),([25,52,284],[26129,22081,25003]),([100,58,241],[8963,50929,49281]),([333,312,75],[2,39683,3723]),([265,204,233],[9297,489,42091]),([264,120,385],[12483,38081,10]),([268,198,9],[12481,38083,12]),([348,156,175,327],[10,10,2,33131,7531,24331]),([48,109,160],[4161,10,40203]),([261,200,5],[9297,34889,34729]),([113,255,234],[50889,50889,2]),([112,222,291],[34563,22089,16529]),([32,139,381],[18931,43721,34561]),([33,95],[50561]),([260,138,219],[9291,9297,4331]),([13,254],[19721]),([280,199],[9297]),([192,225],[34729]),([360,16],[10]),([368,157,176,347],[10,10,2,33131,7531,24331]),([70,191,226,29],[4323,29803,8841,34729,9121,39401]),([150,228,249],[12,2097,4]),([212,245],[34729]),([310,14,331],[36481,4,48481]),([390,299,369],[46937,2,34937]),([248,193,389],[12,10081,13281]),([8,172,184],[27723,48203,18131]),([88,173,181],[19691,24201,8481]),([68,164,185],[7403,29763,4]),([288,180],[12483]),([132,269],[29929])]),
  (37171,[],[([108,174,207],[47689,21929,19017]),([375,354,297],[2,10,3825]),([28,89,203],[50601,24961,24163]),([32,233,254],[47681,47681,4]),([44,97,343],[47803,22203,6563]),([24,59,221],[17801,30891,49281]),([81,51,222],[48491,22889,7363]),([112,236,257],[47809,47809,4]),([25,96],[47801]),([101,58,344],[12161,27001,7403]),([100,204],[5923]),([35,317,333],[47801,22201,7025]),([115,177,347],[50729,25129,6731]),([128,161],[34561]),([195,288,307],[10,10,33425]),([275,193,214,311],[9297,9297,10,4,25297,12]),([255,276],[4]),([312,393,278],[10201,35801,19025]),([332,235],[10]),([175,329,351],[12,48497,26097]),([12,256,261],[19803,12,8601]),([372,279,298],[12,12,33425]),([370,17],[36481]),([92,265,31],[12,32201,39361]),([135,301,176],[34561,50729,321]),([215,305,331],[34729,12,26089]),([368,157],[10]),([392,238],[10]),([15,36],[4]),([95,300,116],[40203,4,30603]),([55,304,325],[7401,29761,4]),([75,196],[4323]),([155,321],[24321])]),
  (69939,[],[([108,207],[21929]),([28,89,203],[50601,24961,24163]),([128,287,161],[22091,34561,42881]),([32,93,283],[50601,24961,24163]),([44,97,363,382],[47841,22243,43401,24163,24163,28963]),([81,51,222],[48491,22889,7363]),([24,59,221],[17801,30891,49281]),([101,284,302],[26881,51049,29003]),([112,233,371],[47689,22249,47065]),([25,364,381],[22241,12961,29001]),([100,55],[25449]),([36,237,375],[50881,22241,48665]),([116,301],[34561]),([165,139,367,386],[35523,27049,9921,7531,7531,29131]),([192,247,226,131],[10,34731,9129,2,10,3531]),([172,269,225],[12,6729,42889]),([196,327,135,306],[10,9129,34731,10,2,7531]),([176,317,349],[19857,12,7057]),([245,152,173],[12,329,4]),([256,305,215],[6889,32497,46729]),([276,309,331],[34897,10,26097]),([340,299,385],[9465,35049,34889]),([48,109,160],[4161,10,40203]),([185,164,68],[2,39363,3403]),([268,171,199,200],[10,12483,12483,18081,40323,4]),([248,193,204,9],[12,35691,10083,38891,13283,36203]),([328,197,219],[12,35841,39041]),([348,156,175],[10,10,33131])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_7_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(24883,[],[([228,207,150],[2,10,3531]),([108,327,175],[22169,47729,15531]),([348,156],[10]),([128,161],[34561]),([238,217],[2]),([28,203,89,170],[24961,50601,47521,15363,323,22731]),([165,386,132],[9921,48577,27721]),([237,349,372],[10,12,26137]),([350,276,297],[15737,46937,4]),([354,333,76],[2,39723,3763]),([368,157,176,347],[10,10,2,33131,7531,24331]),([44,323,95],[22163,47761,15363]),([81,382,52],[9761,48569,27721]),([24,241,53],[30931,5371,12]),([25,94,261],[47721,569,6561]),([100,58],[8963]),([101,51,204],[25329,26721,7403]),([285,254,275],[529,529,4]),([233,311,212],[12,2,17377]),([284,90,312],[34937,5331,37369]),([48,109,160],[4161,10,40203]),([114,120,385],[38923,13321,10]),([113,5],[43763]),([236,10],[2961]),([281,139,9],[9331,34937,29929]),([288,200,199],[12523,12523,2]),([33,304,255],[25001,47761,30931]),([34,59],[38921]),([280,219,138],[9337,9331,9131]),([360,381,78],[4,30563,15361]),([14,96,320],[22561,12,40203]),([300,198],[9377]),([391,234,270],[19721,2121,10]),([8,173,29],[27763,4,43763]),([88,174,181],[19731,24201,8521]),([68,164,185],[7403,29763,4]),([308,180],[12523]),([328,184],[12571]),([268,194,389],[12,10121,13321])]),
  (9779,[],[([213,266,152],[34769,9171,24541]),([333,255,312],[10,2,7741]),([233,261],[34761]),([270,171,228],[10139,32541,3741]),([353,256,275,332],[10,10,2,33341,7741,24541]),([113,174,195],[50769,50769,4]),([373,257,276,352],[10,10,2,33341,7741,24541]),([360,381,78],[4,30563,15361]),([33,94,303],[50601,24961,24163]),([44,143,86,162],[21803,47401,30771,15363,28963,24163]),([81,382,48],[9761,48409,27561]),([24,59,161],[17801,30771,49161]),([101,90,304],[1161,26921,46939]),([25,49,224],[26009,21961,25003]),([100,58,181],[8963,50809,49161]),([29,140,5],[18811,44409,10]),([30,288,6],[22121,13971,46121]),([201,170,194],[361,1321,21339]),([204,120,385],[12363,37961,10]),([109,139,144],[18001,18811,5001]),([110,309],[22129]),([200,138,159],[9171,9171,4]),([205,386],[37961]),([129,165],[10]),([185,149],[12]),([67,128],[4203]),([247,173],[12]),([186,158],[35561]),([387,366,239],[2,46811,46811]),([265,153,214],[12,46769,4371]),([10,269,34],[2123,21339,3601]),([220,289,390],[6123,10,38121]),([133,264],[10]),([307,328,14],[4,36361,36361]),([93,308,114],[48369,4,18809]),([285,53],[39361]),([193,260,281],[40403,24401,4]),([73,284],[12]),([13,95,300],[22561,12,40203]),([290,238,391],[12521,38121,25341])]),
  (17971,[],[([354,276],[10]),([374,296,319],[10,12,40561]),([360,381,78],[4,30563,15361]),([152,213,191],[4371,33171,14819]),([214,286,53,262],[34769,9161,34763,39401,13803,7363]),([81,382,48],[9761,48409,27561]),([44,143,86,162],[21803,47401,30771,15363,28963,24163]),([24,59,161],[17801,30771,49161]),([101,90,244],[1161,26801,12]),([25,91,49],[47601,26009,32163]),([100,58,181],[8963,50809,49161]),([114,308,196],[25209,50769,12]),([149,170,67,128],[4,43609,2,2769,33969,4203]),([267,174,33],[12,3561,32361]),([254,275,133,290],[4,9211,10,34169,8579,29969]),([165,144,6,129],[2,9961,12,36203,23611,27603]),([247,159,11],[20401,36361,30011]),([392,113,139],[22601,3771,18161]),([172,291,243,261],[2179,40369,24361,35771,14001,28961]),([72,233,248,265],[4403,7563,29763,18179,34769,29169]),([109,120,385],[18003,43601,10]),([204,228,195],[5171,31771,30179]),([110,171,249],[50769,22009,12]),([30,5,140],[13969,39571,12]),([201,224],[25801]),([29,175],[47761]),([200,138],[9171]),([185,153],[48579]),([186,158],[35561]),([205,266],[50979]),([387,239,366],[46811,2,34811]),([270,220],[35763]),([234,333,281],[22181,34761,42961]),([34,95,323],[50601,24961,24163]),([154,215,285],[4371,10,34769]),([327,348,15],[4,36361,36361])]),
  (34355,[],[([275,296,254],[4,2,34221]),([375,354,339],[2,12,11001]),([278,312,333],[49401,16601,4]),([372,317,338],[15821,47021,4]),([267,53,92],[3563,36369,32961]),([367,58,97],[3563,36369,32961]),([360,381,16],[4,10,21401]),([270,249,72],[2,39563,3603]),([277,133,192],[34211,3019,33169]),([373,138,197],[3811,36619,33169]),([35,96,343],[50601,24961,24163]),([44,143,86,162],[21803,47401,30771,15363,28963,24163]),([81,382,48],[9761,48409,27561]),([24,59,161],[17801,30771,49161]),([101,90,244],[1161,26801,12]),([25,49,91],[26009,47601,50563]),([100,54,181],[25409,50809,36621]),([115,349,176],[25209,50769,10]),([215,154,281],[9171,34761,34601]),([257,216,11],[9219,3001,13401]),([393,34,139],[22441,3811,19011]),([152,269,191,233],[25211,33171,4411,10,12,27819]),([392,311,260],[2201,12,35803]),([279,114,73],[30601,30561,8963]),([258,396,361],[30221,34801,14201]),([371,36,77],[39601,39603,4041]),([370,116,157],[39569,39571,4209]),([363,17,78],[36201,3363,22561]),([364,385,178],[4,30771,15569]),([368,386,298],[29171,31019,15811]),([200,6,170],[34769,30763,11561]),([205,228,140],[25969,12363,20403]),([29,224,5],[25001,44409,37961])]),
  (12851,[],[([269,219,170],[12483,34899,30761]),([249,390,213],[10081,12,19681]),([369,177],[10]),([212,311,246],[22139,34769,42931]),([29,173,194],[47681,47681,4]),([329,217,236,350],[12,12,4,33299,7699,24499]),([349,218,237,370],[12,12,4,33299,7699,24499]),([109,48,162],[8961,34563,7363]),([81,382,52],[9761,48531,27721]),([44,143,86],[21803,47401,15363]),([24,59,161],[17801,30771,49161]),([101,93,304],[1281,26921,12]),([25,94],[47721]),([100,58,241],[8963,50929,49281]),([360,381,78],[4,30563,15361]),([333,312,75],[2,39683,3723]),([264,6,288],[38081,5171,37321]),([261,284,5],[25801,34889,38081]),([32,139,140],[18931,18931,4]),([112,120,144],[18123,18931,5003]),([265,138,159],[12481,12481,4]),([260,254],[30883]),([113,174,195],[50769,50769,4]),([33,255,303],[50881,24961,6883]),([13,95,300],[22561,12,40203]),([280,308],[5163]),([185,149],[12]),([9,204,192],[48203,27723,23731]),([181,205,69],[20961,12,39363]),([89,201,28],[24201,32201,10]),([49,108],[33001]),([129,165],[10]),([132,184],[36539]),([289,200,268],[12483,2,6083]),([180,309],[16523]),([193,152,245],[32371,6769,10]),([67,151,128],[27689,4203,10899]),([227,186],[14899]),([307,14,328],[36361,4,48361]),([387,299,366],[46931,2,34931])]),
  (37427,[],[([375,354,297],[2,10,3825]),([369,219,238,390],[12,12,4,33299,7699,24499]),([249,213,170,191],[12,6899,6899,13299,13299,4]),([269,172,311],[10,51025,2219]),([29,173,194],[47681,47681,4]),([329,175],[10]),([309,330,216,235],[4,12,12,3699,15699,33299]),([32,270,254],[22081,47681,499]),([112,257,351],[47809,22209,6899]),([192,151,246],[32371,6769,15699]),([212,248],[10]),([332,393,278],[38201,12601,19025]),([312,333,276],[4,12,3825]),([275,154,306],[9291,34889,15825]),([195,317],[19819]),([255,352],[12]),([215,289,308],[10,10,33425]),([115,176,197],[50769,50769,4]),([12,256,261],[19803,12,8601]),([132,268,241],[25169,34561,44361]),([92,240],[40203]),([152,245],[10]),([52,244,265],[7401,29761,4]),([72,264],[12]),([392,260],[12]),([372,279,298],[12,12,33425]),([109,48,162],[8961,34563,7363]),([9,196,201],[19803,12,8601]),([135,328,301],[25169,34561,44361]),([155,305],[10]),([389,178],[10])]),
  (70195,[],[([29,170,191],[47561,47561,4]),([112,270,291],[22089,22089,4]),([212,350,151,246],[22259,9171,34769,17451,43051,15699]),([192,213],[4]),([249,219,390],[35683,10081,7699]),([269,331,172],[51065,10,10259]),([329,217,236],[12,12,33299]),([349,195,173],[10,35065,44665]),([32,93,283],[50601,24961,24163]),([109,48,162],[8961,34563,7363]),([44,97,363,382],[47841,22243,43401,24163,24163,28963]),([81,55,302],[48651,23049,7363]),([101,86,284],[161,26881,46891]),([24,59,161],[17801,30771,49161]),([100,364,381],[6243,34561,29001]),([25,143],[24961]),([36,177,371],[50761,25281,48499]),([116,301],[34561]),([132,193,241],[50769,34561,6761]),([152,268,245],[12,10,44369]),([309,248,200],[15065,35843,35683]),([389,204,197,328],[48201,10,2241,31851,49451,10]),([9,201,348],[12,45443,27041]),([69,205,28],[29763,8841,39361]),([89,180,288],[40203,45289,6083]),([49,184,368],[7401,22243,6251]),([129,108],[2]),([369,196],[10]),([289,215,234,310],[12,12,4,33299,7699,24499])]),
  (25139,[],[([349,176],[10]),([369,177],[10]),([354,333,76],[2,39723,3763]),([360,381,78],[4,30563,15361]),([151,110,6],[9009,2761,13161]),([247,186,28],[14939,10123,39361]),([29,90,195,228],[50601,47721,21961,19769,48371,39779]),([109,48,162],[8961,34563,7363]),([44,95,143],[47761,21803,39771]),([81,382,52],[9761,48569,27721]),([24,59,161],[17801,30771,49161]),([101,86,224],[161,26761,46771]),([25,53,94],[26169,47721,50561]),([100,58,261],[8963,50969,49321]),([289,219,170],[12523,34939,30761]),([149,227,108],[12,9009,17169]),([249,171,10],[10,10121,14761]),([165,144,67,266],[2,39363,22939,3403,49371,2129]),([327,15,159],[36361,20561,39771]),([128,140,174],[17963,47729,42123]),([285,275,254],[529,529,2]),([233,71,132],[43769,9171,4203]),([281,220,5],[9339,34929,34769]),([284,120,385],[12523,38121,10]),([33,276,255,304],[47761,47761,25001,2,40531,40531]),([113,242,312],[34563,22129,16569]),([114,175,196],[50769,50769,4]),([34,96,323],[50561,24961,6563]),([129,181,308],[34561,22169,26921]),([280,239,138],[9339,9331,9171]),([185,153,246],[48579,22939,10]),([212,223,331,30],[18129,22179,9161,16569,39241,46163]),([213,152,241],[9171,34761,34601]),([270,238],[35721]),([387,319,366],[46971,2,34971])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_7_c2 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(19507,[],[([354,276,333],[10,2,7783]),([234,153,286],[9211,34809,15783]),([174,195],[4]),([254,281],[34801]),([177,346,369],[10,12,26011]),([291,192,248],[10181,35781,18983]),([170,191,68],[4,43649,2809]),([178,287,308],[49361,16561,4]),([114,296,215],[47769,50849,14983]),([374,277,353],[10,2,7783]),([165,144,67],[2,39363,3403]),([176,48,87],[34163,2969,32961]),([360,381,78],[4,30563,15361]),([34,95,216,323],[50601,50801,24961,22849,24163,6803]),([44,143,86],[21803,47401,15363]),([24,59,181],[17801,30811,49201]),([81,382,49],[9761,48449,27601]),([25,91,50],[47601,26049,32161]),([100,58,201],[8963,50849,49201]),([101,182],[50809]),([110,385,6],[43641,43641,4]),([111,330,249],[22169,22049,9383]),([224,5],[38003]),([31,139,140],[39611,39611,4]),([30,120,244],[18849,25001,6043]),([221,309],[26961]),([220,7,386],[34811,34811,2]),([225,138,159],[12401,12401,4]),([130,185],[10]),([205,150],[12]),([161,128,267],[46561,26841,22051]),([162,207,129],[49209,46603,10]),([171,186,268],[8411,12,26851]),([172,328],[46983]),([160,387,149],[10,23603,27601]),([163,206],[49209]),([164,327],[6171]),([173,194],[4]),([179,158],[2]),([388,175],[19761]),([154,285,235],[10,4411,46809])]),
  (35891,[],[([375,354,339],[2,12,11001]),([175,306,329],[10,12,26011]),([165,144,67],[2,39363,3403]),([170,191,68],[4,43649,2809]),([177,48,87],[34203,3009,32961]),([173,7,248],[2841,3823,37201]),([178,307,328],[49401,16601,4]),([360,381,16],[4,10,21401]),([367,317,258],[15811,46851,50221]),([373,58,97],[3803,36609,32961]),([368,17],[36401]),([235,154,281],[9211,34801,34601]),([115,54,216],[8961,50849,50803]),([35,96,217,343],[50601,50801,24961,22849,24163,6803]),([44,92,263,282],[47641,22043,31011,24163,24163,28963]),([81,382,49],[9761,48449,27601]),([24,59,181],[17801,30811,49201]),([101,86,244],[161,26801,45249]),([100,91,50],[31603,25249,32161]),([25,143],[24961]),([162,128,267],[46601,26843,22051]),([161,140,129],[2,46601,23603]),([186,171,150],[1211,12,2]),([207,249,174,388],[26851,48623,10001,7823,46041,43801]),([221,212,350],[401,27001,47023]),([220,6,138],[34809,9211,10]),([225,286,159],[51021,12401,35801]),([176,155],[2]),([30,192,349],[47641,22201,47023]),([31,5,264],[14009,25001,45241]),([130,201,196],[34561,47811,1401]),([205,134,269],[48623,26849,7611]),([110,120,285],[18043,31023,49403]),([111,139],[38801]),([224,270],[6051])]),
  (25651,[],[([170,191,149],[4,2,34011]),([290,391,238],[38121,12521,18941]),([270,220],[35763]),([350,257,371],[12,4,24541]),([370,239,258],[12,12,33341]),([177,346,369],[10,12,26011]),([233,332,266],[22181,34809,42971]),([360,381,78],[4,30563,15361]),([165,144,67],[2,39363,3403]),([176,48,87],[34163,2969,32961]),([178,228,207],[16401,49201,2]),([30,194,215],[47721,47721,4]),([354,333,76],[2,39723,3763]),([44,143,86],[21803,47401,15363]),([81,382,49],[9761,48411,27601]),([24,53,95],[5371,47721,50563]),([25,59,181],[38561,409,49201]),([100,94,261],[31723,50969,6561]),([101,58],[12161]),([110,182,308],[34563,22169,26961]),([284,385,6],[38121,38121,4]),([113,309,275],[25209,47729,30981]),([281,304,5],[25801,34929,38121]),([33,139,140],[18971,18971,4]),([280,7,386],[34931,34931,2]),([285,138,159],[12521,12521,4]),([114,195,216],[50809,50809,4]),([205,152,267],[48541,22941,541]),([14,276,320],[22921,12,40563]),([34,96,323],[50561,24961,6563]),([300,324],[5003]),([10,224,213],[48203,27763,23771]),([390,289,198],[45321,10,20521]),([133,234,109],[4409,10981,2931]),([265,120,204],[35763,14981,49203]),([310,29,221],[46123,42921,12])]),
  (35219,[],[([24,97,343],[47801,22201,6563]),([164,385,118],[37881,12281,18689]),([171,223,270],[34683,22055,6049]),([244,90,71],[10,10,49763]),([364,96,77],[10,10,49763]),([44,263,80],[22043,10,12443]),([304,325,116,135],[4,12,12,3489,15489,33089]),([324,94,303,75],[10,2,10,24163,49763,3363]),([81,382,58],[9761,35361,18563]),([375,354,339],[2,12,11001]),([107,245,266],[22049,22049,4]),([31,237,350],[47801,22201,6857]),([111,152],[50729]),([91,112],[4]),([191,221],[34681]),([224,119],[35643]),([144,285,108],[23015,12,7015]),([4,101,88],[12,19483,1081]),([184,87,100],[10,12283,17923]),([204,114],[25417]),([264,133],[12]),([284,73,92],[10,10,32963]),([384,78,363],[10,2,7363]),([344,137,365],[12,4,24289]),([47,346,156],[22203,47801,15489]),([141,54,282],[48617,23015,7363]),([161,59],[9083]),([27,157,381],[47801,43521,24281]),([28,267,281],[22041,615,29121]),([160,347],[6203]),([35,296,317],[47801,47801,4])]),
  (12691,[],[([24,94,203],[47681,21921,39737]),([264,119,89],[12483,34895,31521]),([164,111,225],[25335,50895,7489]),([44,303,80],[22123,10,12523]),([324,117,136,345],[12,12,4,33089,7489,24289]),([81,382,51],[9761,48529,27681]),([144,385,108],[9881,12,19481]),([364,77,96,343],[10,10,2,32963,7363,24163]),([107,154,206],[47689,21929,39737]),([224,87,100],[40497,35683,17923]),([244,88,113],[6935,12,21295]),([284,92],[10]),([4,93,101],[19683,12,8481]),([184,112],[25335]),([204,130],[12]),([304,116,135,325],[12,12,4,33089,7489,24289]),([384,78,97,363],[10,10,2,32963,7363,24163]),([47,149,222],[47521,30897,24283]),([141,52],[48537]),([27,59,221],[17921,30897,49281]),([161,153,307],[1281,26921,12]),([28,207],[21921]),([160,58,241],[9083,50935,49281]),([360,381,138],[4,30683,15481]),([333,312,75],[2,39683,3723]),([344,76,95,323],[10,10,2,32963,7363,24163]),([212,233,70,191],[4,43729,2,2889,34095,4323]),([228,9,192],[10081,12,27723]),([267,180,388],[12483,38081,10]),([261,200,8],[9297,34895,10]),([172,255,234],[47735,47735,2]),([173,199],[38881]),([32,287,254],[25121,47681,30937]),([33,155,306],[50681,25081,6689]),([268,219,198],[12481,12481,2])]),
  (37267,[],[([375,354,297],[2,10,3825]),([24,203,89],[21921,47481,15363]),([164,385,113],[37881,25415,19681]),([244,265,118],[4,35681,20481]),([264,91,243,72],[10,2,10,24163,49763,3363]),([324,94,303,75],[10,2,10,24163,49763,3363]),([304,325,116,135],[4,12,12,3489,15489,33089]),([32,233,254],[47681,47681,4]),([44,343,80],[22203,10,12603]),([81,382,58],[9761,35361,18563]),([364,96,77],[10,10,49763]),([4,87,108],[27523,11483,4]),([144,111,225],[48497,22895,7489]),([184,100],[12283]),([107,149,206],[47489,21929,24289]),([204,88,101],[10,42721,8281]),([224,70],[10]),([284,92],[10]),([384,78,97,363],[10,10,2,32963,7363,24163]),([47,346,156],[22203,47801,15489]),([141,51,222],[48497,22895,7363]),([112,236,257],[47809,47809,4]),([172,221],[34681]),([175,317,333],[47815,22215,7025]),([35,157],[50681]),([115,347],[25129]),([95,344],[12]),([27,59],[17921]),([160,207],[5923]),([161,119],[9089]),([28,381],[13081])]),
  (70035,[],[([24,89,203],[47481,21921,24163]),([164,119,385],[12283,37881,7489]),([244,113,132,265],[12,12,4,33089,7489,24289]),([264,72,91,243],[10,10,2,32963,7363,24163]),([324,117,136,345],[12,12,4,33089,7489,24289]),([344,95,76,323],[10,10,2,49763,24163,7363]),([44,283,80],[22083,10,12483]),([81,59,363,382],[32163,27041,9761,7363,7363,28963]),([4,101,88],[12,19483,1081]),([364,93,100],[35065,12643,38883]),([204,111,130,225],[12,12,4,33089,7489,24289]),([144,305,108],[23055,12,7055]),([184,87,115],[10,25455,5457]),([224,70],[10]),([284,92],[10]),([304,74],[10]),([384,78,97],[10,10,32963]),([107,149,206],[47489,21929,24289]),([47,286,153,302],[22083,47681,31057,15489,29083,24283]),([141,51,222],[48497,22895,7363]),([161,157],[1441]),([27,55,221],[5457,30897,36665]),([172,233,371],[47695,22255,47065]),([32,237],[47841]),([112,287],[25129]),([176,301],[34681]),([28,367,381],[22241,13081,29121]),([160,207],[5923]),([36,317],[47841]),([96,366],[48289])]),
  (24979,[],[([238,217],[2]),([24,203,89],[21921,47481,15363]),([224,112,131,245],[12,12,4,33089,7489,24289]),([164,385,118],[37881,12281,18689]),([284,90],[34937]),([144,100],[35523]),([264,87,108],[40577,24575,4]),([244,88,113],[6935,12,26175]),([304,80,101],[20523,42921,4]),([44,323,95],[22163,47761,15363]),([344,137,365],[12,4,24289]),([4,93,114],[27763,11723,4]),([184,111],[25337]),([204,130,225],[12,4,24289]),([384,78,97,363],[10,10,2,32963,7363,24163]),([324,117,136,345],[12,12,4,33089,7489,24289]),([364,77,96,343],[10,10,2,32963,7363,24163]),([81,382,52],[9761,48569,27721]),([107,206,149],[21929,47489,15489]),([47,326,155],[22163,47761,15489]),([141,51,242],[48535,22935,24963]),([228,207,70],[2,39483,3523]),([161,58,119],[12281,9089,4161]),([360,381,138],[4,30683,15481]),([27,241,53],[30937,5377,12]),([160,154,261],[31723,50975,6681]),([28,150,307],[50681,22121,46977]),([236,10],[2961]),([233,254,71],[4,43769,2929]),([221,200,192],[2,46721,23723]),([222,249,270],[21123,49329,4]),([237,349,372],[10,12,26137]),([350,276,297],[15737,46937,4]),([354,333,76],[2,39723,3763])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_7_c3 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(25747,[],[([24,323,95],[22161,47721,15363]),([344,118,137,365],[12,12,4,33089,7489,24289]),([284,119,86,385],[12523,34929,38121,30561,7489,14561]),([44,80],[10]),([144,108,165],[12,4,7489]),([164,67,143],[10,2,7363]),([81,382,58],[9761,35361,18563]),([141,225,326],[26801,26961,4581]),([107,149],[47489]),([27,89],[50561]),([204,111,130],[12,12,33089]),([224,70,203],[10,2,7363]),([264,100],[35763]),([304,93],[10]),([87,155],[19729]),([47,140],[10]),([287,388,178],[38121,12521,18815]),([207,228,171],[4,12,3615]),([227,179,206],[12403,2,49201]),([201,59],[32403]),([267,160],[35763]),([307,153],[10]),([30,329,215],[22161,47721,15615]),([170,216],[47775]),([90,244],[12]),([110,184],[10]),([150,247],[12]),([50,200],[10]),([101,94,4],[1321,10,13323]),([113,332,275],[22169,47729,15741]),([173,276],[47775]),([233,391],[43761]),([33,239],[18981]),([281,333],[26961]),([290,238],[12521]),([280,381],[34921]),([34,96],[50561]),([14,156],[22681])]),
  (50323,[],[([24,96,243],[47761,22001,39821]),([304,119,86,385],[12563,34969,38161,30561,7489,14561]),([364,77,343],[10,2,7363]),([44,80],[10]),([144,108,165],[12,4,7489]),([164,67,143],[10,2,7363]),([81,382,53],[9761,48609,27761]),([107,225,156,246],[22009,47769,22009,30221,4,39821]),([27,157,346],[47801,22201,6689]),([87,149],[19489]),([47,89,151],[50563,47601,22689]),([307,388,178],[38161,12561,18815]),([367,179,198],[12,12,33215]),([141,58],[35481]),([207,171,228],[12,4,7615]),([287,160,206],[35803,15021,49203]),([267,132],[10]),([227,173,268],[25421,50981,7615]),([327,140,161],[20563,42961,4]),([7,154,175],[27803,11763,4]),([247,150],[10]),([347,197,368],[12,4,24415]),([387,138,366],[10,2,7489]),([30,216,249],[47761,22001,39821]),([170,349,203],[22215,34683,12609]),([110,184],[10]),([90,111],[4]),([370,239],[12]),([50,91,200],[50561,10,40163]),([264,72],[10]),([284,100],[35803])]),
  (39059,[],[([375,354,297],[2,10,3825]),([255,194],[9255]),([24,94,183],[47681,21881,19015]),([244,385,86,119],[38041,34849,12443,22561,3489,40161]),([324,75,303],[10,2,7363]),([304,325,116,135],[4,12,12,3489,15489,33089]),([364,77,96,343],[10,10,2,32963,7363,24163]),([44,80],[10]),([27,165,154,186],[21881,47681,21881,25415,4,19015]),([107,346,143],[22209,10,12609]),([87,108],[4]),([144,110,205,306],[48495,22855,23015,7489,31023,23023]),([164,67],[10]),([204,88,69],[10,10,49763]),([224,100],[35683]),([264,91],[10]),([4,92,101],[19643,12,8441]),([284,112],[24623]),([184,111],[25295]),([384,78,97,363],[10,10,2,32963,7363,24163]),([47,140],[10]),([275,301],[34841]),([344,118,137,365],[12,12,4,33089,7489,24289]),([367,156,179],[10,12,39001]),([81,382,50],[9761,48489,27641]),([141,58],[35481]),([247,178,8],[12441,38043,12]),([327,180,388],[12603,38201,10]),([307,199,176],[35801,12,31801]),([312,213,270],[10223,32625,3825])]),
  (71827,[],[([24,93,183],[47641,21881,39695]),([244,86,119,385],[34849,12443,38041,40161,14561,7489]),([324,117,136,345],[12,12,4,33089,7489,24289]),([344,95,76,323],[10,10,2,49763,24163,7363]),([27,165,153,186],[21881,47641,21881,1289,4,39695]),([107,143,286],[10,22089,6089]),([87,108],[4]),([144,110,326,205],[48495,23055,22855,31063,7489,15063]),([164,67],[10]),([47,88,140],[50561,10,40163]),([204,69],[10]),([224,305,112],[23063,12,7063]),([44,80,283],[10,22083,6083]),([264,91,100],[10,12443,18083]),([304,74],[10]),([4,97,101],[19843,12,8641]),([184,111],[25295]),([284,115,92],[12,10,44663]),([364,96],[10]),([384,78,363],[10,2,7363]),([81,50,202],[48489,22849,7363]),([141,59,366,382],[32283,27041,9881,7483,7363,29083]),([347,155,8],[10,38243,43841]),([247,180,179],[12443,12443,2]),([327,177,199],[12,35841,39041]),([394,333,35],[2241,22441,39641]),([298,257,13],[9303,3041,13441]),([36,350,317],[25281,47841,31063])]),
  (51347,[],[([24,96,183],[47761,21881,39815]),([304,385,86,119],[38161,34969,12563,22561,3489,40161]),([364,77,343],[10,2,7363]),([44,80],[10]),([224,245,112,131],[4,12,12,3489,15489,33089]),([244,71,90,223],[10,10,2,32963,7363,24163]),([311,259,212],[12563,34983,30841]),([291,392,255],[10161,12,19761]),([371,217],[10]),([27,156,165,186],[47761,21881,21881,8609,39815,4]),([107,346,143],[22209,10,12609]),([87,108],[4]),([144,205,226],[22855,22855,4]),([164,67],[10]),([47,88,140],[50561,10,40163]),([284,100],[35803]),([204,69],[10]),([324,94],[10]),([4,95,101],[19763,12,8561]),([264,91],[10]),([344,118,137,365],[12,12,4,33089,7489,24289]),([367,179],[12]),([81,382,58],[9761,35361,18563]),([141,59],[32283]),([184,110,129],[12,12,33089]),([384,78,97,363],[10,10,2,32963,7363,24163]),([254,353,296],[22223,47783,15783]),([114,236,215],[50849,50849,2]),([31,237,216],[47801,47801,2]),([301,330,8],[26041,34975,46201])]),
  (37651,[],[([375,354,297],[2,10,3825]),([24,123,91],[21761,47561,25289]),([192,351,243],[22217,34723,12609]),([32,153,254,267],[50721,47681,25161,22897,3825,40497]),([112,224],[10]),([92,113,265,284],[4,12,12,3825,15825,33425]),([195,333,134],[22217,9129,17409]),([275,303],[34883]),([255,276],[4]),([312,393,94,279],[10201,10209,35803,22561,3825,40161]),([332,235,311],[10,2,7699]),([372,237,256],[10,10,33299]),([12,257],[19801]),([52,240,268],[10,25161,5163]),([392,238,371],[10,2,7699]),([212,131,245],[9169,34729,15699]),([152,226],[10]),([172,241,269],[6761,12,21121]),([72,248,261],[7563,24161,29161]),([132,244],[10]),([352,278,373],[12,4,7825]),([215,301],[34721]),([44,343,80],[22203,10,12603]),([81,382,47],[9761,48369,27521]),([249,150,207],[10097,32499,3699]),([309,390,218],[10201,35801,18899]),([364,96,77],[10,10,49763]),([184,118,5],[12321,37923,12]),([264,120,119],[12483,12483,2]),([324,75],[10])]),
  (70419,[],[([24,91,123],[47561,21761,18889]),([192,243,291],[34723,22097,6089]),([44,283,80],[22083,10,12483]),([32,288,153],[25161,50721,10]),([112,173],[50769]),([92,113,267],[4,48369,7569]),([212,371,241],[22259,34721,43041]),([81,47,323,142],[48369,23049,22729,31057,7363,15057]),([132,193,248],[4329,7569,10]),([52,257,93],[47841,50561,13449]),([196,135,301],[9129,34721,34561]),([184,120,119],[12323,12323,2]),([244,139,265],[35681,4,6083]),([264,5],[38083]),([344,76,95],[10,10,32963]),([324,117,385],[12,10241,12]),([364,89,25],[35057,17441,33921]),([4,88,109],[27563,11523,4]),([304,74],[10]),([384,97,78,363],[10,10,2,49763,24163,7363]),([101,59,382],[8963,37761,7363]),([181,177,149],[1441,321,14257]),([180,368,207],[6243,5123,9459]),([29,347,55],[22241,26257,18723]),([36,157,375],[50721,22241,48657]),([116,302],[34563]),([96,345,317],[12,19849,649]),([28,150,287],[47561,22081,46899]),([48,141,100],[10,18769,32329]),([161,128],[46561])]),
  (25363,[],[([24,95,123],[47721,21761,39769]),([344,76,323],[10,2,7363]),([44,223,80],[21963,10,12363]),([354,333,136],[2,39729,3769]),([364,77,96,343],[10,10,2,32963,7363,24163]),([81,382,47],[9761,48369,27521]),([284,5,90],[38123,34937,19561]),([360,381,78],[4,30563,15361]),([324,89,25,119],[34977,17361,12561,33921,38721,10]),([304,93,100],[10,12523,18163]),([4,88,109],[27563,11523,4]),([244,132,185],[12,50137,18977]),([384,139,114],[12,11721,31721]),([264,118,285],[35721,4,16521]),([144,66,165],[10,4,1929]),([184,120,112,385],[12323,25377,37921,23723,10,43721]),([164,133,245],[48577,22937,10]),([204,101],[42721]),([224,131,265],[12,50939,15739]),([142,107,226],[46561,26763,21969]),([141,48],[12]),([246,128,149],[40539,24537,4]),([326,15,176],[36321,12,22761]),([108,175,150],[47729,47569,14179]),([233,254,52,71],[4,9163,43769,34121,2929,32963]),([249,228,10,213],[2,10121,12,36363,23779,27763]),([151,270,220,241],[2137,40323,24321,35763,13961,4]),([212,227,242,331],[18137,34761,22179,29123,16577,26963]),([161,53,154],[48579,1321,50723]),([28,59,261],[17961,30979,49361]),([29,328,174,207],[22161,47721,21961,10,9379,39737]),([180,170,308],[30723,6123,45377])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_7_c4 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(74515,[],[([24,90,123],[47521,21761,39569]),([44,223,80],[21963,10,12363]),([33,254,275,287],[47721,47721,25161,4,40537,40537]),([333,297,95,394],[12,10249,10241,13449,12,14561]),([353,299,154],[12643,38257,30721]),([196,323,354,375],[34723,22257,22257,6249,6249,4]),([276,114,330,135],[32529,6937,32529,29969,4,39569]),([296,235,332],[9339,10,12]),([13,277,281],[19843,12,8641]),([393,352,258],[45441,10,20641]),([216,257],[50939]),([236,321],[34761]),([344,120,119],[12643,12643,2]),([184,139,245],[12321,50937,49321]),([264,5],[10123]),([284,73,92,263],[10,10,2,32963,7363,24163]),([324,117,385],[12,10241,12]),([113,52,242],[8961,34563,7363]),([193,132,241],[9129,34721,34561]),([93,285,304],[12,12,33467]),([81,382,59,363],[9761,32163,27041,3363,40963,7363]),([391,32,219],[22441,3739,18939]),([36,372,157],[25321,50721,36537]),([116,347,368],[25169,25169,4]),([96,345,177],[12,22769,369]),([181,149,170],[321,321,4]),([180,207,228],[5123,5963,4])]),
  (49939,[],[([258,237],[2]),([371,259],[12]),([244,90,71,223],[10,10,2,49763,24163,7363]),([24,96,123],[47761,21761,39809]),([364,77,343],[10,2,7363]),([44,80],[10]),([375,354,137],[2,39769,3809]),([249,228,131],[2,39529,3569]),([254,275,72],[4,43809,2969]),([304,118,5],[12561,38163,12]),([344,89,25,119],[35017,17401,12601,33921,38721,10]),([324,94,100],[10,12563,18203]),([360,381,16],[4,10,21401]),([366,58,97],[3523,36329,32961]),([372,17],[36561]),([81,47,142],[48369,22729,7363]),([144,66,165],[10,4,1929]),([224,112,285],[12,50979,12]),([184,113,120,385],[25417,12323,37921,18163,43761,10]),([246,332,11],[16617,36321,46161]),([257,52,91],[34203,3009,32961]),([4,88,109],[27563,11523,4]),([264,133,185],[12,50177,19017]),([284,139,115],[35761,12,31761]),([384,78,363],[10,2,7363]),([164,134,265],[48617,22977,10]),([204,101],[42721]),([107,305,156,226],[22169,47769,21969,30229,50219,39819]),([141,48],[12]),([346,176,297],[15529,569,23017]),([367,59,278,382],[3523,30977,29123,33363,7363,24563]),([158,207],[16361]),([128,149,327,161],[4,22209,34561,46977,8321,42961]),([266,213,150],[46769,24579,43777])]),
  (39187,[],[([24,94,123],[47681,21761,19009]),([248,199,149],[12443,34857,30721]),([228,389,192],[10041,12,19641]),([255,354,303],[22223,34843,12609]),([375,297],[10]),([368,157],[10]),([44,343,80],[22203,10,12603]),([81,382,58],[9761,35361,18563]),([191,329,237,350],[22217,47817,22217,457,4,6857]),([275,134,305],[9289,34849,15825]),([175,236,317],[22897,19817,23025]),([195,174,288,307],[2,10,10,3825,15825,33425]),([312,279,153],[35803,10217,30721]),([328,152],[35023]),([28,177,156],[47801,47801,2]),([35,97],[50561]),([115,284],[10]),([308,196,215],[12,12,33257]),([95,325,347],[12,48329,25929]),([364,96,77],[10,10,49763]),([366,17],[36321]),([31,5,59],[44489,18081,39361]),([32,119,120],[39649,39649,4]),([241,267],[25921]),([244,118,139],[12441,12441,4]),([324,75],[10]),([304,116,385],[12,10201,13401]),([240,198,351],[9257,6203,7697]),([111,87,163,204],[10897,36497,10,24163,30857,22857]),([108,47,142],[8961,34563,7363]),([88,185,109],[12,4,7657])]),
  (71955,[],[([24,93,123],[47641,21761,39689]),([248,199,149],[12443,34857,30721]),([44,80,283],[10,22083,6083]),([228,192,309],[12,23063,663]),([28,152,173],[47641,47641,4]),([81,59,363,382],[32163,27041,9761,7363,7363,28963]),([191,130,109],[9129,9129,2]),([244,120,119],[12443,12443,2]),([324,117,5],[12,10243,13443]),([344,76,95,323],[10,10,2,32963,7363,24163]),([241,233,267],[441,25921,40497]),([31,55,290],[5465,22081,7643]),([256,135,301],[9249,34841,34561]),([32,381,237],[13241,47841,15641]),([240,371,385],[6243,34849,29289]),([36,349,317],[25241,47841,657]),([328,197,216],[12,12,33257]),([176,302],[6723]),([116,157,370],[50729,25249,48457]),([96,345,367],[12,48329,25929]),([161,185,68],[20961,12,39363]),([164,139,225],[35521,22897,49281]),([184,87,131],[10,25297,27689]),([111,163,204],[36497,10,22857]),([88,47,142],[32161,6563,7363]),([108,141],[34561]),([196,327,305],[10,34729,44329]),([348,175,153],[10,35065,44665]),([364,92,25],[35063,17441,34041])]),
  (9827,[],[([213,262,72],[34761,9163,24541]),([333,255,312],[10,2,7741]),([233,261],[34761]),([133,308,194,275],[25171,50811,47731,15573,533,22941]),([270,91,224],[10131,35733,3741]),([353,256,332],[10,2,7741]),([149,68,87,182],[9043,43611,34641,29173,15573,15573]),([186,387,158],[9961,35561,18773]),([206,69,144],[39403,9173,3613]),([129,140,386],[18003,43601,10]),([130,181,6],[34601,13163,6771]),([205,49],[18641]),([30,381,2],[13161,13161,4]),([360,16],[10]),([373,257,276,352],[10,10,2,33341,7741,24541]),([25,60,59],[18643,17841,2]),([26,305,110],[22121,47561,34939]),([29,225,90],[25041,50601,10]),([81,102,163],[4,26641,22771]),([200,58,79],[9163,9163,4]),([201,159,382],[9173,37961,34641]),([120,86,114],[30603,31723,21331]),([121,284],[26921]),([45,94,115],[47723,47723,4]),([101,65],[12]),([243,44],[17203]),([33,195,304],[50761,25001,40411]),([383,362,239],[2,46803,46803]),([266,173,214],[12,46771,4373]),([153,265,289],[10,25211,5213]),([220,269,34],[49323,30139,3601]),([10,281,309],[46939,45321,26001]),([13,134],[22643]),([93,260,285],[40203,12,5043]),([113,286],[12]),([53,290],[29961]),([73,303],[12]),([280,238,391],[9341,34941,25341]),([393,258,277,372],[10,10,2,33341,7741,24541])]),
  (18019,[],[([354,276],[10]),([374,296,319],[10,12,40561]),([360,381,98],[4,30603,15401]),([214,153,261],[9171,34761,34601]),([134,195,282,333],[50811,34601,22171,6763,48581,26963]),([34,196,328,95],[50761,25161,50601,6773,14771,36371]),([149,248,191,267],[22013,47611,30981,15573,29173,24373]),([186,87,68,144],[9971,39403,35611,41173,3573,3573]),([129,140,182],[18003,34601,50773]),([206,159,181],[12363,13801,50773]),([130,69,86],[9003,13171,29211]),([205,249,266],[6013,50979,29211]),([72,111,133],[33003,4203,22651]),([29,6,59],[44411,18001,39401]),([30,53,2],[26179,13161,43763]),([81,60,102,163],[2,4,26641,49043,16243,22771]),([243,79,11],[20401,36201,30003]),([25,90,49],[47561,5213,32203]),([26,224,115],[22001,47761,30179]),([65,304,383],[22163,43441,46161]),([263,33,94],[3401,12,50601]),([120,110,245],[31563,6003,12]),([121,58],[12201]),([201,73],[25379]),([101,91,324],[1201,26961,46981]),([45,244,262],[22003,30973,29003]),([44,92],[47603]),([200,158,387],[9173,34773,25173]),([234,275,281],[47781,34761,8561]),([254,332,213],[12,9219,17379]),([233,172,240],[9213,18163,40363]),([270,220],[35763]),([291,258],[35761]),([290,238,259],[35761,35761,4]),([392,239],[3781]),([154,215,285],[4371,10,40413]),([286,174,309],[12,26011,12])]),
  (70243,[],[([29,90,191,204],[50601,47561,25041,22771,3699,40371]),([129,182,68],[34601,9003,24373]),([149,288,181],[22093,34601,42881]),([329,217,236,350],[12,12,4,33299,7699,24499]),([132,242,270,71],[34601,22091,9003,21163,24499,17283]),([212,248,291],[10,22099,6099]),([192,213],[4]),([249,219,390],[35683,10081,7699]),([269,331,172],[51065,10,10259]),([349,176,195,328],[10,10,2,33173,7573,24373]),([9,197,201],[19843,12,8641]),([89,205,180],[12,40203,10643]),([109,193,206],[19693,12,8491]),([49,185,368],[7441,22243,6253]),([69,223],[12]),([389,178],[10]),([309,174],[10]),([369,196],[10]),([152,371,241],[22253,34601,43041]),([289,215,234,310],[12,12,4,33299,7699,24499]),([32,285,93],[25041,50601,10]),([186,87,144],[9971,32373,3573]),([246,159,387],[35683,10081,7573]),([36,344,317],[25041,47841,31051]),([136,301,75],[34601,9003,12]),([216,155,302],[9171,34763,34641]),([266,245,52],[2,39401,3441]),([72,257,133,264],[47843,4203,12,34251,39051,10])]),
  (25187,[],[([129,182,68],[34601,9003,24373]),([349,176,195,328],[10,10,2,33173,7573,24373]),([149,228,181],[21973,34601,42761]),([29,225,90],[25041,50601,10]),([354,333,76],[2,39723,3763]),([369,177,196,348],[10,10,2,33173,7573,24373]),([186,87,144],[9971,32373,3573]),([360,381,98],[4,30603,15401]),([69,194,130,204],[47723,4203,12,34131,38931,10]),([49,180,110],[10,50601,30603]),([109,193,30],[27773,49841,43763]),([9,224,201],[48201,12,44201]),([89,163],[10]),([289,218,10],[12521,38123,12]),([243,86,65],[24531,40533,2]),([249,171,270],[10,4,2139]),([71,290,247,152],[22123,29843,4243,42933,39573,3573]),([206,185,159],[2,12363,35561]),([246,205,140],[32539,35723,12363]),([309,220,219],[12563,12521,2]),([329,200],[12563]),([269,214,239],[12,35721,38921]),([389,178,197,368],[10,10,2,33173,7573,24373]),([212,242,331],[34761,22179,26963]),([91,52,233,254],[49803,27771,11731,4363,47721,4]),([266,72,241],[39403,13801,10]),([213,262,255],[34761,47779,1363]),([133,276,312],[47771,22131,10]),([153,261,332],[34601,22173,26961]),([134,275,53],[47771,9001,34161]),([285,6],[38123]),([286,158,387],[12521,38121,25173]),([391,319,58],[46979,39563,9361])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_7_c5 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(74339,[],[([129,182,68],[34601,9003,24373]),([149,228,181],[21973,34601,42761]),([29,195,110],[47721,50641,43851]),([33,254,275,284],[47721,47721,25041,4,40531,40531]),([333,297,94],[12,10251,13451]),([353,299,332],[12643,2,49441]),([13,277,281],[19843,12,8641]),([393,352,258],[45441,10,20641]),([133,257,52],[47851,9001,34241]),([136,322,354,75],[34601,22251,9003,21323,24667,17443]),([216,328,309],[10,10,50267]),([296,214,235],[9339,9339,4]),([276,373],[12]),([236,321],[34761]),([196,350,372],[12,48539,26139]),([156,197,325],[50771,10,40373]),([36,97,365],[50601,25041,12]),([69,130,185],[4203,7443,10]),([76,137,344],[4203,12,10]),([116,375,320,37],[45451,40243,49841,12643,39721,12]),([96,341,117],[24201,4,241]),([16,345,368],[48243,48361,5173]),([56,217],[4361]),([176,326],[10]),([256,311,330],[10,10,33467]),([396,17,318],[4,10,23041]),([363,44,2],[17443,46241,43441]),([98,360,59],[40203,49803,9443]),([186,87,144],[9971,32373,3573])]),
  (19555,[],[([354,276,333],[10,2,7783]),([234,73,282],[9203,34801,15783]),([254,173,287],[9253,34851,15783]),([374,296,277,353],[10,10,2,50183,24583,7783]),([134,195,216],[50811,50811,4]),([291,192,244],[10181,35773,40411]),([360,381,98],[4,30603,15401]),([68,149,107],[4243,33003,43651]),([183,102,86],[14811,24411,1003]),([65,144,101],[21843,10,42601]),([186,165,7,150],[2,10001,12,36243,23653,27643]),([174,235,309,281],[4413,12,34641,10,34801,44401]),([154,285,215],[10,50811,30813]),([34,95,116],[50601,50601,4]),([214,280,35],[40443,50041,12]),([94,301,115],[24201,4,241]),([114,306,329],[12,48411,26011]),([194,286,310],[6811,12,26051]),([74,135,290],[4203,7643,7651]),([14,304,325],[48241,48241,4]),([54,305,330],[25041,25243,5253]),([311,259,92],[12563,38171,30601]),([394,297,278,373],[10,10,2,50183,24583,7783]),([351,372,258],[4,12,3783]),([31,160,6,59],[39613,14011,38801,10,9043,39401]),([323,44,2],[17363,46161,43441]),([81,60,202,45],[2,22811,12,49243,23443,40453]),([163,91,70],[30013,7653,2]),([263,87,69],[24573,40581,41213]),([383,58,159],[10,46643,4241]),([30,111,249],[50641,22001,45251]),([121,49,79],[25251,12201,18001])]),
  (35939,[],[([375,354,339],[2,12,11001]),([360,381,16],[4,10,21401]),([363,317,58],[15803,3403,50201]),([368,158,217],[3613,15613,33211]),([373,17],[36601]),([278,396,361],[30223,34841,14201]),([98,59],[49803]),([68,149,107],[4243,33003,43651]),([183,102,86],[14811,24411,1003]),([97,36,362],[32201,24203,29641]),([173,234,212],[4413,33213,14861]),([277,236,338,374],[9261,4623,12,40441,25421,10]),([372,136,77],[39651,39643,49843]),([371,298,259],[621,12,50223]),([393,312,34],[2201,22441,39601]),([178,366,391],[10,30013,21211]),([364,382,198],[29003,30811,15603]),([365,386,78],[4,3443,39403]),([177,370,216],[25253,33213,10]),([197,49],[34203]),([359,369,117],[5201,30641,36451]),([395,116,320],[22601,12,40243]),([343,44,2],[17403,46201,43441]),([340,159,11],[9413,35021,30011]),([367,297,258],[15813,46851,50223]),([65,144,101],[21843,10,42601]),([81,60,202,45],[2,22811,12,49243,23443,40453]),([263,79,302,324],[20441,33423,4623,49403,16601,25803]),([35,96,345],[50601,25041,12]),([383,74,87,244],[27801,11441,37241,29413,3823,46851]),([163,69,207],[7613,49211,29843]),([344,25,91],[17401,35021,47601]),([283,54,95],[3403,12,50603]),([93,134,12],[22651,14601,14641])]),
  (74851,[],[([30,191,224,212],[47601,25041,47601,40411,4,30811]),([270,234,91],[12,10131,13331]),([290,239,269],[12523,2,49321]),([350,194,215,329],[35067,10,2,4,12,15867]),([330,237,256,351],[12,12,4,33341,7741,24541]),([33,275,94,284],[47721,50601,25041,14931,40531,3867]),([133,262,291,72],[34601,22131,9003,21203,24541,17323]),([233,267,172],[34811,9213,24541]),([213,310],[12]),([353,299,332],[12643,2,49441]),([333,297,354],[12,4,7867]),([13,277,281],[19843,12,8641]),([153,261,289],[34601,25211,26001]),([173,266],[10]),([93,260,285],[40203,12,5043]),([113,286],[12]),([53,265,372],[7441,22243,6253]),([73,303],[12]),([193,248],[10]),([393,258],[10]),([373,318,394],[12,4,24667]),([136,322,75],[34601,9003,24667]),([236,327,175],[34811,9213,24667]),([276,375],[45467]),([216,370],[12]),([10,217,221],[19843,12,8641]),([156,349,321],[25211,34601,44401]),([176,197],[4]),([390,198],[10]),([36,369,97],[25201,50601,36411])]),
  (50275,[],[([370,216,239],[10,12,39001]),([360,381,16],[4,10,21401]),([375,354,77],[2,39763,3803]),([363,58,117],[3403,15403,33001]),([368,158,217],[3613,15613,33211]),([372,238,297],[3781,15781,33421]),([97,340,361],[40203,24201,4]),([98,17,59],[14601,49803,39803]),([364,382,198],[29003,30811,15603]),([365,386,78],[4,3443,39403]),([343,44,2],[17403,46201,43441]),([68,129,107],[4203,33003,14651]),([172,233,31],[4413,9041,9201]),([268,309,53],[23029,3603,18803]),([81,60,282,45],[2,22971,12,49403,23443,40613]),([359,374,197],[5401,30801,36621]),([338,296,177,371],[30961,9413,34981,50173,24581,30013]),([277,349,116,362],[40581,14971,24563,36413,29203,24203]),([396,366,178],[14211,39813,12]),([258,367,339],[34813,4621,47013]),([395,320],[12]),([278,369,159],[40581,50173,3613]),([373,257],[10]),([392,275,254],[11761,27801,2]),([344,25,86],[17401,35011,47401]),([65,144,101],[21843,10,42601]),([183,90,29],[12,3401,32201]),([263,87,102,69],[24573,14971,40581,8243,41213,48413]),([96,15,79],[14601,28601,39763]),([383,73,202,224],[27761,2001,37201,36621,3781,25803]),([163,74,91],[7813,30013,29421]),([30,111,249],[50641,22001,48413]),([72,311,153],[22163,4243,39613])]),
  (39011,[],[([375,354,297],[2,10,3825]),([195,307,174,288],[10,2,10,24625,50225,3825]),([255,74,302],[9243,34841,15825]),([275,301],[34841]),([186,165,68],[2,39403,3443]),([191,212,89],[4,43691,2851]),([197,49,108],[34203,3011,33001]),([183,8,269],[36201,16491,37241]),([198,308,329],[49401,16601,4]),([135,317,216],[47811,50851,15023]),([368,199],[12]),([312,213,264],[10223,35813,40451]),([360,381,16],[4,10,21401]),([363,58,117],[3403,15403,33001]),([369,17],[36441]),([98,361,59],[6601,49803,12]),([97,36,362],[32201,24203,29641]),([175,306,256,330],[10,4453,25253,46851,26051,10]),([235,305,136],[40493,50091,12]),([155,311,332],[7691,30051,4]),([75,236,324],[50843,12,40491]),([35,96,237,345],[50601,50841,25041,22851,12,40493]),([115,321,300],[24241,40243,2]),([95,116],[4]),([215,194,289],[2,10,3825]),([15,325,350],[48243,48441,5253]),([55,326,351],[29801,25283,26091]),([395,374,298],[2,10,3825]),([338,77,367],[9403,35011,29843]),([372,393,279],[4,12,3825]),([373,278,177],[3825,39693,9293]),([343,44,2],[17403,46201,43441]),([364,382,218],[29003,30851,15643]),([365,359,158],[10641,12,9413])]),
  (70435,[],[([185,139,86],[12323,34731,30601]),([192,242,71],[34721,9123,24499]),([165,129,306],[12,23057,657]),([212,291,241],[22099,34721,42881]),([32,266,173,287],[25121,50761,25121,12,4,24331]),([112,133],[4]),([128,162,346,67],[34601,22251,9003,27043,24331,17443]),([132,244,111,225],[10,2,10,24499,50099,3699]),([245,90,204],[6899,32497,3699]),([265,89],[34897]),([25,93,364],[47681,22241,47065]),([325,137,156],[12,12,33131]),([249,219,371,390],[35683,27057,10081,7699,7699,29299]),([345,115,284],[10,9465,10]),([36,97,367],[50601,25121,48331]),([108,120,205],[17963,12,5923]),([305,94,184],[10,32657,3857]),([5,121,109],[12,19523,1121]),([285,135,154],[12,12,33131]),([385,98,264],[10,45281,16481]),([45,24],[2]),([65,143,44],[12,2,17003]),([365,158,386],[12,4,24331]),([28,2,55],[43561,5459,27843]),([196,322,301],[34721,34721,2]),([29,59,60],[38721,39523,4]),([81,102,223],[4,26761,22891]),([100,79,48],[32203,48371,23561])]),
  (19651,[],[([354,276,333],[10,2,7783]),([234,73,282],[9203,34801,15783]),([94,115],[4]),([96,3],[2961]),([254,281],[34801]),([81,60,45],[2,12,23443]),([97,342,365],[10,12,25843]),([154,329,215,296],[25213,50853,47773,15615,575,22983]),([374,277,353],[10,2,7783]),([291,112,244],[10173,35773,18983]),([364,37,58],[18641,3443,4]),([360,381,118],[4,30643,15441]),([31,7,59],[14013,38801,39441]),([86,107,65],[4,2,33843]),([170,69,202],[9083,34681,15615]),([150,165,203],[18053,34643,33215]),([207,108,160],[10013,35643,40243]),([151,201,70],[34641,9043,12]),([226,50],[18681]),([227,388,178],[38001,12401,18815]),([26,164,111,325],[21881,47601,22161,30013,4575,46981]),([30,179,246],[18855,25081,6041]),([27,326,131],[22161,47601,34981]),([34,135,216],[50681,50801,22853]),([140,2],[34641]),([141,245,283],[26841,50973,33383]),([221,79],[12401]),([121,66],[12]),([220,330],[6163]),([46,136,305],[47763,22161,10]),([98,77],[2]),([174,235,286],[4413,10,40455]),([287,194,310],[12,26053,12]),([134,280,35],[40283,49881,12]),([214,155],[50053]),([307,290,54],[41253,39441,3641]),([11,301,382],[46981,14003,38161]),([240,387],[34853]),([14,304],[48241]),([114,93,264],[2,10,3783])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_7_c6 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(36035,[],[([375,354,339],[2,12,11001]),([97,3],[3001]),([364,17],[36241]),([81,60,45],[2,12,23443]),([95,302,325],[10,12,25843]),([86,107,65],[4,2,33843]),([93,303,164],[15823,3815,50213]),([98,77],[2]),([360,381,16],[4,10,21401]),([373,317,58],[15823,3803,50201]),([235,174,281],[9213,34801,34641]),([155,54,216],[9041,50853,50803]),([278,396,361],[30223,34841,14201]),([363,178,217],[46683,15603,33213]),([118,59],[49843]),([35,116,137],[50641,50641,4]),([365,382,198],[29043,30813,15603]),([207,108,160],[10013,35643,40243]),([170,269,212,288],[22055,47653,31023,15615,29215,24415]),([30,7,131],[44453,50681,19601]),([150,165,203],[18053,34643,33215]),([227,179,201],[12403,13841,50815]),([151,270,287],[22053,621,29253]),([226,50],[18681]),([27,245,136],[22041,47801,30221]),([31,244,2],[25041,13201,46041]),([140,79,202],[9043,50813,49241]),([26,111,132],[47601,47601,4]),([220,246,387],[5083,34813,38041]),([221,74],[25421]),([141,266,282],[26841,51013,29083]),([46,345,112],[22203,47643,35023]),([121,66],[12]),([366,117,36],[10,18681,32241]),([343,75,156],[10,15483,4243]),([277,236,338,374],[9261,4623,12,40441,25421,10]),([372,197],[39655])]),
  (39107,[],[([375,354,297],[2,10,3825]),([97,3],[3001]),([364,17],[36241]),([81,60,45],[2,12,23443]),([95,302,74,283],[10,2,10,24625,50225,3825]),([255,194,308],[9255,34853,15825]),([275,301],[34841]),([86,107,65],[4,2,33843]),([89,303,164],[15815,3655,50213]),([98,77],[2]),([155,317,216],[47813,50853,15023]),([369,58,137],[3643,36453,33041]),([360,381,16],[4,10,21401]),([363,178,237],[46683,15643,33253]),([195,307,256,330],[10,4455,12,46853,26053,10]),([175,306,236],[10,50853,30855]),([235,300,36],[40483,50081,12]),([215,350,156],[12,50053,18893]),([135,321,346],[24281,12,25881]),([35,351,116],[25281,50641,36493]),([115,94,284],[2,10,3825]),([372,298,393,279],[12,4,12,24625,50225,3825]),([373,278,197],[3825,39695,9295]),([312,113,264],[10213,35813,19025]),([338,136,362],[30641,35001,24243]),([15,324,345],[48241,48241,4]),([55,311,327],[7681,29841,29293]),([332,213,265],[38223,12615,40453]),([75,96],[4]),([118,361,59],[6641,49843,12]),([396,198,367],[39815,14213,10]),([343,80,2,44],[12603,46201,17403,10,12,27441]),([32,180,7],[39655,14053,10]),([117,340,366],[40243,12,5083])]),
  (35225,[],[([80,38,381],[8921,34521,24921]),([171,237,350],[47815,22215,6857]),([360,16],[10]),([60,281,24],[23007,12,7007]),([91,152,266],[50727,25087,24289]),([160,385,118],[34689,9089,18689]),([107,346,156],[22209,47807,15489]),([144,114,285],[48617,23015,7489]),([164,267],[26847]),([87,119,157],[17921,47807,33089]),([88,284],[615]),([163,347],[6209]),([95,296,317],[47807,47807,4]),([175,354],[22215]),([375,297],[10]),([191,270,224],[22057,34687,42847]),([23,342,77,321],[22201,47801,22201,121,2,6521]),([15,36],[4]),([373,17],[36601]),([35,76,14],[50561,2,14521]),([228,10,198,389],[10041,35641,10041,18857,2,25257]),([240,199,384],[9255,34847,34687]),([220,32,51,241],[12,12,4,32921,7321,24121]),([11,72,262],[22561,48121,24121]),([31,200,239],[10,10,33257]),([8,34,260],[26215,46855,10]),([323,55,319],[10,10561,40121]),([140,28,4],[12,6727,13887]),([3,27,100],[5129,12,18727]),([120,7],[7529]),([180,99],[9087]),([300,279,258],[32623,32623,2])]),
  (37273,[],[([80,381,33],[34521,25407,19681]),([360,16],[10]),([375,354,297],[2,10,3825]),([60,221,24],[22887,12,6887]),([92,233,254],[47687,47687,4]),([12,236,257],[19801,19801,4]),([175,317,333],[47815,22215,7025]),([275,214,309],[9297,34895,15825]),([255,276],[4]),([172,111,225],[9087,34689,7489]),([312,14,278,393],[10201,35801,10201,19025,2,25425]),([332,235],[10]),([32,259,351],[10,22201,6201]),([95,346,156],[25087,50727,15489]),([107,149,206],[47527,21929,24289]),([144,385,118],[9881,35481,18689]),([164,207],[26727]),([160,38,119],[9081,9087,4121]),([87,157,384],[47807,43521,24287]),([88,224],[495]),([163,347],[6209]),([370,17],[36481]),([372,279,256],[12,10,31801]),([195,331,304],[25295,34687,44487]),([215,308],[10]),([140,31,3],[48497,40329,10889]),([72,267,11],[48329,14561,36321]),([112,268,91],[29887,2,39487]),([192,171],[2]),([212,191,290],[2,12,22097]),([152,243,261],[40329,24321,28961]),([132,247,264],[7529,24287,29127])]),
  (35993,[],[([80,28,281],[25207,51007,615]),([87,152,266],[47607,22047,24289]),([7,157,346],[19801,45401,6689]),([107,143],[10]),([27,120,6,159],[10,2,10,7489,33089,15489]),([144,118,385],[35481,9881,25089]),([227,178,388],[12401,38001,25215]),([220,38,119,381],[9201,9207,34801,4121,24921,34521]),([160,384],[34687]),([140,47,161],[12,4,24121]),([60,24],[12]),([307,176,195,328],[12,12,4,33215,7615,24415]),([327,135,154,306],[10,10,2,33089,7489,24289]),([360,16],[10]),([367,156,137],[10,10,49889]),([67,150,171],[27649,11609,4]),([207,174,288],[48623,23021,7615]),([247,163],[12409]),([387,138,366],[10,2,7489]),([164,151,267],[1207,26847,12]),([287,133],[10]),([170,212,269],[47615,22055,24415]),([204,114,285],[48623,23021,7489]),([90,217,349],[47807,22207,6815]),([110,216],[47807]),([224,270],[26847]),([91,284],[621]),([223,350],[6209]),([95,296,317],[47807,47807,4]),([175,354],[22215]),([155,347],[12]),([375,297],[10]),([373,17],[36601])]),
  (39065,[],[([80,30,201],[25287,50847,7321]),([60,381,24],[6521,12,19321]),([360,16],[10]),([87,154,186],[47687,21887,19015]),([255,354,306],[22223,34849,12615]),([375,297],[10]),([23,342,77,321],[22201,47801,22201,121,2,6521]),([107,346,143],[22209,10,12609]),([144,6,110,205],[9881,48495,22855,27641,2041,7489]),([275,194,308],[9295,34855,15825]),([312,14,278,393],[10201,35801,10201,19025,2,25425]),([367,156,137],[10,10,49889]),([7,161,182,28],[12,48121,4,4,3321,10]),([27,159,68],[10,50561,30521]),([247,178,199],[12441,12441,4]),([327,183,388],[12609,38201,36161]),([307,176],[12]),([240,385,38,119],[34849,9241,9247,39321,3489,4121]),([140,47],[12]),([160,118],[9089]),([164,152,67],[1247,10,13249]),([244,236,212],[1407,447,14223]),([243,351,270],[6209,5249,9425]),([92,213,330],[50847,22207,47023]),([12,36,280],[21423,12,39825]),([91,237,216],[47807,47807,2]),([95,317,350],[47807,25247,40625]),([175,287],[10]),([155,328],[12])]),
  (37657,[],[([360,381,16],[4,10,21401]),([80,27,141],[25167,50727,7321]),([60,24],[12]),([375,354,297],[2,10,3825]),([92,153,254,267],[50727,47687,25167,22897,3825,40497]),([192,245,131],[34727,9129,24499]),([12,33,261,280],[4,12,12,7321,15825,33425]),([23,77,321,342],[47801,22201,22201,6521,6521,4]),([32,11,220,259],[2,10,10,3699,15699,33299]),([212,351,244],[22219,34727,43007]),([132,256,268],[47809,25169,39019]),([112,248,269],[7567,29927,4]),([372,279,298,393],[12,12,4,33425,7825,24625]),([312,14,276],[10201,12,19801]),([332,235,311],[10,2,7699]),([72,257],[19807]),([172,243,264],[40369,24367,4]),([152,226],[10]),([52,240],[10]),([195,333,134,305],[22217,9129,34727,17409,14089,15825]),([275,317],[47825]),([255,352],[12]),([215,304],[34727]),([249,150,207],[10097,32499,3699]),([309,218,390],[35801,10201,25299]),([392,238,371],[10,2,7699]),([263,65,119,122],[34887,12481,9289,40161,24121,4921]),([3,28,100],[5169,12,18767])]),
  (70425,[],[([80,27,141],[25167,50727,7321]),([192,245,131],[34727,9129,24499]),([60,301,24],[23047,12,7047]),([212,291,244],[22099,34727,42887]),([92,288,153],[25167,50727,10]),([180,381,5],[34721,34727,20961]),([23,261,282],[22081,22081,4]),([249,11,310],[10081,23065,2241]),([12,33,267],[4,48361,7561]),([32,259,73],[10,50561,30521]),([132,257,173],[47849,50729,13457]),([112,243,193],[10,4327,30769]),([332,277,393,283],[12,10241,35849,12,39049,48161]),([352,255,236,331],[10,10,2,50099,24499,7699]),([172,93],[49967]),([72,287,264],[48327,12,44327]),([152,226],[10]),([52,248,269],[7561,29921,4]),([372,13,298],[38241,12,11841]),([312,234,333],[10,4,2265]),([240,219,384],[32497,6887,34727]),([260,119,390],[9287,34899,7689]),([263,65,115,122],[34887,25465,9289,27849,24121,18247]),([392,238,371],[10,2,7699]),([196,325,304],[34727,34727,2]),([183,177,149],[31849,30729,14257]),([88,123,150,207],[18769,47567,21927,41969,16369,3699]),([89,347,368],[22247,22247,4])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_7_c7 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(36041,[],[([143,98,384],[12241,37841,25047]),([223,81],[9207]),([360,381,16],[4,10,21401]),([140,2,38],[34641,9041,18521]),([60,24,281,302],[12,23007,23007,607,607,4]),([80,79],[2]),([120,99,27],[32287,12,29847]),([123,284,87],[23013,12,7013]),([203,67,91],[6853,12,21213]),([220,388,178],[34815,9215,18815]),([323,74,55],[10,10,49721]),([243,94,70],[25421,10,11023]),([163,66,90],[10,25253,5255]),([183,96,324],[30215,4615,7447]),([263,71],[10]),([303,72,262],[7021,32623,24121]),([283,53],[10]),([23,77,321,342],[47801,22201,22201,6521,6521,4]),([3,100],[12]),([343,117,364],[12,4,24247]),([363,57,76],[10,10,32921]),([383,58,362],[10,2,7321]),([26,132,265],[47601,22041,24247]),([86,137,345],[47807,22207,6647]),([375,354,339],[2,12,11001]),([207,174,269,288],[48623,26853,23021,7615,7615,29215]),([235,296,317],[47821,47821,4]),([155,349,216],[25213,50853,15615]),([170,212],[47653]),([227,270],[26853])])]
def ck_19_1_7_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_19_1_7_c0 ++ ck_19_1_7_c1 ++ ck_19_1_7_c2 ++ ck_19_1_7_c3 ++ ck_19_1_7_c4 ++ ck_19_1_7_c5 ++ ck_19_1_7_c6 ++ ck_19_1_7_c7
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_19_1_7_ok : ckAllOrbitsOk 19 1 7 163 ck_19_1_7_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_8_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(13107,[],[([44,303,94],[22123,47721,15363]),([81,382,48],[9761,48371,27561]),([24,59,161],[17801,30771,49161]),([128,307,174],[22131,47729,15531]),([165,386,132],[9921,48539,27721]),([185,173,308],[1289,26929,12]),([101,89,284],[1121,26881,46897]),([25,93,52],[47681,26129,32161]),([100,58,241],[8963,50929,49281]),([29,381,5],[13121,13929,20961]),([28,204,120],[25001,18769,12363]),([181,139],[9131]),([108,175],[47729]),([109,245],[537]),([184,288],[6091]),([180,138],[9131]),([265,254],[489]),([264,312],[6131]),([112,255,311],[47729,22129,6899]),([113,385],[13281]),([212,390],[43721]),([269,218],[12481]),([249,200],[35723]),([32,9],[44537]),([261,219],[9299]),([192,389],[43721]),([33,95],[50561]),([13,300],[12]),([280,304],[5003]),([333,75],[39683]),([360,16],[10]),([338,317,36],[2,30441,9321]),([375,339,37],[12,39721,30441]),([296,155,321],[9331,34881,24321]),([329,236,350,217],[12,4,12,24499,50099,3699]),([353,216,298],[39697,12,4539]),([354,322,56],[14123,39721,3363]),([364,57,96,342],[18601,10,44203,32961,7363,24161])]),
  (37683,[],[([32,257,351],[47801,22201,6899]),([112,254],[47689]),([195,317,333,354],[47817,22217,22217,7025,7025,4]),([275,311],[10]),([255,276],[4]),([249,390,218],[10081,35681,18899]),([309,235,256],[12,497,4]),([12,261],[12]),([212,241],[34721]),([92,240,268],[40203,48371,5163]),([132,248,269],[7569,29929,4]),([52,244,265],[7401,29761,4]),([72,264],[12]),([152,245],[10]),([215,301],[34721]),([312,393,278],[10201,35801,19025]),([332,279],[12603]),([372,237],[10]),([352,297,373],[12,4,24625]),([375,339],[12]),([392,238,371],[10,2,7699]),([115,347,176],[25129,50769,15531])]),
  (70451,[],[([192,291],[22097]),([112,173,287],[50769,25129,24331]),([32,93,283],[50601,24961,24163]),([44,97,363,382],[47841,22243,43401,24163,24163,28963]),([81,302,48],[23049,48371,40659]),([24,59,161],[17801,30771,49161]),([101,89,284],[1121,26881,46897]),([128,177,367,386],[47849,22251,43561,24331,24331,29131]),([165,135,306],[48659,23057,7531]),([185,139,368],[12323,27049,7571]),([36,317],[47841]),([108,120,305],[17963,31059,49443]),([109,5],[13123]),([181,204],[25801]),([184,288],[6091]),([28,55],[5459]),([29,301],[657]),([25,364,381],[22241,12961,29001]),([180,385],[34729]),([116,371],[25289]),([196,375],[22257]),([212,241],[34721]),([249,219,390],[35683,10081,7699]),([340,299,389],[9465,35057,34897])]),
  (25395,[],[([354,333,76],[2,39723,3763]),([360,381,78],[4,30563,15361]),([44,223,90,242],[21963,47561,30931,15363,28963,24163]),([81,382,48],[9761,48371,27561]),([24,53,95],[5371,47721,50563]),([101,89,224],[1121,26761,12]),([25,59,161],[38561,369,49161]),([100,94,52],[31723,25329,32163]),([128,227,170,246],[21971,47569,30939,15531,29131,24331]),([165,386,132],[9921,48577,27721]),([185,174,328],[1329,26969,12]),([29,261,5],[577,13929,6929]),([28,120,204],[18769,25001,5963]),([181,58,139],[12321,9131,4201]),([180,228,241],[5963,50937,29161]),([109,133,175],[26177,47769,50731]),([184,245],[50937]),([108,176,327],[47769,22169,6731]),([284,275,254],[30931,30931,2]),([285,138],[12521]),([114,276,255],[50929,50929,2]),([113,308,332],[25169,22169,5339]),([193,10,312],[43761,22137,37361]),([33,220,9],[18979,44577,10]),([281,200],[9337]),([194,219],[38921]),([288,265],[44369]),([34,96,323],[50561,24961,6563]),([213,239],[18161])]),
  (74547,[],[([33,254,275],[47721,47721,4]),([196,375,257],[22257,50937,36667]),([113,52,242],[8961,34563,7363]),([296,235,354,330],[9339,22267,34937,22259,15867,14139]),([276,297],[4]),([333,299,394],[35843,10241,7867]),([353,256],[10]),([116,177,367],[50769,25129,24331]),([36,97,363],[50601,24961,24163]),([44,90,223],[47561,21963,24163]),([81,382,48],[9761,48371,27561]),([24,59,161],[17801,30771,49161]),([101,89,224],[1121,26761,12]),([25,364,381],[22241,12961,29001]),([100,204],[5923]),([128,170,227,246],[47569,21971,30939,24331,24331,29131]),([28,120,241],[18769,30939,50931]),([165,386,132],[9921,48539,27721]),([193,245],[34729])]),
  (49971,[],[([258,237],[2]),([371,259],[12]),([375,354,77],[2,39763,3803]),([249,228,71],[2,39523,3563]),([254,275,72],[4,43809,2969]),([360,381,16],[4,10,21401]),([372,58,97],[3763,36569,32961]),([44,223,90],[21963,47561,15363]),([81,382,48],[9761,48371,27561]),([24,54,96],[5411,47761,50563]),([257,52,91],[34203,3009,32961]),([101,89,224],[1121,26761,12]),([25,59,161],[38561,369,49161]),([100,95,53],[31763,25369,32163]),([128,227,170],[21971,47569,15531]),([165,386,133],[9921,48617,27761]),([185,138,176],[12321,1409,33131]),([305,175,281,333],[369,13761,26169,6721,45417,26961]),([180,204,139],[5003,9129,12361]),([181,5],[34729]),([304,120,385],[12563,38161,10]),([28,171,261],[47561,30979,24321]),([29,328],[22161]),([109,134,265],[26217,577,10]),([184,285],[51017]),([108,177,347],[47809,22209,6731]),([114,332,262],[22209,34563,43001])]),
  (39219,[],[([28,177,347],[47801,22201,6731]),([108,174],[47689]),([248,389,198],[38041,12441,18857]),([191,237,329,350],[47817,22217,22217,6857,6857,4]),([255,354,307],[22223,34851,12617]),([328,155],[10]),([115,236,317],[50889,47809,23025]),([195,288],[10]),([165,386,138],[9921,35521,18731]),([175,196],[4]),([308,199],[35803]),([228,180],[35683]),([275,301],[34841]),([312,393,278],[10201,35801,19025]),([368,157,176],[10,10,33131]),([128,161],[34561]),([375,297],[10]),([111,120,385],[18083,43681,10]),([245,139,221],[12443,13761,50851]),([112,5],[13243]),([244,51],[18601]),([32,59],[38841]),([24,97,343],[47801,22201,6563])]),
  (71987,[],[([28,173,287],[47641,22081,24331]),([108,367],[22249]),([248,199,389],[12443,38041,7657]),([328,197,216,349],[12,12,4,33257,7657,24457]),([348,156,175,327],[10,10,2,33131,7531,24331]),([165,139,386],[35523,9921,7531]),([128,161],[34561]),([191,233,290,309],[47657,22097,31065,24457,24457,29257]),([228,180],[35683]),([8,184,171],[48203,27683,23691]),([308,154],[10]),([388,158,177],[10,10,33131]),([48,185,164],[29761,7401,2]),([268,160,181],[20443,42841,4]),([68,172],[47643]),([88,192],[11651]),([288,195,214],[12,12,33257]),([368,176],[10]),([131,370,221],[22251,34561,43041]),([225,135,306],[48665,23063,7531])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_8_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(51507,[],[([28,347,176],[22201,47761,15531]),([108,170],[47529]),([308,389,198],[38161,12561,18857]),([228,249,192],[4,12,3657]),([31,350,236],[22201,47761,15657]),([111,237],[47809]),([191,227],[10]),([171,268],[12]),([248,151],[10]),([131,221],[34561]),([165,386,138],[9921,35521,18731]),([225,139],[35643]),([194,353,296],[22217,47777,15783]),([254,297,392],[47823,43801,24583]),([311,258],[12561]),([114,120,385],[18203,43801,10]),([305,54],[39361]),([304,5,281],[38163,44201,569]),([115,177],[50729]),([128,161],[34561]),([368,199,218],[12,12,33257]),([288,180],[35803])]),
  (78131,[],[([108,175,207],[47729,21929,19057]),([276,327,375],[34891,22265,6257]),([28,89,203],[50601,24961,24163]),([44,97,363,382],[47841,22243,43401,24163,24163,28963]),([81,51,222],[48529,22889,7363]),([24,59,221],[17801,30891,49281]),([101,93,364],[1281,27041,47065]),([25,52,284],[26129,22081,25003]),([100,204],[5923]),([128,367,161],[22251,34561,43041]),([165,131,226],[48537,22897,7531]),([36,372,237],[25321,50881,10]),([116,257],[50929]),([196,308],[10]),([176,197,351],[4,48537,7737]),([265,241,139],[13761,12483,32491]),([113,120,385],[38883,13281,10]),([264,5],[38083]),([112,234,291],[47729,22089,3867]),([333,299,394],[35843,10241,7867])]),
  (26163,[],[([354,333,76],[2,39723,3763]),([360,381,78],[4,30563,15361]),([44,143,86,162],[21803,47401,30771,15363,28963,24163]),([81,382,48],[9761,48409,27561]),([24,53,95],[5371,47721,50563]),([101,90,304],[1161,26921,46939]),([25,59,161],[38561,369,49161]),([100,58,181],[8963,50809,49161]),([233,332,261],[22181,34761,42961]),([270,171,152,228],[10139,39571,35779,41341,3741,3741]),([290,153,265],[39571,13969,10]),([149,170,308,67],[4,22171,43609,46939,2769,46169]),([213,224,10],[18171,43763,36203]),([289,133,275],[18809,30941,47769]),([214,220,390],[38923,13321,10]),([30,140,5],[39571,13969,10]),([201,194,329],[1321,26961,12]),([284,174,6],[30771,38121,2921]),([29,175,196],[47761,47761,4]),([49,195,110],[47761,4161,34169]),([204,120,385],[12363,37961,10]),([109,144,139],[18811,18001,10601]),([113,276,309],[47769,25209,40541]),([114,328],[25169]),([33,94],[50601]),([281,239],[9341]),([34,96,323],[50561,24961,6563])]),
  (75315,[],[([33,174,275,288],[50761,47721,25201,22939,3867,40539]),([113,372],[22249]),([213,152,266],[9171,34769,15741]),([216,326,354,155],[34769,22259,9171,21331,24667,17451]),([296,332,375],[10,22267,6267]),([276,297],[4]),([333,299,394],[35843,10241,7867]),([353,256],[10]),([13,277,281],[19843,12,8641]),([233,261],[34761]),([93,260,289],[40203,48411,5203]),([133,269,290],[7609,29969,4]),([153,265],[10]),([193,264,285],[40411,24409,4]),([53,284],[25001]),([173,247],[10]),([373,280],[12643]),([393,258],[10]),([236,321],[34761]),([270,171,228],[10139,32541,3741]),([330,239,391],[35843,10241,7741])]),
  (50739,[],[([360,381,16],[4,10,21401]),([375,354,77],[2,39763,3803]),([367,58,97],[3563,36369,32961]),([372,138,197],[3771,36579,33169]),([152,233,191],[4411,33171,43819]),([267,186,170],[14979,24579,1171]),([257,374,296,338],[25421,33381,4621,10,12,40561]),([149,228,67],[22011,43609,46009]),([270,249,91,72],[2,10169,39563,36411,3603,49763]),([44,143,86,162],[21803,47401,30771,15363,28963,24163]),([81,382,48],[9761,48409,27561]),([363,59,17,78],[3363,36201,3363,30203,32963,22561]),([364,385,178],[4,30771,15569]),([24,54,96],[5411,47761,50563]),([101,53,244,262],[25409,26801,50969,7403,7363,29003]),([254,275,133,172],[4,9211,43819,34169,2979,33171]),([392,339,238],[47021,10,9419]),([371,353,157],[41381,39611,3771]),([165,144,6,129],[2,9961,12,36203,23611,27603]),([347,128,140,161],[17411,20603,43001,17963,34561,4]),([25,90,49],[47561,26009,32161])]),
  (78387,[],[([269,219,170],[12483,34899,30761]),([276,326,155],[34889,9291,24667]),([249,213,390],[12,10081,13281]),([212,246,350,151],[34769,22259,9171,27051,24499,17451]),([296,375,321],[22267,34881,43041]),([333,195,299,174],[10259,35843,10259,40361,2,30761]),([29,173,368],[47681,22241,47065]),([329,217,236],[12,12,33299]),([349,176],[10]),([116,177,371],[50769,25289,48499]),([196,257],[22939]),([216,309,328],[10,10,33467]),([36,97,363],[50601,24961,24163]),([109,162,48],[34563,8961,3363]),([44,143,86],[21803,47401,15363]),([81,382,52],[9761,48531,27721]),([24,59,161],[17801,30771,49161]),([101,93,364],[1281,27041,47065])]),
  (52275,[],[([165,144,67],[2,39363,3403]),([170,191,68],[4,43649,2809]),([177,48,87],[34203,3009,32961]),([178,248,287],[16441,49361,33381]),([360,381,16],[4,10,21401]),([367,258,297],[46851,15771,33381]),([375,354,77],[2,39763,3803]),([368,58,97],[3603,36409,32961]),([44,143,86],[21803,47401,15363]),([81,382,49],[9761,48449,27601]),([24,54,96],[5411,47761,50563]),([101,91,324],[1201,26961,46981]),([25,59,181],[38561,409,49201]),([100,95,281],[31763,51009,6561]),([254,353,285],[22223,34809,43009]),([291,192,240],[10181,35803,40403]),([311,296,134],[581,39609,34209]),([234,244,11],[18211,43803,36203]),([235,249,391],[38981,13361,36401]),([310,154],[18851]),([161,140,129],[2,46601,23603]),([162,328,7,186],[16609,36161,21003,46161,43009,2001]),([173,267,128,149],[18983,34051,10981,17251,40581,4]),([174,195,206],[4,36621,8571]),([176,6,185],[3001,8609,2001])]),
  (39315,[],[([24,97,343],[47801,22201,6563]),([164,385,118],[37881,12281,18689]),([244,119],[12443]),([107,157,325,346],[47809,22209,22209,6689,6689,4]),([144,100],[35523]),([255,354,303],[22223,34843,12609]),([324,75,94],[10,10,32963]),([304,116,135],[12,12,33089]),([81,382,58],[9761,35361,18563]),([312,393,278],[10201,35801,19025]),([364,77,96],[10,10,32963]),([44,80],[10]),([264,88,101],[34855,42841,8281]),([47,108,152],[4161,47641,47649]),([141,51],[48497]),([224,87],[40497]),([4,91,112],[27683,11643,4]),([184,111],[25295]),([284,92],[10]),([384,78,363],[10,2,7363])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_8_c2 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(51603,[],[([24,343,96],[22201,47761,15363]),([31,236,245],[47761,25081,8609]),([171,350,223],[22215,34683,12609]),([81,382,58],[9761,35361,18563]),([91,112,264],[4,12,15783]),([111,90,204],[2,10,3657]),([164,385,118],[37881,12281,18689]),([304,119],[12563]),([224,131],[12]),([244,71],[10]),([364,77],[10]),([107,346,156],[22209,47769,15489]),([144,100],[35523]),([228,389,198],[10041,35641,18857]),([311,392,258],[38161,12561,18983]),([254,353,296],[22223,47783,15783]),([371,259,278],[12,12,33383]),([291,240],[35803]),([44,80],[10]),([324,88,101],[34975,42961,8281])]),
  (78227,[],[([24,203,89],[21921,47481,15363]),([264,119,385],[12483,38081,7489]),([164,111,225],[25335,50895,7489]),([144,100],[35523]),([344,76,95,323],[10,10,2,32963,7363,24163]),([276,329,215],[34895,9297,24667]),([324,117,136,345],[12,12,4,33089,7489,24289]),([107,149,206],[47489,21929,24289]),([244,87,108],[40537,24535,4]),([224,88,112],[6895,12,26135]),([284,80,101],[20483,42881,4]),([184,92,113],[7735,30095,4]),([204,130],[12]),([304,93],[10]),([4,97,363],[19843,45441,24163]),([384,78],[10]),([364,96],[10]),([81,51,222],[48529,22889,7363]),([47,157,366,382],[47841,22243,43521,24289,24283,29083])]),
  (101523,[],[([24,97,263],[47801,22041,39863]),([324,119,86,385],[12603,35009,38201,30561,7489,14561]),([224,114,285],[25461,51021,7489]),([144,108,165],[12,4,7489]),([164,67,143],[10,2,7363]),([204,100],[35643]),([27,157,266],[47801,22041,39863]),([107,152],[47609]),([87,184],[12]),([327,179,388],[12603,38201,7615]),([227,174,288],[25461,51021,7615]),([207,160],[35643]),([47,140,366],[10,22243,6243]),([347,151,161],[35021,43001,8401]),([367,156],[10]),([307,150,171],[40663,24661,4]),([7,155,176],[27843,11803,4]),([247,175],[25461]),([267,193],[12])]),
  (75363,[],[([33,94,275,284],[50601,47721,25041,22931,3867,40531]),([133,262,72],[34601,9003,24541]),([213,372],[22259]),([216,322,354,75],[34761,22259,9163,21323,24667,17443]),([296,332,375],[10,22267,6267]),([276,297],[4]),([333,299,394],[35843,10241,7867]),([353,256],[10]),([136,197,368],[50811,25171,24373]),([13,277,281],[19843,12,8641]),([233,261],[34761]),([113,260,289],[40243,48413,5203]),([93,243],[10]),([153,269,290],[7611,29971,4]),([53,265,286],[7441,29801,4]),([173,266],[10]),([73,285],[25043]),([373,280],[12643]),([393,258],[10]),([236,321],[34761]),([270,91,224],[10131,35733,3741])]),
  (50787,[],[([360,381,16],[4,10,21401]),([375,354,77],[2,39763,3803]),([363,58,117],[3403,15403,33001]),([372,158,197],[3773,36579,33171]),([98,361,17,59],[6601,14601,49803,10,12,39803]),([364,382,178],[29003,30771,15563]),([365,386,78],[4,3443,39403]),([97,340,368],[40203,48371,5163]),([343,44,2],[17403,46201,43441]),([81,60,282,45],[2,22971,12,49403,23443,40613]),([243,79,11],[20401,36201,30003]),([257,374,296,338],[25421,33381,4621,10,12,40561]),([258,297,339,362],[33381,4621,34803,40561,24561,35003]),([371,353,177],[41381,39613,3773]),([370,278,239],[579,12,50181]),([392,291,275],[2161,11761,1381]),([396,366,238],[14211,39819,46771]),([359,373,387],[5361,35013,29373]),([367,196,277,348],[15573,15773,41173,22979,24373,40579]),([369,116],[36411]),([395,320],[12]),([149,248,191,267],[22013,47611,30981,15573,29173,24373]),([186,87,68,144],[9971,39403,35611,41173,3573,3573])]),
  (78435,[],[([29,204,90],[25041,50601,7699]),([269,219,390],[12483,38081,7699]),([249,200],[35723]),([349,176,195,328],[10,10,2,33173,7573,24373]),([129,182,68],[34601,9003,24373]),([276,322,75],[34881,9283,24667]),([329,217,236,350],[12,12,4,33299,7699,24499]),([212,242,71],[34761,9163,24499]),([296,375,321],[22267,34881,43041]),([136,257,368],[50931,25171,24493]),([196,369],[12]),([216,309],[10]),([149,181],[34601]),([186,87,144],[9971,32373,3573]),([333,94,284],[10251,35853,3867]),([9,205,192],[48243,27723,23733]),([289,185,201],[20493,42881,29041]),([49,206,193],[29801,47681,1291])]),
  (101475,[],[([68,149,107],[4243,33003,43651]),([173,254,212],[4453,33213,43861]),([183,102,86],[14811,24411,1003]),([278,359,317],[4663,33423,31041]),([288,207,191],[15021,24621,1213]),([363,44,2],[17443,46241,43441]),([98,17,59],[14601,49803,39841]),([393,312,296],[2201,11801,1423]),([65,144,101],[21843,10,42601]),([81,60,302,45],[2,23011,12,49443,23443,40653]),([263,79,12],[20441,36201,30043]),([275,354,93],[22263,43851,46251]),([283,87,69],[24613,40621,41213]),([360,381,159,11],[4,9453,35061,46601,21201,30011]),([186,165,7,150],[2,10001,12,36243,23653,27643]),([368,164,49],[20651,17443,3403]),([182,121,70],[32411,12,25251]),([198,382,117],[24403,14811,15403]),([170,249,88],[22053,43651,46051]),([388,192,174],[11641,27801,41423]),([268,160,181],[20443,42841,4]),([291,270,112,73],[2,10211,39603,36453,3643,49803]),([364,25,91],[17441,35061,47601])]),
  (78627,[],[([185,139,86],[12323,34731,30601]),([276,322,75],[34881,9283,24667]),([165,386,129],[9921,12,19521]),([265,90,204],[34899,9297,3699]),([128,162,346,67],[34601,22251,9003,27043,24331,17443]),([196,257,371],[50937,25297,24499]),([212,71,242],[9163,34761,15699]),([249,219,390],[35721,10081,7699]),([192,200,389],[18123,43721,10]),([269,72,241],[39523,13921,10]),([193,9],[13283]),([268,52],[18761]),([296,375,321],[22267,34881,43041]),([333,115,299,94],[10251,35843,10251,40201,2,30601]),([25,89,284],[47521,22081,46897]),([325,137,156],[12,12,33131]),([345,93],[35065]),([28,59,60],[17961,18763,4]),([33,381,2],[13281,13281,4])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_19_1_8_c3 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(39321,[],[([80,38,381],[8921,34521,24921]),([255,317,354],[47823,22223,7025]),([23,77,321,342],[47801,22201,22201,6521,6521,4]),([60,24],[12]),([275,304],[34847]),([312,14,278,393],[10201,35801,10201,19025,2,25425]),([360,16],[10]),([375,297],[10]),([160,385,118],[34689,9089,18689]),([144,111],[48497]),([107,346,156],[22209,47807,15489]),([164,152,347],[1247,27007,47023]),([87,119,157],[17921,47807,33089]),([88,224],[495]),([163,267],[6049]),([243,236],[31809]),([95,237,350],[50847,25247,6857]),([175,351],[25295]),([191,389],[43681]),([248,198],[12441]),([228,183],[35689]),([244,68],[34855]),([91,384],[43681]),([171,199],[18081]),([172,388],[13241])]),
  (78233,[],[([80,31,221],[25327,50887,7321]),([276,329,215],[34895,9297,24667]),([60,381,24],[6521,12,19321]),([160,119,385],[9087,34689,7489]),([23,69,202],[47481,21921,24121]),([296,375,324],[22267,34887,43047]),([333,15,394],[10241,10241,2]),([144,111,206,225],[48535,26727,22895,7489,7489,29089]),([107,157,366],[47847,22249,24289]),([87,224,112],[30897,5337,12]),([164,149,287],[287,26887,45335]),([88,153,244],[47687,535,6687]),([163,367,384],[6249,37881,29127]),([96,372,237],[25327,50887,10]),([176,257],[50935]),([263,233],[30889]),([343,339,56],[10561,10,30521]),([140,32,3],[48537,40329,10929]),([260,388,9],[34895,34895,4])])]
def ck_19_1_8_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_19_1_8_c0 ++ ck_19_1_8_c1 ++ ck_19_1_8_c2 ++ ck_19_1_8_c3
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_19_1_8_ok : ckAllOrbitsOk 19 1 8 150 ck_19_1_8_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
lemma ck_19_1_9_ok : ckAllOrbitsOk 19 1 9 147 [] = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
lemma ck_19_1_10_ok : ckAllOrbitsOk 19 1 10 129 [] = true := by decide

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


lemma eC14_20_le (m d W : ℕ) : eC14_20 m d W ≤ eCSharp m d := by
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


lemma valid19_rest (hCC : CrossAndChordEngines) (hCK : TwoChordCliqueCoverEngine) :
    (∀ d : ℕ, 1 ≤ d → d ≤ 2 * 19 - 2 →
      let L := 19 + d
      ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
        (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        (∀ k : ℕ, 19 ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
        let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
        ¬ (d = 1 ∧ S.card = 6) →
        (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ eC14_20 19 d S.card) ∧
    (∀ d W, 1 ≤ d → d ≤ 2 * 19 - 2 → W ≤ dCSharp 19 d → eC14_20 19 d W ≤ eCSharp 19 d) := by
  refine ⟨?_, fun d W _ _ _ => eC14_20_le 19 d W⟩
  intro d hd1 hdhi; dsimp only; intro G hbip hxy hyx hmid hne16
  have hcb := validEC_chordBound hCC 19 (by omega) d hd1 hdhi G hbip hxy hyx hmid
  set S : Finset (Fin (19 + d)) := Finset.univ.filter fun j : Fin (19 + d) => G.Adj (Sum.inl ⟨19 + d, by omega⟩) (Sum.inr j)
  by_cases hd : d = 1
  · subst hd
    have hw6 : S.card ≠ 6 := fun h => hne16 ⟨rfl, h⟩
    by_cases hw7 : S.card = 7
    · rw [hw7]; have heq : eC14_20 19 1 7 = 163 := by decide
      rw [heq]; exact hCK hCC 19 1 7 163 (by omega) (by omega) (by omega) (by omega) ck_19_1_7_certs ck_19_1_7_ok G hbip hxy hyx hmid hw7
    · by_cases hw8 : S.card = 8
      · rw [hw8]; have heq : eC14_20 19 1 8 = 150 := by decide
        rw [heq]; exact hCK hCC 19 1 8 150 (by omega) (by omega) (by omega) (by omega) ck_19_1_8_certs ck_19_1_8_ok G hbip hxy hyx hmid hw8
      · by_cases hw9 : S.card = 9
        · rw [hw9]; have heq : eC14_20 19 1 9 = 147 := by decide
          rw [heq]; exact hCK hCC 19 1 9 147 (by omega) (by omega) (by omega) (by omega) [] ck_19_1_9_ok G hbip hxy hyx hmid hw9
        · by_cases hw10 : S.card = 10
          · rw [hw10]; have heq : eC14_20 19 1 10 = 129 := by decide
            rw [heq]; exact hCK hCC 19 1 10 129 (by omega) (by omega) (by omega) (by omega) [] ck_19_1_10_ok G hbip hxy hyx hmid hw10
          · have hne : eC14_20 19 1 S.card = chordBound 19 1 S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
            rw [hne]; exact hcb
  · have hne : eC14_20 19 d S.card = chordBound 19 d S.card := by unfold eC14_20; repeat (rw [if_neg (by omega)])
    rw [hne]; exact hcb

end H4ValidEC_19_Rest

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 :=
  H4ValidEC_19_Rest.valid19_rest
