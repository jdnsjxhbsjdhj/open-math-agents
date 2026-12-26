import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1

namespace H4R1H1

open SimpleGraph Finset
open scoped Classical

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

noncomputable def bipEdgesIn {a b : ℕ} (G : SimpleGraph (Fin a ⊕ Fin b))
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

def eC21_35 (m d W0 : ℕ) : ℕ :=
  if m = 21 ∧ d = 1 ∧ W0 = 10 then 180
  else if m = 23 ∧ d = 1 ∧ W0 = 8 then 252
  else if m = 23 ∧ d = 1 ∧ W0 = 9 then 248
  else if m = 23 ∧ d = 1 ∧ W0 = 10 then 236
  else if m = 23 ∧ d = 1 ∧ W0 = 11 then 193
  else if m = 23 ∧ d = 1 ∧ W0 = 12 then 168
  else chordBound m d W0

def e12_21_35 (m d1 d2 : ℕ) : ℕ :=
  if m = 22 ∧ d1 = 1 ∧ d2 = 2 then 236
  else if m = 23 ∧ d1 = 1 ∧ d2 = 2 then 260
  else if m = 24 ∧ d1 = 1 ∧ d2 = 2 then 288
  else if m = 27 ∧ d1 = 1 ∧ d2 = 2 then 348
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

def ValidE12Bound (e12B : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ (d1 d2 : ℕ) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2) (_hd_hi : d1 + d2 ≤ 2 * m - 2),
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
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ e12B m d1 d2

def R1Data (eCB : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ 7 ∧ ∃ W0 : ℕ, W0 ≤ dCSharp m d ∧
  ∃ (R : SimpleGraph (Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d)))
    (w : Fin (3 * m - 1 - d) ⊕ Fin (3 * m - 2 - d) → ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w v ≤ W0) ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d W0 +
      (Finset.univ.filter fun p : Fin (3 * m - 1 - d) × Fin (3 * m - 2 - d) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, w v) ∧
    (∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 2 else 2 * m - 3)) →
      w y ≤ tradeT m d k (w x)) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft → ∀ a : ℕ, 3 ≤ a → a ≤ m - 1 →
      (∀ j : ℕ, 1 ≤ j → j ≤ a → ∃ P : R.Walk x y, P.IsPath ∧ P.length = 2 * j) →
      w y ≤ tradeT m d (zhWin m d a) (w x)) ∧
    (∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
      (d = 1 → 5 * (w x + w y) ≤ 4 * (m + d)) ∧ (d = 2 → 3 * (w x + w y) ≤ 2 * (m + d)))

def R2Data (eCB e12B : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ d1 d2 : ℕ, 1 ≤ d1 ∧ d1 ≤ 7 ∧ d1 ≤ d2 ∧ d1 + d2 ≤ 2 * m - 2 ∧
  ∃ W1 W2 : ℕ, W1 ≤ dCSharp m d1 ∧ W2 ≤ dCSharp m d2 ∧ (d1 = d2 → W1 ≤ W2) ∧
  ∃ (R : SimpleGraph (Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2)))
    (w1 w2 : Fin (2 * m - 1 - d1 - d2) ⊕ Fin (2 * m - 2 - d1 - d2) → ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2) ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d1 W1 + eCB m d2 W2 +
      e12EdgeBound e12B m d1 d2 W1 W2 +
      (Finset.univ.filter fun p : Fin (2 * m - 1 - d1 - d2) × Fin (2 * m - 2 - d1 - d2) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v)) ∧
    (∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 2 else 2 * m - 3)) →
      w1 y ≤ tradeT m d1 k (w1 x) ∧ w2 y ≤ tradeT m d2 k (w2 x)) ∧
    (∀ x y z, x ≠ y → R.Adj x z → R.Adj y z →
      (d1 = 1 → 5 * (w1 x + w1 y) ≤ 4 * (m + d1)) ∧ (d1 = 2 → 3 * (w1 x + w1 y) ≤ 2 * (m + d1)) ∧
      (d2 = 1 → 5 * (w2 x + w2 y) ≤ 4 * (m + d2)) ∧ (d2 = 2 → 3 * (w2 x + w2 y) ≤ 2 * (m + d2))) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w2 x → 1 ≤ w2 y →
      kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3)

def R3Data (eCB e12B : ℕ → ℕ → ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ d1 d2 d3 : ℕ, 1 ≤ d1 ∧ d1 ≤ 7 ∧ d1 ≤ d2 ∧ d2 ≤ d3 ∧ d1 + d2 + d3 ≤ m - 2 ∧
  ∃ W1 W2 W3 : ℕ, W1 ≤ dCSharp m d1 ∧ W2 ≤ dCSharp m d2 ∧ W3 ≤ dCSharp m d3 ∧
    (d1 = d2 → W1 ≤ W2) ∧ (d2 = d3 → W2 ≤ W3) ∧
  ∃ (R : SimpleGraph (Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3)))
    (w1 w2 w3 : Fin (m - 1 - d1 - d2 - d3) ⊕ Fin (m - 2 - d1 - d2 - d3) → ℕ),
    (∀ u v, R.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) ∧
    (∀ k : ℕ, m ≤ k → ¬ (cycleGraph (2 * k) ⊑ R)) ∧
    (∀ v, w1 v ≤ W1 ∧ w2 v ≤ W2 ∧ w3 v ≤ W3) ∧
    (4 * m - 1) * (4 * m - 2) ≤ 3 * (eCB m d1 W1 + eCB m d2 W2 + eCB m d3 W3 +
      e12EdgeBound e12B m d1 d2 W1 W2 + e12EdgeBound e12B m d1 d3 W1 W3 + e12EdgeBound e12B m d2 d3 W2 W3 +
      (Finset.univ.filter fun p : Fin (m - 1 - d1 - d2 - d3) × Fin (m - 2 - d1 - d2 - d3) =>
        R.Adj (Sum.inl p.1) (Sum.inr p.2)).card + ∑ v, (w1 v + w2 v + w3 v)) ∧
    (∀ x y, x ≠ y → ∀ k ℓ : ℕ, 3 ≤ k →
      (∀ j : ℕ, j < k → ∃ P : R.Walk x y, P.IsPath ∧ P.length = ℓ + 2 * j ∧ 2 ≤ P.length ∧
        P.length ≤ (if x.isLeft = y.isLeft then 2 * m - 4 else 2 * m - 3)) →
      w1 y ≤ tradeT m d1 k (w1 x) ∧ w2 y ≤ tradeT m d2 k (w2 x) ∧ w3 y ≤ tradeT m d3 k (w3 x)) ∧
    (∀ x y, x ≠ y → x.isLeft = y.isLeft →
      (1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w2 x → 1 ≤ w2 y →
        kappaWin m d1 (w1 x) (w1 y) + kappaWin m d2 (w2 x) (w2 y) ≤ m - 3) ∧
      (1 ≤ w1 x → 1 ≤ w1 y → 1 ≤ w3 x → 1 ≤ w3 y →
        kappaWin m d1 (w1 x) (w1 y) + kappaWin m d3 (w3 x) (w3 y) ≤ m - 3) ∧
      (1 ≤ w2 x → 1 ≤ w2 y → 1 ≤ w3 x → 1 ≤ w3 y →
        kappaWin m d2 (w2 x) (w2 y) + kappaWin m d3 (w3 x) (w3 y) ≤ m - 3))


/-! ### Part 1: Exact `d = 1` chord-kill & `ValidECBound eC21_35` -/

lemma attS_forb_two_d1 {m : ℕ} (hm : 5 ≤ m)
    (G : SimpleGraph (Fin (m + 1 + 1) ⊕ Fin (m + 1)))
    (hxy : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + 1), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hN2m : ¬ (cycleGraph (2 * m) ⊑ G))
    (j : Fin (m + 1))
    (hj1 : G.Adj (Sum.inl ⟨m + 1, by omega⟩) (Sum.inr j))
    (hj2 : G.Adj (Sum.inl ⟨m + 1, by omega⟩) (Sum.inr ⟨(j.val + 2) % (m + 1), Nat.mod_lt _ (by omega)⟩)) :
    False := by
  apply hN2m
  let L := m + 1
  let emb : Fin (2 * m) → Fin (L + 1) ⊕ Fin L := fun idx =>
    if idx.val = 0 then Sum.inl ⟨L, by omega⟩
    else if idx.val % 2 = 1 then
      Sum.inr ⟨(j.val + 2 + idx.val / 2) % L, Nat.mod_lt _ (by omega)⟩
    else
      Sum.inl ⟨(j.val + 2 + idx.val / 2) % L, by have := Nat.mod_lt (j.val + 2 + idx.val / 2) (by omega : 0 < L); omega⟩
  have hmod_inj : ∀ x y : ℕ, x < L → y < L → (j.val + 2 + x) % L = (j.val + 2 + y) % L → x = y := by
    intro x y hx hy hmod
    have hadd : ((j.val + 2 + x) + (L - (j.val + 2) % L)) % L = ((j.val + 2 + y) + (L - (j.val + 2) % L)) % L := by
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
    have hsimp : ∀ z : ℕ, z < L → ((j.val + 2 + z) + (L - (j.val + 2) % L)) % L = z := by
      intro z hz
      have hdm : j.val + 2 = L * ((j.val + 2) / L) + (j.val + 2) % L := (Nat.div_add_mod _ L).symm
      have hrem : (j.val + 2) % L < L := Nat.mod_lt _ (by omega)
      have heq : (j.val + 2 + z) + (L - (j.val + 2) % L) = z + L * ((j.val + 2) / L + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
    rw [hsimp x hx, hsimp y hy] at hadd; exact hadd
  have hemb_inj : Function.Injective emb := by
    intro a b hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [emb, ha0, hb0, ↓reduceIte] at hab
      by_cases hb1 : b.val % 2 = 1
      · simp [hb1] at hab
      · simp only [hb1, ↓reduceIte] at hab
        have hv := congrArg Fin.val (Sum.inl.inj hab); dsimp at hv
        have hlt := Nat.mod_lt (j.val + 2 + b.val / 2) (by omega : 0 < L); omega
    · simp only [emb, ha0, hb0, ↓reduceIte] at hab
      by_cases ha1 : a.val % 2 = 1
      · simp [ha1] at hab
      · simp only [ha1, ↓reduceIte] at hab
        have hv := congrArg Fin.val (Sum.inl.inj hab); dsimp at hv
        have hlt := Nat.mod_lt (j.val + 2 + a.val / 2) (by omega : 0 < L); omega
    · simp only [emb, ha0, hb0, ↓reduceIte] at hab
      by_cases ha1 : a.val % 2 = 1 <;> by_cases hb1 : b.val % 2 = 1
      · simp only [ha1, hb1, ↓reduceIte] at hab
        have hmod := congrArg Fin.val (Sum.inr.inj hab); dsimp at hmod
        have hdiv := hmod_inj (a.val / 2) (b.val / 2) (by omega) (by omega) hmod
        exact Fin.ext (by omega)
      · simp [ha1, hb1] at hab
      · simp [ha1, hb1] at hab
      · simp only [ha1, hb1, ↓reduceIte] at hab
        have hmod := congrArg Fin.val (Sum.inl.inj hab); dsimp at hmod
        have hdiv := hmod_inj (a.val / 2) (b.val / 2) (by omega) (by omega) hmod
        exact Fin.ext (by omega)
  have hstep : ∀ a : Fin (2 * m),
      G.Adj (emb a) (emb ⟨(a.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) := by
    intro a
    by_cases ha0 : a.val = 0
    · have ha1 : (a.val + 1) % (2 * m) = 1 := by rw [ha0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [emb, ha0, ha1, ↓reduceIte]
      have h1 : ¬ ((1 : ℕ) = 0) := by omega
      have h2 : (1 : ℕ) % 2 = 1 := by omega
      have h3 : (1 : ℕ) % (2 * m) / 2 = 0 := by
        rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * m)]
      simpa [h1, h2, h3, L] using hj2
    · by_cases halast : a.val = 2 * m - 1
      · have han : (a.val + 1) % (2 * m) = 0 := by
          rw [show a.val + 1 = 2 * m by omega]; exact Nat.mod_self _
        simp only [emb, ha0, han, ↓reduceIte]
        have hodd : a.val % 2 = 1 := by omega
        simp only [hodd, ↓reduceIte]
        have hval : (j.val + 2 + a.val / 2) % L = j.val := by
          have hdv : a.val / 2 = m - 1 := by omega
          have hL : L = m + 1 := rfl
          rw [hdv, show j.val + 2 + (m - 1) = j.val + L by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt j.isLt
        have heq : (⟨(j.val + 2 + a.val / 2) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := Fin.ext hval
        rw [heq]
        exact hj1.symm
      · have han : (a.val + 1) % (2 * m) = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        have han0 : ¬ (a.val + 1 = 0) := by omega
        simp only [emb, ha0, han, han0, ↓reduceIte]
        by_cases hodd : a.val % 2 = 1
        · have hev : ¬ ((a.val + 1) % 2 = 1) := by omega
          simp only [hodd, hev, ↓reduceIte]
          have hdv : (a.val + 1) / 2 = a.val / 2 + 1 := by omega
          have hmod : (j.val + 2 + (a.val + 1) / 2) % L = ((j.val + 2 + a.val / 2) % L + 1) % L := by
            rw [hdv, show j.val + 2 + (a.val / 2 + 1) = (j.val + 2 + a.val / 2) + 1 by omega]
            simp [Nat.add_mod]
          have hinst := hyx ⟨(j.val + 2 + a.val / 2) % L, Nat.mod_lt _ (by omega)⟩
          convert hinst using 2; exact Fin.ext hmod
        · have hev : (a.val + 1) % 2 = 1 := by omega
          simp only [hodd, hev, ↓reduceIte]
          have hdv : (a.val + 1) / 2 = a.val / 2 := by omega
          rw [hdv]
          exact hxy ⟨(j.val + 2 + a.val / 2) % L, Nat.mod_lt _ (by omega)⟩
  refine ⟨⟨⟨emb, ?_⟩, hemb_inj⟩⟩
  intro a b hab
  have hcyc : ∀ (n : ℕ) (hn : 3 ≤ n) (u v : Fin n), (cycleGraph n).Adj u v →
      v = ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∨ u = ⟨(v.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro n hn u v huv
    cases n with
    | zero => omega
    | succ n1 =>
      cases n1 with
      | zero => omega
      | succ n2 =>
        rw [SimpleGraph.cycleGraph_adj] at huv
        rcases huv with h1 | h2
        · right
          have hu : u = v + 1 := by rw [← h1, add_sub_cancel]
          exact Fin.ext (by rw [hu, Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n2 + 2)])
        · left
          have hv : v = u + 1 := by rw [← h2, add_sub_cancel]
          exact Fin.ext (by rw [hv, Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n2 + 2)])
  rcases hcyc (2 * m) (by omega) a b hab with hb | ha
  · rw [hb]; exact hstep a
  · rw [ha]; exact (hstep b).symm

/-- Cyclic shift relabeling of `G : SimpleGraph (Fin (L + 1) ⊕ Fin L)` by `+c` mod `L`:
preserves bipartiteness, `C_{2L}`, `¬ C_{2m}`, and `eC`, and shifts `S` by `-c` mod `L`. -/
lemma shift_d1_chordkill (m c : ℕ) (hm : 5 ≤ m) (hCC : CrossAndChordEngines)
    (G : SimpleGraph (Fin (m + 1 + 1) ⊕ Fin (m + 1)))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hxy : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + 1), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hN2m : ¬ (cycleGraph (2 * m) ⊑ G)) :
    let L := m + 1
    let S' : Finset (Fin L) := Finset.univ.filter fun j : Fin L =>
      G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨(j.val + c) % L, Nat.mod_lt _ (by omega)⟩)
    (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤
      2 * L + ∑ t ∈ Finset.Icc 3 (L - 2),
        alphaCycRuns L (fun p =>
          let q := (p + L - t) % L
          let inS : ℕ → Bool := fun x => decide (⟨x % L, Nat.mod_lt _ (by omega)⟩ ∈ S')
          !( (inS (p + 1) && inS (q + 1)) ||
             (inS (p + L - 1) && inS (q + L - 2)) ||
             (inS p && inS (q + 2)) ||
             (inS (p + L - 2) && inS (q + L - 1)) )) := by
  intro L S'
  let fL : Fin (L + 1) → Fin (L + 1) := fun i =>
    if h : i.val < L then ⟨(i.val + c) % L, by have := Nat.mod_lt (i.val + c) (by omega : 0 < L); omega⟩
    else ⟨L, by omega⟩
  let fR : Fin L → Fin L := fun j => ⟨(j.val + c) % L, Nat.mod_lt _ (by omega)⟩
  let φ : Fin (L + 1) ⊕ Fin L → Fin (L + 1) ⊕ Fin L := Sum.map fL fR
  have hfR_inj : Function.Injective fR := by
    intro a b hab
    have h1 : (a.val + c) % L = (b.val + c) % L := congrArg Fin.val hab
    have h2 : ((a.val + c) + (L - c % L)) % L = ((b.val + c) + (L - c % L)) % L := by
      rw [Nat.add_mod, h1, ← Nat.add_mod]
    have hsimp : ∀ x : Fin L, ((x.val + c) + (L - c % L)) % L = x.val := by
      intro x
      have hc1 : c = L * (c / L) + c % L := (Nat.div_add_mod c L).symm
      have hc2 : c % L < L := Nat.mod_lt c (by omega)
      have : (x.val + c) + (L - c % L) = x.val + L * (c / L + 1) := by rw [Nat.mul_add, mul_one]; omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
    rw [hsimp a, hsimp b] at h2; exact Fin.ext h2
  have hfL_inj : Function.Injective fL := by
    intro a b hab
    by_cases ha : a.val < L <;> by_cases hb : b.val < L
    · simp only [fL, ha, hb, ↓reduceDIte] at hab
      have h1 : fR ⟨a.val, ha⟩ = fR ⟨b.val, hb⟩ := Fin.ext (by simpa [fR] using congrArg Fin.val hab)
      exact Fin.ext (by simpa using congrArg Fin.val (hfR_inj h1))
    · simp only [fL, ha, hb, ↓reduceDIte] at hab
      have hlt := Nat.mod_lt (a.val + c) (by omega : 0 < L)
      have := congrArg Fin.val hab; dsimp at this; omega
    · simp only [fL, ha, hb, ↓reduceDIte] at hab
      have hlt := Nat.mod_lt (b.val + c) (by omega : 0 < L)
      have := congrArg Fin.val hab; dsimp at this; omega
    · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  have hφ_inj : Function.Injective φ := Sum.map_injective.mpr ⟨hfL_inj, hfR_inj⟩
  let G' : SimpleGraph (Fin (L + 1) ⊕ Fin L) := G.comap φ
  have hG' : ∀ u v, G'.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v huv; cases u <;> cases v <;> simp [G', φ] at huv ⊢
    · exfalso; have := hG _ _ huv; simp at this
    · exfalso; have := hG _ _ huv; simp at this
  have hxy' : ∀ i : Fin L, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i) := by
    intro i; show G.Adj (Sum.inl (fL ⟨i.val, by omega⟩)) (Sum.inr (fR i))
    have hi : i.val < L := i.isLt
    simp only [fL, hi, ↓reduceDIte, fR]
    exact hxy ⟨(i.val + c) % L, Nat.mod_lt _ (by omega)⟩
  have hyx' : ∀ i : Fin L, G'.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩) := by
    intro i
    show G.Adj (Sum.inr (fR i)) (Sum.inl (fL ⟨(i.val + 1) % L, _⟩))
    have hlt : (i.val + 1) % L < L := Nat.mod_lt _ (by omega)
    simp only [fL, hlt, ↓reduceDIte, fR]
    have hmod : ((i.val + 1) % L + c) % L = ((i.val + c) % L + 1) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hinst := hyx ⟨(i.val + c) % L, Nat.mod_lt _ (by omega)⟩
    convert hinst using 2; exact Fin.ext hmod
  have hN2m' : ¬ (cycleGraph (2 * m) ⊑ G') := fun ⟨e⟩ =>
    hN2m ⟨⟨⟨φ ∘ e, fun {a b} h => e.toHom.map_rel' h⟩, hφ_inj.comp e.injective⟩⟩
  have hbound := (hCC.2.2.1 m hm G' hG' hxy' hyx' hN2m').1
  have hS_eq : (Finset.univ.filter fun j : Fin L => G'.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)) = S' := by
    ext j; simp [G', φ, fL, fR, S']
  have heC_eq : (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card =
      (Finset.univ.filter fun p : Fin L × Fin L => G'.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card := by
    symm
    apply Finset.card_bij (fun p _ => (fR p.1, fR p.2))
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      have h1 : p.1.val < L := p.1.isLt
      simpa [G', φ, fL, h1, fR] using hp
    · intro p1 _ p2 _ heq; exact Prod.ext (hfR_inj (congrArg Prod.fst heq)) (hfR_inj (congrArg Prod.snd heq))
    · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq
      have hsurj : Function.Surjective fR := Finite.injective_iff_surjective.mp hfR_inj
      obtain ⟨a, ha⟩ := hsurj q.1; obtain ⟨b, hb⟩ := hsurj q.2
      refine ⟨(a, b), ?_, Prod.ext ha hb⟩
      simp only [mem_filter, mem_univ, true_and]
      have h1 : a.val < L := a.isLt
      show G.Adj (Sum.inl (fL ⟨a.val, by omega⟩)) (Sum.inr (fR b))
      simp only [fL, h1, ↓reduceDIte]
      have ha' : (⟨(a.val + c) % L, by have := Nat.mod_lt (a.val + c) (by omega : 0 < L); omega⟩ : Fin (L + 1)) =
          ⟨q.1.val, by omega⟩ := Fin.ext (by simpa [fR] using congrArg Fin.val ha)
      rw [ha', hb]; exact hq
  rw [heC_eq]; exact hS_eq ▸ hbound

/-- Bitmask evaluation of the `d = 1` chord-kill sum for `L = 2 * k` with even mask `me` and odd mask `mo`. -/
def inMask (k me mo x : ℕ) : Bool :=
  let r := x % (2 * k)
  if r % 2 = 0 then me.testBit (r / 2)
  else mo.testBit (r / 2)

lemma testBit_eq_div_mod (n i : ℕ) : n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have h := Nat.mod_lt (n / 2 ^ i) (by omega : 0 < 2)
  interval_cases (n / 2 ^ i % 2) <;> rfl

def ckSumMask (k me mo : ℕ) : ℕ :=
  let L := 2 * k
  2 * L + ((List.range (L - 4)).map fun idx =>
    let t := idx + 3
    alphaCycRuns L (fun p =>
      let q := (p + L - t) % L
      !( (inMask k me mo (p + 1) && inMask k me mo (q + 1)) ||
         (inMask k me mo (p + L - 1) && inMask k me mo (q + L - 2)) ||
         (inMask k me mo p && inMask k me mo (q + 2)) ||
         (inMask k me mo (p + L - 2) && inMask k me mo (q + L - 1)) ))).sum

def popcnt (k mask : ℕ) : ℕ :=
  (List.range k).foldl (fun acc i => acc + (mask / (2 ^ i)) % 2) 0

def isIndepCk (k mask : ℕ) : Bool :=
  (List.range k).all fun i =>
    !((mask / (2 ^ i)) % 2 = 1 && (mask / (2 ^ ((i + 1) % k))) % 2 = 1)

def rotMask (k sh mask : ℕ) : ℕ :=
  (List.range k).foldl (fun acc i =>
    acc + if (mask / (2 ^ ((i + sh) % k))) % 2 = 1 then 2 ^ i else 0) 0

def minRotMask (k mask : ℕ) : ℕ :=
  (List.range k).foldl (fun acc sh => min acc (rotMask k sh mask)) mask

def indepUpTo : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | n + 2 => indepUpTo (n + 1) ++ (indepUpTo n).map (fun m => m + 2 ^ (n + 1))

def indepListCk (k s : ℕ) : List ℕ :=
  (indepUpTo k).filter fun m => decide (isIndepCk k m = true ∧ popcnt k m = s)

def canonListCk (k s : ℕ) : List ℕ :=
  (indepListCk k s).filter fun m => decide (minRotMask k m = m)

def checkExactD1Single (k se so bnd me : ℕ) : Bool :=
  (indepListCk k so).all fun mo => decide (ckSumMask k me mo ≤ bnd)

def checkExactD1Se (k W0 bnd se : ℕ) : Bool :=
  if se ≤ W0 ∧ W0 - se ≤ se then
    (canonListCk k se).all fun me => checkExactD1Single k se (W0 - se) bnd me
  else true

def checkExactD1 (k W0 bnd : ℕ) : Bool :=
  (List.range (k / 2 + 1)).all fun se => checkExactD1Se k W0 bnd se

lemma checkExactD1_of_se (k W0 bnd : ℕ)
    (h : ∀ se < k / 2 + 1, checkExactD1Se k W0 bnd se = true) :
    checkExactD1 k W0 bnd = true := by
  unfold checkExactD1; rw [List.all_eq_true]; intro se hse; exact h se (List.mem_range.mp hse)

lemma checkExactD1Se_of_me (k W0 bnd se : ℕ) (hcond : se ≤ W0 ∧ W0 - se ≤ se)
    (l : List ℕ) (hl : canonListCk k se = l)
    (hall : ∀ me ∈ l, checkExactD1Single k se (W0 - se) bnd me = true) :
    checkExactD1Se k W0 bnd se = true := by
  unfold checkExactD1Se; simp only [hcond, and_self, ↓reduceIte, hl, List.all_eq_true]; exact hall

lemma exact_d1_21_10 : checkExactD1 11 10 180 = true := by decide
lemma exact_d1_23_12 : checkExactD1 12 12 168 = true := by decide
lemma exact_d1_23_11 : checkExactD1 12 11 193 = true := by decide

-- Split `23_10`, `23_9`, `23_8` per canonical `me` and <= 21-element `mo` slices so every `decide` is < 40k heartbeats!
lemma list_all_chunks {α : Type} (p : α → Bool) (l : List α) (c : ℕ) (hc : 0 < c)
    (h : ∀ j < (l.length + c - 1) / c, ((l.drop (j * c)).take c).all p = true) :
    l.all p = true := by
  rw [List.all_eq_true]; intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hj : i / c < (l.length + c - 1) / c := by
    have h1 : i / c * c ≤ i := Nat.div_mul_le_self i c
    have h2 : i < l.length := hi
    have h3 : (i / c + 1) * c ≤ l.length + c - 1 := by
      have hdm : i / c * c + i % c = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i c
      have hmlt : i % c < c := Nat.mod_lt i hc
      rw [Nat.add_mul, one_mul]; omega
    exact (Nat.lt_div_iff_mul_lt hc).mpr (by rw [Nat.add_mul, one_mul] at h3; omega)
  have hmem : l[i] ∈ (l.drop (i / c * c)).take c := by
    rw [List.mem_iff_getElem]
    have hmod : i % c < c := Nat.mod_lt i hc
    have hdiv : i / c * c + i % c = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i c
    have hlen : i % c < ((l.drop (i / c * c)).take c).length := by
      simp only [List.length_take, List.length_drop]; omega
    refine ⟨i % c, hlen, ?_⟩
    simp only [List.getElem_take, List.getElem_drop, hdiv]
  exact List.all_eq_true.mp (h (i / c) hj) _ hmem

lemma checkExactD1Single_of_chunks (k se so bnd me c : ℕ) (hc : 0 < c) (mos : List ℕ)
    (hmos : indepListCk k so = mos)
    (h : ∀ j < (mos.length + c - 1) / c,
      ((mos.drop (j * c)).take c).all (fun mo => decide (ckSumMask k me mo ≤ bnd)) = true) :
    checkExactD1Single k se so bnd me = true := by
  unfold checkExactD1Single; rw [hmos]; exact list_all_chunks _ mos c hc h

lemma canon12_4 : canonListCk 12 4 = [85, 149, 165, 169, 277, 293, 297, 325, 329, 585] := by decide
lemma canon12_5 : canonListCk 12 5 = [341, 597, 661] := by decide
lemma canon12_6 : canonListCk 12 6 = [1365] := by decide

def indep12_2_lit : List ℕ := [5, 9, 10, 17, 18, 20, 33, 34, 36, 40, 65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 160, 257, 258, 260, 264, 272, 288, 320, 513, 514, 516, 520, 528, 544, 576, 640, 1025, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560]
lemma indep12_2_eq : indepListCk 12 2 = indep12_2_lit := by decide
def indep12_3_lit : List ℕ := [21, 37, 41, 42, 69, 73, 74, 81, 82, 84, 133, 137, 138, 145, 146, 148, 161, 162, 164, 168, 261, 265, 266, 273, 274, 276, 289, 290, 292, 296, 321, 322, 324, 328, 336, 517, 521, 522, 529, 530, 532, 545, 546, 548, 552, 577, 578, 580, 584, 592, 641, 642, 644, 648, 656, 672, 1029, 1033, 1034, 1041, 1042, 1044, 1057, 1058, 1060, 1064, 1089, 1090, 1092, 1096, 1104, 1153, 1154, 1156, 1160, 1168, 1184, 1281, 1282, 1284, 1288, 1296, 1312, 1344, 2058, 2066, 2068, 2082, 2084, 2088, 2114, 2116, 2120, 2128, 2178, 2180, 2184, 2192, 2208, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2564, 2568, 2576, 2592, 2624, 2688]
lemma indep12_3_eq : indepListCk 12 3 = indep12_3_lit := by decide
def indep12_4_lit : List ℕ := [85, 149, 165, 169, 170, 277, 293, 297, 298, 325, 329, 330, 337, 338, 340, 533, 549, 553, 554, 581, 585, 586, 593, 594, 596, 645, 649, 650, 657, 658, 660, 673, 674, 676, 680, 1045, 1061, 1065, 1066, 1093, 1097, 1098, 1105, 1106, 1108, 1157, 1161, 1162, 1169, 1170, 1172, 1185, 1186, 1188, 1192, 1285, 1289, 1290, 1297, 1298, 1300, 1313, 1314, 1316, 1320, 1345, 1346, 1348, 1352, 1360, 2090, 2122, 2130, 2132, 2186, 2194, 2196, 2210, 2212, 2216, 2314, 2322, 2324, 2338, 2340, 2344, 2370, 2372, 2376, 2384, 2570, 2578, 2580, 2594, 2596, 2600, 2626, 2628, 2632, 2640, 2690, 2692, 2696, 2704, 2720]
lemma indep12_4_eq : indepListCk 12 4 = indep12_4_lit := by decide
def indep12_5_lit : List ℕ := [341, 597, 661, 677, 681, 682, 1109, 1173, 1189, 1193, 1194, 1301, 1317, 1321, 1322, 1349, 1353, 1354, 1361, 1362, 1364, 2218, 2346, 2378, 2386, 2388, 2602, 2634, 2642, 2644, 2698, 2706, 2708, 2722, 2724, 2728]
lemma indep12_5_eq : indepListCk 12 5 = indep12_5_lit := by decide
lemma ed1_23_10_s5_0_c0 : ((indep12_5_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s5_0_c1 : ((indep12_5_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s5_0 : checkExactD1Single 12 5 5 236 341 = true := by
  apply checkExactD1Single_of_chunks 12 5 5 236 341 18 (by omega) indep12_5_lit indep12_5_eq
  intro j hj; have hj' : j < 2 := hj; interval_cases j
  · exact ed1_23_10_s5_0_c0
  · exact ed1_23_10_s5_0_c1
lemma ed1_23_10_s5_1_c0 : ((indep12_5_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s5_1_c1 : ((indep12_5_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s5_1 : checkExactD1Single 12 5 5 236 597 = true := by
  apply checkExactD1Single_of_chunks 12 5 5 236 597 18 (by omega) indep12_5_lit indep12_5_eq
  intro j hj; have hj' : j < 2 := hj; interval_cases j
  · exact ed1_23_10_s5_1_c0
  · exact ed1_23_10_s5_1_c1
lemma ed1_23_10_s5_2_c0 : ((indep12_5_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s5_2_c1 : ((indep12_5_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s5_2 : checkExactD1Single 12 5 5 236 661 = true := by
  apply checkExactD1Single_of_chunks 12 5 5 236 661 18 (by omega) indep12_5_lit indep12_5_eq
  intro j hj; have hj' : j < 2 := hj; interval_cases j
  · exact ed1_23_10_s5_2_c0
  · exact ed1_23_10_s5_2_c1
lemma ed1_23_10_s6_0_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s6_0_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s6_0_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s6_0_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s6_0_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s6_0_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 236)) = true := by decide
lemma ed1_23_10_s6_0 : checkExactD1Single 12 6 4 236 1365 = true := by
  apply checkExactD1Single_of_chunks 12 6 4 236 1365 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_10_s6_0_c0
  · exact ed1_23_10_s6_0_c1
  · exact ed1_23_10_s6_0_c2
  · exact ed1_23_10_s6_0_c3
  · exact ed1_23_10_s6_0_c4
  · exact ed1_23_10_s6_0_c5
lemma exact_d1_23_10 : checkExactD1 12 10 236 = true := by
  apply checkExactD1_of_se; intro se hse; interval_cases se
  · decide
  · decide
  · decide
  · decide
  · decide
  · apply checkExactD1Se_of_me 12 10 236 5 (by omega) [341, 597, 661] canon12_5
    intro me hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
    rcases hme with rfl | rfl | rfl
    · exact ed1_23_10_s5_0
    · exact ed1_23_10_s5_1
    · exact ed1_23_10_s5_2
  · apply checkExactD1Se_of_me 12 10 236 6 (by omega) [1365] canon12_6
    intro me hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
    subst hme; exact ed1_23_10_s6_0
lemma ed1_23_9_s5_0_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_0_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_0_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_0_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_0_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_0_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_0 : checkExactD1Single 12 5 4 248 341 = true := by
  apply checkExactD1Single_of_chunks 12 5 4 248 341 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_9_s5_0_c0
  · exact ed1_23_9_s5_0_c1
  · exact ed1_23_9_s5_0_c2
  · exact ed1_23_9_s5_0_c3
  · exact ed1_23_9_s5_0_c4
  · exact ed1_23_9_s5_0_c5
lemma ed1_23_9_s5_1_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_1_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_1_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_1_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_1_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_1_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_1 : checkExactD1Single 12 5 4 248 597 = true := by
  apply checkExactD1Single_of_chunks 12 5 4 248 597 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_9_s5_1_c0
  · exact ed1_23_9_s5_1_c1
  · exact ed1_23_9_s5_1_c2
  · exact ed1_23_9_s5_1_c3
  · exact ed1_23_9_s5_1_c4
  · exact ed1_23_9_s5_1_c5
lemma ed1_23_9_s5_2_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_2_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_2_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_2_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_2_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_2_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s5_2 : checkExactD1Single 12 5 4 248 661 = true := by
  apply checkExactD1Single_of_chunks 12 5 4 248 661 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_9_s5_2_c0
  · exact ed1_23_9_s5_2_c1
  · exact ed1_23_9_s5_2_c2
  · exact ed1_23_9_s5_2_c3
  · exact ed1_23_9_s5_2_c4
  · exact ed1_23_9_s5_2_c5
lemma ed1_23_9_s6_0_c0 : ((indep12_3_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s6_0_c1 : ((indep12_3_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s6_0_c2 : ((indep12_3_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s6_0_c3 : ((indep12_3_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s6_0_c4 : ((indep12_3_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s6_0_c5 : ((indep12_3_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s6_0_c6 : ((indep12_3_lit.drop (6 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 248)) = true := by decide
lemma ed1_23_9_s6_0 : checkExactD1Single 12 6 3 248 1365 = true := by
  apply checkExactD1Single_of_chunks 12 6 3 248 1365 18 (by omega) indep12_3_lit indep12_3_eq
  intro j hj; have hj' : j < 7 := hj; interval_cases j
  · exact ed1_23_9_s6_0_c0
  · exact ed1_23_9_s6_0_c1
  · exact ed1_23_9_s6_0_c2
  · exact ed1_23_9_s6_0_c3
  · exact ed1_23_9_s6_0_c4
  · exact ed1_23_9_s6_0_c5
  · exact ed1_23_9_s6_0_c6
lemma exact_d1_23_9 : checkExactD1 12 9 248 = true := by
  apply checkExactD1_of_se; intro se hse; interval_cases se
  · decide
  · decide
  · decide
  · decide
  · decide
  · apply checkExactD1Se_of_me 12 9 248 5 (by omega) [341, 597, 661] canon12_5
    intro me hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
    rcases hme with rfl | rfl | rfl
    · exact ed1_23_9_s5_0
    · exact ed1_23_9_s5_1
    · exact ed1_23_9_s5_2
  · apply checkExactD1Se_of_me 12 9 248 6 (by omega) [1365] canon12_6
    intro me hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
    subst hme; exact ed1_23_9_s6_0
lemma ed1_23_8_s4_0_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 85 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_0_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 85 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_0_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 85 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_0_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 85 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_0_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 85 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_0_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 85 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_0 : checkExactD1Single 12 4 4 252 85 = true := by
  apply checkExactD1Single_of_chunks 12 4 4 252 85 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_8_s4_0_c0
  · exact ed1_23_8_s4_0_c1
  · exact ed1_23_8_s4_0_c2
  · exact ed1_23_8_s4_0_c3
  · exact ed1_23_8_s4_0_c4
  · exact ed1_23_8_s4_0_c5
lemma ed1_23_8_s4_1_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 149 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_1_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 149 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_1_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 149 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_1_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 149 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_1_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 149 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_1_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 149 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_1 : checkExactD1Single 12 4 4 252 149 = true := by
  apply checkExactD1Single_of_chunks 12 4 4 252 149 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_8_s4_1_c0
  · exact ed1_23_8_s4_1_c1
  · exact ed1_23_8_s4_1_c2
  · exact ed1_23_8_s4_1_c3
  · exact ed1_23_8_s4_1_c4
  · exact ed1_23_8_s4_1_c5
lemma ed1_23_8_s4_2_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 165 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_2_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 165 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_2_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 165 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_2_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 165 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_2_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 165 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_2_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 165 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_2 : checkExactD1Single 12 4 4 252 165 = true := by
  apply checkExactD1Single_of_chunks 12 4 4 252 165 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_8_s4_2_c0
  · exact ed1_23_8_s4_2_c1
  · exact ed1_23_8_s4_2_c2
  · exact ed1_23_8_s4_2_c3
  · exact ed1_23_8_s4_2_c4
  · exact ed1_23_8_s4_2_c5
lemma ed1_23_8_s4_3_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 169 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_3_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 169 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_3_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 169 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_3_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 169 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_3_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 169 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_3_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 169 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_3 : checkExactD1Single 12 4 4 252 169 = true := by
  apply checkExactD1Single_of_chunks 12 4 4 252 169 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_8_s4_3_c0
  · exact ed1_23_8_s4_3_c1
  · exact ed1_23_8_s4_3_c2
  · exact ed1_23_8_s4_3_c3
  · exact ed1_23_8_s4_3_c4
  · exact ed1_23_8_s4_3_c5
lemma ed1_23_8_s4_4_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 277 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_4_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 277 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_4_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 277 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_4_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 277 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_4_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 277 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_4_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 277 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_4 : checkExactD1Single 12 4 4 252 277 = true := by
  apply checkExactD1Single_of_chunks 12 4 4 252 277 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_8_s4_4_c0
  · exact ed1_23_8_s4_4_c1
  · exact ed1_23_8_s4_4_c2
  · exact ed1_23_8_s4_4_c3
  · exact ed1_23_8_s4_4_c4
  · exact ed1_23_8_s4_4_c5
lemma ed1_23_8_s4_5_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 293 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_5_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 293 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_5_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 293 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_5_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 293 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_5_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 293 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_5_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 293 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_5 : checkExactD1Single 12 4 4 252 293 = true := by
  apply checkExactD1Single_of_chunks 12 4 4 252 293 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_8_s4_5_c0
  · exact ed1_23_8_s4_5_c1
  · exact ed1_23_8_s4_5_c2
  · exact ed1_23_8_s4_5_c3
  · exact ed1_23_8_s4_5_c4
  · exact ed1_23_8_s4_5_c5
lemma ed1_23_8_s4_6_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 297 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_6_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 297 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_6_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 297 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_6_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 297 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_6_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 297 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_6_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 297 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_6 : checkExactD1Single 12 4 4 252 297 = true := by
  apply checkExactD1Single_of_chunks 12 4 4 252 297 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_8_s4_6_c0
  · exact ed1_23_8_s4_6_c1
  · exact ed1_23_8_s4_6_c2
  · exact ed1_23_8_s4_6_c3
  · exact ed1_23_8_s4_6_c4
  · exact ed1_23_8_s4_6_c5
lemma ed1_23_8_s4_7_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 325 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_7_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 325 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_7_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 325 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_7_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 325 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_7_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 325 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_7_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 325 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_7 : checkExactD1Single 12 4 4 252 325 = true := by
  apply checkExactD1Single_of_chunks 12 4 4 252 325 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_8_s4_7_c0
  · exact ed1_23_8_s4_7_c1
  · exact ed1_23_8_s4_7_c2
  · exact ed1_23_8_s4_7_c3
  · exact ed1_23_8_s4_7_c4
  · exact ed1_23_8_s4_7_c5
lemma ed1_23_8_s4_8_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 329 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_8_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 329 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_8_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 329 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_8_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 329 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_8_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 329 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_8_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 329 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_8 : checkExactD1Single 12 4 4 252 329 = true := by
  apply checkExactD1Single_of_chunks 12 4 4 252 329 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_8_s4_8_c0
  · exact ed1_23_8_s4_8_c1
  · exact ed1_23_8_s4_8_c2
  · exact ed1_23_8_s4_8_c3
  · exact ed1_23_8_s4_8_c4
  · exact ed1_23_8_s4_8_c5
lemma ed1_23_8_s4_9_c0 : ((indep12_4_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 585 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_9_c1 : ((indep12_4_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 585 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_9_c2 : ((indep12_4_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 585 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_9_c3 : ((indep12_4_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 585 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_9_c4 : ((indep12_4_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 585 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_9_c5 : ((indep12_4_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 585 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s4_9 : checkExactD1Single 12 4 4 252 585 = true := by
  apply checkExactD1Single_of_chunks 12 4 4 252 585 18 (by omega) indep12_4_lit indep12_4_eq
  intro j hj; have hj' : j < 6 := hj; interval_cases j
  · exact ed1_23_8_s4_9_c0
  · exact ed1_23_8_s4_9_c1
  · exact ed1_23_8_s4_9_c2
  · exact ed1_23_8_s4_9_c3
  · exact ed1_23_8_s4_9_c4
  · exact ed1_23_8_s4_9_c5
lemma ed1_23_8_s5_0_c0 : ((indep12_3_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_0_c1 : ((indep12_3_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_0_c2 : ((indep12_3_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_0_c3 : ((indep12_3_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_0_c4 : ((indep12_3_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_0_c5 : ((indep12_3_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_0_c6 : ((indep12_3_lit.drop (6 * 18)).take 18).all (fun mo => decide (ckSumMask 12 341 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_0 : checkExactD1Single 12 5 3 252 341 = true := by
  apply checkExactD1Single_of_chunks 12 5 3 252 341 18 (by omega) indep12_3_lit indep12_3_eq
  intro j hj; have hj' : j < 7 := hj; interval_cases j
  · exact ed1_23_8_s5_0_c0
  · exact ed1_23_8_s5_0_c1
  · exact ed1_23_8_s5_0_c2
  · exact ed1_23_8_s5_0_c3
  · exact ed1_23_8_s5_0_c4
  · exact ed1_23_8_s5_0_c5
  · exact ed1_23_8_s5_0_c6
lemma ed1_23_8_s5_1_c0 : ((indep12_3_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_1_c1 : ((indep12_3_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_1_c2 : ((indep12_3_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_1_c3 : ((indep12_3_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_1_c4 : ((indep12_3_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_1_c5 : ((indep12_3_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_1_c6 : ((indep12_3_lit.drop (6 * 18)).take 18).all (fun mo => decide (ckSumMask 12 597 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_1 : checkExactD1Single 12 5 3 252 597 = true := by
  apply checkExactD1Single_of_chunks 12 5 3 252 597 18 (by omega) indep12_3_lit indep12_3_eq
  intro j hj; have hj' : j < 7 := hj; interval_cases j
  · exact ed1_23_8_s5_1_c0
  · exact ed1_23_8_s5_1_c1
  · exact ed1_23_8_s5_1_c2
  · exact ed1_23_8_s5_1_c3
  · exact ed1_23_8_s5_1_c4
  · exact ed1_23_8_s5_1_c5
  · exact ed1_23_8_s5_1_c6
lemma ed1_23_8_s5_2_c0 : ((indep12_3_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_2_c1 : ((indep12_3_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_2_c2 : ((indep12_3_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_2_c3 : ((indep12_3_lit.drop (3 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_2_c4 : ((indep12_3_lit.drop (4 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_2_c5 : ((indep12_3_lit.drop (5 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_2_c6 : ((indep12_3_lit.drop (6 * 18)).take 18).all (fun mo => decide (ckSumMask 12 661 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s5_2 : checkExactD1Single 12 5 3 252 661 = true := by
  apply checkExactD1Single_of_chunks 12 5 3 252 661 18 (by omega) indep12_3_lit indep12_3_eq
  intro j hj; have hj' : j < 7 := hj; interval_cases j
  · exact ed1_23_8_s5_2_c0
  · exact ed1_23_8_s5_2_c1
  · exact ed1_23_8_s5_2_c2
  · exact ed1_23_8_s5_2_c3
  · exact ed1_23_8_s5_2_c4
  · exact ed1_23_8_s5_2_c5
  · exact ed1_23_8_s5_2_c6
lemma ed1_23_8_s6_0_c0 : ((indep12_2_lit.drop (0 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s6_0_c1 : ((indep12_2_lit.drop (1 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s6_0_c2 : ((indep12_2_lit.drop (2 * 18)).take 18).all (fun mo => decide (ckSumMask 12 1365 mo ≤ 252)) = true := by decide
lemma ed1_23_8_s6_0 : checkExactD1Single 12 6 2 252 1365 = true := by
  apply checkExactD1Single_of_chunks 12 6 2 252 1365 18 (by omega) indep12_2_lit indep12_2_eq
  intro j hj; have hj' : j < 3 := hj; interval_cases j
  · exact ed1_23_8_s6_0_c0
  · exact ed1_23_8_s6_0_c1
  · exact ed1_23_8_s6_0_c2
lemma exact_d1_23_8 : checkExactD1 12 8 252 = true := by
  apply checkExactD1_of_se; intro se hse; interval_cases se
  · decide
  · decide
  · decide
  · decide
  · apply checkExactD1Se_of_me 12 8 252 4 (by omega) [85, 149, 165, 169, 277, 293, 297, 325, 329, 585] canon12_4
    intro me hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
    rcases hme with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ed1_23_8_s4_0
    · exact ed1_23_8_s4_1
    · exact ed1_23_8_s4_2
    · exact ed1_23_8_s4_3
    · exact ed1_23_8_s4_4
    · exact ed1_23_8_s4_5
    · exact ed1_23_8_s4_6
    · exact ed1_23_8_s4_7
    · exact ed1_23_8_s4_8
    · exact ed1_23_8_s4_9
  · apply checkExactD1Se_of_me 12 8 252 5 (by omega) [341, 597, 661] canon12_5
    intro me hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
    rcases hme with rfl | rfl | rfl
    · exact ed1_23_8_s5_0
    · exact ed1_23_8_s5_1
    · exact ed1_23_8_s5_2
  · apply checkExactD1Se_of_me 12 8 252 6 (by omega) [1365] canon12_6
    intro me hme; simp only [List.mem_cons, List.not_mem_nil, or_false] at hme
    subst hme; exact ed1_23_8_s6_0



lemma sum_pow_lt (k : ℕ) (P : ℕ → Bool) :
    ((Finset.range k).filter (fun j => P j = true)).sum (fun j => 2 ^ j) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter, pow_succ]
    split_ifs <;> omega

lemma bit_of_sum_pow (k : ℕ) (P : ℕ → Bool) (i : ℕ) (hi : i < k) :
    (((Finset.range k).filter (fun j => P j = true)).sum (fun j => 2 ^ j) / 2 ^ i) % 2 =
      if P i = true then 1 else 0 := by
  induction k with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter]
    by_cases hin : i = n
    · subst hin
      have hlt := sum_pow_lt i P
      have hpos : 0 < 2 ^ i := Nat.pos_of_ne_zero (by positivity)
      by_cases hp : P i = true
      · simp only [hp, ↓reduceIte]
        rw [show ((Finset.range i).filter (fun j => P j = true)).sum (fun j => 2 ^ j) + 2 ^ i =
            ((Finset.range i).filter (fun j => P j = true)).sum (fun j => 2 ^ j) + 1 * 2 ^ i by ring,
            Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [Nat.div_eq_of_lt hlt]
    · have hi' : i < n := by omega
      have hpos : 0 < 2 ^ i := Nat.pos_of_ne_zero (by positivity)
      by_cases hp : P n = true
      · simp only [hp, ↓reduceIte]
        have hpow : 2 ^ n = (2 * 2 ^ (n - i - 1)) * 2 ^ i := by
          rw [mul_assoc, ← pow_add, ← pow_succ']
          congr 1; omega
        rw [hpow, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_left]
        exact ih hi'
      · simp only [hp, ↓reduceIte, add_zero]
        exact ih hi'

lemma mem_indepUpTo : ∀ (k : ℕ) (P : ℕ → Bool),
    (∀ i, i + 1 < k → ¬ (P i = true ∧ P (i + 1) = true)) →
    ((Finset.range k).filter (fun j => P j = true)).sum (fun j => 2 ^ j) ∈ indepUpTo k
  | 0, P, _ => by simp [indepUpTo]
  | 1, P, _ => by
      have h : Finset.range 1 = {0} := rfl
      rw [h]; by_cases h0 : P 0 = true <;> simp [indepUpTo, h0, Finset.filter_singleton]
  | n + 2, P, hno => by
      simp only [indepUpTo, List.mem_append, List.mem_map]
      have hsplit : ((Finset.range (n + 2)).filter (fun j => P j = true)).sum (fun j => 2 ^ j) =
          ((Finset.range (n + 1)).filter (fun j => P j = true)).sum (fun j => 2 ^ j) +
          if P (n + 1) = true then 2 ^ (n + 1) else 0 := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
      rw [hsplit]
      by_cases htop : P (n + 1) = true
      · right
        simp only [htop, ↓reduceIte]
        have hn_false : P n ≠ true := fun hn => hno n (by omega) ⟨hn, htop⟩
        have hdrop : ((Finset.range (n + 1)).filter (fun j => P j = true)).sum (fun j => 2 ^ j) =
            ((Finset.range n).filter (fun j => P j = true)).sum (fun j => 2 ^ j) := by
          rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ, if_neg hn_false, add_zero]
        rw [hdrop]
        exact ⟨_, mem_indepUpTo n P (fun i hi => hno i (by omega)), rfl⟩
      · left
        simp only [htop, ↓reduceIte, add_zero]
        exact mem_indepUpTo (n + 1) P (fun i hi => hno i (by omega))

lemma foldl_add_eq_sum_range (k : ℕ) (f : ℕ → ℕ) :
    (List.range k).foldl (fun acc i => acc + f i) 0 = (Finset.range k).sum f := by
  have hgen : ∀ (n init : ℕ), (List.range n).foldl (fun acc i => acc + f i) init = init + (Finset.range n).sum f := by
    intro n; induction n with
    | zero => intro init; simp
    | succ n ih =>
      intro init; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
      ring
  simpa using hgen k 0

lemma exact_d1_of_check {m k W0 bnd : ℕ} (hm : 5 ≤ m) (hL : m + 1 = 2 * k) (hk : 2 ≤ k)
    (hchk : checkExactD1 k W0 bnd = true) (hCC : CrossAndChordEngines)
    (G : SimpleGraph (Fin (m + 1 + 1) ⊕ Fin (m + 1)))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (hxy : ∀ i : Fin (m + 1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hyx : ∀ i : Fin (m + 1), G.Adj (Sum.inr i)
      (Sum.inl ⟨(i.val + 1) % (m + 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + 1); omega⟩))
    (hN2m : ¬ (cycleGraph (2 * m) ⊑ G))
    (hcard : (Finset.univ.filter fun j : Fin (m + 1) => G.Adj (Sum.inl ⟨m + 1, by omega⟩) (Sum.inr j)).card = W0) :
    (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) =>
      G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ bnd := by
  let L := m + 1
  let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
  have hSforb : ∀ j : Fin L, j ∈ S → ⟨(j.val + 2) % L, Nat.mod_lt _ (by omega)⟩ ∉ S := by
    intro j hj1 hj2
    simp only [S, mem_filter, mem_univ, true_and] at hj1 hj2
    exact attS_forb_two_d1 hm G hxy hyx hN2m j hj1 hj2
  -- Even and odd subsets of `Fin k`:
  let evCnt := (Finset.range k).filter (fun i => decide (⟨(2 * i) % L, Nat.mod_lt _ (by omega)⟩ ∈ S))
  let odCnt := (Finset.range k).filter (fun i => decide (⟨(2 * i + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ S))
  -- Choose parity shift `p0 ∈ {0, 1}` so shifted even count ≥ shifted odd count
  let p0 : ℕ := if evCnt.card < odCnt.card then 1 else 0
  -- Choose `2 * sh` shift so shifted even mask attains its minimum rotation!
  let inS_p0 (r : ℕ) : Bool := decide (⟨(r + p0) % L, Nat.mod_lt _ (by omega)⟩ ∈ S)
  let me0 : ℕ := ((Finset.range k).filter (fun i => inS_p0 (2 * i) = true)).sum (fun i => 2 ^ i)
  -- Find `sh < k` minimizing `rotMask k sh me0`:
  have hex_sh : ∃ sh < k, rotMask k sh me0 = minRotMask k me0 := by
    have hgen : ∀ (l : List ℕ) (init : ℕ),
        (l.foldl (fun acc sh => min acc (rotMask k sh me0)) init = init) ∨
        (∃ sh ∈ l, rotMask k sh me0 = l.foldl (fun acc sh => min acc (rotMask k sh me0)) init) := by
      intro l; induction l with
      | nil => intro init; left; rfl
      | cons a t ih =>
        intro init; simp only [List.foldl_cons]
        rcases ih (min init (rotMask k a me0)) with h1 | ⟨sh, hsh, h2⟩
        · rw [h1]; by_cases hle : init ≤ rotMask k a me0
          · left; exact min_eq_left hle
          · right; exact ⟨a, by simp, (min_eq_right (by omega)).symm⟩
        · right; exact ⟨sh, by simp [hsh], h2⟩
    rcases hgen (List.range k) me0 with h0 | ⟨sh, hsh, h2⟩
    · refine ⟨0, by omega, ?_⟩
      -- `rotMask k 0 me0 = me0`
      have hrot0 : rotMask k 0 me0 = me0 := by
        unfold rotMask
        rw [foldl_add_eq_sum_range]
        have : ∀ i ∈ Finset.range k,
            (if (me0 / 2 ^ ((i + 0) % k)) % 2 = 1 then 2 ^ i else 0) =
            if inS_p0 (2 * i) = true then 2 ^ i else 0 := by
          intro i hi; simp only [mem_range] at hi
          rw [Nat.add_zero, Nat.mod_eq_of_lt hi, bit_of_sum_pow k (fun j => inS_p0 (2 * j)) i hi]
          by_cases h : inS_p0 (2 * i) = true <;> simp [h]
        rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
      rw [hrot0]; exact h0.symm
    · exact ⟨sh, List.mem_range.mp hsh, h2⟩
  obtain ⟨sh, hsh_lt, hsh_min⟩ := hex_sh
  let c : ℕ := p0 + 2 * sh
  have hsh_bound := shift_d1_chordkill m c hm hCC G hG hxy hyx hN2m
  let S' : Finset (Fin L) := Finset.univ.filter fun j : Fin L =>
    G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨(j.val + c) % L, Nat.mod_lt _ (by omega)⟩)
  let inS' (r : ℕ) : Bool := decide (⟨r % L, Nat.mod_lt _ (by omega)⟩ ∈ S')
  let me : ℕ := ((Finset.range k).filter (fun i => inS' (2 * i) = true)).sum (fun i => 2 ^ i)
  let mo : ℕ := ((Finset.range k).filter (fun i => inS' (2 * i + 1) = true)).sum (fun i => 2 ^ i)
  -- Show `inMask k me mo x = inS' x` for all `x`!
  have hinMask_eq : ∀ x : ℕ, inMask k me mo x = inS' x := by
    intro x
    unfold inMask
    have hr : x % (2 * k) < 2 * k := Nat.mod_lt x (by omega)
    have hr2 : (x % (2 * k)) / 2 < k := by omega
    by_cases hev : (x % (2 * k)) % 2 = 0
    · simp only [hev, ↓reduceIte, testBit_eq_div_mod]
      rw [bit_of_sum_pow k (fun i => inS' (2 * i)) ((x % (2 * k)) / 2) hr2]
      have hx : 2 * ((x % (2 * k)) / 2) = x % (2 * k) := by omega
      rw [hx]
      have hmodL : (x % (2 * k)) % L = x % L := by rw [← hL, Nat.mod_mod]
      simp only [inS']
      have hfin : (⟨(x % (2 * k)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨x % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmodL
      by_cases h : (⟨x % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S' <;> simp [hfin, h]
    · simp only [hev, ↓reduceIte, testBit_eq_div_mod]
      rw [bit_of_sum_pow k (fun i => inS' (2 * i + 1)) ((x % (2 * k)) / 2) hr2]
      have hx : 2 * ((x % (2 * k)) / 2) + 1 = x % (2 * k) := by omega
      rw [hx]
      have hmodL : (x % (2 * k)) % L = x % L := by rw [← hL, Nat.mod_mod]
      simp only [inS']
      have hfin : (⟨(x % (2 * k)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨x % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmodL
      by_cases h : (⟨x % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S' <;> simp [hfin, h]
  -- Show `me = rotMask k sh me0` and `minRotMask k me = me`!
  have hme_eq : me = rotMask k sh me0 := by
    unfold rotMask
    rw [foldl_add_eq_sum_range]
    have hitem : ∀ i ∈ Finset.range k,
        (if (me0 / 2 ^ ((i + sh) % k)) % 2 = 1 then 2 ^ i else 0) =
        if inS' (2 * i) = true then 2 ^ i else 0 := by
      intro i hi; simp only [mem_range] at hi
      have hlt : (i + sh) % k < k := Nat.mod_lt _ (by omega)
      rw [bit_of_sum_pow k (fun j => inS_p0 (2 * j)) ((i + sh) % k) hlt]
      have hmod : (2 * ((i + sh) % k) + p0) % L = (2 * i + c) % L := by
        have hq : i + sh = k * ((i + sh) / k) + (i + sh) % k := (Nat.div_add_mod (i + sh) k).symm
        have hLk : L * ((i + sh) / k) = 2 * (k * ((i + sh) / k)) := by rw [show L = 2 * k by omega, Nat.mul_assoc]
        have h1 : 2 * (i + sh) + p0 = (2 * ((i + sh) % k) + p0) + L * ((i + sh) / k) := by omega
        have h2 : 2 * i + c = 2 * (i + sh) + p0 := by omega
        rw [h2, h1, Nat.add_mul_mod_self_left]
      have heqB : inS_p0 (2 * ((i + sh) % k)) = inS' (2 * i) := by
        simp only [inS_p0, inS', S', S, mem_filter, mem_univ, true_and]
        have h2i : (2 * i) % L = 2 * i := Nat.mod_eq_of_lt (by omega)
        simp only [h2i, hmod]
      rw [heqB]; by_cases h : inS' (2 * i) = true <;> simp [h]
    rw [Finset.sum_congr rfl hitem, ← Finset.sum_filter]
  have hrot_add : ∀ a b : ℕ, rotMask k b (rotMask k a me0) = rotMask k ((a + b) % k) me0 := by
    intro a b
    have hbit : ∀ (x i : ℕ), i < k → (rotMask k x me0 / 2 ^ i) % 2 =
        if (me0 / 2 ^ ((i + x) % k)) % 2 = 1 then 1 else 0 := by
      intro x i hi
      have hrw : rotMask k x me0 = ((Finset.range k).filter
          (fun j => decide ((me0 / 2 ^ ((j + x) % k)) % 2 = 1) = true)).sum (fun j => 2 ^ j) := by
        unfold rotMask; rw [foldl_add_eq_sum_range, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_; simp
      rw [hrw, bit_of_sum_pow k _ i hi]; simp
    conv_lhs => rw [rotMask]
    conv_rhs => rw [rotMask]
    rw [foldl_add_eq_sum_range, foldl_add_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mem_range] at hi
    rw [hbit a ((i + b) % k) (Nat.mod_lt _ (by omega))]
    have hm2 : ((i + b) % k + a) % k = (i + (a + b) % k) % k := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hm2]; split_ifs <;> first | rfl | contradiction
  have hme_canon : minRotMask k me = me := by
    unfold minRotMask
    have hle_all : ∀ s < k, me ≤ rotMask k s me := by
      intro s hs
      rw [hme_eq, hrot_add sh s, hsh_min]
      have hfold_le : ∀ (l : List ℕ) (init : ℕ), ∀ x ∈ l,
          l.foldl (fun acc r => min acc (rotMask k r me0)) init ≤ rotMask k x me0 := by
        intro l; induction l with
        | nil => intro _ _ hx; simp at hx
        | cons a t ih =>
          intro init x hx; simp only [List.mem_cons] at hx; simp only [List.foldl_cons]
          rcases hx with rfl | hxt
          · have hmono : ∀ (l' : List ℕ) (v : ℕ), l'.foldl (fun acc r => min acc (rotMask k r me0)) v ≤ v := by
              intro l'; induction l' with
              | nil => intro v; exact le_refl _
              | cons u vs ihv => intro v; simp only [List.foldl_cons]; exact (ihv _).trans (min_le_left _ _)
            exact (hmono t _).trans (min_le_right _ _)
          · exact ih _ x hxt
      exact hfold_le (List.range k) me0 ((sh + s) % k) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have hfold_eq : ∀ (l : List ℕ), (∀ s ∈ l, me ≤ rotMask k s me) →
        l.foldl (fun acc r => min acc (rotMask k r me)) me = me := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a t ih =>
        intro h; simp only [List.foldl_cons]
        rw [min_eq_left (h a (by simp))]
        exact ih (fun s hs => h s (by simp [hs]))
    exact hfold_eq (List.range k) (fun s hs => hle_all s (List.mem_range.mp hs))
  -- Show `me` and `mo` are independent in `C_k`, `popcnt k me = se`, `popcnt k mo = so`, `se + so = W0`, `so ≤ se`, `se ≤ k/2`!
  have hS'_forb : ∀ j : Fin L, j ∈ S' → ⟨(j.val + 2) % L, Nat.mod_lt _ (by omega)⟩ ∉ S' := by
    intro j hj1 hj2
    simp only [S', mem_filter, mem_univ, true_and] at hj1 hj2
    have h1 : ⟨(j.val + c) % L, Nat.mod_lt _ (by omega)⟩ ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]; exact hj1
    have h2 : ⟨(((j.val + c) % L) + 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      have hmod : (((j.val + c) % L) + 2) % L = ((j.val + 2) % L + c) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      convert hj2 using 2; exact Fin.ext hmod
    exact hSforb _ h1 h2
  have hind_me : isIndepCk k me = true := by
    unfold isIndepCk; rw [List.all_eq_true]
    intro i hi; simp only [List.mem_range] at hi
    rw [bit_of_sum_pow k _ i hi, bit_of_sum_pow k _ ((i + 1) % k) (Nat.mod_lt _ (by omega))]
    by_cases h1 : inS' (2 * i) = true
    · simp only [h1, ↓reduceIte]
      have h2 : inS' (2 * ((i + 1) % k)) ≠ true := by
        intro h2
        simp only [inS', decide_eq_true_eq] at h1 h2
        have hmod : ((2 * i) % L + 2) % L = (2 * ((i + 1) % k)) % L := by
          by_cases hik : i + 1 < k
          · rw [Nat.mod_eq_of_lt hik, Nat.mod_eq_of_lt (by omega : 2 * i < L),
                show 2 * i + 2 = 2 * (i + 1) by omega]
          · have hi_eq : i = k - 1 := by omega
            rw [hi_eq, show k - 1 + 1 = k by omega, Nat.mod_self, Nat.mul_zero, Nat.zero_mod,
                Nat.mod_eq_of_lt (by omega : 2 * (k - 1) < L), show 2 * (k - 1) + 2 = L by omega, Nat.mod_self]
        exact hS'_forb _ h1 (by convert h2 using 1; exact Fin.ext hmod)
      simp [h2]
    · simp [h1]
  have hind_mo : isIndepCk k mo = true := by
    unfold isIndepCk; rw [List.all_eq_true]
    intro i hi; simp only [List.mem_range] at hi
    rw [bit_of_sum_pow k _ i hi, bit_of_sum_pow k _ ((i + 1) % k) (Nat.mod_lt _ (by omega))]
    by_cases h1 : inS' (2 * i + 1) = true
    · simp only [h1, ↓reduceIte]
      have h2 : inS' (2 * ((i + 1) % k) + 1) ≠ true := by
        intro h2
        simp only [inS', decide_eq_true_eq] at h1 h2
        have hmod : ((2 * i + 1) % L + 2) % L = (2 * ((i + 1) % k) + 1) % L := by
          by_cases hik : i + 1 < k
          · rw [Nat.mod_eq_of_lt hik, Nat.mod_eq_of_lt (by omega : 2 * i + 1 < L),
                show 2 * i + 1 + 2 = 2 * (i + 1) + 1 by omega]
          · have hi_eq : i = k - 1 := by omega
            rw [hi_eq, show k - 1 + 1 = k by omega, Nat.mod_self, Nat.mul_zero, zero_add,
                Nat.mod_eq_of_lt (by omega : 2 * (k - 1) + 1 < L),
                show 2 * (k - 1) + 1 + 2 = L + 1 by omega, Nat.add_mod_left]
        exact hS'_forb _ h1 (by convert h2 using 1; exact Fin.ext hmod)
      simp [h2]
    · simp [h1]
  let E' := (Finset.range k).filter (fun i => inS' (2 * i) = true)
  let O' := (Finset.range k).filter (fun i => inS' (2 * i + 1) = true)
  have hpop_me : popcnt k me = E'.card := by
    unfold popcnt; rw [foldl_add_eq_sum_range]
    have : ∀ i ∈ Finset.range k, (me / 2 ^ i) % 2 = if inS' (2 * i) = true then 1 else 0 :=
      fun i hi => bit_of_sum_pow k _ i (mem_range.mp hi)
    rw [Finset.sum_congr rfl this, Finset.sum_boole]; simp [E']
  have hpop_mo : popcnt k mo = O'.card := by
    unfold popcnt; rw [foldl_add_eq_sum_range]
    have : ∀ i ∈ Finset.range k, (mo / 2 ^ i) % 2 = if inS' (2 * i + 1) = true then 1 else 0 :=
      fun i hi => bit_of_sum_pow k _ i (mem_range.mp hi)
    rw [Finset.sum_congr rfl this, Finset.sum_boole]; simp [O']
  have hS'_card : S'.card = W0 := by
    rw [← hcard]
    apply Finset.card_bij (fun j _ => ⟨(j.val + c) % L, Nat.mod_lt _ (by omega)⟩)
    · intro j hj; simp only [S', mem_filter, mem_univ, true_and] at hj ⊢; exact hj
    · intro a _ b _ hab
      have h1 : (a.val + c) % L = (b.val + c) % L := congrArg Fin.val hab
      have h2 : ((a.val + c) + (L - c % L)) % L = ((b.val + c) + (L - c % L)) % L := by
        rw [Nat.add_mod, h1, ← Nat.add_mod]
      have hsimp : ∀ x : Fin L, ((x.val + c) + (L - c % L)) % L = x.val := by
        intro x
        have hc1 : c = L * (c / L) + c % L := (Nat.div_add_mod c L).symm
        have hc2 : c % L < L := Nat.mod_lt c (by omega)
        have : (x.val + c) + (L - c % L) = x.val + L * (c / L + 1) := by rw [Nat.mul_add, mul_one]; omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
      rw [hsimp a, hsimp b] at h2; exact Fin.ext h2
    · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj
      refine ⟨⟨(j.val + (L - c % L)) % L, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
      · simp only [S', mem_filter, mem_univ, true_and]
        have hmod : ((j.val + (L - c % L)) % L + c) % L = j.val := by
          have hc1 : c = L * (c / L) + c % L := (Nat.div_add_mod c L).symm
          have hc2 : c % L < L := Nat.mod_lt c (by omega)
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : j.val + (L - c % L) + c = j.val + L * (c / L + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
        convert hj using 2; exact Fin.ext hmod
      · exact Fin.ext (by
          dsimp only
          have hc1 : c = L * (c / L) + c % L := (Nat.div_add_mod c L).symm
          have hc2 : c % L < L := Nat.mod_lt c (by omega)
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : j.val + (L - c % L) + c = j.val + L * (c / L + 1) := by rw [Nat.mul_add, mul_one]; omega
          rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt])
  have hEO_sum : E'.card + O'.card = W0 := by
    rw [← hS'_card]
    have hdisj : Disjoint (E'.image fun i => (⟨(2 * i) % L, Nat.mod_lt _ (by omega)⟩ : Fin L))
        (O'.image fun i => (⟨(2 * i + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_image, E', O', mem_filter, mem_range] at hx1 hx2
      obtain ⟨i1, ⟨hi1, _⟩, rfl⟩ := hx1; obtain ⟨i2, ⟨hi2, _⟩, heq⟩ := hx2
      have := congrArg Fin.val heq; dsimp at this
      rw [Nat.mod_eq_of_lt (by omega : 2 * i1 < L), Nat.mod_eq_of_lt (by omega : 2 * i2 + 1 < L)] at this
      omega
    have hunion : (E'.image fun i => (⟨(2 * i) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) ∪
        (O'.image fun i => (⟨(2 * i + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) = S' := by
      ext j; simp only [mem_union, mem_image, E', O', mem_filter, mem_range, inS', decide_eq_true_eq]
      constructor
      · rintro (⟨i, ⟨_, h⟩, rfl⟩ | ⟨i, ⟨_, h⟩, rfl⟩) <;> exact h
      · intro hj
        by_cases hev : j.val % 2 = 0
        · left; refine ⟨j.val / 2, ⟨by have := j.isLt; omega, ?_⟩, Fin.ext ?_⟩
          · convert hj using 1; exact Fin.ext (by dsimp only; rw [show 2 * (j.val / 2) = j.val by omega, Nat.mod_eq_of_lt j.isLt])
          · dsimp only; rw [show 2 * (j.val / 2) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        · right; refine ⟨j.val / 2, ⟨by have := j.isLt; omega, ?_⟩, Fin.ext ?_⟩
          · convert hj using 1; exact Fin.ext (by dsimp only; rw [show 2 * (j.val / 2) + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt])
          · dsimp only; rw [show 2 * (j.val / 2) + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
    · intro a ha b hb hab; simp only [mem_coe, O', mem_filter, mem_range] at ha hb
      have := congrArg Fin.val hab; dsimp at this
      rw [Nat.mod_eq_of_lt (by omega : 2 * a + 1 < L), Nat.mod_eq_of_lt (by omega : 2 * b + 1 < L)] at this; omega
    · intro a ha b hb hab; simp only [mem_coe, E', mem_filter, mem_range] at ha hb
      have := congrArg Fin.val hab; dsimp at this
      rw [Nat.mod_eq_of_lt (by omega : 2 * a < L), Nat.mod_eq_of_lt (by omega : 2 * b < L)] at this; omega
  have hEO_ge : O'.card ≤ E'.card := by
    -- `E'` has the same card as `(if evCnt.card < odCnt.card then odCnt else evCnt)` by `+sh` shift on `Fin k`!
    have hE_eq : E'.card = if evCnt.card < odCnt.card then odCnt.card else evCnt.card := by
      by_cases hlt : evCnt.card < odCnt.card
      · simp only [hlt, ↓reduceIte]
        apply Finset.card_bij (fun i _ => (i + sh) % k)
        · intro i hi; simp only [E', odCnt, mem_filter, mem_range, mem_univ, true_and, inS', S', decide_eq_true_eq] at hi ⊢
          refine ⟨Nat.mod_lt _ (by omega), ?_⟩
          have h1 : p0 = 1 := by simp [p0, hlt]
          have hmod : (2 * ((i + sh) % k) + 1) % L = (2 * i + c) % L := by
            have hq : i + sh = k * ((i + sh) / k) + (i + sh) % k := (Nat.div_add_mod (i + sh) k).symm
            have hLk : L * ((i + sh) / k) = 2 * (k * ((i + sh) / k)) := by rw [show L = 2 * k by omega, Nat.mul_assoc]
            have : 2 * i + c = (2 * ((i + sh) % k) + 1) + L * ((i + sh) / k) := by omega
            rw [this, Nat.add_mul_mod_self_left]
          have h2i : (2 * i) % L = 2 * i := Nat.mod_eq_of_lt (by omega)
          simp only [h2i] at hi
          simp only [S, mem_filter, mem_univ, true_and]
          have hfin : (⟨(2 * ((i + sh) % k) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(2 * i + c) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
          rw [hfin]; exact hi.2
        · intro a ha b hb hab; simp only [E', mem_filter, mem_range] at ha hb
          have : ((a + sh) + (k - sh)) % k = ((b + sh) + (k - sh)) % k := by
            rw [Nat.add_mod, hab, ← Nat.add_mod]
          have hs : ∀ x < k, ((x + sh) + (k - sh)) % k = x := fun x hx => by
            rw [show x + sh + (k - sh) = x + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          rw [hs a ha.1, hs b hb.1] at this; exact this
        · intro j hj; simp only [odCnt, mem_filter, mem_range, decide_eq_true_eq] at hj
          refine ⟨(j + (k - sh)) % k, ?_, ?_⟩
          · simp only [E', mem_filter, mem_range, inS', S', decide_eq_true_eq]
            refine ⟨Nat.mod_lt _ (by omega), ?_⟩
            have h1 : p0 = 1 := by simp [p0, hlt]
            have h2m : (2 * ((j + (k - sh)) % k)) % L = 2 * ((j + (k - sh)) % k) :=
              Nat.mod_eq_of_lt (by have := Nat.mod_lt (j + (k - sh)) (by omega : 0 < k); omega)
            have hmod : ((2 * ((j + (k - sh)) % k)) % L + c) % L = (2 * j + 1) % L := by
              rw [h2m]
              have hq : j + (k - sh) = k * ((j + (k - sh)) / k) + (j + (k - sh)) % k := (Nat.div_add_mod _ k).symm
              have hle : (j + (k - sh)) / k ≤ 1 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
              · rw [h0, Nat.mul_zero, Nat.zero_add] at hq
                have : 2 * ((j + (k - sh)) % k) + c = (2 * j + 1) + L := by omega
                rw [this, Nat.add_mod_right]
              · rw [h1', Nat.mul_one] at hq
                have : 2 * ((j + (k - sh)) % k) + c = 2 * j + 1 := by omega
                rw [this]
            simp only [S, mem_filter, mem_univ, true_and] at hj
            refine ⟨mem_univ _, ?_⟩
            convert hj.2 using 2; exact Fin.ext hmod
          · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + (k - sh) + sh = j + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj.1]
      · simp only [hlt, ↓reduceIte]
        apply Finset.card_bij (fun i _ => (i + sh) % k)
        · intro i hi; simp only [E', evCnt, mem_filter, mem_range, mem_univ, true_and, inS', S', decide_eq_true_eq] at hi ⊢
          refine ⟨Nat.mod_lt _ (by omega), ?_⟩
          have h1 : p0 = 0 := by simp [p0, hlt]
          have hmod : (2 * ((i + sh) % k)) % L = (2 * i + c) % L := by
            have hq : i + sh = k * ((i + sh) / k) + (i + sh) % k := (Nat.div_add_mod (i + sh) k).symm
            have hLk : L * ((i + sh) / k) = 2 * (k * ((i + sh) / k)) := by rw [show L = 2 * k by omega, Nat.mul_assoc]
            have : 2 * i + c = 2 * ((i + sh) % k) + L * ((i + sh) / k) := by omega
            rw [this, Nat.add_mul_mod_self_left]
          have h2i : (2 * i) % L = 2 * i := Nat.mod_eq_of_lt (by omega)
          simp only [h2i] at hi
          simp only [S, mem_filter, mem_univ, true_and]
          have hfin : (⟨(2 * ((i + sh) % k)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(2 * i + c) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
          rw [hfin]; exact hi.2
        · intro a ha b hb hab; simp only [E', mem_filter, mem_range] at ha hb
          have : ((a + sh) + (k - sh)) % k = ((b + sh) + (k - sh)) % k := by
            rw [Nat.add_mod, hab, ← Nat.add_mod]
          have hs : ∀ x < k, ((x + sh) + (k - sh)) % k = x := fun x hx => by
            rw [show x + sh + (k - sh) = x + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
          rw [hs a ha.1, hs b hb.1] at this; exact this
        · intro j hj; simp only [evCnt, mem_filter, mem_range, decide_eq_true_eq] at hj
          refine ⟨(j + (k - sh)) % k, ?_, ?_⟩
          · simp only [E', mem_filter, mem_range, inS', S', decide_eq_true_eq]
            refine ⟨Nat.mod_lt _ (by omega), ?_⟩
            have h1 : p0 = 0 := by simp [p0, hlt]
            have h2m : (2 * ((j + (k - sh)) % k)) % L = 2 * ((j + (k - sh)) % k) :=
              Nat.mod_eq_of_lt (by have := Nat.mod_lt (j + (k - sh)) (by omega : 0 < k); omega)
            have hmod : ((2 * ((j + (k - sh)) % k)) % L + c) % L = (2 * j) % L := by
              rw [h2m]
              have hq : j + (k - sh) = k * ((j + (k - sh)) / k) + (j + (k - sh)) % k := (Nat.div_add_mod _ k).symm
              have hle : (j + (k - sh)) / k ≤ 1 := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
              · rw [h0, Nat.mul_zero, Nat.zero_add] at hq
                have : 2 * ((j + (k - sh)) % k) + c = 2 * j + L := by omega
                rw [this, Nat.add_mod_right]
              · rw [h1', Nat.mul_one] at hq
                have : 2 * ((j + (k - sh)) % k) + c = 2 * j := by omega
                rw [this]
            simp only [S, mem_filter, mem_univ, true_and] at hj
            refine ⟨mem_univ _, ?_⟩
            convert hj.2 using 2; exact Fin.ext hmod
          · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j + (k - sh) + sh = j + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hj.1]
    have hS_eo : evCnt.card + odCnt.card = W0 := by
      rw [← hcard]
      have hdisj : Disjoint (evCnt.image fun i => (⟨(2 * i) % L, Nat.mod_lt _ (by omega)⟩ : Fin L))
          (odCnt.image fun i => (⟨(2 * i + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [mem_image, evCnt, odCnt, mem_filter, mem_range] at hx1 hx2
        obtain ⟨i1, ⟨hi1, _⟩, rfl⟩ := hx1; obtain ⟨i2, ⟨hi2, _⟩, heq⟩ := hx2
        have := congrArg Fin.val heq; dsimp at this
        rw [Nat.mod_eq_of_lt (by omega : 2 * i1 < L), Nat.mod_eq_of_lt (by omega : 2 * i2 + 1 < L)] at this; omega
      have hunion : (evCnt.image fun i => (⟨(2 * i) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) ∪
          (odCnt.image fun i => (⟨(2 * i + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) = S := by
        ext j; simp only [mem_union, mem_image, evCnt, odCnt, mem_filter, mem_range, decide_eq_true_eq]
        constructor
        · rintro (⟨i, ⟨_, h⟩, rfl⟩ | ⟨i, ⟨_, h⟩, rfl⟩) <;> exact h
        · intro hj
          by_cases hev : j.val % 2 = 0
          · left; refine ⟨j.val / 2, ⟨by have := j.isLt; omega, ?_⟩, Fin.ext ?_⟩
            · convert hj using 1; exact Fin.ext (by dsimp only; rw [show 2 * (j.val / 2) = j.val by omega, Nat.mod_eq_of_lt j.isLt])
            · dsimp only; rw [show 2 * (j.val / 2) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
          · right; refine ⟨j.val / 2, ⟨by have := j.isLt; omega, ?_⟩, Fin.ext ?_⟩
            · convert hj using 1; exact Fin.ext (by dsimp only; rw [show 2 * (j.val / 2) + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt])
            · dsimp only; rw [show 2 * (j.val / 2) + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      change evCnt.card + odCnt.card = S.card
      rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
      · intro a ha b hb hab; simp only [mem_coe, odCnt, mem_filter, mem_range] at ha hb
        have := congrArg Fin.val hab; dsimp at this
        rw [Nat.mod_eq_of_lt (by omega : 2 * a + 1 < L), Nat.mod_eq_of_lt (by omega : 2 * b + 1 < L)] at this; omega
      · intro a ha b hb hab; simp only [mem_coe, evCnt, mem_filter, mem_range] at ha hb
        have := congrArg Fin.val hab; dsimp at this
        rw [Nat.mod_eq_of_lt (by omega : 2 * a < L), Nat.mod_eq_of_lt (by omega : 2 * b < L)] at this; omega
    split_ifs at hE_eq <;> omega
  -- `E'.card ≤ k / 2` because `E'` is independent in `C_k` (no two consecutive mod k):
  have hE_le : E'.card ≤ k / 2 := by
    have hdisj : Disjoint E' (E'.image fun i => (i + 1) % k) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_image] at hx2; obtain ⟨i, hi, rfl⟩ := hx2
      have := List.all_eq_true.mp hind_me i (List.mem_range.mpr (mem_range.mp (mem_filter.mp hi).1))
      rw [bit_of_sum_pow k _ i (mem_range.mp (mem_filter.mp hi).1),
          bit_of_sum_pow k _ ((i + 1) % k) (Nat.mod_lt _ (by omega))] at this
      have h1 := (mem_filter.mp hi).2; have h2 := (mem_filter.mp hx1).2
      simp [h1, h2] at this
    have hsub : E' ∪ (E'.image fun i => (i + 1) % k) ⊆ Finset.range k := by
      intro x hx; simp only [mem_union, mem_image, mem_range] at hx ⊢
      rcases hx with hx | ⟨i, _, rfl⟩
      · exact (mem_range.mp (mem_filter.mp hx).1)
      · exact Nat.mod_lt _ (by omega)
    have hcard_u := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, Finset.card_image_of_injOn] at hcard_u
    · omega
    · intro a ha b hb hab; simp only [mem_coe, E', mem_filter, mem_range] at ha hb
      have : (a + 1) % k = (b + 1) % k := hab
      have h1 : (a + 1) % k = if a + 1 < k then a + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show a + 1 = k by omega]; exact Nat.mod_self k
      have h2 : (b + 1) % k = if b + 1 < k then b + 1 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [show b + 1 = k by omega]; exact Nat.mod_self k
      rw [h1, h2] at this; split_ifs at this <;> omega
  -- Extract `ckSumMask k me mo ≤ bnd` from `hchk`:
  unfold checkExactD1 checkExactD1Se checkExactD1Single at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk E'.card (List.mem_range.mpr (by omega))
  have hcond : E'.card ≤ W0 ∧ W0 - E'.card ≤ E'.card := by omega
  simp only [hcond, and_self, ↓reduceIte, List.all_eq_true] at h1
  have hme_up : me ∈ indepUpTo k := by
    apply mem_indepUpTo k (fun i => inS' (2 * i))
    intro i hi ⟨h1, h2⟩
    have hchk_i := List.all_eq_true.mp hind_me i (List.mem_range.mpr (by omega))
    rw [bit_of_sum_pow k _ i (by omega), Nat.mod_eq_of_lt (by omega : i + 1 < k),
        bit_of_sum_pow k _ (i + 1) (by omega)] at hchk_i
    simp [h1, h2] at hchk_i
  have hmo_up : mo ∈ indepUpTo k := by
    apply mem_indepUpTo k (fun i => inS' (2 * i + 1))
    intro i hi ⟨h1, h2⟩
    have hchk_i := List.all_eq_true.mp hind_mo i (List.mem_range.mpr (by omega))
    rw [bit_of_sum_pow k _ i (by omega), Nat.mod_eq_of_lt (by omega : i + 1 < k),
        bit_of_sum_pow k _ (i + 1) (by omega)] at hchk_i
    simp [h1, h2] at hchk_i
  have hme_mem : me ∈ canonListCk k E'.card := by
    simp only [canonListCk, indepListCk, List.mem_filter, decide_eq_true_eq]
    exact ⟨⟨hme_up, hind_me, hpop_me⟩, hme_canon⟩
  have hmo_mem : mo ∈ indepListCk k (W0 - E'.card) := by
    simp only [indepListCk, List.mem_filter, decide_eq_true_eq]
    exact ⟨hmo_up, hind_mo, by rw [hpop_mo]; omega⟩
  have hck_le : ckSumMask k me mo ≤ bnd := by
    have := h1 me hme_mem mo hmo_mem
    simpa using this
  -- Relate `hsh_bound` RHS to `ckSumMask k me mo`:
  have hrhs_eq : 2 * L + ∑ t ∈ Finset.Icc 3 (L - 2),
      alphaCycRuns L (fun p =>
        let q := (p + L - t) % L
        let inS : ℕ → Bool := fun x => decide (⟨x % L, Nat.mod_lt _ (by omega)⟩ ∈ S')
        !( (inS (p + 1) && inS (q + 1)) ||
           (inS (p + L - 1) && inS (q + L - 2)) ||
           (inS p && inS (q + 2)) ||
           (inS (p + L - 2) && inS (q + L - 1)) )) = ckSumMask k me mo := by
    unfold ckSumMask
    congr 1
    · omega
    have hsum_list : ∀ (n : ℕ) (f : ℕ → ℕ), ((List.range n).map f).sum = (Finset.range n).sum f := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
    rw [hsum_list]
    apply Finset.sum_bij (fun t _ => t - 3)
    · intro t ht; simp only [mem_Icc, mem_range] at ht ⊢; omega
    · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
    · intro i hi; simp only [mem_range] at hi; exact ⟨i + 3, mem_Icc.mpr (by omega), by omega⟩
    · intro t ht; simp only [mem_Icc] at ht
      have ht3 : t - 3 + 3 = t := by omega
      rw [ht3]; congr 1; funext p
      simp only [hinMask_eq, inS', show L = 2 * k from hL]
  exact le_trans hsh_bound (hrhs_eq.trans_le hck_le)

lemma validEC_21_35 (hCC : CrossAndChordEngines) (m : ℕ) (hm1 : 21 ≤ m) (hm2 : m ≤ 35) :
    ValidECBound eC21_35 m := by
  intro d hd1 hdhi; dsimp only; intro G hG hxy hyx hmid
  let L := m + d
  let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
  -- Pullback `G` to `Fin L ⊕ Fin L` for `eCSharp`:
  let G0 : SimpleGraph (Fin L ⊕ Fin L) :=
    G.comap (Sum.map (fun i : Fin L => (⟨i.val, by omega⟩ : Fin (L + 1))) id)
  have hG0 : ∀ u v, G0.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
    intro u v huv; cases u <;> cases v <;> simp [G0] at huv ⊢
    · exfalso; have := hG _ _ huv; simp at this
    · exfalso; have := hG _ _ huv; simp at this
  have hmid0 : ∀ k, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G0) := by
    intro k hk1 hk2 ⟨e⟩
    have hinj : Function.Injective (Sum.map (fun i : Fin L => (⟨i.val, by omega⟩ : Fin (L + 1))) (id : Fin L → Fin L)) :=
      Sum.map_injective.mpr ⟨fun a b h => Fin.ext (by simpa using congrArg Fin.val h), Function.injective_id⟩
    exact hmid k hk1 hk2 ⟨⟨⟨_ ∘ e, fun {a b} h => e.toHom.map_rel' h⟩, hinj.comp e.injective⟩⟩
  have heSharp : (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤
      eCSharp m d := hCC.2.1 m d (by omega) hd1 G0 hG0 hxy hyx hmid0
  have hchord : (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤
      chordBound m d S.card := by
    unfold chordBound
    by_cases hd_1 : d = 1
    · subst hd_1; simp only [↓reduceIte]
      exact le_min heSharp (hCC.2.2.1 m (by omega) G hG hxy hyx (hmid m (le_refl m) (by omega))).2
    · by_cases hd_2 : d = 2
      · subst hd_2; simp only [hd_1, ↓reduceIte]
        exact le_min heSharp (hCC.2.2.2.1 m (by omega) G hG hxy hyx
          (hmid m (le_refl m) (by omega)) (hmid (m + 1) (by omega) (by omega)))
      · simp only [hd_1, hd_2, ↓reduceIte]; exact heSharp
  unfold eC21_35
  split_ifs with h1 h2 h3 h4 h5 h6
  · rcases h1 with ⟨rfl, rfl, hS⟩
    exact exact_d1_of_check (k := 11) (by omega) rfl (by omega) exact_d1_21_10 hCC G hG hxy hyx
      (hmid 21 (le_refl 21) (by omega)) hS
  · rcases h2 with ⟨rfl, rfl, hS⟩
    exact exact_d1_of_check (k := 12) (by omega) rfl (by omega) exact_d1_23_8 hCC G hG hxy hyx
      (hmid 23 (le_refl 23) (by omega)) hS
  · rcases h3 with ⟨rfl, rfl, hS⟩
    exact exact_d1_of_check (k := 12) (by omega) rfl (by omega) exact_d1_23_9 hCC G hG hxy hyx
      (hmid 23 (le_refl 23) (by omega)) hS
  · rcases h4 with ⟨rfl, rfl, hS⟩
    exact exact_d1_of_check (k := 12) (by omega) rfl (by omega) exact_d1_23_10 hCC G hG hxy hyx
      (hmid 23 (le_refl 23) (by omega)) hS
  · rcases h5 with ⟨rfl, rfl, hS⟩
    exact exact_d1_of_check (k := 12) (by omega) rfl (by omega) exact_d1_23_11 hCC G hG hxy hyx
      (hmid 23 (le_refl 23) (by omega)) hS
  · rcases h6 with ⟨rfl, rfl, hS⟩
    exact exact_d1_of_check (k := 12) (by omega) rfl (by omega) exact_d1_23_12 hCC G hG hxy hyx
      (hmid 23 (le_refl 23) (by omega)) hS
  · exact hchord



lemma eC21_35_le_eCSharp (m d W : ℕ) (hm1 : 21 ≤ m) (hm2 : m ≤ 35) :
    eC21_35 m d W ≤ eCSharp m d := by
  unfold eC21_35 chordBound
  split_ifs with h1 h2 h3 h4 h5 h6
  · rcases h1 with ⟨rfl, rfl, rfl⟩; decide
  · rcases h2 with ⟨rfl, rfl, rfl⟩; decide
  · rcases h3 with ⟨rfl, rfl, rfl⟩; decide
  · rcases h4 with ⟨rfl, rfl, rfl⟩; decide
  · rcases h5 with ⟨rfl, rfl, rfl⟩; decide
  · rcases h6 with ⟨rfl, rfl, rfl⟩; decide
  · exact Nat.min_le_left _ _
  · exact Nat.min_le_left _ _
  · exact le_refl _


end H4R1H1

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro hCC m hm1 hm2
  exact ⟨H4R1H1.validEC_21_35 hCC m hm1 hm2,
    fun d W _ _ _ => H4R1H1.eC21_35_le_eCSharp m d W hm1 hm2⟩
