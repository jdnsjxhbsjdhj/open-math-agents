import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1

namespace H12ValidEC_13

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

def eC12_13 (m d W0 : ℕ) : ℕ :=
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
def ck_13_1_3_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(19,[],[([18,62,87],[23241,10697,3251]),([32,56],[10]),([4,19],[4]),([57,184,40],[4817,17361,9131]),([71,41],[4427]),([70,183],[16969]),([102,48],[10]),([168,10],[10]),([77,92],[4]),([107,122],[4]),([137,152],[4]),([116,49,101],[10,2,3643]),([147,93],[10]),([162,108],[10]),([177,123],[10]),([132,22],[19321]),([117,100,35],[6779,19321,1683]),([161,94],[10]),([176,109],[10]),([146,23],[19321]),([5,21],[11005]),([84,63],[15011]),([78,99,114],[16969,16969,4]),([130,50,115],[10,2,3643]),([131,36],[19321]),([98,64],[15011]),([6,83],[10]),([79,113,128],[16969,16969,4]),([97,7],[12]),([186,54,67,171],[10,10,2,16187,3643,11875]),([167,25],[12]),([11,153],[10]),([192,138],[10]),([124,8],[12]),([111,96],[2]),([189,112],[12]),([174,39],[19323]),([154,53,169],[15011,4,11873]),([172,66,157],[10,2,11875]),([187,81],[10]),([144,51,129],[10,2,3643]),([191,24],[11005]),([139,65,143],[15011,2465,11875]),([140,52,155],[15011,4,11873]),([170,38,82],[10,22849,2075]),([158,95],[12]),([188,125],[12]),([175,160],[2]),([110,173],[10]),([145,37],[19321]),([156,141],[2]),([126,190],[10]),([9,142],[23633]),([80,127],[16969])]),
  (35,[],[([19,62,77],[23269,23269,4]),([5,85,102],[12,22093,12685]),([33,18],[2]),([47,32,101],[2,12,10727]),([117,63],[10]),([57,41,42],[17389,2,4]),([72,54],[17389]),([71,40,2],[17389,3279,12]),([185,97,170],[22879,2,16999]),([55,183,6],[10,14647,10333]),([70,20],[12]),([84,184],[16999]),([168,10],[10]),([122,107],[2]),([137,152],[4]),([131,64],[10]),([49,78,129],[24839,12,11903]),([92,114],[16997]),([98,22],[12]),([115,36,65],[1711,12,24839]),([132,50,113],[19351,6805,10]),([145,95],[12]),([162,108],[10]),([177,123],[10]),([147,23],[19349]),([93,128],[16997]),([176,109],[10]),([187,68],[10]),([11,153],[10]),([138,9],[12]),([192,25],[11005]),([154,39,172],[12,2495,12293]),([167,67],[15037]),([175,125],[12]),([188,7],[4]),([173,80],[10]),([110,160],[10]),([169,24],[10]),([190,79],[11117]),([126,37,144],[12,2495,12293]),([191,124],[10]),([139,140],[4]),([116,111],[5237]),([8,127],[12]),([112,130],[2495]),([146,51],[19351]),([161,38],[19351]),([143,94],[22879]),([157,81,142],[12,2,3279]),([189,96],[10]),([159,66],[10]),([155,53,174],[12,10333,14647]),([156,141],[2]),([158,52],[10])]),
  (67,[],[([20,77,92],[23297,23297,4]),([62,47],[2]),([132,78],[10]),([137,122],[2]),([146,79],[10]),([64,3],[1345]),([57,42,33],[2,12,11539]),([129,66],[12]),([177,123],[10]),([6,102,21],[22121,4,1737]),([34,84,117],[10,10755,2915]),([68,53],[2]),([107,50,131],[4483,10,12323]),([32,2,56,115],[21337,10,10755,12,18201,2915]),([48,63,19],[4,4341,16633]),([71,41],[17417]),([72,55],[17417]),([85,40],[17417]),([99,184],[18593]),([87,69],[17419]),([116,7],[17809]),([86,54],[17417]),([98,183],[17025]),([185,111,170],[22907,2,17027]),([186,67],[10]),([168,10],[10]),([65,128,145],[10,12,12715]),([112,23],[12]),([130,8,93],[17809,12,11147]),([160,80],[10]),([143,37,94],[10,171,24865]),([147,51,127],[19379,6833,10]),([108,142],[17025]),([152,24],[14925]),([162,38],[19379]),([126,125],[2]),([144,9,159],[17809,4,23689]),([138,153],[4]),([190,110],[10]),([174,81],[10]),([155,140],[2]),([139,124],[2]),([191,167],[12]),([157,95],[171]),([175,39],[19377]),([172,11],[17809]),([188,82],[10]),([169,154],[2]),([192,25],[11005]),([189,109],[10]),([176,161],[2]),([141,52],[12]),([158,173],[4])]),
  (131,[],[([21,92,107],[23325,23325,4]),([77,62],[2]),([147,93],[10]),([7,117,22],[22149,4,1765]),([35,98,132],[10,10783,2943]),([57,42,129],[2,13133,8039]),([32,47],[4]),([63,48],[2]),([66,51],[2]),([144,64],[10]),([72,18,87],[10,4,983]),([81,96],[4]),([168,10],[10]),([172,53],[10]),([11,153],[10]),([49,116,20],[12,4341,8429]),([82,67],[2]),([102,78,187],[12,4901,6469]),([143,80],[12]),([65,3],[1373]),([158,52],[10]),([173,25,40],[9213,1767,4]),([86,55],[17445]),([99,2],[3335]),([113,41],[4511]),([85,70,131],[2,13133,8039]),([33,79],[23327]),([34,71],[10]),([56,100,185],[24111,10,4901]),([4,68,101],[10,983,24109]),([83,130],[2941]),([186,54],[10]),([69,171],[10]),([112,183],[17053]),([122,137],[4]),([152,24,176],[14925,10,14701]),([161,94],[10]),([159,38,109],[9215,12,24893]),([157,108,123,142],[7647,22935,2,4,3333,17055]),([145,9,160],[17837,4,23717]),([162,138],[12]),([177,39],[19407]),([192,154],[12]),([141,126],[2]),([167,95],[15093]),([175,125],[12]),([169,184],[4]),([190,170],[6863]),([156,124,174],[22935,12743,10]),([155,140],[2])]),
  (73,[],[([132,78,117],[10,2,3703]),([137,122],[2]),([168,40,183],[12,4,11845]),([177,123],[10]),([42,18,2],[12,3221,6357]),([56,86,185],[24871,10,4873]),([62,92,47],[23303,2,1351]),([48,63,102],[4,12,3703]),([87,5,68,186],[4873,17417,4873,9191,2,12327]),([101,34],[10]),([84,99,21],[4,12,1653]),([6,50,114],[11061,23605,3221]),([3,57,70],[12,12,16247]),([17,55],[10]),([20,97],[10]),([98,26],[4481]),([115,65,130],[12,4,3703]),([107,36,128],[4481,17025,12237]),([129,66,79,144],[12,12,4,16247,3703,11935]),([146,109],[12]),([143,67,80,158],[12,12,4,16247,3703,11935]),([147,127,37],[6833,19377,85]),([162,24],[19377]),([108,93,142],[2,17025,11929]),([160,110],[12]),([7,51],[11061]),([126,125],[2]),([157,81,172],[12,4,11935]),([11,82,169],[11145,12,16941]),([188,95,173],[10,2,11935]),([49,23],[24389]),([112,69],[4487]),([111,8],[12]),([131,94,141],[12,14281,19775]),([161,38],[19377]),([171,39,52,156],[10,10,2,16157,3613,11845]),([152,10],[12]),([154,9],[10]),([190,153],[12]),([138,175],[10])]),
  (137,[],[([147,93],[10]),([168,40,183],[12,4,11845]),([77,131,20],[12,4397,8429]),([42,18,85,2],[12,11179,3221,12,6357,4901]),([56,100,185],[24899,10,4901]),([62,33,72,116],[4397,8827,12,3613,10781,13133]),([87,4],[4901]),([63,107,48],[23331,2,1379]),([49,64],[4]),([101,68,83],[17445,17445,4]),([115,35],[10]),([98,113,22],[4,12,1653]),([3,128,51],[22149,9605,85]),([17,55,57],[10,10669,2829]),([7,92],[9605]),([84,69,187],[15883,10,3731]),([21,111,132],[10,10781,2941]),([70,6,186],[3731,10,21763]),([102,82],[17445]),([112,26],[4509]),([129,66],[12]),([171,39,52,156],[10,10,2,16157,3613,11845]),([154,9],[10]),([157,38,142],[10,2,3613]),([11,96,169],[11173,12,3333]),([79,108,159],[24899,12,11963]),([145,24,95],[1765,12,24893]),([122,37,146],[4509,10,12349]),([8,124],[10]),([50,141],[11845]),([126,125],[2]),([143,67],[12]),([161,94],[10]),([175,138],[12]),([162,80],[19411]),([189,109],[10]),([139,10],[12]),([140,25,155],[12,4,3613]),([170,53],[7533]),([173,158],[2])]),
  (265,[],[([87,72,33],[2,10,1653]),([92,107,77],[4,2,16695]),([162,108],[10]),([168,40,183],[12,4,11845]),([96,117,132],[24137,8065,4]),([159,122,137],[7679,22967,4]),([176,109],[10]),([8,127,142,23],[12,23605,4,4,1653,10]),([3,57,18],[12,4,1653]),([17,2,47],[2,23213,5573]),([42,20,99,114],[23751,11207,11207,12237,12237,4]),([56,26],[4397]),([64,49],[2]),([50,130,147],[12,22183,12775]),([22,7],[2]),([94,5],[1401]),([62,86,4,145],[10,21393,10815,17725,2975,18257]),([101,34],[10]),([84,21],[12]),([85,63],[22821]),([70,69],[2]),([78,93,102],[4,10,4151]),([98,55],[7287]),([116,82,97],[17473,17473,4]),([143,67],[12]),([112,68,83],[15911,15911,4]),([115,65,186],[12,4929,6497]),([129,36],[10]),([126,125],[2]),([188,95],[10]),([146,161,9],[4,17865,17865]),([80,123,160],[24927,12,10]),([171,39,52,156],[10,10,2,16157,3613,11845]),([154,153],[2]),([185,53,170],[10,2,11845]),([174,11],[17865]),([192,138],[10]),([173,25,110],[19293,12,24921]),([190,51],[11061])]),
  (273,[],[([162,108],[10]),([168,10],[10]),([32,86,17],[12,2,8345]),([42,184,57],[10,4,897]),([92,146,21],[12,4425,8457]),([102,48,5],[10,4929,7169]),([154,26,9],[12,10,14729]),([56,19,41,99],[12,15793,11209,18929,12,24137]),([70,3,35],[10,12385,13553]),([78,107,115],[23361,10,19049]),([64,131,122],[12,9641,233]),([100,47,63],[11993,12,12777]),([77,87,34],[8857,4425,1681]),([18,51,66],[23353,23353,4]),([4,71],[12]),([116,79,97],[12,17473,19041]),([130,50],[10]),([36,65,142],[24809,12,11873]),([117,7,188],[4929,4929,2]),([22,125,147],[10,10809,2969]),([98,113,69],[4,7289,7289]),([8,127,143],[12,23633,12657]),([84,23,83],[14737,2,19441]),([112,82],[15913]),([126,183],[17081]),([158,52],[10]),([129,54,186],[10025,18649,12]),([144,81],[12]),([172,53],[10]),([190,123,153],[10,12,19825]),([94,137,161],[2193,12,10]),([156,25],[1681]),([160,110],[12]),([187,40,175],[19321,20225,3753]),([95,155,138],[16969,2193,22961]),([171,39],[10])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_13_1_3_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(529,[],[([102,87,78],[2,12,11629]),([107,122,92],[4,2,16725]),([168,183,10],[4,10,10445]),([177,162,153],[2,12,5349]),([110,132,147],[24165,8093,4]),([100,6,21],[17753,1681,4]),([109,62,77],[1437,16725,4]),([174,137,152],[7709,22997,4]),([170,11,26],[17753,1681,4]),([65,36],[15793]),([79,113,129],[16969,10,12657]),([56,19,41],[12,15793,18929]),([70,3],[10]),([32,86,17],[12,2,8345]),([42,184,57],[10,4,897]),([18,69,47,157],[10,23241,10837,15401,2997,22997]),([4,52,67],[9661,9661,4]),([9,24],[4]),([23,8],[2]),([53,167,176],[19713,23781,2605]),([172,66,83],[10,12,19069]),([191,124],[10]),([116,101,5],[2,4957,17753]),([154,169,192],[4,10,10445]),([98,22],[12]),([35,108,64],[23381,24809,6533]),([49,34],[2]),([114,51],[12]),([144,82,97],[6133,6133,4]),([140,139],[2]),([175,95],[10]),([189,96],[10]),([112,71],[24565]),([158,143],[2]),([48,99,145],[11873,22213,13189]),([117,93],[12]),([130,80,187],[12,4957,6525])])]
def ck_13_1_3_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_13_1_3_c0 ++ ck_13_1_3_c1
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_13_1_3_ok : ckAllOrbitsOk 13 1 3 83 ck_13_1_3_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_13_1_4_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(51,[],[([32,101,62],[10727,23269,7563]),([18,41],[8765]),([57,40,184],[17361,4817,12267]),([71,102],[13077]),([70,183],[16969]),([19,63],[24809]),([5,98],[12]),([84,187],[10]),([117,49],[19323]),([168,10],[10]),([122,107],[2]),([137,152],[4]),([162,108],[10]),([177,123],[10]),([176,109],[10]),([92,113],[16969]),([147,23],[19349]),([132,114,22],[6807,19321,1681]),([6,64,112],[11089,12,19743]),([131,36,94],[19321,12,2103]),([161,24],[19349]),([124,8],[12]),([111,78,115],[15037,2465,10]),([189,96],[10]),([146,128,37],[6807,19349,1683]),([116,50,7,79],[1711,17783,12,7169,2075,11117]),([93,127],[16969]),([138,9],[12]),([145,51,130],[19323,2,3671]),([125,65,126],[15009,4,19743]),([190,110],[10]),([139,66,140],[15009,4,19743]),([191,80,143],[11117,23633,10]),([129,38,142],[1683,14227,3643]),([160,52,141],[19351,6805,10]),([159,144],[2]),([175,25],[19349]),([95,155],[16969]),([174,156,39],[6807,19349,1683]),([97,54,81,170],[4455,4461,16999,16215,3251,11901]),([188,169],[6805]),([173,53,158],[19323,2,3671]),([167,67,171],[15037,2465,11875]),([11,153],[10]),([154,172],[2495]),([157,192],[17753])]),
  (147,[],[([18,65,129],[23325,10781,3251]),([21,107,117,132],[23325,10781,10781,3341,3341,4]),([77,62,101],[2,10,11875]),([32,56],[10]),([63,78],[4]),([4,64,71],[9607,12,4117]),([35,98],[10]),([7,22],[4]),([49,99],[10]),([57,184,40],[4817,17361,9131]),([113,41],[4511]),([70,130],[2943]),([102,187,82],[4901,17445,9221]),([116,83],[6079]),([112,183],[17053]),([147,93],[10]),([186,54,67,171],[10,10,2,16187,3643,11875]),([168,10],[10]),([144,81,94,159],[12,12,4,16277,3733,11965]),([158,52,143],[10,2,3643]),([161,124],[12]),([172,53,66,157],[10,10,2,16187,3643,11875]),([122,51,142],[4511,17053,11875]),([8,108,146],[11173,23717,3341]),([126,24],[12]),([139,140],[4]),([152,137],[2]),([191,167],[12]),([189,96,109,174],[10,10,2,16277,3733,11965]),([155,95,170],[22849,4,11959]),([11,153],[10]),([80,160,145],[12,3733,2]),([175,125],[12]),([169,138],[22933]),([154,9],[10]),([192,25,177],[11005,2,14701])]),
  (275,[],[([18,66,143],[23353,10809,3251]),([22,107,122],[23353,23353,4]),([32,87,56],[10699,10,5995]),([162,108],[10]),([8,127,147],[12,22177,12769]),([57,184,40],[4817,17361,9131]),([158,52,65],[10,10,16187]),([71,115,4],[24929,10,4931]),([78,100,35],[16971,4425,1683]),([64,99,131],[3249,12,13161]),([36,21,79],[2,2073,2073]),([92,77,146],[2,12,10817]),([50,23,63],[24417,16187,16185]),([113,41,5],[15907,3369,14617]),([70,102],[24139]),([48,97,117],[19713,1017,24139]),([112,82],[15913]),([116,84,83],[17475,17475,2]),([130,187],[18649]),([126,183],[17081]),([19,94,144],[5715,10809,10]),([172,53,157],[10,2,3643]),([186,54,67,171],[10,10,2,16187,3643,11875]),([168,10],[10]),([188,139,173],[22969,2,17089]),([176,109],[10]),([137,152],[4]),([167,25,191],[12,10,14729]),([140,123],[15123]),([9,138],[10]),([190,110],[10]),([160,39,175],[1795,4,12377]),([81,96],[4])]),
  (531,[],[([18,62,87],[23241,10697,3251]),([102,48],[10]),([32,157,56],[10839,10,6135]),([107,122,92],[4,2,16725]),([23,147,162],[10837,10837,4]),([177,123],[10]),([110,95],[2]),([172,66,53],[10,10,24419]),([9,141,67],[12,11089,113]),([174,137,152],[7709,22997,4]),([175,11],[17893]),([57,35,114,129],[23781,11237,11237,12267,12267,4]),([79,36],[4425]),([65,80],[4]),([4,19,64],[4,13583,13583]),([37,22,145],[2,14617,14617]),([51,24,126],[24417,19715,10]),([71,184,40],[18537,5993,9131]),([109,6],[1429]),([77,101,5,160],[10,21421,10845,17753,3005,18285]),([99,49,78],[12,22849,2075]),([100,117,132],[10307,24173,4]),([93,108],[4]),([116,70],[17503]),([127,84,41],[15941,15935,4427]),([113,98,131],[2,10305,24167]),([111,96],[2]),([189,82],[9277]),([158,83],[6133]),([130,97],[17501]),([144,187],[18677]),([140,183],[17109]),([186,54,171],[10,2,3643]),([188,153,173],[22997,2,17117])]),
  (99,[],[([137,122],[2]),([177,123],[10]),([132,50,117],[19351,2,3699]),([107,127],[16997]),([168,68,183],[15039,4,11901]),([11,153],[10]),([47,62,32],[4,2,16605]),([57,42,33],[2,12,11539]),([72,55,63],[17417,563,20553]),([19,102,2],[10725,21337,22513]),([20,41],[18957]),([71,40],[17389]),([84,77],[15039]),([85,184],[18565]),([6,78,112],[11117,12,19771]),([98,116],[2495]),([115,7,130],[17781,4,23661]),([185,111,170],[22907,2,17027]),([147,93,128],[10,6835,16997]),([162,24],[19377]),([138,9],[12]),([152,10],[12]),([64,125,23],[19741,24445,14925]),([129,8,79],[17781,12,11145]),([190,110],[10]),([146,37,109],[19349,12,2131]),([131,94,51],[12,1739,4455]),([108,141],[16997]),([126,65,80],[15039,15039,4]),([143,38,67],[1711,12,24839]),([160,52,145],[19351,2,3699]),([161,124],[12]),([139,140],[4]),([191,144],[23661]),([176,25],[19377]),([167,81],[15065]),([171,95,156],[7619,2,16997]),([157,39,172],[1711,4,12293]),([175,53,155],[19379,6833,10]),([66,142,159],[10,12,12715]),([174,189],[4]),([192,154],[12]),([158,169],[14253])]),
  (291,[],[([162,108,147],[10,2,3763]),([19,62,77],[23269,23269,4]),([22,65,80],[24837,24837,4]),([92,132,49,114],[10819,4455,16997,8459,6807,7683]),([78,93],[4]),([117,188,96],[4929,17473,9251]),([131,97,116],[6107,2,24137]),([173,67],[10]),([5,85,79],[12,9635,617]),([50,113,130],[10,12,12685]),([36,112],[10]),([33,70,144],[10,10811,2971]),([64,23],[24445]),([8,122,127],[9633,12,3361]),([159,109,174],[12,4,11995]),([47,101,18],[12,4341,8373]),([145,95,160],[12,4,3763]),([72,54],[17389]),([57,42,41],[2,17389,2]),([71,40,2],[17389,3279,12]),([185,139,170],[22963,2,17083]),([176,152],[12]),([32,55,143],[8765,10811,8065]),([84,183],[16997]),([126,184],[17083]),([187,68],[10]),([168,10],[10]),([137,52,161],[4539,10,12379]),([157,39,172],[1711,4,12293]),([53,155,138,175],[10,2187,12379,22961,12769,10]),([154,9],[10]),([190,123,110],[10,10,24539])]),
  (547,[],[([177,162,153],[2,12,5349]),([19,62,158],[23269,10837,22999]),([23,66,81],[24837,24837,4]),([171,137,40],[7703,1711,24557]),([175,11],[17893]),([168,183,10],[4,10,10445]),([173,80,97],[10,12,19069]),([9,122,141],[9661,12,3389]),([33,70,102],[10,10727,2887]),([47,101,18],[12,4341,8373]),([110,192,169],[14767,16997,6917]),([54,176,188],[3783,14647,14375]),([67,24,170],[15821,11903,14533]),([152,94,109],[4575,4575,4]),([191,124],[10]),([167,96,123],[4575,15149,16335]),([154,41,6],[4567,17119,14645]),([131,111,146],[17501,4,2999]),([140,2],[17109]),([174,53],[19351]),([172,157],[2]),([68,144,187],[8093,12,18677]),([185,50],[13581]),([189,132,22],[1037,11005,4959]),([37,113,130],[10,3669,12685]),([126,55],[15935]),([71,42,114],[15823,11239,24167]),([32,63],[23271]),([51,36],[2]),([57,72],[4]),([79,128],[3277]),([93,78],[2]),([49,20,92],[4341,2103,2101])]),
  (195,[],[([57,42,33],[2,12,11539]),([62,77,47],[4,2,16635]),([65,3],[1373]),([68,53],[2]),([147,51,132],[19379,2,3727]),([66,142,159],[10,12,12715]),([122,137],[4]),([168,82,183],[15067,4,11929]),([67,156,173],[10,12,12715]),([11,153],[10]),([172,25,40],[9185,1739,4]),([143,93,108],[7619,22907,4]),([152,24,176],[14925,10,14701]),([162,52,141],[19407,6861,10]),([161,38,124],[19377,12,2159]),([158,10,95],[17809,12,11173]),([157,94,109],[7619,22907,4]),([167,81,174],[15065,2549,12]),([144,9],[17809]),([154,39],[12]),([171,69],[12]),([177,123],[10]),([192,138],[10]),([191,140],[12]),([80,130],[10]),([155,145],[20161]),([160,169],[14309]),([175,125],[12]),([54,86],[24081]),([190,126],[12]),([170,55],[12]),([139,79,146],[15065,2549,12]),([8,41],[19405]),([189,92,112],[11145,12,19799]),([98,2],[17025]),([99,117],[12713]),([129,32,56],[8431,6079,10]),([20,116,131],[10781,10781,4]),([21,78],[24865]),([7,184],[6835]),([34,71],[10]),([85,48],[12]),([185,63],[5657]),([64,72],[4119])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_13_1_4_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(579,[],[([62,77,47],[4,2,16635]),([177,162,123],[2,10,1833]),([67,3],[1429]),([57,42,33],[2,12,11539]),([172,11],[17809]),([20,102,92],[10753,23297,12417]),([132,147,108],[4,12,1833]),([23,80,95],[24865,24865,4]),([65,128,50,115],[10,2,10,12025,24569,1833]),([93,129],[3307]),([107,131],[10]),([146,189,110],[18677,6133,9281]),([6,94,99],[9663,12,4173]),([174,111,124],[12,12,16337]),([188,145,82],[22205,10,10053]),([37,144,159],[12323,12323,4]),([34,19],[2]),([48,63,72],[4,10,4091]),([51,66],[4]),([160,84],[10055]),([9,137,141],[9661,12,3389]),([171,69],[12]),([87,68],[17417]),([116,56,71],[9971,20945,4]),([158,173,10],[4,17809,17809]),([168,167,40],[2,12,4567]),([186,41],[1739]),([64,32,86],[16635,17905,12]),([79,24,126],[24473,19771,10]),([191,140],[12]),([85,2],[3307]),([127,55],[17501]),([157,81],[12]),([98,183],[17025])]),
  (387,[],[([57,42,143],[2,13161,8067]),([67,52],[2]),([158,65],[10]),([162,108],[10]),([32,47],[4]),([77,92,187],[4,21393,1373]),([81,66],[2]),([172,53],[10]),([157,68],[12]),([82,116,131],[2941,8065,4]),([102,48],[10]),([72,18,87],[10,4,983]),([62,70,186],[8823,21365,10]),([63,4,78],[21395,4,5687]),([80,33,130],[16691,10,10809]),([173,25,40],[9213,1767,4]),([168,96,183],[15095,4,11957]),([11,153],[10]),([71,144,56],[13161,2,10027]),([137,152],[4]),([177,123,156],[10,6891,17053]),([171,39,138],[10,22963,2185]),([159,10,109],[17837,12,11201]),([192,154],[12]),([167,95,175],[15093,2577,12]),([176,139],[12]),([174,94,155],[10,21757,11957]),([185,64,49],[5685,13553,2]),([83,101,132],[24109,8065,13163]),([69,54,100],[2,24109,24109]),([86,3,79],[4901,619,5713]),([85,2,35],[4901,12,13555]),([145,9,160],[17837,4,23717]),([34,55],[8821]),([170,161],[20219]),([140,8,41],[10,4539,19405]),([21,93],[23353]),([99,146],[13161]),([22,107],[23353]),([112,147],[2971])]),
  (153,[],[([56,26,183],[4397,16941,12237]),([42,18],[12]),([63,107,132],[23331,10787,3341]),([77,101],[10]),([17,51,113,128],[23325,10781,10781,3221,3221,4]),([3,70],[12]),([102,6,82,187],[4901,17445,4901,9221,2,12357]),([116,35],[19293]),([98,22,83],[12,15883,19413]),([7,50],[11089]),([4,84],[12]),([21,111],[10]),([49,64],[4]),([112,186],[17059]),([115,189],[17753]),([147,93],[10]),([168,10],[10]),([154,39,169],[12,4,11845]),([161,94,146],[10,2,3733]),([122,37,142],[4509,17053,12237]),([126,24,141],[12,4,3613]),([8,66,124],[11089,10,2163]),([129,69],[6077]),([139,52],[14981]),([140,25,38,155],[12,12,4,16157,3613,11845]),([152,108],[15093]),([137,80,159],[4517,17061,12357]),([191,143],[23633]),([158,95,173],[12,4,11965]),([176,81],[19411]),([144,160,109],[12747,203,205]),([145,9],[17837]),([162,138],[12]),([175,125],[12]),([123,156],[17053]),([171,40],[1681]),([167,53,170],[15009,2437,11845]),([11,96],[11173])]),
  (281,[],[([56,26,183],[4397,16941,12237]),([42,99,18],[11207,12,3367]),([64,107,122],[23359,23359,4]),([168,10],[10]),([162,108],[10]),([17,52,127,142],[23353,10809,10809,3221,3221,4]),([3,21,47,86],[2585,9493,22065,16157,3613,11845]),([78,115,147],[10,10817,2977]),([8,23],[4]),([70,7,186],[3759,10,21791]),([22,51,125],[24809,10,19685]),([50,65],[4]),([36,63,130],[16185,14589,12]),([92,77,146],[2,12,10817]),([129,5],[18649]),([102,34,87],[19293,2,3641]),([117,96],[17473]),([116,82,97],[17473,17473,4]),([112,83],[15911]),([126,187],[17089]),([84,4],[10]),([98,69,188],[15911,10,3759]),([94,123,174],[24929,12,11993]),([190,9],[4]),([154,39,169],[12,4,11845]),([11,170,40],[23633,11061,1653]),([171,110],[15129]),([140,25,38,155],[12,12,4,16157,3613,11845]),([160,81,175],[1801,4,12383]),([95,158,138],[10,2193,22967]),([159,109],[12]),([177,153],[12]),([157,172],[4])]),
  (585,[],[([168,183,10],[4,10,10445]),([177,162,123],[2,10,1833]),([171,52,39,156],[10,10,2,24389,11845,3613]),([174,94,81,159],[10,10,2,24479,11935,3703]),([191,176,124,137],[2,10,10,1833,7713,16337]),([107,128,21],[17025,4481,9101]),([42,18,2],[12,3221,6357]),([56,86,185],[24871,10,4873]),([51,66,144],[4,12,3703]),([62,47,92],[2,23303,5663]),([48,63,102,115],[4,12,12,3703,7713,16337]),([65,50],[2]),([6,99,112],[12,12,16337]),([3,70,57],[12,12,24479]),([17,141,53],[10837,23381,85]),([20,5,95],[2,23381,5741]),([9,24,147],[4,22205,3781]),([23,8,139],[2,10,7713]),([87,68,186],[17417,4873,12327]),([129,79],[12]),([143,37],[10]),([84,26],[15849]),([98,97],[2]),([101,34,131],[10,24961,1043]),([93,108],[4]),([126,110,189],[15945,3401,12417]),([160,111],[6133]),([188,82,173],[10,2,3703])]),
  (1097,[],[([122,176,23],[12,4481,8513]),([192,138,11],[10,4,7337]),([42,18,2,127],[12,3221,11263,6357,287,1065]),([56,185,86],[10,24871,953]),([62,102,117],[10759,10759,4]),([48,158,115],[22239,12,4605]),([6,21,99,114],[4,12,23605,3613,12,4]),([20,97,5,70],[10,2,10,11935,24479,1743]),([3,57,47],[12,9493,85]),([17,55,155,170],[10,10865,10865,3025,10,4]),([143,67,80],[12,12,16247]),([84,34],[12]),([101,130,145],[24989,24989,4]),([87,63,186],[12,4873,6441]),([98,142],[24989]),([157,38,51],[10,10,16157]),([160,93,125],[10,6161,19769]),([108,132],[10]),([140,25,183],[12,3417,12]),([146,109,189],[12,4985,12]),([154,9],[10]),([107,161,36],[12,4481,8513]),([65,49,78],[21853,16247,11151]),([129,66],[12]),([94,137],[9701]),([10,168],[12]),([52,171],[12])]),
  (1161,[],[([77,131,20],[12,4397,8429]),([87,33,4],[10,4901,7141]),([168,40,69],[12,4599,2045]),([10,155,25,170],[12,4,23605,1653,4,12]),([3,51,57,72],[9605,12,22037,9303,9303,4]),([17,55,2],[10,2,11845]),([84,18],[11963]),([171,52],[10]),([42,22,100],[23807,11179,3613]),([56,142,85],[24983,24899,7351]),([157,38],[10]),([63,92,48,107],[23331,2,23331,21455,4,5691]),([7,113,126],[12,12,16367]),([21,111,95],[10,23409,15569]),([49,64,116,129],[4,12,12,1863,7743,16367]),([66,162,177],[10871,10871,4]),([122,79,146],[4515,10,12]),([101,83],[17445]),([108,123],[4]),([115,35],[10]),([98,183],[3333]),([147,9,190],[4985,4985,2]),([140,186],[3423]),([161,94],[10]),([24,153,174],[10,12349,19895]),([70,6],[3731]),([112,189],[10]),([154,192],[10]),([102,82],[17445]),([11,96],[11173])]),
  (561,[],[([168,183,10],[4,10,10445]),([70,41,26],[4425,4425,2]),([177,162,153],[2,12,5349]),([79,122,36],[23389,4425,16717]),([170,137,96],[7701,22877,24565]),([175,11],[17893]),([42,184,57],[10,4,897]),([53,24,169],[15793,11873,12]),([110,139,173],[24959,10,3397]),([54,83,87],[11125,7981,2465]),([56,19,113],[12,11237,261]),([93,22],[4425]),([84,8,127],[3789,24957,12]),([65,141,158],[11901,12,12685]),([98,5],[10]),([107,161,78],[12,4461,8493]),([49,6],[7169]),([132,100],[17509]),([17,71,48],[12,23241,14653]),([114,32,47],[19863,12021,4]),([51,66],[4]),([117,35,62],[19321,4965,16185]),([18,52,67],[23381,23381,4]),([4,101],[22093]),([9,143],[23661]),([23,112],[10]),([131,102,188],[15943,4957,17781]),([92,111],[8877]),([145,37,130],[19321,2,3669]),([126,97],[15941]),([140,187],[17117]),([144,191],[17781]),([154,39],[12]),([156,80],[7589]),([189,109],[10])])]
def ck_13_1_4_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  ck_13_1_4_c0 ++ ck_13_1_4_c1
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_13_1_4_ok : ckAllOrbitsOk 13 1 4 74 ck_13_1_4_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_13_1_5_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(307,[],[([78,122,147],[23361,10817,3371]),([92,113],[16969]),([117,188,96],[4929,17473,9251]),([162,108],[10]),([18,66,143],[23353,10809,3251]),([22,65],[24837]),([32,184],[21309]),([57,40],[17361]),([71,41],[4427]),([19,144],[10809]),([70,183],[16969]),([126,97],[4545]),([131,116,36],[2,19321,1709]),([64,112,23],[19743,24445,12]),([50,79],[2075]),([5,127],[22969]),([8,130],[23663]),([84,187],[10]),([168,10],[10]),([176,109,161],[10,2,3763]),([159,138,174],[22969,4,17089]),([190,123,110,175],[10,10,2,24539,11995,3763]),([137,52,156],[4539,17081,11875]),([160,177,39],[10427,1795,19433]),([9,157,25],[23633,11005,1709]),([95,139],[2195]),([140,67,155],[15011,4,3277]),([153,11],[12]),([192,81],[11117]),([152,167],[4]),([171,53,154],[9131,5211,19715]),([172,54],[1711]),([169,158],[20133]),([170,191],[10419])]),
  (563,[],[([177,162,153],[2,12,5349]),([79,36,114],[4425,16971,3643]),([57,40,157],[17361,13189,3643]),([23,137,66],[23381,24837,7319]),([32,62,101],[23269,10727,11875]),([18,41,67],[8765,23381,16187]),([71,102],[13077]),([19,113],[261]),([70,158],[2999]),([175,11],[17893]),([168,183,10],[4,10,10445]),([9,122,141],[9661,12,3389]),([93,22],[4425]),([65,80,126],[4,19743,19743]),([37,145,78],[14617,16213,10]),([51,24,130],[24417,3671,3669]),([107,92,161],[2,12,10847]),([5,127,98],[261,12,15943]),([49,117,6],[14619,7169,4957]),([84,144,187],[2999,10,18677]),([132,110],[17501]),([109,152,176],[2223,12,10]),([189,96],[10]),([131,97],[17503]),([111,140,184],[2223,16999,17111]),([191,124],[10]),([174,53],[19351]),([171,54],[1683]),([172,154],[5239]),([167,123],[15149])]),
  (403,[],[([18,143,65],[10809,23325,7563]),([32,56],[10]),([57,184,40],[4817,17361,9131]),([116,187,82],[18621,6077,9221]),([77,146,107],[10817,23333,7653]),([102,70],[17475]),([35,108,64],[23355,24809,7261]),([21,41],[8849]),([99,78],[22849]),([112,147],[2971]),([113,83],[4517]),([22,66],[24809]),([4,63],[13555]),([130,71],[20973]),([8,140],[12]),([126,183],[17081]),([144,81,94,159],[12,12,4,16277,3733,11965]),([158,95,173],[12,4,11965]),([162,52],[19407]),([172,53,157],[10,2,3643]),([186,54,67,171],[10,10,2,16187,3643,11875]),([168,10],[10]),([137,152],[4]),([167,174,25],[2549,12,19321]),([11,96,169],[11173,12,16969]),([139,39,170],[4539,17083,12267]),([191,123],[19447]),([190,9],[4]),([161,153],[5321]),([154,109,192],[15123,10,7253]),([160,175],[4]),([138,155],[17081])]),
  (1171,[],[([18,62],[23241]),([32,171,56],[10867,10,6163]),([24,159,174],[12349,12349,4]),([21,117,65],[10781,24809,3823]),([77,101],[10]),([57,41,184],[15795,4817,3643]),([63,78,130],[4,12,7743]),([35,98],[10]),([80,143,162,177],[10,10873,10873,3033,3033,4]),([66,81],[4]),([4,67,71],[9691,12,4201]),([99,49],[12]),([122,107,146],[2,10,11965]),([102,83,187],[17447,4901,3733]),([144,94],[12]),([158,52],[10]),([108,123],[4]),([7,109,113],[9691,12,4201]),([38,140],[10]),([141,125],[15975]),([147,190],[4985]),([155,10],[10]),([154,183],[17137]),([70,172],[3027]),([186,54],[10]),([112,175],[3027]),([189,96],[10])]),
  (787,[],[([18,66,87],[23353,10697,19469]),([32,157,56],[10839,10,6135]),([172,53],[10]),([57,184,35],[4817,23781,13553]),([177,162,95],[2,19441,1829]),([130,82,5],[6105,18651,12]),([174,40,67],[1795,17873,16185]),([168,183,10],[4,10,10445]),([71,65,4],[617,10,6499]),([158,19,83],[8485,6133,10]),([102,48,117],[10,4,1017]),([127,84,41],[4545,4539,4427]),([144,64,70],[10,6107,8879]),([99,131,36],[13161,12,19321]),([100,77,160],[22849,13191,10845]),([116,79,97],[12,17473,19041]),([186,54,171],[10,2,3643]),([126,107,122],[15123,15123,4]),([92,147,113],[10845,16969,21001]),([22,108,123],[23381,23381,4]),([23,161],[12377]),([78,187],[21421]),([9,154],[12]),([140,191],[10]),([188,153,173],[22997,2,17117]),([110,11,169],[7281,3361,12])]),
  (611,[],[([93,128,50],[16997,4455,12025]),([107,162,127],[10849,16997,21029]),([177,123],[10]),([132,63,102],[4967,15945,1833]),([168,183,10],[4,10,10445]),([20,144,2],[10837,6413,22597]),([19,42,41],[9187,8793,2]),([57,72,115],[4,13105,11239]),([47,62,32],[4,2,16605]),([71,40,55],[17389,17389,4]),([84,80],[15543]),([85,159],[13189]),([23,66,81],[24837,24837,4]),([33,158],[10839]),([171,137,110],[7703,22907,24567]),([185,170,111],[2,22907,22907]),([140,184],[17111]),([68,11,169],[7197,3277,12]),([157,24,172],[19237,4,12293]),([9,94],[11147]),([51,131,146],[3699,14647,4]),([37,126,145],[10,12321,2523]),([65,141],[11901]),([6,154],[22999]),([98,188],[10]),([67,167,173],[19741,12,2521]),([191,124,176],[10,2,3793]),([152,53,175],[4567,17119,14675])]),
  (1123,[],[([24,158,137],[12321,23409,15187]),([94,127,51],[16997,4455,12]),([190,23,41],[11005,1851,8905]),([68,183,11],[11901,7197,10473]),([122,176,37],[12,4483,8515]),([57,42,33],[2,12,11539]),([108,177,141],[10877,16997,21057]),([124,95,7],[4491,1457,6553]),([192,81,138],[11117,10,11267]),([168,2],[17139]),([171,32,55],[8515,10081,8765]),([115,67],[14797]),([10,155,172],[12,23661,12685]),([52,93,128],[16243,10,16997]),([64,125,147],[19741,1075,24195]),([38,140,159],[10,12321,2523]),([66,25],[24445]),([80,142,160],[3277,12,10335]),([19,62,77],[23269,23269,4]),([47,102,71],[10755,10,20917]),([84,173,184],[3027,16999,14283]),([85,117],[13105]),([20,63],[24837]),([129,72],[7347]),([185,111],[22907]),([132,50],[19351]),([154,188],[17147]),([54,167,189],[2243,14675,17147])]),
  (1177,[],[([56,22,183],[12439,16941,6469]),([42,18],[12]),([63,107],[23331]),([7,113,126],[12,12,16367]),([17,155,170],[10865,10865,4]),([3,70],[12]),([66,162,177],[10871,10871,4]),([122,146],[10]),([108,123],[4]),([147,9,190],[4985,4985,2]),([161,94],[10]),([77,174,101],[10873,10,6169]),([80,109,143],[24899,10,19805]),([102,6,187],[4901,4901,2]),([21,84,111],[10,10,16277]),([49,116],[12]),([35,98],[10]),([158,38],[19293]),([24,153,53],[10,24809,14981]),([4,25],[10479]),([10,168],[12]),([52,67],[4]),([140,83],[15967]),([112,186],[17059]),([154,192],[10]),([115,175],[3033]),([189,96],[10]),([125,40],[4509])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_13_1_5_ok : ckAllOrbitsOk 13 1 5 63 ck_13_1_5_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_13_1_6_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(819,[],[([32,67,157],[23383,10839,3251]),([57,184,36],[4817,23783,13581]),([18,41,113],[8765,15159,24165]),([92,123,161],[23391,10847,3371]),([117,188,96],[4929,17473,9251]),([131,97],[6107]),([78,84,187],[8879,21421,10]),([79,5],[6499]),([130,122],[15131]),([22,65],[24837]),([19,66],[23381]),([23,158],[12293]),([71,40],[5993]),([70,144],[2971]),([127,162],[13189]),([126,183],[17081]),([9,154],[12]),([140,191],[10]),([168,10],[10]),([177,53],[19435]),([172,11,54],[17783,1711,11089]),([171,152,167],[22991,5209,4]),([175,109],[9251]),([176,110],[1831])]),
  (2355,[],[([22,122],[23353]),([25,177],[10893]),([117,161],[11301]),([126,190],[10]),([123,138],[4]),([159,109],[12]),([8,127],[12]),([11,169],[12]),([92,113],[16969]),([64,112],[19743]),([95,155],[16969]),([67,154],[19743]),([36,116,131],[3669,14617,4]),([50,130],[12]),([5,158],[1095]),([84,172],[3055]),([39,173],[14617])]),
  (1587,[],[([32,101,62,114],[10727,23269,15159,7563,14227,11875]),([57,184,41,171],[4817,17389,13217,1683,20107,3643]),([18,37,67],[2643,23381,24811]),([71,36,66],[12441,645,24811]),([19,102,113],[10725,261,14253]),([70,172,183],[3027,16969,14253]),([110,167,137],[2251,16335,15177]),([168,97,10],[4603,10,14765]),([124,11,187],[7309,12021,6953]),([54,177,188],[3811,14647,14403]),([192,154],[12]),([140,6,122],[17117,15151,5741]),([144,127,5],[21701,18679,3397]),([145,162,98],[12805,6135,10083]),([141,84,158],[4573,12685,3027]),([23,123],[23409])]),
  (2451,[],[([18,66],[23353]),([21,173],[10893]),([57,157],[11293]),([81,144],[10]),([112,82],[4517]),([67,186],[12]),([158,95],[12]),([172,53],[10]),([11,169],[12]),([32,56],[10]),([102,70],[17475]),([35,64],[24809]),([99,78],[22849]),([4,63],[13555]),([71,130],[13133]),([137,155],[17053]),([8,161],[1095]),([126,175],[3055])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_13_1_6_ok : ckAllOrbitsOk 13 1 6 58 ck_13_1_6_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_13_2_4_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(99,[(1,6),(2,2),(3,4651),(4,4681),(5,4683),(12,0),(13,4),(17,6),(18,2),(19,481),(22,4201),(23,601),(24,631),(27,2731),(28,0),(29,4),(30,4),(33,6),(34,2),(36,4201),(37,601),(38,631),(39,633),(44,0),(45,0),(46,4),(49,6),(50,2),(51,601),(52,631),(53,633),(59,2851),(60,6453),(61,0),(62,4),(65,6),(66,2),(67,633),(73,2851),(74,6451),(75,6483),(77,0),(78,4),(81,6),(82,2),(87,2851),(88,6451),(89,6481),(92,6001),(93,0),(94,4),(97,6),(98,2),(99,641),(102,2881),(103,6481),(104,6483),(106,6001),(107,2401),(108,2431),(109,0),(110,4),(113,6),(114,2),(121,2401),(122,2431),(123,2433),(125,0),(126,4),(129,6),(130,2),(136,2431),(137,2433),(141,0),(142,4),(145,6),(146,2),(157,0),(158,4),(161,6),(162,2),(173,0),(174,4),(177,6),(178,2),(189,0),(190,4),(193,6),(194,2),(195,2),(199,1051),(200,1081),(205,0),(206,4),(209,6),(210,6),(211,2),(213,1051),(214,4651),(215,4681),(221,0),(222,4)],[([20,68,84,124],[26731,26731,12301,20,4203,26]),([35,58,197],[10081,24481,3753]),([76,212,42],[34351,19951,26]),([91,43],[35701]),([90,83],[17253]),([21,139],[14101]),([6,120,140],[28,25381,31683]),([105,196,216],[19531,26,40651]),([156,54,116],[22201,28,2433]),([180,72,10],[46053,26,8251]),([7,25,69,154,135],[12631,12751,27151,28,47401,33031,26,14103,51453,34803]),([115,138,151],[19533,48301,16351]),([134,100,9],[17281,28,37083]),([119,57,182,198,26],[5133,19533,19533,5131,3753,14103,2,20,26,22081]),([11,164,184],[26,55981,2851]),([217,101,8],[22241,20,8281]),([147,41,186],[5133,10,45601]),([133,181,117],[19531,18,55051]),([203,131],[26]),([204,85,150],[12751,12,51483]),([218,118],[26]),([148,132],[18]),([172,40,152],[22201,7831,4203]),([171,55,153],[22201,7803,4203]),([188,56,166],[22233,7831,26]),([155,70,149],[1983,34831,22651]),([168,71,185,220],[153,4,20401,28,8251,20431]),([187,86,167],[10,7831,10]),([201,170,183],[2,7803,16383]),([165,163],[2]),([169,219],[20401])]),
  (547,[(1,6),(2,2),(3,4651),(4,4653),(6,1171),(7,4771),(8,4773),(12,0),(13,4),(17,6),(18,2),(19,481),(21,1173),(22,4201),(23,601),(26,4321),(27,2731),(28,0),(29,4),(30,4),(33,6),(34,2),(36,4201),(37,601),(38,603),(40,4321),(41,721),(42,723),(44,0),(45,0),(46,4),(49,6),(50,2),(51,601),(52,603),(53,1181),(55,721),(56,723),(59,2851),(60,6453),(61,0),(62,4),(65,6),(66,2),(67,1181),(68,4781),(70,723),(73,2851),(74,6451),(77,0),(78,4),(81,6),(82,2),(87,2851),(88,6451),(89,6453),(92,6001),(93,0),(94,4),(97,6),(98,2),(101,4331),(102,731),(105,2973),(106,6001),(107,2401),(108,2403),(109,0),(110,4),(113,6),(114,2),(115,4331),(116,731),(119,2971),(120,6573),(121,2401),(122,2403),(123,2981),(124,6581),(125,0),(126,4),(129,6),(130,2),(133,2971),(134,6571),(137,2981),(138,6581),(141,0),(142,4),(145,6),(146,2),(147,2971),(148,6571),(149,6573),(152,6121),(153,2521),(154,2523),(157,0),(158,4),(161,6),(162,2),(166,6121),(167,2521),(168,2523),(171,6131),(172,2531),(173,0),(174,4),(177,6),(178,2),(181,2521),(182,2523),(186,2531),(189,0),(190,4),(193,6),(194,2),(195,2),(199,1051),(203,1171),(205,0),(206,4),(209,6),(210,6),(211,2),(213,1051),(214,4651),(217,1171),(218,4771),(221,0),(222,4)],[([20,71,169],[26821,41221,4203]),([24,131,156,188],[26821,12421,12421,10,14231,14681]),([99,83,139],[18,26,13653]),([84,100],[20]),([5,86,91],[39871,28,4771]),([35,75,184],[26,12423,3423]),([39,85,135],[57301,26,51453]),([9,25],[20]),([54,136],[26]),([69,151],[42451]),([76,43,197],[48751,5551,4203]),([215,58,72,198],[10,10,2,18603,4203,13653]),([90,196,212],[19501,19501,20]),([140,118,104,216],[20071,48873,34471,28181,13781,4331]),([155,103,201],[35821,21421,4331]),([150,204],[10]),([170,117,187],[12,4,4331])]),
  (1059,[(1,6),(2,2),(3,4651),(4,4653),(7,1201),(8,4801),(9,4803),(12,0),(13,4),(17,6),(18,2),(19,481),(22,4201),(23,601),(27,2731),(28,0),(29,4),(30,4),(33,6),(34,2),(36,4201),(37,601),(38,603),(41,4351),(42,751),(43,753),(44,0),(45,0),(46,4),(49,6),(50,2),(51,601),(52,603),(54,1211),(56,751),(57,753),(59,2851),(60,6453),(61,0),(62,4),(65,6),(66,2),(68,1211),(69,4811),(71,753),(73,2851),(74,6451),(77,0),(78,4),(81,6),(82,2),(83,4811),(87,2851),(88,6451),(89,6453),(92,6001),(93,0),(94,4),(97,6),(98,2),(102,4361),(103,761),(106,6001),(107,2401),(108,2403),(109,0),(110,4),(113,6),(114,2),(116,4361),(117,761),(120,3003),(121,2401),(122,2403),(124,3011),(125,0),(126,4),(129,6),(130,2),(131,761),(134,3001),(135,6603),(138,3011),(139,6611),(141,0),(142,4),(145,6),(146,2),(148,3001),(149,6601),(152,3011),(153,6611),(157,0),(158,4),(161,6),(162,2),(163,6601),(164,6603),(167,6151),(168,2551),(169,2553),(172,6161),(173,0),(174,4),(177,6),(178,2),(181,6151),(182,2551),(183,2553),(186,6161),(187,2561),(189,0),(190,4),(193,6),(194,2),(195,2),(196,2551),(197,2553),(199,1051),(201,2561),(204,1201),(205,0),(206,4),(209,6),(210,6),(211,2),(213,1051),(214,4651),(218,1201),(219,4801),(221,0),(222,4)],[([20,184,67],[41251,26701,19661]),([25,72],[28501]),([35,75],[26]),([76,137,53,154],[41711,27311,12911,8703,4,12]),([10,147,26],[11101,20,47101]),([100,188,39],[12461,33901,9751]),([85,101,136],[20,32551,19501]),([40,24,86],[18,57301,57301]),([5,84,21],[44403,20,18151]),([91,58,212],[6901,50101,13653]),([90,140],[56553]),([115,99,132],[18,4,26861]),([165,118],[5261]),([156,119,123],[48903,20111,2851]),([215,6],[20]),([202,105,185],[11553,2,3453]),([155,104,171,217],[48903,20,5701,38103,4361,50251])]),
  (195,[(1,6),(2,2),(3,1081),(4,4681),(5,4711),(6,4713),(12,0),(13,4),(17,6),(18,2),(19,481),(20,4713),(23,4231),(24,631),(25,661),(27,2731),(28,0),(29,4),(30,4),(33,6),(34,2),(37,4231),(38,631),(39,661),(40,663),(44,0),(45,0),(46,4),(49,6),(50,2),(52,631),(53,661),(54,663),(60,2883),(61,0),(62,4),(65,6),(66,2),(67,633),(68,663),(74,2881),(75,6483),(77,0),(78,4),(81,6),(82,2),(88,2881),(89,6481),(90,6513),(93,0),(94,4),(97,6),(98,2),(102,2881),(103,6481),(104,6511),(107,6031),(108,2431),(109,0),(110,4),(113,6),(114,2),(115,673),(117,2911),(118,6511),(119,6513),(121,6031),(122,2431),(123,2461),(124,2463),(125,0),(126,4),(129,6),(130,2),(136,2431),(137,2461),(138,2463),(141,0),(142,4),(145,6),(146,2),(151,2461),(152,2463),(157,0),(158,4),(161,6),(162,2),(173,0),(174,4),(177,6),(178,2),(189,0),(190,4),(193,6),(194,2),(195,2),(200,1081),(201,1111),(205,0),(206,4),(209,6),(210,6),(211,2),(214,1081),(215,4681),(216,4711),(221,0),(222,4)],[([51,83,213,35],[26763,53311,18,1561,19081,15481]),([76,59,139,36],[19981,15031,28,9211,42061,9663]),([92,57,73],[19981,19981,20]),([21,100,43],[26761,10111,28083]),([22,156,84],[12361,28531,26]),([91,42,58],[19981,19981,20]),([106,99],[181]),([105,196,212],[19531,19531,20]),([7,135,155],[28,27181,31683]),([120,217,140],[26,31683,27181]),([69,8,85],[8281,20,12781]),([172,55,132],[22231,28,2463]),([180,87,10],[46083,26,8281]),([134,26,182,198],[5161,19563,19563,28,16681,20]),([199,41,133,183],[10533,26313,18,2461,28,19563]),([204,116,150],[22273,12,51513]),([218,181,179],[7861,12,2]),([148,9],[28]),([169,101,153],[28,18,3783]),([131,70,166],[5163,48331,13681]),([184,56,165],[26,6033,10]),([168,72,185],[28,4,4233]),([11,186,164],[56013,26,6061]),([71,187,167],[16833,26,7831]),([86,154],[26]),([147,163],[20]),([188,171,149],[2,12,6061])]),
  (1091,[(1,6),(2,2),(3,1081),(4,4681),(5,4683),(7,1201),(8,4801),(9,4803),(12,0),(13,4),(17,6),(18,2),(19,481),(22,1203),(23,4231),(24,631),(27,2731),(28,0),(29,4),(30,4),(33,6),(34,2),(37,4231),(38,631),(39,633),(41,4351),(42,751),(43,753),(44,0),(45,0),(46,4),(49,6),(50,2),(52,631),(53,633),(56,751),(57,753),(60,2883),(61,0),(62,4),(65,6),(66,2),(67,633),(69,1213),(71,753),(74,2881),(75,6483),(77,0),(78,4),(81,6),(82,2),(83,1213),(84,4813),(88,2881),(89,6481),(93,0),(94,4),(97,6),(98,2),(102,2881),(103,6481),(104,6483),(107,6031),(108,2431),(109,0),(110,4),(113,6),(114,2),(117,4363),(118,763),(120,3003),(121,6031),(122,2431),(123,2433),(125,0),(126,4),(129,6),(130,2),(131,4363),(132,763),(134,3001),(135,6603),(136,2431),(137,2433),(139,3013),(140,6613),(141,0),(142,4),(145,6),(146,2),(148,3001),(149,6601),(153,3013),(154,6613),(157,0),(158,4),(161,6),(162,2),(163,6601),(164,6603),(167,6151),(168,2551),(169,2553),(173,0),(174,4),(177,6),(178,2),(181,6151),(182,2551),(183,2553),(187,6163),(188,2563),(189,0),(190,4),(193,6),(194,2),(195,2),(196,2551),(197,2553),(200,1081),(202,2563),(204,1201),(205,0),(206,4),(209,6),(210,6),(211,2),(214,1081),(215,4681),(218,1201),(219,4801),(221,0),(222,4)],[([21,124,86],[12331,55651,45763]),([25,147,172],[26851,12451,10]),([115,138,54,152],[19533,5131,48331,4363,18763,8863]),([100,116,201],[20,12,1651]),([156,99,119,133,217],[3913,48903,20101,34501,22681,22681,8281,18763,4363,13813]),([171,70,155],[10,18,4233]),([6,106,101],[28,39903,29551]),([40,150,170],[26,42931,31683]),([55,185,72],[14133,4,1983]),([216,73],[10]),([10,87,26],[12781,20,46981]),([198,59,92],[11551,1081,56433]),([36,184,20],[12453,18,38551]),([76,51,68],[12,631,4])]),
  (387,[(1,6),(2,2),(4,1111),(5,4711),(6,4741),(7,4743),(12,0),(13,4),(17,6),(18,2),(19,481),(20,4713),(21,4743),(24,4261),(25,661),(26,691),(27,2731),(28,0),(29,4),(30,4),(33,6),(34,2),(38,4261),(39,661),(40,691),(41,693),(44,0),(45,0),(46,4),(49,6),(50,2),(53,661),(54,691),(55,693),(61,0),(62,4),(65,6),(66,2),(68,663),(69,693),(75,2913),(77,0),(78,4),(81,6),(82,2),(89,2911),(90,6513),(93,0),(94,4),(97,6),(98,2),(103,2911),(104,6511),(105,6543),(109,0),(110,4),(113,6),(114,2),(117,2911),(118,6511),(119,6541),(122,6061),(123,2461),(124,2463),(125,0),(126,4),(129,6),(130,2),(131,705),(132,2941),(133,6541),(134,6543),(136,6061),(137,2461),(138,2491),(139,2493),(141,0),(142,4),(145,6),(146,2),(151,2461),(152,2491),(153,2493),(157,0),(158,4),(161,6),(162,2),(166,2491),(167,2493),(173,0),(174,4),(177,6),(178,2),(189,0),(190,4),(193,6),(194,2),(195,2),(201,1111),(202,1141),(205,0),(206,4),(209,6),(210,6),(211,2),(215,1111),(216,4711),(217,4741),(221,0),(222,4)],[([184,42,11,200],[2013,20461,20,2,14161,27211]),([180,43,102,10],[12,46113,26,18661,16893,8311]),([86,165,181],[22713,13711,20]),([87,56],[2]),([72,182,116,203],[26,18663,16863,37561,11911,12]),([169,76,3],[24091,25891,10]),([179,187,101],[31741,46111,26]),([204,115,57],[12811,22291,28113]),([163,172,100],[2941,17311,26]),([188,171,71],[2,22263,2013]),([147,186,9],[10,12,20461]),([220,148,196],[26,7891,48361]),([183,73],[28]),([168,59,60],[11491,6993,20]),([185,70],[10]),([199,67,83],[15541,6511,20]),([22,156,84],[12361,26791,26]),([23,99],[57361]),([219,58],[22291]),([120,74,140],[5163,2913,9211]),([121,197,213],[21361,21361,20]),([8,150,212],[28,7861,19593]),([37,91,155],[26,12393,15061]),([106,52],[28]),([135,218],[26]),([149,198,214],[19593,19593,20]),([51,35],[18]),([88,108],[27661]),([164,85],[17311]),([36,154,170],[12393,12393,20])]),
  (561,[(1,6),(2,2),(3,4651),(6,1171),(7,4771),(12,0),(13,4),(17,6),(18,2),(21,4171),(22,571),(23,601),(26,4321),(27,721),(28,0),(29,4),(30,4),(33,6),(34,2),(35,4171),(36,571),(37,601),(38,1179),(40,4321),(41,721),(44,0),(45,0),(46,4),(49,6),(50,2),(51,601),(52,1179),(53,4779),(55,721),(58,2821),(59,6421),(61,0),(62,4),(65,6),(66,2),(67,4779),(68,4781),(72,2821),(73,6421),(74,6451),(76,2859),(77,0),(78,4),(81,6),(82,2),(83,609),(86,4329),(87,2851),(88,6451),(91,5971),(92,2371),(93,0),(94,4),(97,6),(98,2),(100,4329),(101,729),(102,731),(106,2371),(107,2401),(108,2979),(109,0),(110,4),(113,6),(114,2),(115,729),(116,731),(119,2971),(121,2401),(122,2979),(123,6579),(124,6581),(125,0),(126,4),(129,6),(130,2),(133,2971),(134,6571),(136,2979),(137,6579),(138,6581),(141,0),(142,4),(145,6),(146,2),(147,2971),(148,6571),(152,6121),(153,2521),(156,6129),(157,0),(158,4),(161,6),(162,2),(166,6121),(167,2521),(170,6129),(171,2529),(172,2531),(173,0),(174,4),(177,6),(178,2),(181,2521),(185,2529),(186,2531),(189,0),(190,4),(193,6),(194,2),(195,2),(198,1021),(199,1051),(203,1171),(205,0),(206,4),(209,6),(210,6),(211,2),(212,1021),(213,4621),(214,4651),(217,1171),(218,4771),(221,0),(222,4)],[([75,43,196],[5071,19471,3721]),([60,20],[28]),([84,131,188],[26829,12429,14231]),([99,139],[26]),([19,151,56,168],[12421,26821,41221,12,4,4171]),([4,71,183],[39871,25471,13621]),([140,8,103,201],[5671,48871,5671,10629,25031,4331]),([90,25,149,200],[45729,47529,10,10,16771,32679]),([69,85],[20]),([155,118,216],[7021,50221,13781]),([54,70],[20]),([135,39],[28]),([9,165],[28]),([24,105],[10]),([5,120],[12]),([150,104],[34029]),([154,204],[20401]),([219,132,11,202],[10,4,2,37171,13781,27271]),([89,42,197,180],[5071,19471,2529,14071,26,2])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_13_2_4_ok : ckAllOrbitsOk 13 2 4 63 ck_13_2_4_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_13_2_5_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(1123,[(1,6),(2,2),(3,4651),(4,4681),(5,4683),(7,1201),(8,4801),(9,4803),(12,0),(13,4),(17,6),(18,2),(19,481),(22,4201),(23,601),(24,631),(27,2731),(28,0),(29,4),(30,4),(33,6),(34,2),(36,4201),(37,601),(38,631),(39,633),(41,4351),(42,751),(43,753),(44,0),(45,0),(46,4),(49,6),(50,2),(51,601),(52,631),(53,633),(54,1211),(56,751),(57,753),(59,2851),(60,6453),(61,0),(62,4),(65,6),(66,2),(67,633),(68,1211),(69,4811),(71,753),(73,2851),(74,6451),(75,6483),(77,0),(78,4),(81,6),(82,2),(83,4811),(84,4813),(87,2851),(88,6451),(89,6481),(92,6001),(93,0),(94,4),(97,6),(98,2),(99,641),(102,2881),(103,6481),(104,6483),(106,6001),(107,2401),(108,2431),(109,0),(110,4),(113,6),(114,2),(116,4361),(117,761),(118,763),(120,3003),(121,2401),(122,2431),(123,2433),(124,3011),(125,0),(126,4),(129,6),(130,2),(131,761),(132,763),(134,3001),(135,6603),(136,2431),(137,2433),(138,3011),(139,6611),(140,6613),(141,0),(142,4),(145,6),(146,2),(148,3001),(149,6601),(152,3011),(153,6611),(154,6613),(157,0),(158,4),(161,6),(162,2),(163,6601),(164,6603),(167,6151),(168,2551),(169,2553),(172,6161),(173,0),(174,4),(177,6),(178,2),(181,6151),(182,2551),(183,2553),(186,6161),(187,2561),(188,2563),(189,0),(190,4),(193,6),(194,2),(195,2),(196,2551),(197,2553),(199,1051),(200,1081),(201,2561),(202,2563),(204,1201),(205,0),(206,4),(209,6),(210,6),(211,2),(213,1051),(214,4651),(215,4681),(218,1201),(219,4801),(221,0),(222,4)],[([100,147],[26861]),([115,151],[48301]),([20,72,184,212],[26851,41251,24481,4203,13653,16353]),([76,58],[19951]),([35,86],[55651]),([21,185],[41251]),([156,119,133,217],[48903,20101,34501,18763,4363,13813]),([165,216],[48461]),([11,203,220],[27301,18,4]),([179,198,26],[19653,28,22081]),([180,6],[48461]),([10,101],[41583]),([85,150,166],[51483,42481,20]),([105,155],[56553]),([40,170],[42931])]),
  (1571,[(1,6),(2,2),(3,4651),(4,4653),(6,1171),(7,4771),(8,4801),(9,4803),(12,0),(13,4),(17,6),(18,2),(19,481),(21,1173),(22,4201),(23,601),(26,4321),(27,2731),(28,0),(29,4),(30,4),(33,6),(34,2),(36,4201),(37,601),(38,603),(40,4321),(41,721),(42,751),(43,753),(44,0),(45,0),(46,4),(49,6),(50,2),(51,601),(52,603),(53,1181),(54,1211),(55,721),(56,751),(57,753),(59,2851),(60,6453),(61,0),(62,4),(65,6),(66,2),(67,1181),(68,4781),(69,4811),(70,723),(71,753),(73,2851),(74,6451),(77,0),(78,4),(81,6),(82,2),(83,4811),(87,2851),(88,6451),(89,6453),(92,6001),(93,0),(94,4),(97,6),(98,2),(101,4331),(102,731),(103,761),(105,2973),(106,6001),(107,2401),(108,2403),(109,0),(110,4),(113,6),(114,2),(115,4331),(116,731),(117,761),(119,2971),(120,6573),(121,2401),(122,2403),(123,2981),(124,6581),(125,0),(126,4),(129,6),(130,2),(131,761),(133,2971),(134,6571),(135,6603),(137,2981),(138,6581),(139,6611),(141,0),(142,4),(145,6),(146,2),(147,2971),(148,6571),(149,6601),(152,6121),(153,2521),(154,2523),(156,3019),(157,0),(158,4),(161,6),(162,2),(163,6601),(164,6603),(166,6121),(167,2521),(168,2551),(169,2553),(171,6131),(172,2531),(173,0),(174,4),(177,6),(178,2),(181,2521),(182,2551),(183,2553),(186,2531),(187,2561),(189,0),(190,4),(193,6),(194,2),(195,2),(196,2551),(197,2553),(199,1051),(201,2561),(203,1171),(204,1201),(205,0),(206,4),(209,6),(210,6),(211,2),(213,1051),(214,4651),(217,1171),(218,4771),(219,4801),(221,0),(222,4)],[([20,72,86,184],[26851,55621,12421,18603,4203,13653]),([35,75],[26]),([76,58,212],[19951,34351,13653]),([150,118,188,216],[5231,2973,48431,4331,13781,16481]),([99,132],[26861]),([10,180],[28]),([24,104],[39461]),([165,220],[26]),([11,198],[27151]),([179,202],[19661]),([140,90],[48903]),([39,85],[57301]),([136,100],[55051]),([5,84],[44403]),([170,91],[52921])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_13_2_5_ok : ckAllOrbitsOk 13 2 5 51 ck_13_2_5_certs = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def ck_13_2_6_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(3171,[(1,6),(2,2),(3,4651),(4,4681),(5,4683),(7,1201),(8,4801),(9,4831),(10,4833),(12,0),(13,4),(17,6),(18,2),(19,481),(22,4201),(23,601),(24,631),(27,2731),(28,0),(29,4),(30,4),(33,6),(34,2),(36,4201),(37,601),(38,631),(39,633),(41,4351),(42,751),(43,781),(44,0),(45,0),(46,4),(49,6),(50,2),(51,601),(52,631),(53,633),(54,1211),(55,1241),(56,751),(57,781),(58,783),(59,2851),(60,6453),(61,0),(62,4),(65,6),(66,2),(67,633),(68,1211),(69,4811),(70,4841),(71,753),(72,783),(73,2851),(74,6451),(75,6483),(77,0),(78,4),(81,6),(82,2),(83,4811),(84,4841),(85,4843),(87,2851),(88,6451),(89,6481),(92,6001),(93,0),(94,4),(97,6),(98,2),(99,641),(102,2881),(103,6481),(104,6483),(106,6001),(107,2401),(108,2431),(109,0),(110,4),(113,6),(114,2),(116,4361),(117,761),(118,791),(119,793),(120,3003),(121,2401),(122,2431),(123,2433),(124,3011),(125,0),(126,4),(129,6),(130,2),(131,761),(132,791),(133,793),(134,3001),(135,6603),(136,2431),(137,2433),(138,3011),(139,6611),(140,6613),(141,0),(142,4),(145,6),(146,2),(147,793),(148,3001),(149,6601),(150,6633),(152,3011),(153,6611),(154,6641),(155,6643),(157,0),(158,4),(161,6),(162,2),(163,6601),(164,6631),(167,6151),(168,2551),(169,2553),(172,6161),(173,0),(174,4),(177,6),(178,2),(179,6633),(181,6151),(182,2551),(183,2581),(184,2583),(186,6161),(187,2561),(188,2591),(189,0),(190,4),(193,6),(194,2),(195,2),(196,2551),(197,2581),(198,2583),(199,1051),(200,1081),(201,2561),(202,2591),(203,2593),(204,1201),(205,0),(206,4),(209,6),(210,6),(211,2),(212,2583),(213,1051),(214,4651),(215,4681),(216,2591),(217,2593),(218,1201),(219,4801),(220,4831),(221,0),(222,4)],[([11,185],[55983]),([35,86],[55651]),([76,40],[56143]),([20,151],[46243]),([156,105],[48933]),([25,6],[53891])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma ck_13_2_6_ok : ckAllOrbitsOk 13 2 6 48 ck_13_2_6_certs = true := by decide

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
    (m : ℕ) (hm1 : 13 ≤ m) (hm2 : m ≤ 13) :
    ValidECBound eC12_13 m ∧ (∀ d W, 1 ≤ d → d ≤ 2 * m - 2 → W ≤ dCSharp m d → eC12_13 m d W ≤ eCSharp m d) := by
  refine ⟨?_, ?_⟩
  · intro d hd1 hd_hi
    dsimp only
    intro G hbip hxy hyx hmid
    have hcb := validEC_chordBound hCC m (by omega) d hd1 hd_hi G hbip hxy hyx hmid
    set S : Finset (Fin (m + d)) := Finset.univ.filter fun j : Fin (m + d) => G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr j)
    change (Finset.univ.filter fun p : Fin (m + d) × Fin (m + d) => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ eC12_13 m d S.card
    by_cases hd2 : d ≤ 2
    · interval_cases m <;> interval_cases d
      · by_cases hw0 : S.card = 3
        · rw [hw0]; have heq : eC12_13 13 1 3 = 83 := by decide
          rw [heq]; exact hCK hCC 13 1 3 83 (by omega) (by omega) (by omega) (by omega) ck_13_1_3_certs ck_13_1_3_ok G hbip hxy hyx hmid hw0
        · by_cases hw1 : S.card = 4
          · rw [hw1]; have heq : eC12_13 13 1 4 = 74 := by decide
            rw [heq]; exact hCK hCC 13 1 4 74 (by omega) (by omega) (by omega) (by omega) ck_13_1_4_certs ck_13_1_4_ok G hbip hxy hyx hmid hw1
          · by_cases hw2 : S.card = 5
            · rw [hw2]; have heq : eC12_13 13 1 5 = 63 := by decide
              rw [heq]; exact hCK hCC 13 1 5 63 (by omega) (by omega) (by omega) (by omega) ck_13_1_5_certs ck_13_1_5_ok G hbip hxy hyx hmid hw2
            · by_cases hw3 : S.card = 6
              · rw [hw3]; have heq : eC12_13 13 1 6 = 58 := by decide
                rw [heq]; exact hCK hCC 13 1 6 58 (by omega) (by omega) (by omega) (by omega) ck_13_1_6_certs ck_13_1_6_ok G hbip hxy hyx hmid hw3
              · have hne : eC12_13 13 1 S.card = chordBound 13 1 S.card := by unfold eC12_13; repeat (rw [if_neg (by omega)])
                rw [hne]; exact hcb
      · by_cases hw0 : S.card = 4
        · rw [hw0]; have heq : eC12_13 13 2 4 = 63 := by decide
          rw [heq]; exact hCK hCC 13 2 4 63 (by omega) (by omega) (by omega) (by omega) ck_13_2_4_certs ck_13_2_4_ok G hbip hxy hyx hmid hw0
        · by_cases hw1 : S.card = 5
          · rw [hw1]; have heq : eC12_13 13 2 5 = 51 := by decide
            rw [heq]; exact hCK hCC 13 2 5 51 (by omega) (by omega) (by omega) (by omega) ck_13_2_5_certs ck_13_2_5_ok G hbip hxy hyx hmid hw1
          · by_cases hw2 : S.card = 6
            · rw [hw2]; have heq : eC12_13 13 2 6 = 48 := by decide
              rw [heq]; exact hCK hCC 13 2 6 48 (by omega) (by omega) (by omega) (by omega) ck_13_2_6_certs ck_13_2_6_ok G hbip hxy hyx hmid hw2
            · have hne : eC12_13 13 2 S.card = chordBound 13 2 S.card := by unfold eC12_13; repeat (rw [if_neg (by omega)])
              rw [hne]; exact hcb
    · have hne : eC12_13 m d S.card = chordBound m d S.card := by unfold eC12_13; repeat (rw [if_neg (by omega)])
      rw [hne]; exact hcb
  · intro d W _ _ _
    unfold eC12_13
    by_cases hc : m = 12 ∧ d = 1 ∧ W = 3
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 12 ∧ d = 1 ∧ W = 4
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 12 ∧ d = 1 ∧ W = 5
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 12 ∧ d = 1 ∧ W = 6
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 12 ∧ d = 2 ∧ W = 4
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 12 ∧ d = 2 ∧ W = 5
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 13 ∧ d = 1 ∧ W = 3
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 13 ∧ d = 1 ∧ W = 4
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 13 ∧ d = 1 ∧ W = 5
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 13 ∧ d = 1 ∧ W = 6
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 13 ∧ d = 2 ∧ W = 4
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 13 ∧ d = 2 ∧ W = 5
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    by_cases hc : m = 13 ∧ d = 2 ∧ W = 6
    · rw [if_pos hc]; rcases hc with ⟨rfl, rfl, rfl⟩; decide
    rw [if_neg hc]
    unfold chordBound
    by_cases h1 : d = 1
    · simp only [h1, ↓reduceIte]; exact Nat.min_le_left _ _
    · by_cases h2 : d = 2
      · simp only [h2, ↓reduceIte]; exact Nat.min_le_left _ _
      · simp only [h1, h2, ↓reduceIte]; exact le_refl _

end H12ValidEC_13

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 :=
  H12ValidEC_13.validEC_sub
