import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1

namespace H4ValidEC_19_1_6_S4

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
def sl_c0 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(4883,[],[([24,91,123],[47561,21761,18889]),([192,291,243],[22097,34723,12489]),([312,234],[10]),([317,296],[2]),([375,297],[10]),([44,283,80],[22083,10,12483]),([81,382,47],[9761,48369,27521]),([212,131,245],[9169,34729,15699]),([249,150,207],[10097,32499,3699]),([304,74,93],[10,10,32963]),([332,235,254,311],[10,10,2,33299,7699,24499]),([352,236,255,331],[10,10,2,33299,7699,24499]),([184,118,5],[12321,37923,12]),([264,120,119],[12483,12483,2]),([29,267,288],[22081,22081,4]),([181,149,173],[321,1281,21297]),([32,153,174],[50721,50721,4]),([112,224],[10]),([28,59],[17961]),([92,287,113],[48329,4,18769]),([180,58,139],[9123,9129,4163]),([244,132],[12]),([108,141],[34561]),([48,89,25],[50561,44369,33921]),([101,4],[10]),([144,66,165],[10,4,1929]),([161,100],[32369]),([204,88],[10]),([109,164,385],[10,13121,9921]),([128,107,226],[2,30899,21969]),([142,286,185],[26883,26723,9297]),([284,115],[12]),([364,77,96,343],[10,10,2,32963,7363,24163]),([384,78,97,363],[10,10,2,32963,7363,24163]),([344,76,95,323],[10,10,2,32963,7363,24163]),([360,381,158],[4,30723,15521]),([386,365,219],[2,46769,46769]),([260,218,390],[9299,34899,25299]),([269,72,241],[39523,13921,10]),([172,240,33],[40363,49961,12]),([152,193],[22777]),([9,248,261],[2083,46897,29161]),([200,268,389],[6083,10,38081]),([12,94],[22561]),([52,265],[29761]),([324,75,303],[10,2,7363]),([275,134,310],[9289,34897,29969]),([309,330,216],[4,12,3699]),([392,238,257,371],[10,10,2,33299,7699,24499]),([372,237,256,351],[10,10,2,33299,7699,24499])]),
  (37011,[],[([207,186,129],[2,10,3489]),([212,233,191],[4,2,34095]),([375,354,297],[2,10,3825]),([24,183,89],[21881,47481,163]),([204,111,130,225],[12,12,4,33089,7489,24289]),([215,308,194,289],[10,2,10,24625,50225,3825]),([364,96,77,343],[10,10,2,49763,24163,7363]),([44,80],[10]),([367,156,137,346],[10,10,2,49889,24289,7489]),([27,154,165],[47681,21881,19015]),([107,86,143],[2,10,24163]),([87,184,265],[12,45289,4495]),([47,325,88,140],[22203,50561,10,35015,12603,40163]),([224,70,203],[10,2,7363]),([244,113,132],[12,12,33089]),([304,385,116],[10201,12,19801]),([324,94,303,75],[10,2,10,24163,49763,3363]),([4,243,91,108],[2083,27683,11483,15363,24495,29295]),([264,72],[10]),([384,78,97,363],[10,10,2,32963,7363,24163]),([81,382,58],[9761,35361,18563]),([101,50,222],[25289,50889,24963]),([141,59],[32283]),([284,92],[10]),([100,51],[25289]),([344,118,365],[12,4,7489]),([144,110,246],[48495,22895,25089]),([164,67,306],[10,51015,2209]),([161,7,149],[10,281,19481]),([217,9],[3001]),([32,270,254],[22081,47681,25425]),([112,236,257],[47809,47809,4]),([35,317,333],[47801,22201,7025]),([95,330,351],[48489,48489,4]),([115,157],[50689]),([175,287],[10]),([152,173,268],[4,12,3825]),([275,309],[34895]),([255,276],[4]),([155,176],[4]),([172,151],[2]),([312,393,278],[10201,35801,19025])]),
  (12435,[],[([207,186,129],[2,10,3489]),([218,197],[2]),([347,136,155,326],[10,10,2,33089,7489,24289]),([324,75,94,303],[10,10,2,32963,7363,24163]),([24,89,183],[47481,21881,6563]),([27,165,154,306],[21881,47681,22121,1329,4535,24289]),([107,86,143],[2,10,24163]),([87,108],[4]),([264,385,118],[38081,12481,18689]),([44,80],[10]),([47,88,140],[50561,10,40163]),([244,100],[35723]),([284,92,119],[10,12481,18121]),([144,225,110],[22895,48495,18689]),([164,67],[10]),([204,111,130],[12,12,33089]),([224,70,203],[10,2,7363]),([4,93,101],[19683,12,8481]),([184,112],[25335]),([304,116,135,325],[12,12,4,33089,7489,24289]),([327,177],[12]),([364,77,96,343],[10,10,2,32963,7363,24163]),([384,78,97,363],[10,10,2,32963,7363,24163]),([212,233,191],[4,2,34095]),([333,195,312],[39695,2,7735]),([216,328,351],[10,12,26095]),([344,76,95,323],[10,10,2,32963,7363,24163]),([81,382,51],[9761,48529,27681]),([141,50,222],[48495,22895,24963]),([215,149,170],[2935,34135,4]),([161,153,7],[1281,10,13283]),([307,28,179],[17321,12521,10]),([367,137,156,346],[10,10,2,33089,7489,24289]),([217,348,371],[10,12,26095]),([227,206,8],[2,10081,36281]),([261,59,180],[9283,9295,4283]),([267,9,388],[38081,38081,2]),([287,152,160],[10,12483,18123]),([201,268,69],[26881,15361,17283]),([247,199,173],[35681,12,31681]),([387,138,157,366],[10,10,2,33089,7489,24289]),([202,171,249],[46683,49289,12]),([205,228,290],[21089,16535,26895]),([260,58],[9283])]),
  (34963,[],[([375,354,339],[2,12,11001]),([24,97,343],[47801,22201,6563]),([364,119,138,385],[12,12,4,33089,7489,24289]),([367,156,137,346],[10,10,2,49889,24289,7489]),([371,236,259],[10,12,39001]),([27,165,186],[21881,21881,4]),([107,143,245,266],[10,22049,22049,6049,6049,4]),([87,325,157],[45409,19809,289]),([35,216,237],[50841,50841,4]),([31,212,350],[47641,22201,47023]),([47,88,140],[50561,10,40163]),([44,183,80],[21883,10,12283]),([304,116,86],[12,7009,13409]),([204,69],[10]),([224,112,285,306],[12,23023,23023,12,623,4]),([144,108,205,226],[12,22855,22855,12,455,4]),([164,67],[10]),([244,71,90,223],[10,10,2,32963,7363,24163]),([111,50,202],[8961,34563,7363]),([91,201],[6561]),([171,150],[2]),([151,248,270],[12,45255,26055]),([141,382,58],[9881,35481,18563]),([81,282,263],[23009,26841,40963]),([284,92,73],[10,10,49763]),([4,303,96,101],[2203,19803,12,12,32609,8601]),([324,75,94],[10,10,32963]),([264,114,133],[12,12,33089]),([184,110,129],[12,12,33089]),([384,78,363],[10,2,7363]),([115,296,54],[47809,8961,34201]),([95,281],[6561]),([100,59],[8961]),([344,118,365],[12,4,7489]),([175,154,317],[2,47815,11815]),([155,176],[4]),([15,36],[4]),([161,152,7],[1241,10,13243]),([51,172,30],[4281,2,9081]),([369,17],[36441]),([373,178],[3815]),([191,269,170],[12,2,17255])]),
  (6291,[],[([317,296],[2]),([375,297],[10]),([24,93,183],[47641,21881,39695]),([244,385,86,119],[38041,34849,12443,22561,3489,40161]),([364,77,96,343],[10,10,2,32963,7363,24163]),([27,153,165,186],[47641,21881,21881,8489,39695,4]),([107,286,143],[22089,10,12489]),([87,108],[4]),([144,110,205],[48495,22855,7489]),([164,67],[10]),([47,88,140],[50561,10,40163]),([204,69],[10]),([224,100],[35683]),([44,283,80],[22083,10,12483]),([264,91],[10]),([4,92,101],[19643,12,8441]),([184,111],[25295]),([284,115,134,305],[12,12,4,33089,7489,24289]),([307,176],[12]),([304,116,135,325],[12,12,4,33089,7489,24289]),([384,78,97,363],[10,10,2,32963,7363,24163]),([81,382,50],[9761,48489,27641]),([141,58],[35481]),([327,154,306],[10,2,24289]),([360,381,138],[4,30683,15481]),([161,152,7],[1241,10,13243]),([247,178,8],[12441,38043,12]),([347,136,155,326],[10,10,2,33089,7489,24289]),([324,75,94,303],[10,10,2,32963,7363,24163]),([287,28,179],[17281,12481,10]),([207,129,228],[10,4,2055]),([267,151,160],[10,12443,18083]),([202,248,170,289],[26843,46681,26883,10,4503,22095]),([201,180,59],[2,35641,9083]),([227,172,199],[12,35641,38841]),([387,157,366],[10,2,24289]),([241,212,233],[441,441,4]),([191,270,221],[22095,34681,42841]),([31,213,234],[47681,47681,4]),([32,290],[25241]),([51,112],[4161]),([171,388],[43681]),([240,118],[9249]),([12,280],[12]),([260,291],[5283]),([389,279,368],[46895,2,34895]),([312,74],[39643]),([367,137,156,346],[10,10,2,33089,7489,24289]),([344,76,95,323],[10,10,2,32963,7363,24163])]),
  (3219,[],[([24,263,92],[22041,47601,15363]),([27,266,152,165],[22041,47601,21881,15489,9255,8449]),([107,86,143],[2,10,24163]),([44,80],[10]),([81,382,58],[9761,35361,18563]),([87,108,184],[4,12,15615]),([47,140],[10]),([141,59],[32283]),([144,385,118],[9881,35481,18689]),([224,119],[12403]),([164,67],[10]),([204,100],[35643]),([244,90],[10]),([101,91,4],[1201,10,13203]),([110,269,212],[22049,47609,15615]),([170,213],[47655]),([30,179],[18855]),([221,270],[26841]),([227,178,388],[12401,38001,25215]),([220,381],[34801]),([31,93],[50561]),([11,153],[22681]),([240,391],[10]),([207,160],[35643]),([247,150],[10]),([7,151,161],[19603,12,8401]),([50,111],[4161]),([201,171],[46681]),([264,114,133,285],[12,12,4,33089,7489,24289]),([267,174,193,288],[12,12,4,33215,7615,24415]),([287,175,194,308],[12,12,4,33215,7615,24415]),([291,73],[39603]),([284,115,134,305],[12,12,4,33089,7489,24289]),([384,78,97,363],[10,10,2,32963,7363,24163]),([387,138,157,366],[10,10,2,33089,7489,24289]),([360,16],[10]),([364,77,96,343],[10,10,2,32963,7363,24163]),([296,275],[2]),([317,338],[4]),([307,176,195,328],[12,12,4,33215,7615,24415]),([354,276],[10]),([375,297],[10]),([367,137,156,346],[10,10,2,33089,7489,24289]),([344,76,95,323],[10,10,2,32963,7363,24163]),([374,277],[10]),([304,116,135,325],[12,12,4,33089,7489,24289]),([327,177,196,348],[12,12,4,33215,7615,24415]),([333,35],[39641]),([347,136,155,326],[10,10,2,33089,7489,24289]),([324,75,94,303],[10,10,2,32963,7363,24163]),([312,282,34],[14043,39601,3361]),([254,281],[34801])]),
  (16787,[],[([254,233],[2]),([354,276],[10]),([24,203,89],[21921,47481,15363]),([224,112,131,245],[12,12,4,33089,7489,24289]),([164,385,118],[37881,12281,18689]),([144,265,108],[22975,12,6975]),([244,71,90,223],[10,10,2,32963,7363,24163]),([284,305,115,134],[4,12,12,3489,15489,33089]),([304,93,283,74],[10,2,10,24163,49763,3363]),([44,323,80],[22163,10,12563]),([344,76,95],[10,10,32963]),([4,88,101],[19483,12,8281]),([184,87,100],[10,12283,17923]),([384,78,97,363],[10,10,2,32963,7363,24163]),([81,382,58],[9761,35361,18563]),([107,206,149],[21929,47489,15489]),([47,326,155],[22163,47761,15489]),([141,262,52],[22975,48575,18563]),([161,59],[9083]),([160,53],[25375]),([27,119],[18729]),([204,111,130,225],[12,12,4,33089,7489,24289]),([264,72,91,243],[10,10,2,32963,7363,24163]),([324,117,136,345],[12,12,4,33089,7489,24289]),([364,77,96,343],[10,10,2,32963,7363,24163]),([28,150],[50681]),([174,275,296],[47775,47775,4]),([34,312,333],[22161,22161,4]),([94,156],[22689]),([114,261],[34561]),([228,207,70],[2,39483,3523]),([234,213],[2]),([258,237],[2]),([350,238],[12]),([257,236],[2]),([371,217],[10]),([351,216],[10]),([360,381,138],[4,30683,15481]),([374,277],[10]),([14,301,327],[12,48321,25921]),([194,33],[9081]),([54,175,173],[4281,33121,32335]),([154,308,113],[12,32329,39489]),([392,255,291],[19761,2161,10]),([8,35,200],[21375,12,39777]),([287,388,9],[10161,10161,4]),([180,281,307],[50975,6163,25921]),([280,10,199],[6977,32575,10]),([288,198,219],[35761,35761,4])]),
  (8595,[],[([233,254,212],[4,2,34137]),([333,255],[10]),([24,203,89],[21921,47481,15363]),([224,112,131,245],[12,12,4,33089,7489,24289]),([164,385,118],[37881,12281,18689]),([144,100],[35523]),([238,270,291],[49321,16521,4]),([264,285,114,133],[4,12,12,3489,15489,33089]),([107,206,149],[21929,47489,15489]),([284,263,92,73],[2,10,10,15363,3363,49763]),([184,80,101],[20283,42681,4]),([44,303,94],[22123,47721,15363]),([324,117,136,345],[12,12,4,33089,7489,24289]),([4,87,108],[27523,11483,4]),([384,78,97,363],[10,10,2,32963,7363,24163]),([81,382,58],[9761,35361,18563]),([204,111,130,225],[12,12,4,33089,7489,24289]),([344,76,95,323],[10,10,2,32963,7363,24163]),([360,381,138],[4,30683,15481]),([364,77,96,343],[10,10,2,32963,7363,24163]),([33,154,275,306],[50721,47721,25081,22937,24289,6929]),([47,150,88],[47523,50561,14689]),([27,59,241],[17921,30937,49321]),([160,52],[25335]),([141,51,242],[48535,22935,24963]),([173,312],[22135]),([93,155],[22689]),([113,244],[10]),([161,119],[9089]),([28,90],[50561]),([304,116,135,325],[12,12,4,33089,7489,24289]),([193,32],[9081]),([228,207,70],[2,39483,3523]),([235,10],[2921]),([330,237],[12]),([353,256],[10]),([13,281,307],[12,48321,25921]),([153,174,260],[4,40323,40323]),([53,288,172],[29881,33121,10]),([391,198],[18937]),([8,34,200],[21335,12,39737]),([267,388,9],[10121,10121,4]),([180,261,287],[50935,6123,25921]),([268,199],[35723]),([280,219],[9337]),([213,234,192],[4,2,34137]),([249,71,221],[39523,13921,10]),([222,191,310],[46721,26923,22137])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def sl_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(4499,[],[([24,89,203],[47481,21921,24163]),([164,385,118],[37881,12281,18689]),([244,265,113,132],[4,12,12,3489,15489,33089]),([264,91,243,72],[10,2,10,24163,49763,3363]),([312,234],[10]),([317,296],[2]),([375,297],[10]),([44,283,80],[22083,10,12483]),([81,382,58],[9761,35361,18563]),([107,149,206,225],[47489,21929,30897,24289,24289,29089]),([144,100],[35523]),([184,87,111],[10,25295,5297]),([204,88,101],[10,42721,8281]),([4,93],[19683]),([224,70],[10]),([304,116,135,325],[12,12,4,33089,7489,24289]),([384,78,97,363],[10,10,2,32963,7363,24163]),([47,153,108],[47681,4161,34089]),([141,51,222],[48497,22895,7363]),([161,59],[9083]),([160,207,221],[5923,50895,29121]),([28,119],[39489]),([27,154,286],[47681,22081,6689]),([172,233,254],[47695,47695,4]),([112,287],[25129]),([32,94],[50561]),([92,284],[12]),([332,235],[10]),([364,77,96,343],[10,10,2,32963,7363,24163]),([324,117,136,345],[12,12,4,33089,7489,24289]),([344,76,95,323],[10,10,2,32963,7363,24163]),([352,236],[10]),([360,381,138],[4,30683,15481]),([12,291,261],[45281,12,44481]),([192,31],[9081]),([152,173,240],[4,40323,40323]),([52,268,171],[29881,33121,10]),([212,191,290],[2,12,22097]),([130,228,9],[29889,14681,10081]),([249,218],[35681]),([180,247,33],[49283,30095,3521]),([8,241,200],[495,12,32497]),([267,199],[12481]),([248,198,219],[35681,35681,4]),([260,388],[34895]),([390,279,369],[46897,2,34897]),([214,255,330],[50897,12,24497]),([372,237],[10]),([392,13],[4]),([338,16],[12]),([354,36],[39681]),([318,15],[12]),([309,275,74],[46895,39523,9283])]),
  (2451,[],[([24,93,263],[47641,22041,6563]),([164,385,118],[37881,12281,18689]),([107,153,245,266],[47649,22049,22049,6689,6689,4]),([27,59],[17921]),([81,58,382],[35361,9761,24963]),([144,100],[35523]),([160,152],[31643]),([31,233,270],[47641,22041,6857]),([171,223],[34683]),([161,119],[9089]),([191,221],[34681]),([244,71,90],[10,10,32963]),([28,267],[22041]),([111,204],[10]),([91,112],[4]),([224,131],[12]),([44,80],[10]),([47,88],[50561]),([141,108],[46561]),([184,87],[10]),([4,92,101],[19643,12,8441]),([228,389,198],[10041,35641,18857]),([264,114,133,285],[12,12,4,33089,7489,24289]),([291,213],[10]),([384,78,97,363],[10,10,2,32963,7363,24163]),([240,199,381],[9255,34841,34681]),([248,51,227],[39481,2,7521]),([151,220,32],[40323,49921,12]),([241,8],[34855]),([11,172],[22723]),([180,247,388],[6043,10,38041]),([284,115,134,305],[12,12,4,33089,7489,24289]),([296,275],[2]),([317,338],[4]),([311,214,290],[10,2,7657]),([354,276],[10]),([375,297],[10]),([360,16],[10]),([364,77,96,343],[10,10,2,32963,7363,24163]),([374,277],[10]),([304,116,135,325],[12,12,4,33089,7489,24289]),([331,215,234,310],[10,10,2,33257,7657,24457]),([344,76,95,323],[10,10,2,32963,7363,24163]),([351,216,235,330],[10,10,2,33257,7657,24457]),([288,309,195],[4,12,3657]),([333,35],[39641]),([391,218,237,370],[10,10,2,33257,7657,24457]),([254,73,282],[9243,34841,24163]),([312,194,281],[39655,14041,34681]),([289,13,34],[36441,3641,4]),([255,54,302],[9241,34841,24963]),([318,15],[12]),([324,75,94,303],[10,10,2,32963,7363,24163]),([332,55,174],[39641,39655,33121])]),
  (12339,[],[([165,144,67],[2,39363,3403]),([176,155],[2]),([197,218],[4]),([328,174],[10]),([349,195],[10]),([216,237],[4]),([368,157],[10]),([333,75,312],[39683,2,7723]),([177,156],[2]),([348,175],[10]),([369,196],[10]),([217,238],[4]),([327,255,276],[15691,46891,4]),([329,194],[10]),([360,78,381],[30563,4,24161]),([212,233,70],[4,43729,2889]),([128,307,161],[22131,34561,42921]),([296,317],[4]),([338,374,36],[10,30441,39721]),([370,58,37],[3683,18881,2]),([17,339],[10]),([375,396,117],[4,39729,22601]),([81,382,51],[9761,48529,27681]),([44,143,86],[21803,47401,15363]),([101,50,222],[25289,50889,24963]),([24,52,94],[5331,47681,50563]),([100,59,221],[8961,50889,49281]),([25,93,241],[47681,529,6561]),([261,284,5],[25801,34889,38081]),([264,87,6],[34891,38081,14601]),([120,385,112],[10,23723,27721]),([113,290,254],[25289,47729,12]),([32,139,140],[18931,18931,4]),([260,7,386],[34891,34891,2]),([265,138,159],[12481,12481,4]),([132,225],[10]),([245,152,291],[12,26889,22131]),([33,95,303],[50561,24961,6563]),([13,234],[22881]),([280,304],[5003]),([390,198,269],[10,45281,16481]),([207,29,171],[39401,12,27683]),([249,200],[35723]),([330,351,15,116],[4,36481,3689,36481,18929,22603]),([347,277,256,326],[46891,15691,2,2,34891,6889]),([354,322,56],[14123,39721,3363]),([353,136,298],[39689,12,4531]),([367,257,346],[15691,2,6889]),([325,352,137,236],[26129,12,489,3729,10,33291]),([350,371,57,96],[4,3683,36489,18881,36489,32961]),([318,297],[2]),([340,77,361],[30563,4,24161]),([359,97,363],[30601,4961,24163]),([364,16,341],[36201,44201,12]),([373,299],[12]),([343,76,320],[18563,10563,40163]),([362,158,393],[46603,21283,30091]),([365,342],[13763]),([372,344],[10931]),([394,300],[12]),([321,235],[15681]),([323,14],[36161])]),
  (18483,[],[([191,212,269],[4,12,15783]),([354,276,333],[10,2,7783]),([31,249,233],[22041,47641,25383]),([171,192,268],[4,12,15783]),([194,173,287],[2,10,15783]),([254,312,153,286],[22183,9251,34849,17371,14051,15783]),([234,255],[4]),([291,392,258],[10161,35761,18983]),([311,259,290],[12563,2,49361]),([174,195],[4]),([371,217],[10]),([114,215,236],[50849,50849,4]),([348,156],[10]),([177,198],[4]),([351,277,372],[12,4,24583]),([374,296,319],[10,12,40561]),([11,235,241],[19763,12,8561]),([134,310,281],[25249,34561,44441]),([154,175],[4]),([391,218],[10]),([197,176],[2]),([368,157],[10]),([347,178],[12]),([34,95,323],[50601,24961,24163]),([44,143,86],[21803,47401,15363]),([24,59,201],[17801,30851,49241]),([25,50],[26049]),([81,49,202],[48449,22849,24963]),([111,309,330],[22169,22169,4]),([91,245,30],[12,32201,39361]),([51,220,244],[10,25001,5003]),([71,110],[33003]),([131,205],[10]),([101,58,382],[12161,37761,24963]),([100,144],[5803]),([331,257,352],[12,4,7783]),([360,381,78],[4,30563,15361]),([94,280,35],[40203,49801,12]),([74,284,115],[7403,4163,12]),([54,96],[50563]),([14,301,324],[12,48201,25801]),([214,193,288],[2,10,15783]),([120,87,224],[30563,49243,451]),([5,140,221],[12,449,50851]),([304,6,385],[38161,38161,2]),([165,67],[39363]),([240,7,139],[34851,9249,10]),([285,138,159],[35761,35761,4]),([305,386],[38161]),([225,151],[12]),([300,394],[10]),([389,228],[2041]),([317,76,342],[9363,34961,24163]),([345,318,366],[46969,4,34969]),([369,17],[36441])]),
  (6195,[],[([317,296],[2]),([375,297],[10]),([165,144,67],[2,39363,3403]),([175,154],[2]),([196,217],[4]),([308,173],[10]),([348,156],[10]),([177,198],[4]),([312,74,291],[39643,2,7683]),([176,155],[2]),([197,218],[4]),([328,174],[10]),([368,157],[10]),([195,216],[4]),([307,234,255],[15651,46851,4]),([360,78,381],[30563,4,24161]),([191,212,69],[4,43689,2849]),([275,301],[34841]),([128,287,161],[22091,34561,42881]),([338,16],[12]),([354,36],[39681]),([318,15],[12]),([333,302,35],[14083,39641,3361]),([327,236,55],[451,39403,32441]),([309,330,115,14],[4,3649,36441,18889,36441,14603]),([329,350,95,56],[4,36449,3643,36449,18841,49761]),([332,135,277],[39649,12,4491]),([347,237,116],[451,39409,32489]),([306,235,214],[449,15651,2]),([349,370,96,37],[4,36449,3641,36449,18881,49801]),([369,58,97],[3643,36449,32961]),([17,339],[10]),([396,343,117],[48161,22601,12]),([340,77,361],[30563,4,24161]),([359,257,363],[30883,4961,24483]),([374,57],[39683]),([367,278,137],[46891,10,9289]),([320,76,341],[30563,4,24161]),([364,59,382],[3403,29003,7363]),([395,256,323],[22881,48161,34843]),([344,321],[44201]),([353,136,322],[39689,14083,34601]),([352,325],[14049]),([276,75,326],[9283,34889,29803]),([319,215,331],[30841,5281,12]),([300,13],[10]),([305,94],[10]),([298,362],[34883]),([303,280],[10563]),([324,342],[29003]),([304,93,283],[10,2,24163]),([346,158,371],[12,26091,7691]),([373,299],[12]),([345,138],[12]),([394,310],[48441]),([311,233],[10]),([351,365],[29289]),([372,279],[12]),([393,284],[48201]),([366,159],[12]),([392,260],[12]),([44,143,86],[21803,47401,15363]),([81,202,49],[22849,48449,18563]),([101,50,92],[25289,1241,50563]),([24,51,201],[5291,30851,10]),([100,221],[50889]),([25,87,264],[50561,22041,46891]),([240,7,139],[34851,9249,10])]),
  (17459,[],[([170,191,149],[4,2,34011]),([354,276],[10]),([174,286,309],[10,12,26011]),([177,346,369],[10,12,26011]),([350,196],[10]),([370,197],[10]),([176,48,87],[34163,2969,32961]),([165,144,67],[2,39363,3403]),([172,7,228],[2801,3781,37203]),([178,287,308],[49361,16561,4]),([374,296,319],[10,12,40561]),([347,216,237],[15611,46811,4]),([30,91,243],[50601,24961,24163]),([110,49,182],[8961,34563,7363]),([44,95,143],[47761,21803,39771]),([81,382,53],[9761,48571,27761]),([101,86,244],[161,26801,46811]),([25,59,181],[38561,409,49201]),([24,96,323],[47761,22161,6563]),([100,58],[8963]),([34,195,333],[50801,22161,48581]),([114,261],[34561]),([360,381,78],[4,30563,15361]),([130,249,201],[22011,34561,42801]),([150,171,29],[4,9001,34001]),([267,206,160],[14981,35763,35603]),([50,111,109],[4161,33001,32209]),([152,31,6],[9001,2801,14011]),([128,247,161],[22011,34561,42801]),([162,68,207,129],[163,49209,46603,2009,4203,10]),([173,289,248],[12,3781,32581]),([186,175,140],[1371,35603,28563]),([388,138],[18811]),([163,153,387],[23769,36161,43761]),([164,159,327],[10601,6171,16561]),([179,158],[2]),([185,120],[35603]),([205,139],[35603]),([328,349,15],[4,36401,36401]),([268,194,33],[12,3601,32401]),([220,390,213],[10,23763,27761]),([234,133,262],[9209,34803,34601]),([270,192,11],[10,10161,14801]),([310,240,239],[12563,12563,2]),([10,215,221],[19763,12,8561]),([90,200,235],[40203,11771,42163]),([70,204,225],[7403,29763,4]),([224,5],[38003]),([330,214],[10]),([154,311,113],[30011,9009,39609])]),
  (9267,[],[([170,191,149],[4,2,34011]),([333,255,312],[10,2,7741]),([30,228,212],[22001,47601,25341]),([270,291,234],[4,12,3741]),([113,194,215],[50809,50809,4]),([173,266,152,247],[10,2,10,24541,50141,3741]),([213,267],[6811]),([233,269],[10]),([290,391,238],[38121,12521,18941]),([350,257,371],[12,4,24541]),([178,157],[2]),([370,239,258],[12,12,33341]),([373,276,352],[10,2,24541]),([10,214,221],[19723,12,8521]),([330,237,256,351],[12,12,4,33341,7741,24541]),([353,275,332],[10,2,24541]),([133,289,261],[25209,34561,44401]),([153,174],[4]),([390,198],[10]),([177,346,369],[10,12,26011]),([327,196],[12]),([360,78,381],[30563,4,24161]),([33,94,303],[50601,24961,24163]),([44,87,143],[47403,21803,6563]),([24,59,181],[17801,30811,49201]),([25,86,304],[47401,22121,46931]),([100,382,49],[34563,25209,27601]),([81,48,182],[48409,22809,24963]),([101,58],[12161]),([110,288,309],[22129,22129,4]),([90,225,29],[12,32201,39361]),([50,200,224],[10,25001,5003]),([70,109],[33003]),([130,185],[10]),([175,7],[2921]),([310,236,331],[12,4,7741]),([93,260,34],[40203,49801,12]),([13,95,281],[22561,12,6561]),([53,264,114],[7401,4161,12]),([73,284],[12]),([120,204,385],[49203,10,10001]),([5,140,201],[12,409,50811]),([150,171,129],[4,2,34011]),([165,144,67],[2,39363,3403]),([161,68,186],[12,21001,29803]),([162,128,307],[46601,26923,22131]),([172,193,248],[4,3741,10]),([207,163],[35611]),([388,138],[18811]),([205,6],[10003]),([220,139],[9209]),([265,159],[35721])]),
  (3123,[],[([296,275],[2]),([317,338],[4]),([354,276],[10]),([375,297],[10]),([374,277],[10]),([178,157],[2]),([165,144,67],[2,39363,3403]),([170,191,68],[4,43649,2809]),([174,286,309],[10,12,26011]),([175,306,329],[10,12,26011]),([176,326,349],[10,12,26011]),([177,346,369],[10,12,26011]),([287,213,234],[15611,46811,4]),([291,270,73],[2,39603,3643]),([360,381,78],[4,30563,15361]),([173,48,87],[34043,2849,32961]),([254,153,290],[9251,10,25251]),([333,35],[39641]),([44,143,86],[21803,47401,15363]),([81,382,49],[9761,48449,27601]),([24,50,92],[5251,47601,50563]),([25,59,181],[38561,409,49201]),([100,91,201],[31603,50849,6561]),([101,58],[12161]),([224,385,6],[38001,38001,4]),([221,244,5],[25801,34809,38001]),([120,30],[25249]),([111,248,212],[25209,47649,12]),([110,182,249],[34563,22009,16449]),([220,7,139],[34811,9209,10]),([225,138,159],[12401,12401,4]),([130,140,386],[18043,43641,10]),([205,150],[12]),([31,93,263],[50561,24961,6563]),([11,192],[22801]),([240,264],[5003]),([161,128,267],[46561,26841,22051]),([162,207,129],[49209,46603,10]),([186,171,268],[1211,26851,12]),([160,387,149],[10,23603,27601]),([163,206],[49209]),([164,185],[4]),([179,158],[2]),([388,172],[19641]),([288,195,34],[12,3601,32401]),([368,17],[36401]),([298,14],[12]),([353,36],[39641]),([307,54,215],[39403,411,50801]),([312,282,74],[14043,39643,163]),([311,134,256],[39609,12,4451]),([193,214,260,281],[4,40403,24401,40403,6841,4]),([269,12,114],[36441,3609,22601]),([285,310,135,194],[26049,12,409,3649,10,33211]),([154,235,289],[4411,7611,40461]),([308,55,94],[3603,36409,32961]),([255,301],[34801]),([327,115,196],[39409,12,50809]),([332,155,302],[39651,14043,34603]),([284,13],[36203]),([283,95],[12]),([279,258],[2]),([280,303],[4963])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def sl_c2 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(16947,[],[([249,228,213],[2,12,23779]),([254,275,233],[4,2,34179]),([354,276],[10]),([258,291,312],[49361,16561,4]),([351,296,317],[15779,46979,4]),([374,277],[10]),([247,191,52],[15571,3563,49961]),([256,11],[2961]),([257,350,373],[10,12,26179]),([349,176],[10]),([369,177],[10]),([109,48,162],[8961,34563,7363]),([114,175,196],[50769,50769,4]),([29,223,90],[24961,50601,15363]),([34,95,323],[50601,24961,24163]),([44,86,143],[47401,21803,24163]),([81,382,53],[9761,48571,27761]),([24,59,161],[17801,30771,49161]),([25,144],[21801]),([101,58],[12161]),([100,224],[5963]),([360,381,78],[4,30563,15361]),([152,193,241],[50771,34601,6761]),([129,170,328,181],[47571,22171,34561,46979,8361,42961]),([149,227,28],[12,9001,17161]),([165,6,67],[9961,39363,22561]),([128,140,266],[17963,30979,49363]),([185,132,153],[48579,48579,4]),([186,108,159],[10,35563,40201]),([327,348,15],[4,36361,36361]),([267,174,33],[12,3561,32361]),([151,212,248,30],[4371,12,9001,10,9161,18761]),([246,110,71],[39409,39403,49803]),([49,204,180],[25001,10,10603]),([269,10],[10161]),([89,195,201],[19771,24201,8561]),([9,91,215,220],[22561,11763,12,19769,40203,38963]),([69,184,205],[7403,29763,4]),([309,218,239],[12561,12561,4]),([289,219,310],[35763,4,16563]),([245,133,172],[12,369,33171]),([154,308,113],[12,9009,18769]),([171,242],[24363]),([270,255,72],[1379,39563,34163]),([234,281],[34761]),([329,194],[10]),([392,138],[18971]),([240,261,290],[4,49363,21161]),([243,262,332],[28963,16569,26963]),([244,265],[4]),([134,333,284],[22171,10,12571])]),
  (8755,[],[([333,255],[10]),([329,175],[10]),([349,176],[10]),([353,256],[10]),([369,177],[10]),([373,257],[10]),([360,381,78],[4,30563,15361]),([29,90,223],[50601,24961,24163]),([44,143,86,162],[21803,47401,30771,15363,28963,24163]),([24,59,161],[17801,30771,49161]),([81,382,48],[9761,48371,27561]),([109,170,308],[47569,22129,46939]),([25,52,94],[26129,47721,50563]),([100,224,241],[5963,50929,29001]),([101,58],[12161]),([113,174,195],[50769,50769,4]),([33,275,254],[47721,47721,2]),([129,228,181],[21971,34561,42761]),([149,227,28],[12,9001,17161]),([49,110,108],[4161,33001,32209]),([151,30,6],[9001,2761,13971]),([249,171,10],[10,10121,14761]),([128,67,140],[9003,17963,40163]),([165,144,120],[2,35563,10603]),([185,159,138],[35561,35561,2]),([186,247,268],[22939,22939,4]),([307,328,14],[4,36361,36361]),([289,192,219,220],[10,12523,12523,18121,40363,4]),([9,288,201],[45323,12,42921]),([89,180,214],[40203,11731,42123]),([69,184,205],[7403,29763,4]),([269,218,239,290],[35721,35721,4,4,16521,6123]),([200,194,389],[31723,10,13321]),([309,193],[10]),([152,213,242],[4371,34603,34763]),([212,246,71],[34769,9163,39403]),([153,32],[9001]),([133,312,261],[22131,34561,42921]),([265,139],[35723]),([233,112,266],[9169,34771,12]),([245,204],[32539]),([270,132],[39569]),([311,332,34],[4,39561,18921]),([387,299,366],[46931,2,34931]),([391,237],[10]),([235,114,276],[9169,50939,50929]),([93,281,260],[24201,40203,2]),([173,264,285],[40371,24369,4]),([73,284],[12]),([5,300],[46929]),([13,95,303],[22561,48161,6563]),([53,304],[25003]),([280,385],[34929])]),
  (4659,[],[([312,234,291],[10,2,7699]),([317,296],[2]),([375,297],[10]),([29,170,191],[47561,47561,4]),([112,173,194],[50769,50769,4]),([109,48,162],[8961,34563,7363]),([81,382,58],[9761,35361,18563]),([44,93,143],[47681,21803,39691]),([101,86,284],[161,26881,46891]),([25,161,59],[369,38561,35561]),([100,144],[5803]),([24,94,283],[47681,22081,6563]),([32,254,270],[47681,22081,6899]),([212,151,246],[9171,34769,15699]),([192,213],[4]),([249,390,218],[10081,35681,18899]),([269,219,248],[12483,2,49281]),([332,235,311],[10,2,7699]),([369,177],[10]),([9,193,201],[19683,12,8481]),([132,268,241],[25169,34561,44361]),([152,245],[10]),([309,216,330],[12,4,7699]),([89,181,205],[6601,12,20961]),([69,204,28],[12,8841,18601]),([49,288,180],[22083,10,12483]),([129,108],[2]),([149,128,227],[2,12,21971]),([289,215,310],[12,4,7699]),([389,178],[10]),([12,33],[4]),([92,240,113],[40203,4,30603]),([52,244,265],[7401,29761,4]),([172,261],[24361]),([72,264],[12]),([5,140],[12]),([67,165,6],[29763,14561,9961]),([120,184,385],[49163,10,9961]),([186,158],[35561]),([185,138,159],[35561,35561,4]),([200,139,381],[9169,34761,34561]),([260,386],[34891]),([287,13,308],[36361,4,48361]),([387,279,366],[46891,2,34891]),([329,217,236,350],[12,12,4,33299,7699,24499]),([352,255,331],[10,2,24499]),([154,195,327],[50771,12,24371]),([349,237,370],[12,4,24499]),([360,16],[10]),([372,256,351],[10,2,24499]),([392,238,257,371],[10,10,2,33299,7699,24499]),([275,74,302],[9283,34881,24163]),([338,36],[30441])]),
  (1587,[],[([275,254],[2]),([296,317],[4]),([333,255],[10]),([354,276],[10]),([375,297],[10]),([353,256],[10]),([374,277],[10]),([373,257],[10]),([270,249,72],[2,39563,3603]),([360,381,78],[4,30563,15361]),([312,34],[39601]),([332,35],[39601]),([318,15],[12]),([338,16],[12]),([44,143,86,162],[21803,47401,30771,15363,28963,24163]),([81,382,48],[9761,48409,27561]),([24,49,91],[5211,47561,50563]),([101,90,244],[1161,26801,12]),([25,59,161],[38561,369,49161]),([100,58,181],[8963,50809,49161]),([149,170,67,128],[4,43609,2,2769,33969,4203]),([165,144,6,129],[2,9961,12,36203,23611,27603]),([204,120,385],[12363,37961,10]),([201,140,5],[9171,34769,10]),([109,192,171],[47609,47609,2]),([110,139],[38761]),([29,224,191],[25001,47561,30811]),([30,92,243],[50561,24961,6563]),([200,159,138],[9171,9171,2]),([205,228],[25969]),([185,248],[26809]),([10,240],[12]),([186,158],[35561]),([220,386],[34811]),([247,11,268],[36361,4,48361]),([387,239,366],[46811,2,34811]),([152,287,193],[12,50771,15571]),([233,261],[34761]),([267,288,12,33],[4,36361,3561,36361,18801,4]),([278,13],[12]),([352,36],[39601]),([298,14],[12]),([172,262,53],[24363,49963,3363]),([291,153,265],[39611,14009,10]),([290,133,235],[39569,12,4411]),([266,173,194],[12,371,4]),([372,37],[39601]),([390,57,362],[39563,13963,24963]),([391,137,370],[39611,2,29969]),([258,117],[9209]),([367,217,238,346],[15611,46811,2,4,34769,34811]),([17,178,361],[22761,12,6761]),([396,197,340],[22761,12,40403]),([363,97,76,341],[15363,10,44161,2,6601,24161]),([359,77,364],[30561,5001,12]),([259,263,93],[4961,30561,163]),([392,113],[22601]),([260,73,283,94],[30563,4963,30563,24963,4,163]),([279,114],[30601]),([393,214],[22801]),([264,54,282],[3403,29003,7363]),([269,134,281],[3611,29201,34561]),([234,213,286],[2,34809,24409]),([311,154,285],[39611,14009,10])]),
  (16691,[],[([108,170,207],[47529,21929,6731]),([228,150],[10]),([254,233],[2]),([354,276],[10]),([128,327,161],[22171,34561,42961]),([28,203,89],[24961,50601,15363]),([248,151,227],[10,2,7531]),([348,156,175],[10,10,33131]),([44,323,95],[22163,47761,15363]),([24,59,261],[17801,30971,49361]),([25,53],[26169]),([81,52,262],[48569,22969,24963]),([101,58,382],[12161,37761,24963]),([100,204],[5923]),([114,275,296],[47769,47769,4]),([34,312,333],[22161,22161,4]),([234,213],[2]),([258,237],[2]),([350,238],[12]),([257,236],[2]),([371,217],[10]),([351,216],[10]),([374,277],[10]),([165,132,266,287],[48577,22977,22977,25131,25131,4]),([194,133],[9129]),([174,195],[4]),([285,386,138],[10161,35761,18731]),([185,164,48],[2,39361,3401]),([360,381,78],[4,30563,15361]),([368,157,176,347],[10,10,2,33131,7531,24331]),([88,160,29],[40203,49801,12]),([68,173,109],[27769,4163,43771]),([8,90,181],[22561,12,6561]),([180,139],[9129]),([328,9],[38161]),([134,309,33],[29929,8961,39521]),([388,158,177,367],[10,10,2,33131,7531,24331]),([184,120,265],[12323,50977,49363]),([268,171,152,247],[10,10,2,49931,24331,7531]),([225,192,246],[46729,4,34729]),([392,113,255,291],[22601,19761,2161,47769,2171,10]),([305,281,74],[13761,39363,12]),([94,280,35],[40203,49801,12]),([154,284,115],[40331,49929,12]),([54,96],[50563]),([14,301,324],[12,48201,25801]),([5,200],[46729]),([304,385],[38161]),([300,10,389],[34977,34977,2]),([308,198,219],[12561,12561,4]),([288,199],[35763]),([214,311,193],[12,2,17377]),([394,297,15],[10,4,14961])]),
  (8499,[],[([108,170,207],[47529,21929,6731]),([228,150],[10]),([233,254,212],[4,2,34137]),([333,255],[10]),([128,307,161],[22131,34561,42921]),([28,203,89],[24961,50601,15363]),([238,270,291],[49321,16521,4]),([328,155,174],[10,10,33131]),([44,303,94],[22123,47721,15363]),([33,95],[50561]),([24,90,52],[47521,5331,49763]),([25,59,241],[38561,529,49321]),([81,51,242],[48529,22929,24963]),([113,175],[50729]),([101,58,382],[12161,37761,24963]),([100,204],[5923]),([48,109,160],[4161,10,40203]),([348,156,327],[10,2,7531]),([165,131,246,267],[48537,22937,22937,25131,25131,4]),([235,10],[2921]),([88,29,172],[49801,27731,27723]),([8,194,200],[11723,12,38923]),([68,164,181],[7403,24161,29001]),([185,386,138],[37921,12321,18731]),([193,132],[9129]),([173,289,275],[12,19737,537]),([265,139],[35723]),([180,248],[49323]),([225,151,192],[12,46729,4331]),([226,191,70],[46729,39403,9123]),([221,71,112],[12,46561,4163]),([222,245],[20963]),([133,312,261],[22131,34561,42921]),([249,234,213],[1337,12,2]),([184,120,385],[12323,37921,10]),([268,198,9],[35721,10123,12]),([288,153],[10]),([308,196],[12]),([388,158,177,367],[10,10,2,33131,7531,24331]),([280,219,381],[9337,34921,34721]),([360,16],[10]),([220,32,311],[12,16523,22121]),([223,269,390],[49329,36161,10121]),([224,310],[6131]),([239,218],[2]),([391,199],[3737]),([285,264,53],[2,39361,3401]),([368,157,176,347],[10,10,2,33131,7531,24331]),([73,260,34],[40163,49761,12]),([93,281,304],[24201,12,25801]),([5,114],[19723]),([13,284],[48203]),([236,329,352],[10,12,26137])]),
  (4403,[],[([108,174,287],[47689,22089,6731]),([28,89,203],[50601,24961,24163]),([128,207,161],[21931,34561,42721]),([312,234],[10]),([317,296],[2]),([375,297],[10]),([44,283,93],[22083,47681,15363]),([24,59,221],[17801,30891,49281]),([25,51,204],[26089,21921,7403]),([81,58,382],[35361,9761,24963]),([100,284],[6083]),([101,222],[50889]),([112,233,254],[47689,47689,4]),([32,94],[50561]),([332,235],[10]),([165,386,138],[9921,35521,18731]),([308,154,173],[10,10,33131]),([48,109,160],[4161,10,40203]),([328,155,307],[10,2,7531]),([352,236],[10]),([12,291,261],[45281,12,44481]),([245,152,193],[12,46729,4331]),([88,171,29,247],[27691,49801,2091,32321,24331,2083]),([8,181],[12]),([68,164,185],[7403,29763,4]),([192,131,226],[9129,34731,7531]),([172,225,269],[6729,12,26889]),([132,31],[8961]),([92,113,240],[4,40203,40203]),([52,265,111],[29761,33001,10]),([72,33,244],[49761,7403,7401]),([212,191,290],[2,12,22097]),([70,219,249],[40161,2089,49283]),([150,9,228],[14721,12,2081]),([248,200,199],[35683,35683,2]),([268,198],[12481]),([241,264,5],[25801,6889,38083]),([120,184,385],[5923,10,37921]),([180,139,381],[9129,34721,34561]),([260,389],[34897]),([288,195],[12]),([388,158,177,367],[10,10,2,33131,7531,24331]),([390,279,369],[46897,2,34897]),([214,255,330],[50897,12,24497]),([348,156,175,327],[10,10,2,33131,7531,24331]),([360,16],[10]),([368,157,176,347],[10,10,2,33131,7531,24331]),([372,237],[10]),([392,13],[4]),([309,331,216],[26097,12,3697]),([310,14,35],[36481,3681,4]),([275,74,302],[9283,34881,24163]),([338,36],[30441])]),
  (2355,[],[([28,173,267],[47641,22041,6731]),([108,170],[47529]),([111,233,249,270],[47649,22049,22049,6857,6857,4]),([191,227],[10]),([171,192],[4]),([8,172,181],[19643,12,8441]),([128,161],[34561]),([88,160],[40203]),([131,221],[34561]),([48,164,185],[7401,29761,4]),([68,184],[12]),([165,386,138],[9921,35521,18731]),([225,139],[35643]),([228,389,198],[10041,35641,18857]),([248,151],[10]),([291,213],[10]),([24,93,263],[47641,22041,6563]),([31,92],[50601]),([44,382],[43401]),([81,58],[35361]),([101,59],[8963]),([25,264],[22041]),([100,381],[34561]),([240,385],[34849]),([180,268],[6043]),([388,158,177,367],[10,10,2,33131,7531,24331]),([245,224,51],[2,39361,3401]),([91,220,32],[40203,49801,12]),([71,112],[4163]),([120,241],[4449]),([5,244],[45243]),([11,260],[12]),([288,195,214,309],[12,12,4,33257,7657,24457]),([296,275],[2]),([311,256],[12]),([317,338],[4]),([354,276],[10]),([375,297],[10]),([360,16],[10]),([374,277],[10]),([308,196,215,329],[12,12,4,33257,7657,24457]),([331,234,310],[10,2,24457]),([348,156,175,327],[10,10,2,33131,7531,24331]),([351,216,235,330],[10,10,2,33257,7657,24457]),([328,155,174,307],[10,10,2,33131,7531,24331]),([368,157,176,347],[10,10,2,33131,7531,24331]),([391,218,237,370],[10,10,2,33257,7657,24457]),([333,35],[39641]),([318,15],[12]),([353,36],[39641]),([371,217,236,350],[10,10,2,33257,7657,24457]),([285,154,306,135],[12,4,12,24331,49931,3531]),([298,14],[12]),([395,96,320],[22561,12,40203]),([359,363,37],[4961,12,39241]),([396,97,340],[22561,12,40203]),([17,78,361],[22561,12,10]),([339,76,117,343],[30561,30601,4961,4163,24963,10])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def sl_c3 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(819,[],[([254,233],[2]),([275,296],[4]),([317,338],[4]),([312,234],[10]),([333,255],[10]),([354,276],[10]),([375,297],[10]),([332,235],[10]),([353,256],[10]),([374,277],[10]),([352,236],[10]),([373,257],[10]),([44,223,90],[21963,47561,15363]),([81,382,48],[9761,48371,27561]),([24,59,161],[17801,30771,49161]),([25,89,224],[47521,21961,12]),([101,58],[12161]),([100,204],[5923]),([128,227,170],[21971,47569,15531]),([165,386,138],[9921,35521,18731]),([185,139],[12323]),([180,228],[5963]),([181,5],[34729]),([184,120,385],[12323,37921,10]),([108,171],[47569]),([28,381],[43561]),([29,91],[50561]),([9,220],[12]),([200,389],[10]),([249,71],[39523]),([360,16],[10]),([372,237],[10]),([291,33],[39561]),([311,34],[39561]),([298,14],[12]),([331,35],[39561]),([318,15],[12]),([278,13],[12]),([351,36],[39561]),([212,151,241],[9171,34721,24321]),([258,12],[12]),([371,37],[39561]),([270,242,32],[13963,39521,3361]),([10,172,240],[22721,12,40363]),([239,243,92],[4961,30561,163]),([391,247,112],[48321,22601,3569]),([245,152,266,133],[12,4,12,24331,49931,3531]),([269,52,214],[39521,12,4363]),([246,267,132,153],[4,3531,12,10,3531,4]),([213,72,261],[9163,34721,24161]),([248,262,53],[29163,3563,3363]),([290,73,192],[39563,39577,33163]),([289,173,265],[10,13929,6769]),([244,11,113],[36203,12,22601]),([259,93,260],[30561,4,40203]),([392,193,263],[22761,48161,34723]),([268,282,54],[29163,3563,3363]),([264,174,281],[30731,29001,6761]),([310,286,114],[13971,39529,3529]),([279,94,280],[30561,4,40203]),([393,194,283],[22761,48161,34723]),([309,134,216],[39529,12,4371]),([285,154,306,135],[12,4,12,24331,49931,3531]),([288,74,302,55],[3563,29163,3563,24163,49763,3363]),([215,301],[34721]),([287,175,305],[12,29129,6769]),([284,307,115],[5131,12,3569]),([330,75],[39563]),([329,155,308],[39531,2,7571]),([299,95,300],[30561,4,40203]),([394,195,303],[22761,48161,34723])])]

def sl_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  sl_c0 ++ sl_c1 ++ sl_c2 ++ sl_c3

def sl_pred (c : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ))) (sm : ℕ) : Bool :=
  (sm < 2 ^ 20) &&
  (if 2 * 20 + sum1cvD1 20 sm ≤ 172 then true
   else (c.find? (fun e => e.1 == sm)).elim false fun e => ckOrbitOk 19 1 sm 172 e.2.1 e.2.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_0 : ([4883, 37011]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_1 : ([12435, 34963]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_2 : ([18579, 6291]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_3 : ([33939, 17555]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_4 : ([9363, 3219]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_5 : ([16787, 8595]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_6 : ([4499, 2451]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_7 : ([12339, 18483]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_8 : ([6195, 33843]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_9 : ([17459, 9267]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_10 : ([3123, 16947]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_11 : ([8755, 4659]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_12 : ([1587, 16691]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_13 : ([8499, 4403]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
lemma part_14 : ([2355, 819]).all (sl_pred sl_certs) = true := by decide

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


lemma all_orbs_ok : ∀ sm ∈ [4883, 37011, 12435, 34963, 18579, 6291, 33939, 17555, 9363, 3219, 16787, 8595, 4499, 2451, 12339, 18483, 6195, 33843, 17459, 9267, 3123, 16947, 8755, 4659, 1587, 16691, 8499, 4403, 2355, 819], sl_pred sl_certs sm = true := by
  intro sm hsm
  have hsp : [4883, 37011, 12435, 34963, 18579, 6291, 33939, 17555, 9363, 3219, 16787, 8595, 4499, 2451, 12339, 18483, 6195, 33843, 17459, 9267, 3123, 16947, 8755, 4659, 1587, 16691, 8499, 4403, 2355, 819] = [4883, 37011] ++ [12435, 34963] ++ [18579, 6291] ++ [33939, 17555] ++ [9363, 3219] ++ [16787, 8595] ++ [4499, 2451] ++ [12339, 18483] ++ [6195, 33843] ++ [17459, 9267] ++ [3123, 16947] ++ [8755, 4659] ++ [1587, 16691] ++ [8499, 4403] ++ [2355, 819] := rfl
  rw [hsp] at hsm
  simp only [List.mem_append] at hsm
  rcases hsm with ((((((((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13) | h14)
  · exact List.all_eq_true.mp part_0 sm h0
  · exact List.all_eq_true.mp part_1 sm h1
  · exact List.all_eq_true.mp part_2 sm h2
  · exact List.all_eq_true.mp part_3 sm h3
  · exact List.all_eq_true.mp part_4 sm h4
  · exact List.all_eq_true.mp part_5 sm h5
  · exact List.all_eq_true.mp part_6 sm h6
  · exact List.all_eq_true.mp part_7 sm h7
  · exact List.all_eq_true.mp part_8 sm h8
  · exact List.all_eq_true.mp part_9 sm h9
  · exact List.all_eq_true.mp part_10 sm h10
  · exact List.all_eq_true.mp part_11 sm h11
  · exact List.all_eq_true.mp part_12 sm h12
  · exact List.all_eq_true.mp part_13 sm h13
  · exact List.all_eq_true.mp part_14 sm h14

lemma main_ok :
    CrossAndChordEngines →
      let L := 20
      ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
        (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        (∀ k : ℕ, 19 ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
        let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
        (∃ sm ∈ [4883, 37011, 12435, 34963, 18579, 6291, 33939, 17555, 9363, 3219, 16787, 8595, 4499, 2451, 12339, 18483, 6195, 33843, 17459, 9267, 3123, 16947, 8755, 4659, 1587, 16691, 8499, 4403, 2355, 819], ∀ j : Fin L, j ∈ S ↔ sm.testBit j.val = true) →
        (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card ≤ eC14_20 19 1 6 := by
  intro hCC
  dsimp only
  intro G hbip hxy hyx hmid ⟨sm, hsm_mem, hiff⟩
  have hp := all_orbs_ok sm hsm_mem
  unfold sl_pred at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨hsm_lt, hok⟩
  have hmask : maskOfFinset (Finset.univ.filter fun j : Fin 20 => G.Adj (Sum.inl ⟨20, by omega⟩) (Sum.inr j)) = sm := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [maskOfFinset_testBit]
    by_cases hj : j < 20
    · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      exact ⟨fun ⟨_, hmem⟩ => (hiff ⟨j, hj⟩).mp hmem, fun hb => ⟨hj, (hiff ⟨j, hj⟩).mpr hb⟩⟩
    · have hl : decide (∃ h : j < 20, (⟨j, h⟩ : Fin 20) ∈ Finset.univ.filter fun j : Fin 20 => G.Adj (Sum.inl ⟨20, by omega⟩) (Sum.inr j)) = false := by
        rw [decide_eq_false_iff_not]; rintro ⟨h, _⟩; exact hj h
      rw [hl]
      exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hsm_lt (Nat.pow_le_pow_right (by omega) (by omega)))).symm
  have heq : eC14_20 19 1 6 = 172 := by decide
  rw [heq]
  by_cases hfree : 2 * 20 + sum1cvD1 20 sm ≤ 172
  · exact ckOrbitOk_sound (m := 19) (d := 1) (B := 172) (by omega) (by omega) (by omega) hCC G hbip hxy hyx hmid [] [] (by
      rw [hmask]; unfold ckOrbitOk; simp [hfree])
  · simp only [hfree, ↓reduceIte] at hok
    cases hf : sl_certs.find? (fun e => e.1 == sm) with
    | none => rw [hf] at hok; simp only [Option.elim] at hok; cases hok
    | some e =>
      rw [hf] at hok; simp only [Option.elim] at hok
      exact ckOrbitOk_sound (m := 19) (d := 1) (B := 172) (by omega) (by omega) (by omega) hCC G hbip hxy hyx hmid e.2.1 e.2.2 (by
        rw [hmask]; exact hok)

end H4ValidEC_19_1_6_S4

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 :=
  H4ValidEC_19_1_6_S4.main_ok
