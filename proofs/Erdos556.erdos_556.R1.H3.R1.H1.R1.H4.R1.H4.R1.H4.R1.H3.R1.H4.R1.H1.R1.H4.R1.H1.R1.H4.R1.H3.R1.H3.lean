import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1

namespace H4ValidEC_19_1_6_S3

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
  [(35107,[],[([375,354,339],[2,12,11001]),([365,139,158,386],[12,12,4,33131,7531,24331]),([368,176,157,347],[10,10,2,49931,24331,7531]),([371,236,217,350],[10,10,2,50057,24457,7657]),([360,381,16],[4,10,21401]),([28,170,89],[47521,50601,14731]),([25,86,107],[47401,47401,4]),([165,129,286,307],[12,23017,23017,617,617,4]),([185,88,227],[10,50857,2051]),([245,110,224],[10,2,15657]),([225,246,132,151],[4,12,12,3531,15531,33131]),([68,184,161],[12,10,44201]),([191,222,70,249],[34721,9123,22057,24457,21123,22043]),([111,237,329],[19811,45411,6857]),([131,205],[10]),([171,192,270],[4,45257,12]),([31,92,267],[50601,25121,48331]),([51,220,112],[10,50601,30603]),([71,172,221],[50723,10,6721]),([288,153],[10]),([48,326,160],[22203,10,12603]),([108,67,162,186],[32203,6601,12,15531,21923,21003]),([128,164],[10]),([8,174],[27803]),([305,136,155],[12,12,33131]),([328,389,198],[38201,12601,18857]),([228,289,310],[23023,23023,4]),([248,199],[12443]),([308,196,215],[12,12,33257]),([388,177,367],[10,2,24331]),([268,194,213],[12,12,33257]),([348,175],[10]),([35,96,117],[50601,50601,4]),([285,244,93],[32623,10,7823]),([325,114,264],[10,9423,10]),([5,116,121],[19803,12,8601]),([45,100,344],[10,22203,6203]),([265,120,304],[12443,33423,49403]),([385,98,324],[10,45401,16601]),([65,143,24],[12,8841,17001])]),
  (18723,[],[([354,276,333],[10,2,7783]),([345,138,157,366],[12,12,4,33131,7531,24331]),([368,199,218,389],[12,12,4,33257,7657,24457]),([348,156,175,327],[10,10,2,33131,7531,24331]),([351,216,235,330],[10,10,2,33257,7657,24457]),([365,139,158,386],[12,12,4,33131,7531,24331]),([360,381,98],[4,30603,15401]),([371,217,236,350],[10,10,2,33257,7657,24457]),([374,296,277,353],[10,10,2,50183,24583,7783]),([31,233,92],[47641,50601,14851]),([34,95,116],[50601,50601,4]),([25,86,107],[47401,47401,4]),([165,129,186],[12,4,7531]),([68,184,89,203],[12,4,12,7657,33257,15657]),([305,284,110],[2,34977,24577]),([225,132,151,246],[12,12,4,33131,7531,24331]),([245,91],[10]),([28,306,173],[22161,47641,15531]),([285,154,113],[12,6983,14731]),([308,170,287],[34977,2,15777]),([48,160],[10]),([185,88,227],[10,50857,2051]),([248,192,290],[25383,50983,25257]),([228,198,249],[35641,4,16441]),([191,70,222,309],[9123,34721,22177,15657,22163,26963]),([111,265],[12]),([171,268],[12]),([131,205,224],[10,10,33257]),([51,220,244],[10,25001,5003]),([71,221],[10]),([288,195,214],[12,12,33257]),([8,176],[19761]),([108,67,162],[32203,6601,15531]),([128,164],[10]),([11,255,312],[11763,37363,7783]),([134,73,282],[9003,34601,15783]),([174,328],[12]),([234,331],[12]),([114,135],[4]),([291,392,258],[10161,35761,18983]),([311,259],[12563])]),
  (17187,[],[([254,275,233],[4,2,34179]),([354,276],[10]),([258,291,312],[49361,16561,4]),([351,296,317],[15779,46979,4]),([374,277],[10]),([185,139,86],[12323,34731,30601]),([365,158,386],[12,4,24331]),([165,266,129],[22977,12,6977]),([245,133,110],[12,10,44579]),([243,52,111],[3403,15403,33001]),([256,132,171],[34171,2977,33171]),([194,261,73],[34721,9123,12]),([249,228,71],[2,39523,3563]),([257,350,373],[10,12,26179]),([345,138,157,366],[12,12,4,33131,7531,24331]),([360,381,98],[4,30603,15401]),([25,89,224],[47521,21961,12]),([285,135,306,154],[12,4,12,7531,33131,15531]),([305,90,113],[34979,10,26179]),([128,162,67],[34601,9003,24331]),([205,120,108],[12323,10,23563]),([265,92,184],[10,32577,3777]),([385,115,204],[19761,45161,39777]),([65,143,24],[12,8841,17001]),([225,121,100],[42761,20363,2]),([5,116,95],[19761,19761,2]),([45,81],[10]),([34,175,327],[50761,25121,24331]),([325,137,156,346],[12,12,4,33131,7531,24331]),([109,170,48,227],[19571,32201,48331,33961,24331,21963]),([28,53,2],[5379,43561,43763]),([29,59,60],[38721,39523,4]),([114,282,333],[6601,45371,26963]),([134,262,284],[34603,10,25803]),([161,58,79],[35521,35521,4]),([180,328],[6163]),([181,382],[37921]),([101,68],[48371]),([44,91],[47563]),([223,244,10],[4,36201,36201]),([214,33],[9121]),([263,242,193],[2,46723,46723]),([102,304,383],[26961,9801,46161]),([392,218],[18979]),([74,195,281],[4323,10,34721]),([174,280,35],[40363,49961,12]),([94,301,324],[24201,12,25801])]),
  (8995,[],[([333,255],[10]),([185,139,86],[12323,34731,30601]),([365,158,386],[12,4,24331]),([165,246,129],[22937,12,6937]),([325,137,156,346],[12,12,4,33131,7531,24331]),([345,138,157,366],[12,12,4,33131,7531,24331]),([353,256],[10]),([360,381,98],[4,30603,15401]),([373,257],[10]),([128,162,286,67],[34601,22131,9003,26923,24331,17323]),([265,134,110],[12,6937,14139]),([25,89,224],[47521,21961,12]),([285,90,112],[34939,10,26139]),([245,120,108],[35723,40539,23563]),([205,121,24],[42721,45923,10]),([225,132,109],[12,10,44537]),([65,143,44],[12,2,17003]),([385,114,204],[19721,45161,39737]),([5,115,94],[19721,19721,2]),([45,100,304],[10,22123,6123]),([305,136,155,326],[12,12,4,33131,7531,24331]),([33,174,275,307],[50761,47721,25121,22939,24331,6931]),([68,184,161],[12,10,44201]),([193,254,52],[47737,9121,34121]),([243,32,93],[3401,12,50601]),([233,192,262],[9177,34763,24361]),([113,72,241],[32203,6601,10]),([133,264,242],[10,34603,44203]),([213,312,261],[22139,34721,42921]),([91,239,270],[40201,2131,49323]),([28,59,60],[17961,18763,4]),([101,58,2],[35401,6603,12]),([29,170,227],[47561,25121,24331]),([48,79],[17961]),([81,102],[4]),([223,10],[36201]),([71,228,212],[7563,4363,23739]),([151,220],[40323]),([180,308],[6123]),([181,382],[37921]),([249,200],[35723]),([269,218],[35721]),([311,332,14],[4,36521,36521]),([391,299,370],[46939,2,34939]),([383,219,362],[46763,2,34763]),([280,175],[30723]),([173,260,34],[40363,49961,12]),([235,194,276],[9177,50939,50937]),([303,73],[10]),([284,13],[36203])]),
  (4899,[],[([185,139,86],[12323,34731,30601]),([165,386,129],[9921,12,19521]),([192,242,71],[34721,9123,24499]),([212,291,241],[22099,34721,42881]),([312,234],[10]),([317,296],[2]),([365,97],[10]),([375,297],[10]),([128,266,162,67],[22091,34601,9003,42883,17283,24331]),([249,111,219,90],[10091,35683,10091,40201,2,30601]),([25,114,93],[47681,47681,2]),([245,133,152],[12,12,33131]),([265,89],[34897]),([325,137,156,346],[12,12,4,33131,7531,24331]),([332,235,254,311],[10,10,2,33299,7699,24499]),([32,174,284],[50721,25001,40371]),([112,173,287],[22771,48331,24331]),([132,225,244],[10,10,33299]),([108,120,205],[17963,12,5923]),([28,2,204],[43561,25001,37161]),([29,59,60],[38721,39523,4]),([181,58,79],[12321,12321,4]),([101,65],[12]),([180,138],[9131]),([5,121,109],[12,19523,1121]),([48,100,382],[36371,43561,6603]),([161,68,24],[12,40371,43563]),([44,94],[47683]),([45,81],[10]),([143,102,184],[14731,4331,26721]),([223,92],[12]),([285,135,154,306],[12,12,4,33131,7531,24331]),([305,136,155,326],[12,12,4,33131,7531,24331]),([383,279,362],[46883,2,34883]),([345,157,366],[12,4,24331]),([352,236,255,331],[10,10,2,33299,7699,24499]),([372,237,256,351],[10,10,2,33299,7699,24499]),([385,98,264],[10,45281,16481]),([360,381,158],[4,30723,15521]),([260,218,390],[9299,34899,25299]),([269,248,52],[2,39521,3561]),([72,283,113],[12,50603,15403]),([172,240,33],[40363,49961,12]),([200,389,193],[10,31683,19681]),([261,288,9],[25961,34897,38081]),([12,268],[48363]),([309,330,216],[4,12,3699]),([392,238,257,371],[10,10,2,33299,7699,24499])]),
  (12387,[],[([186,165,68],[2,39403,3443]),([196,175],[2]),([217,238],[4]),([329,194],[10]),([369,177],[10]),([333,75,312],[39683,2,7723]),([360,98,381],[30603,4,24201]),([197,176],[2]),([349,195],[10]),([216,237],[4]),([328,255,276],[15693,46893,4]),([218,269,290],[6081,16521,4]),([212,233,90],[4,43731,2891]),([149,308,181],[22133,34601,42921]),([296,317],[4]),([338,374,36],[10,30441,39721]),([370,58,37],[3683,18881,2]),([17,339],[10]),([375,396,137],[4,39731,22641]),([363,342,158,257],[2,46643,15683,46643,481,33291]),([368,298,277,347],[46933,15733,2,2,34933,34891]),([348,297,56],[46933,39443,9321]),([359,97,365],[30601,5041,12]),([323,15,116],[36201,12,22641]),([340,57,364],[12,5003,25001]),([343,322,157,136],[2,46643,15443,46643,46601,2]),([350,371,16],[4,36481,36481]),([330,115,256],[36491,12,22931]),([395,320],[12]),([318,354],[10]),([353,76,321],[39683,14081,10]),([344,77,372],[3403,5331,25323]),([345,96],[10]),([327,235,351],[15693,26093,12]),([326,236,352],[491,26131,12]),([346,325],[2]),([373,156],[39693]),([95,331,14],[48491,14601,36481]),([319,324],[5001]),([341,117,362],[241,4,24201]),([332,114,311],[36531,2,48531]),([303,44,2],[17323,46121,43441]),([366,178,299],[12,46931,4533]),([367,179],[12]),([394,78,361],[39723,14121,10]),([300,59,6],[9323,34931,29801]),([393,254,280],[22881,12,40523]),([81,60,242,45],[2,22891,12,49323,23443,40533]),([215,50,29],[34123,2923,2]),([198,248,9],[49281,12,10121]),([183,8,204,289],[36201,4,16531,48201,37281,6091]),([203,150,129,182],[46643,15443,2,2,34643,34601]),([207,193,49],[1293,39441,34081]),([69,205,108],[25043,33003,10]),([389,192,200],[27721,12,18123]),([191,89],[43691])]),
  (18531,[],[([191,212,170],[4,2,34053]),([354,276,333],[10,2,7783]),([194,287,173,268],[10,2,10,24583,50183,3783]),([186,165,68],[2,39403,3443]),([197,347,370],[10,12,26053]),([351,258,277,372],[12,12,4,33383,7783,24583]),([374,296,319],[10,12,40561]),([234,282,312,73],[6841,12,32443,21243,24583,17363]),([254,233,288],[2,34853,24453]),([134,215,236],[50851,50851,4]),([31,330,249],[22161,22041,9383]),([198,177],[2]),([291,92,244],[10171,35773,3783]),([311,259,290],[12563,2,49361]),([371,278,392],[12,4,24583]),([11,235,241],[19763,12,8561]),([154,310,255,281],[25251,4451,34601,12,44441,34841]),([174,195],[4]),([391,218],[10]),([360,98,381],[30603,4,24201]),([183,108,49],[15403,3403,49801]),([196,8],[2961]),([131,309,50],[22171,9001,17361]),([34,95,116],[50601,50601,4]),([114,280,35],[40243,49841,12]),([94,301,115],[24201,4,241]),([14,304,135],[48241,22643,12]),([74,285,306],[7443,29803,4]),([54,305],[25041]),([214,193,269],[2,10,3783]),([394,297,15],[10,4,14961]),([348,217],[12]),([51,246,30],[29801,2,39401]),([71,202,130],[10,33043,46601]),([111,201,70],[6601,32203,12]),([151,206],[10]),([91,245,220],[12,40203,10643]),([331,257,352],[12,4,7783]),([171,192,150],[4,2,34053]),([69,181,207],[10,29843,21041]),([228,89,199],[10051,35643,40201]),([329,180],[20563]),([149,185,328,7],[10,22173,43641,6173,36241,46161]),([182,88],[15403]),([203,102,86],[14851,24451,1003]),([388,184,227],[48201,2041,49251])]),
  (6243,[],[([317,296],[2]),([375,297],[10]),([198,177],[2]),([183,108,49],[15403,3403,49801]),([186,165,68],[2,39403,3443]),([194,8],[2881]),([191,212,89],[4,43691,2851]),([195,307,330],[10,12,26053]),([196,327,350],[10,12,26053]),([197,347,370],[10,12,26053]),([308,234,255],[15653,46853,4]),([312,291,74],[2,39643,3683]),([360,381,98],[4,30603,15401]),([275,174,311],[9293,10,25293]),([338,16],[12]),([354,36],[39681]),([318,15],[12]),([17,218,361],[22841,12,6841]),([369,58,37],[3643,18841,2]),([374,57],[39683]),([363,342,158,137],[2,46643,15443,46643,46601,2]),([368,176,237],[10,15653,50853]),([396,117,340],[22601,12,40243]),([349,257,56],[30903,18843,9241]),([359,97,365],[30601,5041,12]),([348,277,136],[46893,39451,9251]),([343,322,157,236],[2,46643,15643,46643,441,33251]),([364,341,77],[44201,10,12]),([372,156,351],[39653,2,25291]),([373,256],[39703]),([339,96,345],[30601,5041,12]),([320,116,14],[30643,10,14601]),([395,298],[10]),([217,344,362],[40451,24443,29003]),([329,35],[18841]),([323,302,135,276],[2,15443,46883,46601,46883,4451]),([328,216,55],[12,39443,32443]),([303,114,235],[15403,443,22891]),([309,155],[3653]),([333,175,301],[39693,14081,34641]),([332,75],[39643]),([353,76,321],[39683,14081,10]),([324,94],[10]),([352,278],[12]),([326,215,305],[15651,2,40453]),([346,325],[2]),([95,331,300],[48491,40203,10883]),([319,115],[30641]),([394,304],[48201]),([306,214,285],[15651,2,40453]),([299,310],[5241]),([367,279,388],[46893,4,34893]),([366,178,392],[12,21251,30053]),([393,78],[39683]),([371,159,382],[3693,29283,34641]),([280,59,6],[9283,34891,29801]),([389,192,228,270],[19641,2041,37281,10,12,26893]),([13,79,283],[39683,48201,16481]),([69,181,150],[10,4243,46641])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def sl_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(17507,[],[([354,276],[10]),([350,196],[10]),([370,197],[10]),([374,296,319],[10,12,40561]),([360,381,98],[4,30603,15401]),([30,224,191],[25041,47601,30811]),([130,195,49],[47771,9001,34161]),([134,275,53],[47771,9001,34161]),([34,95,116],[50601,50601,4]),([170,248,29],[12,9041,17201]),([183,86,65],[24411,40413,2]),([268,153,129],[3613,10173,10981]),([68,149,107],[4243,33003,43613]),([172,213,287,131],[50813,15781,9051,24411,32411,6981]),([186,165,7,328],[2,10001,26971,36243,16573,37361]),([254,332,33],[12,9201,17361]),([263,102,69,87],[14971,40581,24573,48413,1043,29213]),([81,60,45],[2,12,23443]),([163,44,91,79,282],[17043,30013,20241,33373,47601,17801,30973,28401,15781,49363]),([25,181,2],[30813,43441,10001]),([88,207,179,309],[2011,40201,37371,35603,26971,16561]),([70,111,201],[50603,10,6601]),([243,73,291],[7781,49371,30003]),([150,205,182],[10,34643,44243]),([174,215,133],[50813,9051,32411]),([50,200,225,249],[10,25041,22003,5043,6003,5213]),([270,31,192],[10163,10,50801]),([90,244,221],[12,24201,44201]),([72,233,267,311],[4403,29843,22163,34811,12,26973]),([10,235,240],[11763,12,38963]),([92,11],[14601]),([290,245,239],[35773,35763,10641]),([110,202,226],[6601,12,21003]),([310,238,259],[12561,12561,4]),([330,214],[10]),([390,220,289],[12,2161,49363]),([234,173,261],[9213,34801,34641]),([266,140],[35763]),([26,115,144],[47761,21841,39771]),([120,304,325],[6163,6163,4]),([121,58],[12201]),([383,159,362],[46643,2,34643]),([388,59],[3603]),([392,158],[39613]),([101,164],[26641]),([206,160,387],[35603,10001,10])]),
  (9315,[],[([333,255,312],[10,2,7741]),([330,237,256,351],[12,12,4,33341,7741,24541]),([353,275,332],[10,2,24541]),([133,72,262,291],[9003,34601,22131,15741,22123,21203]),([213,267,172],[6811,32413,24541]),([233,212,269],[2,10,15741]),([30,191,224],[47601,25041,40411]),([270,391,234],[10121,12,19721]),([290,91,239],[38131,12523,40201]),([370,197],[10]),([173,214,261],[50813,34641,6801]),([153,215,194],[50813,50813,2]),([10,289,221],[45323,12,42921]),([350,238,257,371],[12,12,4,33341,7741,24541]),([373,276,352],[10,2,24541]),([390,198],[10]),([130,181,69],[34601,9003,12]),([360,381,98],[4,30603,15401]),([33,94,115],[50601,50601,4]),([50,226,29],[29801,2,39401]),([90,225,49],[12,32203,18643]),([70,182,129],[10,33043,46601]),([110,309,200],[45331,40243,12523]),([150,186],[10]),([310,236,331],[12,4,7741]),([170,149,248],[2,12,22013]),([183,102,86],[14811,24411,1003]),([68,2],[2641]),([113,260,34],[40243,49841,12]),([193,265,134],[40413,50011,12]),([73,114,303],[50603,12,24203]),([93,281,304],[24201,12,25801]),([13,284,305],[48241,48241,4]),([53,285],[25041]),([65,144,101],[21843,10,42601]),([88,179,207],[40201,2011,49203]),([25,60,59],[18643,17841,2]),([81,202,163],[22811,26641,50013]),([243,44,79,87],[17203,20401,24533,17801,47441,41841]),([26,107],[47441]),([45,164],[21843]),([120,58],[9003]),([121,165],[26641]),([140,201,382],[50811,34643,10001]),([6,160],[12]),([205,7,386],[10001,10001,2]),([206,158],[35601]),([220,159],[9211]),([266,387],[10121]),([280,393],[10])]),
  (3171,[],[([296,275],[2]),([317,338],[4]),([354,276],[10]),([375,297],[10]),([374,277],[10]),([291,270,73],[2,39603,3643]),([360,381,98],[4,30603,15401]),([333,35],[39641]),([68,149,107],[4243,33003,43651]),([183,102,86],[14811,24411,1003]),([65,144,101],[21843,10,42601]),([186,165,7,150],[2,10001,12,36243,23653,27643]),([318,15],[12]),([353,36],[39641]),([81,60,202,45],[2,22811,12,49243,23443,40453]),([170,191,49,88],[4,9043,43651,34001,2811,33003]),([163,44,91,2],[17043,30013,45841,47601,43441,2801]),([69,181,130],[10,4203,46601]),([182,164,206],[41003,21003,49211]),([207,192,160],[1253,35643,28443]),([268,12,179],[36401,20441,39653]),([263,112,213],[15403,403,22851]),([25,244,50],[22001,5253,18603]),([26,111,87],[47601,50601,14013]),([120,201,58,79],[50851,9003,9003,35601,35601,4]),([121,59],[9003]),([70,212,131],[47643,4203,32451]),([226,158],[12401]),([225,140,386],[12403,38001,10]),([30,245,6],[25041,44451,38001]),([221,159,382],[9213,38001,34641]),([220,249],[5203]),([388,259,367],[46853,2,34853]),([383,77],[10]),([31,92,113],[50601,50601,4]),([11,260],[12]),([240,264],[5003]),([173,234,269],[4413,7613,40461]),([254,281],[34801]),([288,309,13,34],[4,36401,3601,36401,18841,4]),([283,54,95],[3403,12,50603]),([298,14],[12]),([312,282,134],[14043,39611,46601]),([265,193,214,286],[30813,30813,4,4,24411,6851]),([93,279,114],[40201,4,30601]),([311,154,256],[39611,12,4453]),([287,194,215],[12,413,4]),([174,235,289],[4413,7613,40461]),([308,196,55],[12,3603,32403]),([303,96],[12]),([255,74,306],[9243,34811,29803]),([285,135,302],[12,29043,34601]),([290,155,301],[3653,29241,34601]),([332,75],[39643]),([284,115],[12]),([393,258],[10]),([280,94,305],[30603,5043,12]),([331,175,310],[39613,2,7653]),([299,278],[2])]),
  (16995,[],[([249,228,171],[2,10,3573]),([254,275,233],[4,2,34179]),([354,276],[10]),([129,182,68],[34601,9003,24373]),([258,291,312],[49361,16561,4]),([351,296,317],[15779,46979,4]),([374,277],[10]),([149,328,181],[22173,34601,42961]),([349,176,195],[10,10,33173]),([243,191,52],[15563,3403,49961]),([256,11],[2961]),([257,350,373],[10,12,26179]),([369,177,196,348],[10,10,2,33173,7573,24373]),([29,90,111],[50601,50601,4]),([134,261,73],[34601,9003,12]),([34,95,116],[50601,50601,4]),([69,130,185],[4203,7443,10]),([49,180,110],[10,50601,30603]),([360,381,98],[4,30603,15401]),([109,288,30,193],[2173,49841,27773,10163,15573,27763]),([89,224,201],[12,24201,44201]),([9,204,225],[48241,48241,4]),([186,87,144],[9971,32373,3573]),([206,387,158],[37961,12361,18773]),([25,86,2],[47401,43441,2601]),([26,304,53,60],[22161,26171,39403,18603,20563,18163]),([45,79,262],[17841,30973,49361]),([121,58],[12201]),([101,59],[35441]),([120,115,282],[31763,50971,6603]),([65,44,163],[2,30773,21843]),([81,102],[4]),([223,244,10],[4,36201,36201]),([383,362,159],[2,46643,46643]),([200,269],[49363]),([214,267,152],[34773,9173,18773]),([286,174,215],[12,46771,4373]),([194,310,153],[12,32371,39573]),([329,205],[12573]),([389,178,197,368],[10,10,2,33173,7573,24373]),([246,172,213],[12,46771,4373]),([247,212,71],[46771,39443,9163]),([263,33,94],[3401,12,50601]),([154,333,281],[22173,34601,42961]),([234,255,133],[4,9171,34171]),([92,240],[40203]),([242,91],[15403]),([306,285,54],[2,39401,3441])]),
  (8803,[],[([333,255],[10]),([129,182,68],[34601,9003,24373]),([149,308,181],[22133,34601,42921]),([329,175,194],[10,10,33173]),([349,176,195,328],[10,10,2,33173,7573,24373]),([29,228,90],[21961,50601,36371]),([353,256],[10]),([369,177,196,348],[10,10,2,33173,7573,24373]),([373,257],[10]),([69,130,185],[4203,7443,10]),([49,180,110],[10,50601,30603]),([186,87,144],[9971,32373,3573]),([206,268,109],[50939,10,10133]),([360,381,98],[4,30603,15401]),([89,224,192,30],[12,27731,49801,30771,18641,32361]),([9,225,201],[48241,12,44241]),([133,254,52],[47731,9001,34121]),([33,94,115],[50601,50601,4]),([25,86,2],[47401,43441,2601]),([26,262,114],[531,47721,203]),([65,163,44],[30773,2,17043]),([81,60,45],[2,12,23443]),([223,79,10],[20361,36201,29963]),([101,58],[35401]),([120,305,204],[6123,5963,9339]),([121,59],[9003]),([243,32,93],[3401,12,50601]),([102,383,72],[9801,48533,27721]),([71,290,247,132],[22123,29843,4203,42933,39571,3571]),([91,270,239],[2131,40201,35723]),([249,171],[10]),([212,311,220],[22139,18123,20523]),([233,152],[9173]),([269,214,390],[12,10121,13321]),([289,173],[10]),([213,241],[34761]),([193,242],[6763]),([246,205,140],[32539,35723,12363]),([153,312,261],[22133,34601,42921]),([266,387,158],[10121,35721,18773]),([389,178,197,368],[10,10,2,33173,7573,24373]),([200,159,382],[9171,34763,34641]),([309,216],[12]),([280,275,304],[30923,5003,40533]),([286,265,53],[2,39401,3441]),([73,134,284],[4203,12,10]),([113,260,34],[40243,49841,12]),([6,281],[46931]),([13,285],[48243]),([303,14,324],[36201,4,48201])]),
  (4707,[],[([312,234,291],[10,2,7699]),([317,296],[2]),([375,297],[10]),([29,90,191,204],[50601,47561,25041,22771,3699,40371]),([129,182,68],[34601,9003,24373]),([149,288,181],[22093,34601,42881]),([69,193,205],[47683,25043,38893]),([49,185,206],[7441,29801,4]),([309,216,235,330],[12,12,4,33299,7699,24499]),([332,254,311],[10,2,24499]),([132,71,242,270],[9003,34601,22091,15699,22083,21163]),([212,248],[10]),([192,213],[4]),([9,194],[19681]),([109,180,201],[40243,24241,4]),([89,163],[10]),([152,241],[34601]),([249,390,218],[10081,35681,18899]),([269,172],[10]),([289,215,310],[12,4,7699]),([389,178,197,368],[10,10,2,33173,7573,24373]),([186,87,144],[9971,32373,3573]),([246,387,158],[10081,35681,18773]),([266,245,52],[2,39401,3441]),([112,240,33],[40243,49841,12]),([329,217,236,350],[12,12,4,33299,7699,24499]),([352,255,331],[10,2,24499]),([349,176,195,328],[10,10,2,33173,7573,24373]),([369,177,196,348],[10,10,2,33173,7573,24373]),([32,93,114],[50601,50601,4]),([72,133,264],[4203,12,10]),([92,261,113],[24201,4,241]),([12,265],[48243]),([26,2,381],[13001,13001,2]),([25,60,59],[18643,17841,2]),([81,102,223],[4,26761,22891]),([45,86,79],[47403,17841,28201]),([65,44],[2]),([101,58],[35401]),([120,285],[6083]),([121,382],[37801]),([6,280],[46891]),([140,386],[10]),([200,159],[9171]),([260,284],[5003]),([283,13,304],[36201,4,48201]),([360,16],[10]),([383,362,219],[2,46763,46763]),([392,238,257,371],[10,10,2,33299,7699,24499]),([98,343,37],[10,32201,3401]),([338,36],[30441])]),
  (19475,[],[([144,66,123],[10,2,7363]),([24,96,323],[47761,22161,6563]),([354,276,333],[10,2,7783]),([234,133,286],[9209,34809,583]),([44,80],[10]),([154,266,285],[10,10,33383]),([254,281],[34801]),([174,153,267],[2,10,3783]),([344,76,95],[10,10,32963]),([364,77,343],[10,2,7363]),([157,136],[2]),([347,155],[10]),([164,86,67,143],[10,10,2,49763,24163,7363]),([177,156],[2]),([367,137],[10]),([374,296,277,353],[10,10,2,50183,24583,7783]),([34,195,216],[50801,50801,4]),([346,158],[12]),([81,49,182,283],[48449,22809,22969,7363,30981,22981]),([114,93,215],[2,50849,22809]),([291,192,248],[10181,35781,18983]),([170,191,68],[4,43649,2809]),([94,115,308,329],[4,48409,48409,7609,25249,4]),([30,5,59],[44449,18041,39361]),([31,330,249],[22161,22041,9383]),([221,119,58,382],[9209,12401,38001,8961,34561,24963]),([224,385,6],[38001,38001,4]),([220,139,118],[9209,9209,2]),([304,74],[10]),([284,120],[35763]),([110,48],[8963]),([101,91,4],[1201,10,13203]),([244,90,25],[10,17201,43643]),([324,100],[12563]),([201,111],[46561]),([204,130],[12]),([264,225],[50181]),([50,181],[10]),([184,87,129],[10,12,27609]),([384,78,97,363],[10,10,2,32963,7363,24163]),([360,381,198],[4,30803,15601]),([300,392,258],[34983,9383,18983]),([311,290,54],[2,39601,3641]),([134,235,309],[4409,25209,10]),([11,35],[21381]),([14,301],[12]),([214,280],[40443]),([240,310,391],[6163,10,38161]),([194,173,268,287],[2,10,10,3783,15783,33383]),([317,338],[4]),([351,318,372],[46981,4,34981])]),
  (25107,[],[([144,123,66],[2,10,3363]),([149,170,128],[4,2,33969]),([24,95,223],[47721,21961,39779]),([344,76,323],[10,2,7363]),([44,80],[10]),([157,345,368],[10,12,25969]),([349,176],[10]),([354,333,136],[2,39729,3769]),([364,77,96,343],[10,10,2,32963,7363,24163]),([369,177],[10]),([156,86,47],[2969,34163,49761]),([151,207,6],[3739,2761,45963]),([158,137],[2]),([284,118,5],[12521,38123,12]),([81,382,52],[9761,48569,27721]),([289,228,10],[9339,38123,36363]),([29,174,195],[47721,47721,4]),([324,90,25,119],[34979,17361,12561,33961,38761,10]),([304,93,100],[10,12523,18163]),([249,171,30],[10,10123,32361]),([360,381,78],[4,30563,15361]),([367,58,37],[3563,18761,2]),([101,4,94],[10,1321,19723]),([346,196,217],[15569,46769,4]),([164,143,67],[2,10,3363]),([246,205,140],[32539,35723,12363]),([107,226,285,142],[21969,22129,34561,33379,42763,42923]),([141,120,108],[2,46561,23563]),([326,139],[20561]),([264,110,133],[24579,12,26179]),([384,88,183],[27561,1961,24163]),([244,71],[10]),([109,307,48,162],[22169,8961,34563,17361,42961,7363]),([89,161],[6561]),([155,28,387],[34161,13361,14441]),([153,288,227],[12,3779,9339]),([152,131,185],[2,36539,36539]),([247,150,186],[10,14939,10]),([49,180,175],[10,47763,31763]),([129,181,308],[34561,22169,26921]),([154,165,266],[8529,10,22939]),([327,15,276],[36361,30939,22961]),([159,138,265],[2,49321,49321]),([184,112,385],[48579,9961,43721]),([204,69],[10]),([224,113],[25379]),([386,365,219],[2,46769,46769])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def sl_c2 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(37395,[],[([144,123,66],[2,10,3363]),([149,170,128],[4,2,33969]),([375,354,297],[2,10,3825]),([24,97,343],[47801,22201,6563]),([44,80],[10]),([364,96,77],[10,10,49763]),([152,245,131,226],[10,2,10,24499,50099,3699]),([155,305,134,286],[10,2,10,24625,50225,3825]),([367,17],[36361]),([369,219,238,390],[12,12,4,33299,7699,24499]),([372,256,237,351],[10,10,2,50099,24499,7699]),([157,86,47],[3009,34203,49761]),([81,162,183],[22769,22769,4]),([249,213,91],[12,10089,13289]),([269,191,207],[10,9299,18899]),([329,173,194,267],[35025,10,9425,4,19025,19025]),([29,176,197],[47801,47801,4]),([309,330,216,235],[4,12,12,3699,15699,33299]),([32,254,270],[47681,22081,6899]),([112,224,243],[10,10,33299]),([92,113,265,284],[4,12,12,3825,15825,33425]),([192,110,246],[32369,6769,499]),([212,248],[10]),([52,240,268],[10,25161,5163]),([132,153],[4]),([35,317,333],[47801,22201,7025]),([275,303],[34883]),([195,257],[22899]),([115,327,348],[25169,25169,4]),([89,48,205],[32161,12,29763]),([95,116],[4]),([109,88],[2]),([215,289,308],[10,10,33425]),([9,201,196],[12,19803,1401]),([12,94,261],[22561,12,6561]),([4,25],[4]),([15,36],[4]),([49,28],[2]),([69,180],[40163]),([72,241],[10]),([101,382,58],[37761,12161,18563]),([172,151,227],[2,10,3699]),([255,276],[4]),([312,393,278],[10201,35801,19025])]),
  (12819,[],[([144,123,66],[2,10,3363]),([24,303,94],[22121,47681,15363]),([44,80],[10]),([149,170,128],[4,2,33969]),([269,390,218],[38081,12481,18899]),([249,200],[35723]),([324,75],[10]),([349,237,370],[12,4,24499]),([369,219,238],[12,12,33299]),([81,47,162,183],[48369,22769,22769,24963,24963,4]),([155,86,107],[2929,34129,4]),([156,325,348],[10,12,25969]),([157,345,368],[10,12,25969]),([212,110,131,246],[9169,9169,34769,4,499,499]),([158,186,207],[49161,16361,4]),([329,217,236,350],[12,12,4,33299,7699,24499]),([333,312,135],[2,39689,3729]),([344,76,95,323],[10,10,2,32963,7363,24163]),([360,381,78],[4,30563,15361]),([364,77,96,343],[10,10,2,32963,7363,24163]),([29,173,194],[47681,47681,4]),([264,6,119],[38081,12483,10]),([304,93,5],[10,38121,13281]),([32,288,311,254],[25161,22121,47681,5299,30939,15699]),([261,59,120],[9283,9289,4163]),([33,174,195],[50761,50761,4]),([101,58,382],[12161,37761,24963]),([260,118,139],[9289,9289,4]),([280,255,308],[30883,5163,40539]),([13,287],[48361]),([181,69,205],[12,20961,29763]),([89,48],[32161]),([109,88],[2]),([112,164],[36539]),([204,132],[25339]),([184,129],[12]),([4,92,25],[27723,4,43723]),([284,100],[12483]),([224,113],[30099]),([244,265],[4]),([384,97,363],[10,2,24163]),([192,213,9],[4,43723,2883]),([241,28],[40539]),([289,201,180],[42881,20483,2]),([49,161],[10]),([52,193],[50761]),([389,178,268],[10,45281,16481]),([309,216,235,330],[12,12,4,33299,7699,24499]),([141,67,108],[12,46561,4163])]),
  (34323,[],[([144,123,66],[2,10,3363]),([275,296,254],[4,2,34221]),([375,354,339],[2,12,11001]),([153,132],[2]),([266,154],[12]),([278,312,333],[49401,16601,4]),([372,317,338],[15821,47021,4]),([366,159],[12]),([24,243,91],[22001,47561,15363]),([264,72],[10]),([270,249,234],[2,12,23821]),([155,305,328],[10,12,25969]),([267,92,53],[36369,3563,49761]),([44,343,80],[22203,10,12603]),([364,96,77],[10,10,49763]),([35,176,197],[50761,50761,4]),([149,170,67],[4,43609,2769]),([157,86,47],[3009,34203,49761]),([81,48,303,162],[48409,23009,22769,31019,7363,15019]),([152,327,6],[47021,2801,46203]),([158,227,306],[16401,49401,33419]),([215,134,113],[9169,9169,2]),([277,12],[3001]),([204,120,119],[12363,12363,2]),([324,5,94],[38203,10,27801]),([304,139,118,325],[35801,35801,4,2,6203,16601]),([141,25,108],[10,46561,27603]),([142,107,205,246],[46561,26763,26803,21969,22009,4419]),([4,90,101],[19563,12,8361]),([244,100],[12403]),([344,95],[10]),([164,143,128],[2,12,23569]),([184,110,285],[12,23019,619]),([224,114,89],[25419,10,11021]),([284,73,263],[10,2,7363]),([384,78,97,363],[10,10,2,32963,7363,24163]),([367,17],[36361]),([373,58],[3803]),([360,381,16],[4,10,21401]),([115,54,196],[8961,50809,50763]),([186,150,228,287],[12,26809,23019,12,619,33421]),([165,151,347],[1209,27009,47021]),([387,59],[3563]),([201,191,349],[361,27001,47021]),([200,281],[51019]),([30,171,192],[50761,50761,4]),([29,248],[22001])]),
  (17939,[],[([144,123,66],[2,10,3363]),([354,276],[10]),([24,91,243],[47561,22001,24163]),([44,323,80],[22163,10,12563]),([344,76,95],[10,10,32963]),([154,285,308],[10,12,25969]),([157,345,368],[10,12,25969]),([364,77,96,343],[10,10,2,32963,7363,24163]),([374,296,319],[10,12,40561]),([149,170,67],[4,43609,2769]),([156,86,47],[2969,34163,49761]),([152,6,227],[2801,3781,37161]),([158,286,307],[49361,16561,4]),([34,175,196],[50761,50761,4]),([81,48,283,162],[48409,22969,22769,30979,7363,14979]),([214,133,261],[9169,34761,34561]),([204,120,119],[12363,12363,2]),([304,5,93],[38163,10,27761]),([284,139,118,305],[35761,35761,4,2,6163,16561]),([141,25,108],[10,46561,27603]),([4,89,110],[27603,11563,4]),([264,90,100],[6979,35763,38763]),([324,94],[10]),([184,113,385],[48581,9961,43761]),([224,101],[42761]),([244,115],[30181]),([384,78,97,363],[10,10,2,32963,7363,24163]),([164,143,128],[2,12,23569]),([107,205,142,246],[21969,34561,22009,42763,4419,26803]),([360,381,178],[4,30763,15561]),([29,53,191],[5381,47561,33163]),([109,171,328],[47609,22169,46981]),([114,195,333],[50809,22169,48581]),([30,228,249],[22001,22001,4]),([49,248,262],[22003,30981,29163]),([181,382,58],[9961,35561,18563]),([200,59],[9161]),([201,329],[26961]),([14,275,301],[19761,12,6961]),([132,153,185],[4,36579,36579]),([129,150,165],[4,10,8369]),([186,140],[35603]),([161,151,327],[1201,26961,46981]),([247,11],[36361]),([266,159],[35761]),([267,33,174],[3561,12,50761]),([387,138],[10])]),
  (9747,[],[([144,123,66],[2,10,3363]),([24,95,303],[47721,22121,6563]),([333,255,312],[10,2,7741]),([213,132,266],[9169,34769,541]),([44,80],[10]),([153,265,246],[10,10,50141]),([233,261],[34761]),([324,75,94],[10,10,32963]),([344,76,323],[10,2,7363]),([156,325,348],[10,12,25969]),([157,345,368],[10,12,25969]),([158,137],[2]),([353,256,275,332],[10,10,2,33341,7741,24541]),([364,77,96,343],[10,10,2,32963,7363,24163]),([373,257,276,352],[10,10,2,33341,7741,24541]),([33,174,195],[50761,50761,4]),([326,176],[12]),([155,86,47],[2929,34123,49761]),([81,48,162,263],[48409,22769,22929,7363,30939,22939]),([113,92,194],[2,50809,22769]),([270,171,227],[10139,35739,18941]),([149,170,67],[4,43609,2769]),([93,114,287,308],[4,48369,48369,7569,25209,4]),([29,5,59],[44409,18001,39361]),([30,309,228],[22121,22001,9341]),([201,119,58,382],[9169,12361,37961,8961,34561,24963]),([101,90,4],[1161,10,13163]),([304,25,135],[17321,12,11723]),([49,288,110],[22121,4161,17329]),([181,100],[32409]),([244,89,205],[40541,50139,12]),([164,143,128],[2,12,23569]),([13,34],[4]),([109,385,6],[43601,43601,4]),([200,139,118],[9169,9169,2]),([204,120],[12363]),([184,129],[12]),([224,285],[4539]),([264,133],[12]),([284,73],[10]),([141,108],[46561]),([384,78,97,363],[10,10,2,32963,7363,24163]),([142,107,306],[46561,26923,22129]),([193,260,214],[40403,4,30803]),([53,269,290],[7601,29961,4]),([10,281],[46939]),([173,152,247],[2,10,3741]),([220,289,390],[6123,10,38121])]),
  (24851,[],[([228,207,192],[2,12,23737]),([238,217],[2]),([348,156],[10]),([24,95,123],[47721,21761,39769]),([344,76,323],[10,2,7363]),([44,203,80],[21923,10,12323]),([224,89,70],[10,10,49763]),([237,349,372],[10,12,26137]),([350,276,297],[15737,46937,4]),([354,333,136],[2,39729,3769]),([364,77,96,343],[10,10,2,32963,7363,24163]),([368,157],[10]),([233,254,71],[4,43769,2929]),([284,118,5],[12521,38123,12]),([324,94,25,119],[10,17361,12561,34121,38921,10]),([304,93,100],[10,12523,18163]),([144,66,165],[10,4,1929]),([360,381,78],[4,30563,15361]),([81,382,52],[9761,48569,27721]),([101,163,4],[50729,10,9923]),([131,249,170,222],[29929,33129,34563,10137,13923,24321]),([226,90,51],[36329,3523,49761]),([236,10],[2961]),([28,149,175],[47521,47721,21377]),([288,198,9],[12521,38123,12]),([244,87,132,185],[40537,12,50137,27729,45129,18977]),([384,139,109],[12,11521,31521]),([264,114,120,385],[12,35723,10121,38923,13321,10]),([164,133,112],[48577,48577,2]),([184,111,265],[25337,50977,12]),([204,130,285],[12,4537,15777]),([246,287,312],[22987,16577,5337]),([225,29,150],[39361,15529,50721]),([107,206,128],[21929,4,10]),([141,48],[12]),([221,151,242],[321,4,24323]),([270,234,391],[12,10121,13321]),([47,142,68],[7363,4,12]),([88,176,155],[19769,19769,2]),([108,154,327],[47729,22169,12]),([161,58],[35521]),([326,15,347],[36321,4,48321]),([280,275,307],[30923,5123,40577]),([281,200,59],[9337,9323,9123]),([33,311,332],[22161,22161,4])]),
  (69907,[],[([24,123],[21761]),([28,149,287],[47521,22081,46897]),([32,153,291],[50721,22081,48497]),([36,157,371],[50721,25281,48497]),([44,203,80],[21923,10,12323]),([108,163,142,47],[10,34563,8961,2,10,3363]),([88,185,141],[12,6561,42721]),([81,59,363,382],[32163,27041,9761,7363,7363,28963]),([112,243,51,222],[10,8961,34563,10,2,7363]),([92,233,265],[19689,12,6889]),([172,269,221],[12,6721,42881]),([192,247,131,237],[10,9129,47857,10,31857,47849]),([101,323,4,97],[51049,10,1441,10243,12,19843]),([116,55,302],[8961,34563,7363]),([96,345,317],[12,19849,649]),([176,135,301],[32329,6721,34561]),([196,327,305],[10,34729,44329]),([256,353,309],[12,6897,43057]),([276,331,215],[10,9297,10]),([244,113,120,385],[12,35683,10081,38883,13281,10]),([264,91,5],[10,38083,43681]),([164,109,139,225],[12,35521,22897,38721,12,49281]),([184,87,68],[10,10,49763]),([324,117],[12]),([344,95,76],[10,10,49763]),([161,119,89],[32329,161,31521]),([364,25,93],[17441,35065,47681]),([384,78],[10]),([284,134,325],[12,51065,15865]),([304,74,283],[10,2,7363]),([100,144],[49123]),([224,70],[10]),([204,130,245],[12,50897,15697]),([66,27,165],[49761,1929,1923]),([386,199,267],[46729,37281,6081]),([128,206,107],[12,2,17129]),([366,136,177],[10,15529,50729]),([48,160,207],[10,21923,5923]),([181,8,173],[10,1281,19683])]),
  (37139,[],[([375,354,297],[2,10,3825]),([24,94,123],[47681,21761,19009]),([44,203,80],[21923,10,12323]),([364,96,77,343],[10,10,2,49763,24163,7363]),([368,176,199],[10,12,39001]),([372,279,298,393],[12,12,4,33425,7825,24625]),([28,174,149],[47681,47521,44617]),([32,233,254],[47681,47681,4]),([312,276,153],[12,10217,13417]),([332,235],[10]),([360,381,16],[4,10,21401]),([81,142,163],[22729,22729,4]),([108,156,47],[47809,8961,34201]),([88,185,141],[12,6561,42721]),([128,206,27],[12,8961,17121]),([35,236,257],[50881,50881,4]),([12,256,267,311],[19803,48323,2203,39017,10,49417]),([392,331,238],[45401,10,20601]),([215,333,301],[30097,34721,14081]),([115,284,303],[10,10,33425]),([275,113,134],[9289,9289,4]),([195,288,307],[10,10,33425]),([255,193,214],[32497,32497,4]),([135,196,327],[4329,12,10]),([175,329,317],[12,19817,617]),([395,374,36],[2,22441,19001]),([75,300,321],[40163,24161,4]),([15,97],[22561]),([55,325,177],[29761,50723,329]),([95,116],[4]),([155,286,305],[10,10,33425]),([48,160,89],[10,50561,30563]),([92,243,51,222],[6563,32161,6563,10,2,7363]),([112,91],[2]),([172,221,131],[6721,32329,46561]),([192,247,225],[10,34729,44329]),([4,87,25],[27523,4,32161]),([101,382,58],[37761,12161,18563]),([366,17],[36321]),([370,118],[3689]),([304,120,119],[35803,35803,2])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def sl_c3 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(12563,[],[([24,94,123],[47681,21761,39729]),([324,75,303],[10,2,7363]),([44,203,80],[21923,10,12323]),([264,118,5],[12481,38083,12]),([344,76,95,323],[10,10,2,32963,7363,24163]),([328,155],[10]),([333,312,135],[2,39689,3729]),([348,156],[10]),([364,77,96,343],[10,10,2,32963,7363,24163]),([368,157],[10]),([81,382,51],[9761,48529,27681]),([360,381,78],[4,30563,15361]),([28,149,174],[47521,47681,21337]),([268,207,9],[9297,38083,36323]),([226,185,111,87],[32497,3529,10089,7737,37929,10897]),([228,150,29],[10,10083,32321]),([130,204,25],[10,2723,17121]),([304,89,100],[34937,12523,38723]),([284,119,92],[12481,10,23721]),([144,66,165],[10,4,1929]),([4,101,93],[12,19683,1281]),([224,163,112],[14897,12,48537]),([384,139,109],[12,11521,31521]),([244,113,120,385],[12,35683,10081,38883,13281,10]),([164,132,225],[48537,22897,10]),([184,68],[10]),([88,47,142],[32161,6563,7363]),([108,175,154],[47729,47729,2]),([107,206,128],[21929,4,10]),([141,265,52],[26881,48537,39361]),([306,14,255],[36321,489,22921]),([161,153,307],[1281,26921,12]),([48,160,287],[10,22121,6083]),([8,193,172],[11683,27723,2]),([33,200,59],[39697,38881,9123]),([261,58,199],[12481,9297,4321]),([32,233,254],[47681,47681,4]),([260,219,198],[9297,9297,2]),([248,180],[35723]),([280,234],[30883]),([13,291],[45321]),([288,181,27],[42881,46083,10]),([173,311,241],[48497,6721,42921]),([192,131,221],[9129,34721,34561]),([212,70,191],[43729,2,4323]),([249,218],[35681]),([222,269,245],[26883,20963,13929]),([310,236],[12])]),
  (35091,[],[([375,354,339],[2,12,11001]),([24,90,123],[47521,21761,18849]),([44,263,80],[22043,10,12443]),([364,96,77,343],[10,10,2,49763,24163,7363]),([368,199,218,389],[12,12,4,33257,7657,24457]),([371,236,217,350],[10,10,2,50057,24457,7657]),([31,270,152],[22041,50721,36457]),([28,149,170],[47521,47521,4]),([228,192,289,310],[12,23023,23023,12,623,4]),([248,151],[10]),([308,329,196,215],[4,12,12,3657,15657,33257]),([111,223,204],[10,10,50057]),([171,109,130],[32329,32329,4]),([191,227,249],[10,22057,6057]),([91,245,267],[12,48329,25929]),([328,155],[10]),([131,172,221],[50729,34561,6721]),([288,247,153],[32623,10,7823]),([51,92,220],[50561,10,40163]),([11,234,32],[27803,4,32441]),([71,112],[4163]),([291,213,12],[10,10201,14841]),([331,260,259],[12603,12603,2]),([311,279,258,332],[35801,35801,4,2,6203,16601]),([391,237,370],[10,2,24457]),([351,235],[10]),([35,156,177],[50721,50721,4]),([8,176,181],[19803,12,8601]),([88,163,47,142],[6563,32161,6563,10,2,7363]),([108,87],[2]),([81,382,58],[9761,35361,18563]),([48,185,27],[29761,2,39361]),([128,206,107],[12,2,17129]),([268,180,174],[12443,7823,23803]),([388,158,327],[10,45401,16601]),([68,160],[40163]),([348,198,369],[12,4,7657]),([360,381,16],[4,10,21401]),([366,97,118],[36329,3529,4]),([373,317,338],[15823,47023,4])]),
  (6419,[],[([24,93,123],[47641,21761,39689]),([44,283,80],[22083,10,12483]),([248,199,149],[12443,34857,30721]),([228,389,192],[10041,12,19641]),([304,74],[10]),([317,296],[2]),([368,157],[10]),([375,297],[10]),([81,382,58],[9761,35361,18563]),([191,290,233],[22097,47657,15657]),([28,152,173],[47641,47641,4]),([308,196,215,329],[12,12,4,33257,7657,24457]),([241,120,59],[9249,9243,8963]),([31,5,267],[44489,25121,37281]),([244,118,139],[12441,12441,4]),([240,198],[9257]),([344,76,95,323],[10,10,2,32963,7363,24163]),([348,217,369],[12,4,24457]),([111,87,163,204],[10897,36497,10,24163,30857,22857]),([101,92,4],[1241,10,13243]),([264,91,25,119],[10,17241,12441,43683,18081,10]),([284,100],[12483]),([144,66,165],[10,4,1929]),([364,77,96,343],[10,10,2,32963,7363,24163]),([108,47,142],[8961,34563,7363]),([88,185,109],[12,4,7657]),([161,68],[12]),([184,130,225],[25257,50897,15657]),([164,128],[12]),([224,112,385],[12,10041,13241]),([384,78,97,363],[10,10,2,32963,7363,24163]),([141,245,51],[26841,48497,39361]),([107,206,131],[21929,5297,7697]),([171,180,268],[18083,12,6043]),([221,27],[40497]),([181,288,160],[26881,2,20483]),([8,174,153],[19681,19681,2]),([48,172],[47641]),([247,158,388],[20441,38041,12]),([386,279,365],[46889,2,34889]),([286,13,234],[36321,449,22881]),([32,94],[50561]),([12,280],[12]),([260,287],[5123]),([360,218,381],[30843,4,24441]),([312,291,134],[2,39649,3689]),([324,75,303],[10,2,7363]),([328,197,216,349],[12,12,4,33257,7657,24457]),([338,16],[12]),([354,36],[39681])]),
  (17171,[],[([254,275,233],[4,2,34179]),([354,276],[10]),([258,291,312],[49361,16561,4]),([351,296,317],[15779,46979,4]),([374,277],[10]),([24,90,123],[47521,21761,39569]),([244,71,223],[10,2,7363]),([44,323,80],[22163,10,12563]),([344,76,95],[10,10,32963]),([246,52,91],[3523,36329,32961]),([249,228,131],[2,39529,3569]),([256,112,171],[34169,2977,33169]),([257,350,373],[10,12,26179]),([364,77,96,343],[10,10,2,32963,7363,24163]),([34,155,176],[50721,50721,4]),([81,47,283,142],[48369,22969,22729,30977,7363,14977]),([194,133,261],[9129,34721,34561]),([184,120,119],[12323,12323,2]),([304,5,93],[38163,10,27761]),([284,139,118,305],[35761,35761,4,2,6163,16561]),([4,88,25],[27563,4,43563]),([144,66,165],[10,4,1929]),([204,385,113],[37961,25377,27761]),([164,109,265],[12,22977,577]),([224,89,100],[10,12363,38723]),([101,382,58],[37761,12161,18563]),([324,94],[10]),([264,72,243],[10,2,7363]),([384,78,97,363],[10,10,2,32963,7363,24163]),([360,381,158],[4,30723,15521]),([108,149,170],[47529,47529,4]),([28,150,327],[47561,22161,46979]),([114,53,175],[8961,50769,50723]),([180,328,207],[6163,5123,9379]),([29,59],[38721]),([181,262],[50977]),([161,128],[46561]),([48,185,141],[29761,10,42721]),([107,226,285],[21969,30979,33379]),([266,245,193],[2,46729,46729]),([214,333,281],[22179,34721,42961]),([386,365,219],[2,46769,46769]),([392,33,255],[22441,19761,47761]),([234,213],[2]),([152,11,241],[14721,6721,12]),([132,242,269],[34563,29929,21123])]),
  (8979,[],[([333,255],[10]),([24,90,123],[47521,21761,39569]),([44,303,80],[22123,10,12523]),([324,75,94],[10,10,32963]),([344,76,95,323],[10,10,2,32963,7363,24163]),([353,256],[10]),([364,77,96,343],[10,10,2,32963,7363,24163]),([373,257],[10]),([360,381,78],[4,30563,15361]),([81,47,263,142],[48369,22929,22729,30937,7363,14937]),([184,120,119],[12323,12323,2]),([284,92,5],[10,38123,43721]),([264,139,118,285],[35721,35721,4,2,6123,16521]),([4,88,25],[27563,4,43563]),([144,66,165],[10,4,1929]),([304,89,100],[34937,12523,38723]),([384,97,363],[10,2,24163]),([101,382,58],[37761,12161,18563]),([224,131,265],[12,50939,15739]),([204,385,112],[37961,25337,27721]),([164,109,132],[12,48537,26137]),([244,71,223],[10,2,7363]),([141,185,48],[26721,12,39361]),([226,10],[36321]),([107,151,245],[47569,30937,24329]),([193,52,242],[9121,34723,7363]),([233,254,212],[4,2,34137]),([246,128,149],[40539,24537,4]),([161,150,307],[1161,26921,46939]),([108,175,154],[47729,47729,2]),([28,241,59],[30939,17961,35721]),([33,287,275],[25161,47721,30937]),([113,174,312],[50769,22129,48539]),([93,114],[4]),([180,207,228],[5123,5963,4]),([181,170,308],[321,26921,46939]),([29,227],[25121]),([386,365,219],[2,46769,46769]),([249,200],[35723]),([213,32],[9121]),([269,218,239],[35721,35721,4]),([270,192,391],[10,10121,14761]),([280,389],[34937]),([13,34],[4]),([311,332,14],[4,36521,36521]),([235,194,276],[9177,50939,50937]),([306,133],[10]),([53,260,288],[10,25161,5163]),([153,261],[6721]),([173,281],[24361])])]

def sl_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  sl_c0 ++ sl_c1 ++ sl_c2 ++ sl_c3

def sl_pred (c : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ))) (sm : ℕ) : Bool :=
  (sm < 2 ^ 20) &&
  (if 2 * 20 + sum1cvD1 20 sm ≤ 172 then true
   else (c.find? (fun e => e.1 == sm)).elim false fun e => ckOrbitOk 19 1 sm 172 e.2.1 e.2.2)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma part_0 : ([35107, 18723, 17187, 8995, 4899, 12387, 34915, 18531]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma part_1 : ([6243, 33891, 17507, 9315, 3171, 16995, 8803, 4707]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma part_2 : ([19475, 25107, 37395, 12819, 34323, 17939, 9747, 24851]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma part_3 : ([69907, 37139, 12563, 35091, 18707, 6419, 17171, 8979]).all (sl_pred sl_certs) = true := by decide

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


lemma all_orbs_ok : ∀ sm ∈ [35107, 18723, 17187, 8995, 4899, 12387, 34915, 18531, 6243, 33891, 17507, 9315, 3171, 16995, 8803, 4707, 19475, 25107, 37395, 12819, 34323, 17939, 9747, 24851, 69907, 37139, 12563, 35091, 18707, 6419, 17171, 8979], sl_pred sl_certs sm = true := by
  intro sm hsm
  have hsp : [35107, 18723, 17187, 8995, 4899, 12387, 34915, 18531, 6243, 33891, 17507, 9315, 3171, 16995, 8803, 4707, 19475, 25107, 37395, 12819, 34323, 17939, 9747, 24851, 69907, 37139, 12563, 35091, 18707, 6419, 17171, 8979] = [35107, 18723, 17187, 8995, 4899, 12387, 34915, 18531] ++ [6243, 33891, 17507, 9315, 3171, 16995, 8803, 4707] ++ [19475, 25107, 37395, 12819, 34323, 17939, 9747, 24851] ++ [69907, 37139, 12563, 35091, 18707, 6419, 17171, 8979] := rfl
  rw [hsp] at hsm
  simp only [List.mem_append] at hsm
  rcases hsm with ((h0 | h1) | h2) | h3
  · exact List.all_eq_true.mp part_0 sm h0
  · exact List.all_eq_true.mp part_1 sm h1
  · exact List.all_eq_true.mp part_2 sm h2
  · exact List.all_eq_true.mp part_3 sm h3

lemma main_ok :
    CrossAndChordEngines →
      let L := 20
      ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
        (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        (∀ k : ℕ, 19 ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
        let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
        (∃ sm ∈ [35107, 18723, 17187, 8995, 4899, 12387, 34915, 18531, 6243, 33891, 17507, 9315, 3171, 16995, 8803, 4707, 19475, 25107, 37395, 12819, 34323, 17939, 9747, 24851, 69907, 37139, 12563, 35091, 18707, 6419, 17171, 8979], ∀ j : Fin L, j ∈ S ↔ sm.testBit j.val = true) →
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

end H4ValidEC_19_1_6_S3

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 :=
  H4ValidEC_19_1_6_S3.main_ok
