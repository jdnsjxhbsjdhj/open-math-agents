import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1

namespace H4ValidEC_19_1_6_S2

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
  [(8601,[],[([80,31,241],[25327,50927,24921]),([233,254,212],[4,2,34137]),([333,255],[10]),([360,58,381],[12,4,24121]),([60,24],[12]),([160,385,38,119],[34689,9081,9087,39321,3489,4121]),([220,32,9],[12,10,44537]),([238,270,291],[49321,16521,4]),([340,57,361],[12,4,24121]),([23,75,281,302],[47721,22121,22121,6521,6521,4]),([93,154,275,306],[50727,47727,25087,22937,24289,6929]),([107,150,206],[47529,21929,6689]),([144,245,111],[22935,48535,18689]),([173,112],[9087]),([87,149],[47487]),([164,118],[12281]),([88,207],[21927]),([163,244],[50935]),([140,28,4],[12,6727,13887]),([228,50],[39481]),([330,237],[12]),([353,256],[10]),([235,10],[2921]),([193,312,264],[22137,34687,42927]),([13,155,34],[22681,4,32321]),([33,74,12],[50561,2,14521]),([120,27,3],[12,40289,10729]),([100,7,384],[7527,10,44327]),([180,99],[9087]),([240,391,179],[10,32535,3735]),([200,279,389],[33337,10,6935]),([260,219,198],[32537,32537,2]),([280,199],[9335]),([268,202,69],[35727,10129,15321]),([8,70],[22521]),([283,53],[10]),([300,36,55,321],[12,12,4,32921,7321,24121]),([73,284,307],[12,48327,25927]),([153,92,94],[32327,49927,49767]),([263,113,174],[12,30729,4287]),([133,288,172],[29889,33129,10]),([267,183,388],[35729,10121,36161]),([287,68],[38129]),([213,234,192],[4,2,34137]),([393,14],[4]),([320,37,56,341],[12,12,4,32921,7321,24121]),([215,276,331],[50937,12,10]),([236,329,352],[10,12,26137]),([373,257],[10]),([223,269,390],[49329,36161,10121]),([222,191,310],[46721,6127,22137]),([225,131,248],[289,21089,29889])]),
  (4505,[],[([80,38,381],[8921,34521,24921]),([360,16],[10]),([60,221,24],[22887,12,6887]),([160,385,118],[34689,9089,18689]),([312,234],[10]),([317,296],[2]),([375,297],[10]),([23,74,261,282],[47681,22081,22081,6521,6521,4]),([144,111,206,225],[48497,26727,22895,7489,7489,29089]),([107,286,153],[22089,47687,15489]),([164,149,287],[287,26887,46897]),([87,119,224],[17921,30897,49281]),([88,207],[21927]),([163,384],[37881]),([172,233,254],[47695,47695,4]),([92,154],[50687]),([332,235],[10]),([12,73,291],[22561,45281,48489]),([32,11],[2]),([140,31,3],[48497,40329,10889]),([192,91],[9087]),([212,290,171],[12,9135,17295]),([112,173,243],[4287,10,40329]),([263,52,259],[10,10561,40121]),([72,33],[49761]),([152,244,268],[6727,12,21087]),([132,247,93],[7529,49887,3527]),([264,68,203],[34895,9297,12]),([8,69,202],[22561,48121,24121]),([248,198,219],[35681,35681,4]),([191,50],[9121]),([130,228,9],[29889,14681,10081]),([249,218],[35681]),([240,199],[32495]),([260,388],[34895]),([267,183],[12489]),([27,99,100],[18727,18727,4]),([180,4],[34687]),([200,179],[9135]),([120,7,28],[7529,29889,4]),([220,390],[10]),([214,255,330],[50897,12,24497]),([352,236],[10]),([280,35,54,301],[12,12,4,32921,7321,24121]),([340,57,361],[12,4,24121]),([392,13],[4]),([300,36,55,321],[12,12,4,32921,7321,24121]),([320,37,56,341],[12,12,4,32921,7321,24121]),([363,76,342],[10,2,24121]),([338,96],[30561]),([354,116],[39689]),([372,237],[10]),([309,331,216],[26097,12,3697]),([310,14],[36481]),([275,134,305],[9289,34887,24289]),([308,215,256],[12,495,50897]),([333,304,135],[14087,39689,12])]),
  (2457,[],[([80,38,381],[8921,34521,24921]),([60,24],[12]),([171,233,270],[47655,22055,6857]),([191,224],[34687]),([23,73,241,262],[47641,22041,22041,6521,6521,4]),([228,10,198,389],[10041,35641,10041,18857,2,25257]),([291,213],[10]),([360,16],[10]),([87,153,266],[47647,22047,6689]),([91,152],[50727]),([107,385],[43521]),([144,118],[35481]),([164,267],[26847]),([88,119],[38681]),([160,384],[34687]),([8,32,200],[21255,12,39657]),([11,72],[22561]),([31,239],[10]),([243,51],[10]),([220,199],[32455]),([240,388],[34855]),([3,27,100],[5129,12,18727]),([140,28,4],[12,6727,13887]),([120,7],[7529]),([180,99],[9087]),([248,227,111],[2,39487,3527]),([151,223,92],[40329,49927,12]),([131,172],[4289]),([71,244],[12]),([183,179],[10561]),([68,247],[45249]),([296,275],[2]),([317,338],[4]),([311,214,290],[10,2,7657]),([354,276],[10]),([375,297],[10]),([374,277],[10]),([260,34,53,281],[12,12,4,32921,7321,24121]),([331,215,234,310],[10,10,2,33257,7657,24457]),([340,57,361],[12,4,24121]),([351,216,235,330],[10,10,2,33257,7657,24457]),([288,309,195],[4,12,3657]),([391,218,237,370],[10,10,2,33257,7657,24457]),([254,133,285],[9249,34847,24289]),([280,35,54,301],[12,12,4,32921,7321,24121]),([333,95],[39647]),([312,194,284],[39655,14047,34687]),([289,114,255],[3649,46857,4447]),([300,36,55,321],[12,12,4,32921,7321,24121]),([320,37,56,341],[12,12,4,32921,7321,24121]),([363,76,342],[10,2,24121]),([371,217,236,350],[10,10,2,33257,7657,24457]),([263,286,94],[5089,12,3527]),([12,282,74],[48121,22521,121]),([279,154,283],[30681,4961,40329]),([298,14],[12])]),
  (19587,[],[([107,128,185],[4,12,15615]),([227,388,178],[38001,12401,18815]),([207,160],[35643]),([354,276,333],[10,2,7783]),([234,73,282],[9203,34801,15783]),([94,115],[4]),([254,281],[34801]),([347,197,368],[12,4,24415]),([367,179,198],[12,12,33215]),([87,165,108,184],[12,4,12,7615,33215,15615]),([97,76],[2]),([344,95],[10]),([365,37,58],[18681,3483,4]),([360,381,138],[4,30683,15481]),([117,96],[2]),([364,77],[10]),([114,93,264,283],[2,10,10,3783,15783,33383]),([170,308,202,69],[22175,34681,9083,42963,17363,24415]),([291,153,132,245],[10175,10175,35775,2,18983,18983]),([287,175,194],[12,12,33215]),([307,131],[34981]),([27,156,135],[47761,47761,2]),([31,59,60],[38801,39603,4]),([30,216,329],[47761,22161,6815]),([154,215,296],[22855,19775,22983]),([34,305,326],[25081,25081,4]),([174,267,286],[10,10,33383]),([150,171,7],[4,43643,2803]),([247,161,26],[42801,46003,10]),([374,277,353],[10,2,7783]),([81,3],[10]),([220,2],[34801]),([221,79],[12401]),([141,67,246],[12,26801,22043]),([50,140,382],[36455,43641,6683]),([201,70,151],[12,281,50683]),([47,121],[10]),([327,177,196,348],[12,12,4,33215,7615,24415]),([387,155],[19761]),([214,280,35],[40443,50041,12]),([240,290,235,391],[49363,31763,10,12,10161,13361]),([11,301,330],[46981,45361,26041]),([14,306],[48283]),([54,310],[25241]),([74,304],[12]),([134,113,265,284],[2,10,10,3783,15783,33383]),([311,392,258],[38161,12561,18983]),([300,259],[9381]),([351,318,372],[46981,4,34981]),([394,297,278,373],[10,10,2,50183,24583,7783])]),
  (18819,[],[([354,276,333],[10,2,7783]),([31,132,233,246],[50681,47641,25121,22855,3783,40455]),([111,90,204,223],[2,10,10,3657,15657,33257]),([171,222,70],[34681,9083,24457]),([91,112,245,264],[4,12,12,3783,15783,33383]),([114,93,283],[2,10,15783]),([191,330,221],[22177,34681,42961]),([174,312,73,282],[22175,9083,34681,17363,14043,15783]),([254,290],[10]),([234,255],[4]),([291,392,258],[10161,35761,18983]),([311,214],[10]),([11,235,241],[19763,12,8561]),([151,220],[40323]),([351,277,372],[12,4,24583]),([51,227,248],[7521,29881,4]),([71,92,244,263],[4,12,12,3783,15783,33383]),([94,115],[4]),([131,110,205,224],[2,10,10,3657,15657,33257]),([194,236],[50857]),([371,217,350],[10,2,7657]),([331,257,352],[12,4,7783]),([374,296,319],[10,12,40561]),([391,218,237,370],[10,10,2,33257,7657,24457]),([81,60,203],[2,26721,16323]),([97,76],[2]),([344,95],[10]),([365,37,58],[18681,3483,4]),([360,381,138],[4,30683,15481]),([117,96],[2]),([364,77],[10]),([44,80,323],[10,22163,6163]),([107,128,265],[4,30977,15775]),([228,129,185],[10055,35655,18857]),([288,389,198],[10161,35761,18857]),([247,186,8],[9255,38043,36321]),([28,306,327],[22161,22161,4]),([34,305,155],[25081,50721,12]),([27,135,156],[47761,47761,4]),([160,3,59],[34683,9081,10]),([161,2],[34683]),([47,79],[17921]),([141,67],[12]),([240,199,382],[9255,34843,34721]),([300,326],[5083]),([14,35],[4]),([54,175,280],[4281,10,40323]),([154,281,308],[6721,12,21081]),([74,287],[7523])]),
  (19523,[],[([86,107,65],[4,2,33843]),([354,276,333],[10,2,7783]),([96,3],[2961]),([234,73,282],[9203,34801,15783]),([94,115],[4]),([81,60,45],[2,12,23443]),([97,342,365],[10,12,25843]),([254,173,287],[9253,34813,15783]),([346,116],[10]),([364,37,58],[18641,3443,4]),([360,381,118],[4,30643,15441]),([366,117],[10]),([374,296,277,353],[10,10,2,50183,24583,7783]),([88,144,123],[3613,36413,2]),([98,283,244],[49361,16441,50181]),([183,122,80],[14813,35603,35443]),([226,165,7],[9213,38003,36243]),([26,112,133,245],[47641,47641,22001,4,3783,10]),([291,192,249],[10181,32583,3783]),([31,160,2],[39613,13201,34643]),([30,191,329],[47601,22161,46981]),([154,285,215],[10,50853,30813]),([306,158,179],[12561,12561,4]),([286,155,387],[12,10161,13361]),([134,195,307,216],[22813,12,22813,10,4,413]),([34,304,325],[25041,25041,4]),([206,159,27],[35641,10043,12]),([186,108,207],[10,4,2013]),([68,227,149],[22003,4243,10]),([150,181,69],[34641,9043,12]),([268,170,49],[40583,17243,9043]),([184,87,25],[10,10003,33841]),([89,225,164],[30861,3613,9213]),([90,111,264],[4,30983,15781]),([246,120,141],[20403,42801,4]),([266,130,140],[40583,12443,18043]),([6,136,305],[19761,45363,10]),([46,101],[10]),([326,131],[34981]),([386,135],[19761]),([66,102],[10]),([50,151,309],[4241,22161,22173]),([201,59],[35641]),([220,79],[9203]),([221,330],[26961]),([182,121,70],[14813,12,48453]),([388,367,259],[2,46853,46853]),([14,35],[4]),([54,235,280],[4401,10,40443])]),
  (17987,[],[([86,107,65],[4,2,33843]),([354,276],[10]),([96,3],[2961]),([206,387,158],[37961,12361,18773]),([346,177,367],[12,4,24373]),([366,159,178],[12,12,33173]),([186,267,150],[22979,12,6979]),([81,60,45],[2,12,23443]),([94,282,305],[10,12,25843]),([97,342,365],[10,12,25843]),([360,381,118],[4,30643,15441]),([364,37,58],[18641,3443,4]),([374,296,319],[10,12,40561]),([92,144,123],[3773,36573,2]),([98,283,224],[49361,16401,50179]),([214,73,261],[9163,34761,10]),([17,278,361],[22961,12,6961]),([149,182,307,68],[34641,22173,9043,26963,24373,17363]),([286,155,131],[12,6979,14181]),([306,133,110,245],[10,34979,9381,44579,10,12]),([26,136,115],[47761,47761,2]),([266,140,129],[35763,40581,23603]),([226,141,25],[42761,45963,10]),([386,135,225],[19761,45201,39779]),([6,111,285],[19601,2163,579]),([246,153,130],[12,10,44579]),([46,120,304,325],[10,22163,22163,6163,6163,4]),([66,87,102],[4,10,8243]),([326,157,176,347],[12,12,4,33173,7573,24373]),([34,195,328],[50801,25161,24373]),([29,53,191,248],[5381,47561,22001,33163,7563,24373]),([30,2],[13161]),([134,196],[22773]),([154,262],[34643]),([49,79],[18001]),([121,59],[32243]),([181,69,205],[12,25841,25043]),([200,249],[6003]),([201,329],[26961]),([89,122,163],[36413,10,22773]),([72,213,264],[4363,12,40413]),([88,183,164],[15573,3573,49973]),([93,114],[4]),([243,44,80],[17203,12403,10]),([263,90],[24579]),([101,91,324],[1201,26961,46981]),([244,11],[36241]),([384,78],[10]),([99,323],[6161])]),
  (9795,[],[([86,107,65],[4,2,33843]),([206,387,158],[37961,12361,18773]),([186,140],[35603]),([333,255,312],[10,2,7741]),([213,72,262],[9163,34761,15741]),([93,114],[4]),([233,261],[34761]),([95,3],[2921]),([346,177,367],[12,4,24373]),([366,159,178],[12,12,33173]),([81,60,45],[2,12,23443]),([96,322,345],[10,12,25843]),([97,342,365],[10,12,25843]),([149,287,182,68],[22133,34641,9043,42923,17323,24373]),([270,132,111,224],[10133,10133,35733,2,18941,18941]),([30,2,381],[13161,13161,2]),([29,195,308],[47721,22121,6773]),([266,154,173],[12,12,33173]),([133,194,275],[22813,19733,22941]),([33,284,305],[25041,25041,4]),([26,225,135],[21961,47721,30141]),([153,246,265],[10,10,33341]),([286,110],[34939]),([200,58,79],[9163,9163,4]),([201,59],[9163]),([360,16],[10]),([326,157,176,347],[12,12,4,33173,7573,24373]),([353,256,332],[10,2,7741]),([364,17],[36241]),([121,144,66],[26641,12,10]),([129,150,6],[4,43603,2763]),([226,141,25],[42761,45963,10]),([120,382,49],[6643,48413,27601]),([181,69,130],[12,241,50643]),([46,101],[10]),([306,156,175,327],[12,12,4,33173,7573,24373]),([386,118,205],[10,45161,16361]),([89,122,163],[36413,10,22773]),([98,77],[2]),([220,269,214,390],[49323,31723,10,12,10121,13321]),([10,281,309],[46939,45321,26001]),([193,34,260],[50001,40403,10]),([13,134],[22643]),([53,285],[25041]),([73,94],[4]),([289,113],[36413]),([290,391,238],[38121,12521,18941]),([280,239],[9339]),([303,44,80],[17323,12523,10]),([243,87],[24533]),([383,299,362],[46923,2,34923])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def sl_c1 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(24771,[],[([91,70],[2]),([96,3],[2961]),([81,60,45],[2,12,23443]),([86,107,65],[4,2,33843]),([89,44],[33883]),([90,202,225],[10,12,25843]),([97,342,365],[10,12,25843]),([203,129,150],[15443,46643,4]),([207,186,69],[2,39443,3483]),([217,196],[2]),([350,215],[10]),([238,290,311],[6121,16561,4]),([233,254,111],[4,43773,2933]),([354,76,333],[39723,2,7763]),([224,51,30],[3443,18641,2]),([223,171,50],[46683,10,9081]),([204,9,130],[36241,12,22681]),([216,10],[13361]),([236,257],[4]),([237,258],[4]),([370,197],[10]),([349,276,297],[15735,46935,4]),([218,239,269],[4,49321,49321]),([360,118,381],[30643,4,24241]),([170,329,201],[22175,34641,42961]),([228,214,330],[1335,26975,12]),([227,310,172],[26933,12,17375]),([191,212],[4]),([249,200],[35723]),([270,234,391],[12,10121,13321]),([213,226,110],[18175,43773,10]),([390,198],[10]),([220,241,331],[4,16563,26961]),([219,192],[23721]),([222,72],[12]),([364,37,58],[18641,3443,4]),([369,318,57],[46975,39483,9361]),([371,157,178],[18933,3735,4]),([363,99],[12]),([344,16,137],[36241,12,22681]),([351,136,277],[36533,12,22973]),([343,98],[12]),([17,339],[10]),([317,338],[4]),([359,117,366],[30641,5081,12]),([340,15],[10]),([396,345],[48241]),([375,341,77],[14161,39763,12]),([323,80,2],[12563,46161,10]),([324,101,87],[42961,34973,1041]),([243,93,122,164],[12,14933,50135,36573,3773,26683]),([116,320,346],[40243,12,5083]),([95,79,102],[28561,8563,49041]),([123,165,92,384],[26683,48573,9841,7735,45881,43721]),([244,52],[3443]),([71,221,247],[10,29843,21041]),([248,180],[35723]),([235,205],[28573]),([389,206,193],[48281,27761,23775]),([94,73,183],[2,39735,3775])]),
  (37059,[],[([212,233,191],[4,2,34095]),([375,354,297],[2,10,3825]),([90,69],[2]),([97,3],[3001]),([203,91],[12]),([364,17],[36241]),([81,60,45],[2,12,23443]),([92,265,113,284],[12,4,12,7825,33425,15825]),([86,107,65],[4,2,33843]),([95,302,74,283],[10,2,10,24625,50225,3825]),([207,186,171],[2,12,23695]),([215,308,194,289],[10,2,10,24625,50225,3825]),([255,333,276],[12,4,3825]),([275,254,303],[2,34883,24483]),([155,236,257],[50893,50893,4]),([32,351,270],[22201,22081,9425]),([312,393,278],[10201,35801,19025]),([332,279,311],[12603,2,49401]),([372,237],[10]),([369,317,338],[15815,47015,4]),([175,256,301],[50893,34641,6881]),([12,331,261],[45403,12,43001]),([195,216],[4]),([392,238],[10]),([363,99],[12]),([370,58,137],[3683,36493,33041]),([360,381,16],[4,10,21401]),([217,50,129],[34203,3013,33041]),([204,330,9],[16613,36241,46203]),([218,197],[2]),([35,324,136],[25041,50681,12]),([89,243,264],[15695,46895,4]),([98,77],[2]),([152,221,71],[34641,9043,12]),([52,267,31],[29841,2,39441]),([132,51],[32241]),([112,266,240],[12,40243,10683]),([352,151],[46215]),([72,222,246],[10,7483,25883]),([172,227],[10]),([192,213,228],[4,10,8495]),([70,122],[36493]),([224,87,123,165],[6893,14893,50095,10,12,26683]),([249,219,110],[35683,10093,30641]),([135,300,36],[40283,49881,12]),([115,321,345],[24241,12,25841]),([350,156,371],[18893,4,25293]),([373,178,339],[3815,47025,4613])]),
  (12483,[],[([90,69],[2]),([95,3],[2921]),([81,60,45],[2,12,23443]),([203,91],[12]),([207,186,171],[2,12,23695]),([218,197],[2]),([86,107,65],[4,2,33843]),([89,44],[33883]),([96,322,345],[10,12,25843]),([97,342,365],[10,12,25843]),([204,9,290],[36241,16533,37281]),([212,233,110],[4,43733,2893]),([215,50,129],[34123,2933,33041]),([216,328,351],[10,12,26095]),([217,348,371],[10,12,26095]),([329,255,276],[15695,46895,4]),([333,312,75],[2,39683,3723]),([360,381,118],[4,30643,15441]),([364,37,58],[18641,3443,4]),([17,238,361],[22881,12,6881]),([370,178,57],[3695,18883,9081]),([98,164,243],[16281,49281,33293]),([296,195,332],[9335,10,25335]),([323,135,156],[15443,46643,4]),([338,36,317],[30441,2,4521]),([324,15,136],[36241,12,22681]),([330,237,56],[12,3683,32483]),([349,176,257],[10,495,50893]),([344,16,137],[36241,12,22681]),([350,196,277],[10,30945,4495]),([340,117,366],[30643,5083,12]),([359,157],[30683]),([343,177,256],[46683,15683,33293]),([369,219],[12]),([363,76],[10]),([353,298],[12]),([354,318],[12]),([375,297],[10]),([396,346],[48281]),([339,352,116],[5321,30641,36533]),([320,236,341],[30883,4,24481]),([327,235,306],[15693,2,40495]),([373,77],[39683]),([374,319],[12]),([395,325],[48241]),([347,321],[13841]),([326,14,115],[36281,10,22641]),([331,134,310],[36493,2,48493]),([303,80,2],[12523,46121,10]),([368,299,389],[46935,4,34935]),([367,198,393],[12,21293,30095]),([394,78],[39723]),([300,59,7],[9323,34933,29841]),([372,179,382],[3735,29323,34681]),([362,79],[12]),([390,213,249,291],[19681,2081,37321,10,12,26935]),([94,101],[8521]),([304,102,87],[42923,34933,1043])]),
  (35011,[],[([375,354,339],[2,12,11001]),([97,3],[3001]),([364,17],[36241]),([81,60,45],[2,12,23443]),([91,222,245],[10,12,25843]),([95,302,325],[10,12,25843]),([371,236,259],[10,12,39001]),([86,107,65],[4,2,33843]),([89,164,223],[3655,15655,33253]),([93,303,324],[15823,47023,4]),([98,77],[2]),([360,381,16],[4,10,21401]),([369,58,137],[3643,36453,33041]),([373,178,237],[3815,36623,33253]),([363,317,338],[15803,47003,4]),([35,116,346],[50641,25081,12]),([118,361,59],[6641,49843,12]),([155,74,281],[9043,34641,10]),([278,396,362],[30223,34843,14203]),([198,392,367],[30055,10,14053]),([151,70,201],[9043,34641,10]),([365,382,218],[29043,30853,15643]),([344,101,80],[43001,20603,2]),([203,66,87],[40455,24453,4]),([383,244,88],[37241,11481,34853]),([102,79,92],[35441,1243,42041]),([44,2,96,183],[43441,47801,21883,11801,37081,39815]),([264,12],[36241]),([283,99,122],[35801,15013,49041]),([343,75,136],[10,15443,50643]),([117,36,366],[32241,12,25081]),([78,370,179],[7643,4283,3655]),([123,165,90,284],[26683,48455,23013,7655,33415,31023]),([384,94,108],[27801,11481,29415]),([184,8],[36241]),([340,217,374],[30843,5403,48623]),([359,258,297],[9423,31001,33423]),([197,156,128],[9093,3013,13413]),([368,199],[12]),([395,298],[10]),([372,256,279],[10,12,39001]),([140,50,132],[25253,31643,50643]),([27,54,266],[26213,22041,7483]),([141,186,202],[26681,50853,29083]),([26,112,345],[47641,22201,47023]),([46,265,282],[22043,31015,29043]),([121,185],[26681])]),
  (18627,[],[([354,276,333],[10,2,7783]),([96,3],[2961]),([81,60,45],[2,12,23443]),([91,245,112,264],[12,4,12,7783,33383,15783]),([31,212,233],[47641,47641,4]),([86,107,65],[4,2,33843]),([94,282,73,263],[10,2,10,24583,50183,3783]),([97,342,365],[10,12,25843]),([154,215,236],[50853,50853,4]),([371,259,278,392],[12,12,4,33383,7783,24583]),([291,312,244],[4,35773,20573]),([311,214],[10]),([254,193,288],[9255,34853,15783]),([234,255],[4]),([11,235,246,290],[19763,48283,2163,38975,10,49375]),([194,310,281],[12,34681,44441]),([174,283],[34683]),([391,218],[10]),([89,164,223],[3655,15655,33253]),([98,77],[2]),([351,258,277,372],[12,12,4,33383,7783,24583]),([360,118,381],[30643,4,24241]),([364,37,58],[18641,3443,4]),([374,296,319],[10,12,40561]),([151,201,70],[34641,9043,12]),([51,247,30],[29841,2,39441]),([71,202,150],[10,33083,46641]),([131,330,220],[45373,40283,12563]),([171,50,226],[9081,10,25081]),([331,257,352],[12,4,7783]),([111,90],[2]),([191,170,269],[2,12,22055]),([134,280,35],[40283,49881,12]),([114,301,135],[24241,4,281]),([34,115,136],[50641,50641,4]),([389,59],[3643]),([228,109,199],[10053,35643,40241]),([14,155,304],[22683,48241,40293]),([54,286,307],[7481,29841,4]),([74,95],[4]),([17,339],[10]),([394,297,15],[10,4,14961]),([343,117],[12]),([26,108,325],[47481,22161,46975]),([204,87,123,165],[6853,14853,50055,10,12,26683]),([102,79,88],[35441,1083,41881]),([121,2],[9881])]),
  (33987,[],[([270,249,192],[2,10,3615]),([275,296,254],[4,2,34221]),([375,354,339],[2,12,11001]),([97,3],[3001]),([278,312,333],[49401,16601,4]),([264,12],[36241]),([364,17],[36241]),([372,317,338],[15821,47021,4]),([81,60,45],[2,12,23443]),([90,202,69,183],[10,2,10,24415,50015,3615]),([150,217,349],[47813,22213,6815]),([170,201],[34641]),([370,216,197],[10,10,50015]),([92,303,324],[15821,47021,4]),([35,116,137],[50641,50641,4]),([95,302,325],[10,12,25843]),([155,74,53],[9043,9043,2]),([363,99],[12]),([373,58],[3803]),([360,381,16],[4,10,21401]),([86,107,65],[4,2,33843]),([93,203,164],[36621,3815,50013]),([98,77],[2]),([263,212,173],[15603,46683,50013]),([277,132],[3013]),([30,224,131],[25041,50681,12]),([70,151,206],[4243,7483,10]),([50,200,225],[10,25041,5043]),([118,361,59],[6641,49843,12]),([207,108,165],[10013,32415,3615]),([26,2,54],[43481,5415,27803]),([27,136],[47801]),([140,79],[9043]),([141,246],[26801]),([46,111,345],[47603,22203,47021]),([121,66],[12]),([15,321,346],[12,48281,25881]),([343,36,117],[39241,12,50641]),([395,374,156],[2,22681,19013]),([115,326,34],[12,32241,18681]),([135,301,327],[6681,12,21041]),([257,11,236],[3001,2,19803]),([130,309,31,214],[2215,49881,27815,10203,15615,27803]),([10,245,221],[48241,12,44241]),([110,89,184],[2,10,3615]),([55,154,331],[33081,30001,30013]),([75,282,306],[10,7483,25883]),([175,281],[34681]),([7,226],[45203]),([160,287],[49403])]),
  (17603,[],[([354,276],[10]),([96,3],[2961]),([81,60,45],[2,12,23443]),([90,202,69,183],[10,2,10,24415,50015,3615]),([150,216,329],[47773,22173,6815]),([170,249,201],[22015,34641,42801]),([350,196,215],[10,10,33215]),([370,197,349],[10,2,7615]),([30,224,131],[25041,50681,12]),([92,164,203],[3775,36581,33213]),([86,107,65],[4,2,33843]),([94,282,305],[10,12,25843]),([97,342,365],[10,12,25843]),([98,283,304],[49361,16561,4]),([364,37,58],[18641,3443,4]),([360,381,118],[4,30643,15441]),([374,296,319],[10,12,40561]),([154,73,261],[9043,34641,10]),([34,115,136],[50641,50641,4]),([70,151,206],[4243,7483,10]),([50,200,225],[10,25041,5043]),([207,108,165],[10013,32415,3615]),([26,53,2],[5375,43481,43763]),([27,59],[38641]),([140,79],[9043]),([141,246,262],[26801,50973,29083]),([121,111,325],[1201,26961,46981]),([46,135,245],[47761,22003,39781]),([130,213,31,289],[27775,49881,2175,32401,24415,2163]),([10,235,240],[11763,12,38963]),([110,89,184],[2,10,3615]),([221,382,7],[38001,34813,21043]),([227,388,178],[38001,12401,18815]),([220,179],[9213]),([287,311,194],[21213,12,39615]),([310,238,11],[12561,38163,12]),([290,239],[35763]),([270,192,291],[10,4,2181]),([234,173,268],[9213,34815,7615]),([214,267],[6813]),([226,160,387],[12403,38001,10]),([330,237],[12]),([390,198,217,369],[10,10,2,33215,7615,24415]),([72,93,122],[4,36573,36573]),([233,332,254],[22181,4,10]),([392,33],[22441]),([112,259,153],[40241,22693,30681]),([174,275,281],[47775,34641,8561])]),
  (9411,[],[([333,255,312],[10,2,7741]),([95,3],[2921]),([30,111,212,225],[50641,47601,25081,22813,3741,40413]),([90,69,183,202],[2,10,10,3615,15615,33215]),([150,215,309],[47733,22133,6815]),([170,201],[34641]),([81,60,45],[2,12,23443]),([153,72,262,291],[9043,34641,22133,15741,22123,21203]),([233,263],[34803]),([93,114],[4]),([213,234],[4]),([270,391,238],[10121,35721,18941]),([290,269,193],[2,10,3615]),([10,214,221],[19723,12,8521]),([130,200],[40283]),([173,261],[34641]),([50,206,227],[7481,29841,4]),([70,91,224,243],[4,12,12,3741,15741,33341]),([110,89,184,203],[2,10,10,3615,15615,33215]),([330,237,256,351],[12,12,4,33341,7741,24541]),([350,196,329],[10,2,7615]),([310,236,331],[12,4,7741]),([353,275,332],[10,2,24541]),([370,197,216,349],[10,10,2,33215,7615,24415]),([390,198,217,369],[10,10,2,33215,7615,24415]),([33,284,134],[25041,50681,12]),([98,77],[2]),([86,107,65],[4,2,33843]),([96,322,345],[10,12,25843]),([364,37,58],[18641,3443,4]),([360,381,118],[4,30643,15441]),([97,342,365],[10,12,25843]),([133,260,34],[40283,49881,12]),([113,92,244],[2,10,3741]),([207,108,164],[10013,35613,18815]),([267,388,178],[10121,35721,18815]),([26,135,165],[47721,21841,39735]),([27,285,306],[22121,22121,4]),([140,2],[34641]),([141,59],[9043]),([46,79],[17881]),([121,66],[12]),([220,179,382],[9213,34803,34681]),([226,160,387],[12403,38001,10]),([280,305],[5043]),([287,266,53],[2,39441,3481]),([281,7],[34933]),([13,154],[22683])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def sl_c2 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(19491,[],[([165,144,129],[2,12,23611]),([354,276,333],[10,2,7783]),([234,73,282],[9203,34801,15783]),([174,286,153,267],[10,2,10,24583,50183,3783]),([254,281],[34801]),([177,346,369],[10,12,26011]),([345,96],[10]),([365,97],[10]),([374,296,277,353],[10,10,2,50183,24583,7783]),([170,191,88],[4,43651,2811]),([176,107,48],[2971,34163,49801]),([163,7,248],[36201,16451,37201]),([178,287,308],[49361,16561,4]),([68,186,161],[29803,10,13801]),([225,138,6],[12401,38003,12]),([291,259,113,92],[35763,10171,10171,30601,30601,2]),([25,86,244],[47401,22001,46811]),([305,139,140],[12563,12563,4]),([285,135,159],[12,35761,38961]),([205,131,386],[12,10001,13201]),([185,164,26],[2,10003,18601]),([67,128,226],[4203,22003,22011]),([162,306,87],[26963,15403,38171]),([114,195,216],[22811,22811,4]),([134,284,215],[10,50851,30811]),([34,95,116],[50601,50601,4]),([183,224,49],[22861,3403,18603]),([214,280,35],[40443,50041,12]),([194,173,268],[2,10,3783]),([149,160,181],[18003,34601,4]),([327,154,235],[10,15651,4411]),([94,301,324],[24201,12,25801]),([5,121,111],[12,19603,1201]),([265,110,120],[40583,12443,18043]),([245,91,100],[10,20403,38803]),([45,24],[2]),([325,137],[12]),([65,143,44],[12,2,17003]),([385,98,304],[10,45361,16561]),([14,115,329],[22603,48401,48451]),([54,290,311],[7641,30001,4]),([74,309],[25203]),([130,192,202,249],[47651,34601,22011,8443,3783,26841]),([30,2,381],[43641,43641,2]),([31,59,60],[38801,39603,4]),([50,79],[18041])]),
  (25123,[],[([345,96],[10]),([349,176],[10]),([365,97],[10]),([369,177],[10]),([354,333,76],[2,39723,3763]),([360,381,98],[4,30603,15401]),([25,115,86,224],[47721,47401,21961,14171,39779,46771]),([285,144,6],[9331,38123,36203]),([29,170,195],[47561,47721,21379]),([289,228,90,219],[9339,38131,12523,36371,10761,40201]),([65,143,24],[12,8841,17001]),([67,26,108,182],[8841,50603,15571,50601,371,24201]),([243,284,52],[22987,3403,18603]),([247,288,132,206],[22987,3571,32539,18771,42931,3779]),([163,89,28],[12,3401,32201]),([149,227,48],[12,9003,17163]),([71,30,2],[8841,2761,13161]),([151,266,130],[15739,2,6979]),([165,87,186],[10,4,1971]),([69,110,308,181],[50603,22163,10,45371,6601,42921]),([249,171,10],[10,10121,14761]),([81,60,223,262],[2,26761,22931,16363,49363,33339]),([45,100,94,324],[10,47723,22163,31723,6163,12]),([102,383,72,204],[9801,48571,26761,27721,37161,3739]),([245,184,139,286],[14939,35721,22987,35561,22979,16523]),([49,180,174,328],[10,47723,22163,31723,6163,12]),([129,68,161],[9003,34601,10]),([109,175,196],[19771,19771,4]),([9,193,214],[27763,11723,4]),([225,113,120],[7779,12363,18163]),([305,138,159],[12561,12561,4]),([265,134,140,386],[12,35723,10121,38923,13321,10]),([185,153,246],[48579,22939,10]),([205,152],[25339]),([128,162,327],[34601,22171,26963]),([385,114],[19721]),([5,116,95],[19761,19761,2]),([325,121,304],[42961,2,26961]),([387,319,58],[46971,39403,9361]),([101,242,73],[22931,48571,12]),([44,79,323],[17801,22163,16561]),([201,194,329],[1321,26961,12]),([309,218,239],[12561,12561,4])]),
  (70179,[],[([25,86,111],[47401,47561,26091]),([29,170,191],[47561,47561,4]),([249,213,310,331],[12,23065,23065,12,665,4]),([269,219,90],[12483,38091,30601]),([329,217,236,350],[12,12,4,33299,7699,24499]),([349,195,173],[10,35065,44665]),([32,93,288],[50601,25161,48371]),([36,97,368],[50601,25161,48371]),([132,244,270,71],[10,22091,9003,6091,10,17283]),([112,242,291,133],[6601,45291,4,26883,46603,39571]),([192,130,151],[32371,32371,4]),([212,248,371],[10,22259,6259]),([152,193,241],[50771,34601,6761]),([309,268,174],[32665,10,7865]),([72,257,113],[47843,50603,13451]),([52,240,264],[10,25001,5003]),([9,197,204,328],[19843,48203,2243,39051,10,49451]),([389,348,178],[45441,10,20641]),([65,143,24],[12,8841,17001]),([12,255,33],[27843,4,32481]),([92,284,261],[12,24201,44201]),([172,227,246],[10,10,33299]),([352,280,279],[12643,12643,2]),([312,234,13],[10,10241,14881]),([332,277,299],[12,35841,39041]),([392,238],[10]),([372,256],[10]),([45,100,144],[10,21803,5803]),([149,28,182],[9001,34603,12]),([49,177,180],[47843,10,39043]),([89,48,163],[32203,10,7403]),([109,206,161],[12,6601,42761]),([69,162,108],[10,33003,201]),([129,68,184],[9003,10,12]),([289,200],[12483]),([369,196],[10]),([298,359,37],[4665,9281,12]),([383,344,102],[37441,1801,43041]),([396,17,318],[4,10,23041]),([16,341,317],[12,19841,641])]),
  (37411,[],[([375,354,297],[2,10,3825]),([365,116,139],[10,12,39001]),([369,219,238,390],[12,12,4,33299,7699,24499]),([372,256,237,351],[10,10,2,50099,24499,7699]),([360,381,16],[4,10,21401]),([32,254,93],[47681,50601,14891]),([25,86,111],[47401,47561,26091]),([65,143,24],[12,8841,17001]),([249,213,191,90],[12,6899,10091,13299,13291,14771]),([269,170,248],[34899,2,12]),([29,173,194],[47681,47681,4]),([329,175],[10]),([309,330,216,235],[4,12,12,3699,15699,33299]),([132,71,270,242],[9003,22091,34601,22083,15699,13963]),([212,130,151],[9171,9171,4]),([192,257],[19819]),([112,133,266,285],[4,12,12,3825,15825,33425]),([152,268,241],[12,34601,44361]),([72,264,283],[12,12,33425]),([52,114],[50603]),([12,333,276],[37403,11803,3825]),([312,393,278],[10201,35801,19025]),([332,279,311],[12603,2,49401]),([392,260],[12]),([92,240,261],[40203,24201,4]),([172,227,246],[10,10,33299]),([352,244],[20611]),([255,74,302],[32483,6881,15825]),([275,154],[9291]),([195,317],[19819]),([215,289,308],[10,10,33425]),([135,176,197],[50771,50771,4]),([35,96,117],[50601,50601,4]),([115,326,348],[12,48371,25971]),([9,196,201],[19803,12,8601]),([155,301,328],[34601,12,25961]),([75,136,324],[4203,12,10]),([55,300],[10]),([15,321,344],[12,48201,25801]),([95,36],[49801]),([45,100,144],[10,21803,5803]),([389,178],[10])]),
  (17955,[],[([354,276],[10]),([345,96],[10]),([365,97],[10]),([374,296,319],[10,12,40561]),([360,381,98],[4,30603,15401]),([67,26,2],[8841,2601,13001]),([163,102,24],[14771,9963,10]),([214,275,53],[47779,9161,34161]),([254,332,33],[12,9201,17361]),([25,86,111],[47401,47561,21211]),([65,143,44],[12,2,17003]),([81,60,48],[2,48371,23563]),([205,144,6],[9171,37963,36203]),([165,87,186],[10,4,1971]),([152,191,206],[33171,39619,6771]),([243,79,282,304],[20401,33381,4581,49363,16561,25803]),([267,149,170],[40581,24579,4]),([270,249,11],[2,10161,36403]),([72,248,233,266],[7563,4403,29803,23779,29171,34771]),([256,297,35],[50981,9201,32561]),([323,15,116],[36201,12,22603]),([34,95,196],[50601,50761,22771]),([45,100,90,244],[10,47563,22003,31563,6003,12]),([29,140,59],[18811,18001,9003]),([30,171,195],[50761,47761,21381]),([394,215,308],[22801,48361,10]),([201,139,58],[9171,12361,9001]),([185,159,130],[35561,12,31561]),([200,228,329],[5163,6163,4581]),([247,128,153],[17211,7781,5379]),([129,182,161],[34601,34601,2]),([162,69,101],[12,14771,36411]),([327,348,115],[4,36371,36371]),([14,301,175,333],[12,22761,45361,361,26161,48579]),([68,204,121],[30819,18771,42761]),([181,120,110],[32411,201,31563]),([49,73,224],[5381,25003,3781]),([265,109,286],[40581,4,30981]),([325,114],[10]),([383,239,91],[46803,11601,30601]),([387,138,306],[10,45361,16561]),([285,135,386],[12,10161,13361]),([5,113],[27763]),([225,133],[25379]),([245,284],[33381]),([305,94],[10]),([263,213],[46763]),([385,117],[10])]),
  (9763,[],[([333,255,312],[10,2,7741]),([213,72,262],[9163,34761,15741]),([233,152,266],[9211,34771,15741]),([325,95],[10]),([345,96],[10]),([353,256,275,332],[10,10,2,33341,7741,24541]),([365,97],[10]),([373,257,276,352],[10,10,2,33341,7741,24541]),([270,239,112,91],[35723,10131,10131,30601,30601,2]),([25,86,224],[47401,21961,46771]),([205,144,6],[9171,37963,36203]),([67,26,2],[8841,2601,13001]),([165,87,186],[10,4,1971]),([360,381,98],[4,30603,15401]),([65,143,24],[12,8841,17001]),([163,204,48],[22819,3403,18603]),([81,60,182,243],[2,22771,26801,49203,16403,22939]),([30,140,171,228],[39571,50761,22001,42003,16403,3741]),([29,170,308],[47561,22121,46939]),([129,174,68],[47731,9003,34123]),([133,264,194],[10,50811,30771]),([33,94,115],[50601,50601,4]),([44,79,90],[17801,47561,41961]),([102,284,383],[26921,9801,46121]),([45,100,304],[10,22123,6123]),([101,69,162],[48411,22771,10]),([285,138,159],[12521,12521,4]),([265,134,386],[12,10121,13321]),([113,195,286],[22771,12,6771]),([225,109,120],[10,12363,18003]),([185,139,206],[35601,4,16363]),([245,110,121],[10,42801,8361]),([5,114],[19723]),([305,136],[12]),([385,117],[10]),([49,130,288],[4201,22121,22131]),([161,59],[35561]),([181,58],[35561]),([200,309],[6123]),([201,382],[37961]),([149,128,247],[2,30941,22011]),([387,299,366],[46931,2,34931]),([280,238,391],[9341,34941,25341]),([13,34],[4]),([303,14,324],[36201,4,48201]),([307,153,214],[10,15611,4371]),([53,260,289],[10,25201,5203]),([93,261],[6601]),([173,281],[24361]),([193,290],[12])]),
  (24867,[],[([228,207,150],[2,10,3531]),([238,217],[2]),([348,156,175,327],[10,10,2,33131,7531,24331]),([28,89,110],[50601,50601,4]),([225,132,151,246],[12,12,4,33131,7531,24331]),([233,254,91],[4,43771,2931]),([237,349,372],[10,12,26137]),([285,86,107,139],[34931,34931,12523,4,40201,40201]),([165,186,129],[4,12,3531]),([108,67,162],[32203,6601,15531]),([128,164],[10]),([185,138,386],[12321,37921,25131]),([365,97],[10]),([68,109,161],[50603,10,6601]),([245,184,120],[32537,35723,12323]),([265,134],[12]),([48,160],[10]),([345,157,366],[12,4,24331]),([368,176,347],[10,2,24331]),([350,276,297],[15737,46937,4]),([354,333,76],[2,39723,3763]),([25,94,115],[47721,47721,4]),([305,121,24],[42921,46123,10]),([65,143,44],[12,2,17003]),([205,131,226],[12,4,7531]),([223,170,51],[15523,3403,49921]),([236,10],[2961]),([88,173,29],[27771,49801,43763]),([8,181,174],[12,19723,1321]),([328,9,216],[38161,12,11761]),([288,199,200],[12523,12523,4]),([308,204,180],[12571,12523,10603]),([248,227,212],[2,12,23737]),([70,289,191],[22123,4323,17337]),([268,194,219],[12,35721,38921]),([388,158,177,367],[10,10,2,33131,7531,24331]),([222,192,243],[46723,4,34723]),([71,249,221],[29923,10,13921]),([330,220],[12563]),([270,312,234,391],[26977,12,10121,10,46161,13321]),([90,269,311],[2131,37371,26977]),([239,213],[23761]),([360,381,98],[4,30603,15401]),([385,113],[27761]),([5,116,95],[19761,19761,2]),([45,100,304],[10,22161,6123])]),
  (69923,[],[([25,86,107],[47401,47401,4]),([28,186,207],[21921,21921,4]),([128,162,266,67],[34601,22091,9003,26883,24331,17283]),([108,346,205],[45451,12,9457]),([32,93,287],[50601,25121,48331]),([36,97,367],[50601,25121,48331]),([165,129,226,247],[12,22897,22897,12,497,4]),([185,139,164],[12323,2,49121]),([325,137,156],[12,12,33131]),([48,109,160],[50601,10,40203]),([68,184,161],[12,10,44201]),([225,90],[10]),([245,133,306,327],[12,23065,23065,12,665,4]),([265,111,89],[10,34897,44497]),([345,115,204],[10,9457,19057]),([348,175,9],[10,38243,43841]),([305,120,113,244],[35843,10,15065,31683,49283,10]),([385,98,264],[10,45281,16481]),([5,117,121],[19843,12,8641]),([65,143,24],[12,8841,17001]),([45,100,284],[10,22083,6083]),([285,135,154],[12,12,33131]),([365,158,386],[12,4,24331]),([328,197,200,389],[12,35843,10241,39043,12,10]),([268,171,152],[10,10,49931]),([8,173,29],[19683,4,34081]),([88,177,181],[19851,24201,8641]),([368,176],[10]),([388,219,193],[12,11681,31681]),([248,199,269],[35683,4,16483]),([308,180],[35843]),([228,150,249],[10,4,2097]),([288,195,349],[12,4665,12]),([70,2],[2721]),([214,255,33],[50897,9121,32481]),([72,31],[8841]),([310,55,236],[3683,12,50883]),([74,291,242],[7683,36665,42883]),([303,324,71],[4,40665,40665]),([112,51,233],[32201,19691,47681])])]
set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
def sl_c3 : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  [(37155,[],[([375,354,297],[2,10,3825]),([365,139,158,386],[12,12,4,33131,7531,24331]),([368,176,157,347],[10,10,2,49931,24331,7531]),([372,279,298,393],[12,12,4,33425,7825,24625]),([360,381,16],[4,10,21401]),([28,174,186,207],[47681,21921,21921,19017,19017,4]),([108,162,67,266],[6601,32203,45291,24331,26883,22083]),([128,107,164],[2,10,15531]),([68,161,129,184],[10,4203,12,46601,25801,10]),([225,109,120],[10,35683,38723]),([48,326,160],[22203,10,12603]),([165,133,86],[48617,6731,13291]),([185,88,247],[10,50897,2091]),([245,89],[6897]),([25,93,114],[47681,47681,4]),([305,136,155],[12,12,33131]),([325,95],[10]),([32,233,254],[47681,47681,4]),([312,333,276],[4,12,3825]),([332,235],[10]),([265,111,204],[10,9297,10]),([65,143,24],[12,8841,17001]),([205,131,150,226],[12,12,4,33131,7531,24331]),([228,29,199],[10083,35681,10]),([328,9,198],[38203,12601,10]),([348,175],[10]),([308,196,200,389],[12,35803,10201,39003,13401,10]),([248,193,269,214],[12,4,48625,3825,4,12]),([268,171,152],[10,10,49931]),([8,177],[19801]),([255,74,302],[32483,6881,15825]),([275,307],[34891]),([388,219,329],[12,37401,6203]),([70,2],[2721]),([115,236,257],[22891,22891,4]),([195,288],[10]),([135,285,304],[10,10,33425]),([35,96,117],[50601,50601,4]),([215,256,301],[50897,34721,6881]),([12,264,311],[48203,2203,49411])]),
  (12579,[],[([325,137,156,346],[12,12,4,33131,7531,24331]),([348,175,327],[10,2,24331]),([28,174,186,207],[47681,21921,21921,8531,39737,4]),([108,162,67],[6601,32203,24331]),([128,164,107],[10,2,24331]),([328,155,307],[10,2,7531]),([265,86,139],[34891,12483,40201]),([165,386,129],[9921,12,19521]),([185,131,226],[25337,50897,7531]),([365,97],[10]),([48,109,160],[50601,10,40203]),([68,184,161],[12,10,44201]),([225,90],[10]),([245,89],[6897]),([223,264,51],[22945,3403,18603]),([333,312,75],[2,39683,3723]),([345,138,157,366],[12,12,4,33131,7531,24331]),([368,176,347],[10,2,24331]),([25,93,114],[47681,47681,4]),([65,143,24],[12,8841,17001]),([285,100,121],[20483,42881,4]),([205,112,120],[7737,12323,18123]),([305,136,326],[12,4,7531]),([385,98,284],[10,45321,16521]),([5,94,115],[19721,19721,4]),([45,113,204],[47681,21923,39697]),([70,29,2],[8841,2721,13121]),([88,172,193],[27731,11691,4]),([8,173,181],[19683,12,8481]),([102,71,383],[48531,9801,43681]),([81,60,203,242],[2,26721,22891,16323,49323,33297]),([44,79,222],[17801,30891,49281]),([101,58],[35401]),([72,133,241,291],[4203,10,22123,34601,22131,26881]),([303,14,255],[36201,483,22921]),([132,233,254],[47691,47691,4]),([212,150,191],[43737,2,4331]),([261,9,59],[34897,9283,39521]),([32,200,199],[18937,18937,2]),([268,198,219],[12481,12481,4]),([288,180],[12483]),([248,269],[4]),([228,192],[12]),([221,52],[12]),([310,236],[12]),([260,381],[34881]),([33,234],[50881]),([249,218],[35681]),([308,196],[12])])]

def sl_certs : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ)) :=
  sl_c0 ++ sl_c1 ++ sl_c2 ++ sl_c3

def sl_pred (c : List (ℕ × List (ℕ × ℕ) × List (List ℕ × List ℕ))) (sm : ℕ) : Bool :=
  (sm < 2 ^ 20) &&
  (if 2 * 20 + sum1cvD1 20 sm ≤ 172 then true
   else (c.find? (fun e => e.1 == sm)).elim false fun e => ckOrbitOk 19 1 sm 172 e.2.1 e.2.2)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma part_0 : ([17561, 9369, 8601, 4505, 2457, 19587, 18819, 35907]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma part_1 : ([19523, 37443, 17987, 9795, 24771, 37059, 12483, 35011]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma part_2 : ([18627, 33987, 17603, 9411, 35875, 19491, 25123, 70179]).all (sl_pred sl_certs) = true := by decide
set_option maxRecDepth 2000 in
set_option maxHeartbeats 8000000 in
lemma part_3 : ([37411, 34339, 17955, 9763, 24867, 69923, 37155, 12579]).all (sl_pred sl_certs) = true := by decide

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


lemma all_orbs_ok : ∀ sm ∈ [17561, 9369, 8601, 4505, 2457, 19587, 18819, 35907, 19523, 37443, 17987, 9795, 24771, 37059, 12483, 35011, 18627, 33987, 17603, 9411, 35875, 19491, 25123, 70179, 37411, 34339, 17955, 9763, 24867, 69923, 37155, 12579], sl_pred sl_certs sm = true := by
  intro sm hsm
  have hsp : [17561, 9369, 8601, 4505, 2457, 19587, 18819, 35907, 19523, 37443, 17987, 9795, 24771, 37059, 12483, 35011, 18627, 33987, 17603, 9411, 35875, 19491, 25123, 70179, 37411, 34339, 17955, 9763, 24867, 69923, 37155, 12579] = [17561, 9369, 8601, 4505, 2457, 19587, 18819, 35907] ++ [19523, 37443, 17987, 9795, 24771, 37059, 12483, 35011] ++ [18627, 33987, 17603, 9411, 35875, 19491, 25123, 70179] ++ [37411, 34339, 17955, 9763, 24867, 69923, 37155, 12579] := rfl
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
        (∃ sm ∈ [17561, 9369, 8601, 4505, 2457, 19587, 18819, 35907, 19523, 37443, 17987, 9795, 24771, 37059, 12483, 35011, 18627, 33987, 17603, 9411, 35875, 19491, 25123, 70179, 37411, 34339, 17955, 9763, 24867, 69923, 37155, 12579], ∀ j : Fin L, j ∈ S ↔ sm.testBit j.val = true) →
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

end H4ValidEC_19_1_6_S2

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 :=
  H4ValidEC_19_1_6_S2.main_ok
