import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1

namespace H12ValidE12

open SimpleGraph Finset

section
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

def e12_12_13 (m d1 d2 : ℕ) : ℕ :=
  if m = 12 ∧ d1 = 1 ∧ d2 = 2 then 72
  else if m = 12 ∧ d1 = 1 ∧ d2 = 3 then 78
  else if m = 12 ∧ d1 = 2 ∧ d2 = 2 then 66
  else if m = 12 ∧ d1 = 3 ∧ d2 = 3 then 42
  else if m = 13 ∧ d1 = 1 ∧ d2 = 3 then 76
  else if m = 13 ∧ d1 = 3 ∧ d2 = 3 then 42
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


end

def isForbDelsarteC (m d1 d2 dx dy : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let bad : ℕ → Bool := fun h => decide (m ≤ h ∧ h < m + d1)
  if dx = 0 ∧ dy = 0 then false
  else if dx = 0 then bad (1 + dy) || bad (1 + L1 - dy)
  else if dy = 0 then bad (1 + dx) || bad (1 + L2 - dx)
  else
    bad (1 + dx + dy) || bad (1 + dx + L1 - dy) ||
    bad (1 + L2 - dx + dy) || bad (1 + L2 - dx + L1 - dy)

lemma isForbDelsarteC_eq (m d1 d2 dx dy : ℕ) :
    isForbDelsarteC m d1 d2 dx dy = isForbDelsarte m d1 d2 dx dy := by
  unfold isForbDelsarteC isForbDelsarte
  simp

def maxProd4 (a2 b2 a1 b1 : ℤ) : ℤ :=
  max (max (a2 * a1) (a2 * b1)) (max (b2 * a1) (b2 * b1))

lemma mul_le_maxProd4 {a2 b2 a1 b1 u v : ℤ} (hu1 : a2 ≤ u) (hu2 : u ≤ b2)
    (hv1 : a1 ≤ v) (hv2 : v ≤ b1) : u * v ≤ maxProd4 a2 b2 a1 b1 := by
  unfold maxProd4
  by_cases hv : 0 ≤ v
  · have h1 : u * v ≤ b2 * v := mul_le_mul_of_nonneg_right hu2 hv
    by_cases hb2 : 0 ≤ b2
    · exact h1.trans ((mul_le_mul_of_nonneg_left hv2 hb2).trans (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact h1.trans ((mul_le_mul_of_nonpos_left hv1 (by omega)).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
  · have h1 : u * v ≤ a2 * v := mul_le_mul_of_nonpos_right hu1 (by omega)
    by_cases ha2 : 0 ≤ a2
    · exact h1.trans ((mul_le_mul_of_nonneg_left hv2 ha2).trans (le_trans (le_max_right _ _) (le_max_left _ _)))
    · exact h1.trans ((mul_le_mul_of_nonpos_left hv1 (by omega)).trans (le_trans (le_max_left _ _) (le_max_left _ _)))

def checkBracket1D (L : ℕ) (cs ss los his : Array (Array ℤ)) : Bool :=
  (List.range cs.size).all fun r =>
    let c := cs.getD r #[]
    let s := ss.getD r #[]
    let lo := los.getD r #[]
    let hi := his.getD r #[]
    (List.range L).all fun x =>
      (List.range L).all fun xp =>
        let dx := (x + L - xp) % L
        let v := c.getD x 0 * c.getD xp 0 + s.getD x 0 * s.getD xp 0
        decide (lo.getD dx 0 ≤ v ∧ v ≤ hi.getD dx 0)

def checkDelsarteOffDx (m d1 d2 : ℕ)
    (lo2 hi2 lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (M1 : ℤ) (dx : ℕ) : Bool :=
  (List.range (m + d1)).all fun dy =>
    if (dx = 0 ∧ dy = 0) ∨ isForbDelsarteC m d1 d2 dx dy then true
    else
      let tot := (coeffs.map fun t =>
        (t.2.2 : ℤ) * maxProd4
          ((lo2.getD t.1 #[]).getD dx 0) ((hi2.getD t.1 #[]).getD dx 0)
          ((lo1.getD t.2.1 #[]).getD dy 0) ((hi1.getD t.2.1 #[]).getD dy 0)).sum
      decide (tot ≤ -M1)

def checkDelsarteCert (m d1 d2 : ℕ)
    (c2s s2s lo2 hi2 c1s s1s lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (D_hi M1 : ℤ) (target : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  decide (0 < M1) &&
  decide (2 * (1 + (D_hi / M1).toNat) ≤ target) &&
  checkBracket1D L2 c2s s2s lo2 hi2 &&
  checkBracket1D L1 c1s s1s lo1 hi1 &&
  decide ((coeffs.map fun t => (t.2.2 : ℤ) * (hi2.getD t.1 #[]).getD 0 0 * (hi1.getD t.2.1 #[]).getD 0 0).sum ≤ D_hi) &&
  (List.range L2).all (checkDelsarteOffDx m d1 d2 lo2 hi2 lo1 hi1 coeffs M1)

lemma checkDelsarteCert_of_parts (m d1 d2 : ℕ)
    (c2s s2s lo2 hi2 c1s s1s lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (D_hi M1 : ℤ) (target : ℕ)
    (h1 : (decide (0 < M1) && decide (2 * (1 + (D_hi / M1).toNat) ≤ target) &&
      decide ((coeffs.map fun t => (t.2.2 : ℤ) * (hi2.getD t.1 #[]).getD 0 0 * (hi1.getD t.2.1 #[]).getD 0 0).sum ≤ D_hi)) = true)
    (hbr2 : checkBracket1D (m + d2) c2s s2s lo2 hi2 = true)
    (hbr1 : checkBracket1D (m + d1) c1s s1s lo1 hi1 = true)
    (hoff : ∀ dx < m + d2, checkDelsarteOffDx m d1 d2 lo2 hi2 lo1 hi1 coeffs M1 dx = true) :
    checkDelsarteCert m d1 d2 c2s s2s lo2 hi2 c1s s1s lo1 hi1 coeffs D_hi M1 target = true := by
  unfold checkDelsarteCert
  simp only [Bool.and_eq_true] at h1 ⊢
  refine ⟨⟨⟨⟨⟨h1.1.1, h1.1.2⟩, hbr2⟩, hbr1⟩, h1.2⟩, ?_⟩
  rw [List.all_eq_true]; intro dx hdx; exact hoff dx (List.mem_range.mp hdx)

section
open scoped Classical
lemma delsarte_of_cert (m d1 d2 : ℕ) (hm : 5 ≤ m) (hd1 : 1 ≤ d1) (hd12 : d1 ≤ d2)
    (c2s s2s lo2 hi2 c1s s1s lo1 hi1 : Array (Array ℤ))
    (coeffs : List (ℕ × ℕ × ℕ)) (D_hi M1 : ℤ) (target : ℕ)
    (hidx : coeffs.all (fun t => decide (t.1 < c2s.size ∧ t.2.1 < c1s.size)) = true)
    (hchk : checkDelsarteCert m d1 d2 c2s s2s lo2 hi2 c1s s1s lo1 hi1 coeffs D_hi M1 target = true)
    (hCC : CrossAndChordEngines)
    (G : SimpleGraph (Fin ((m + d1) + (m + d2)) ⊕ Fin ((m + d1) + (m + d2))))
    (hG : ∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
    (h1a : ∀ i : Fin (m + d1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin (m + d1), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + d1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d1); omega⟩))
    (h2a : ∀ i : Fin (m + d2), G.Adj (Sum.inl ⟨(m + d1) + i.val, by omega⟩) (Sum.inr ⟨(m + d1) + i.val, by omega⟩))
    (h2b : ∀ i : Fin (m + d2), G.Adj (Sum.inr ⟨(m + d1) + i.val, by omega⟩)
      (Sum.inl ⟨(m + d1) + (i.val + 1) % (m + d2), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d2); omega⟩))
    (hmid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cycleGraph (2 * k) ⊑ G)) :
    (Finset.univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ target := by
  let L1 := m + d1; let L2 := m + d2
  unfold checkDelsarteCert at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hM1, htarget⟩, hbr2⟩, hbr1⟩, hdiag⟩, hoff⟩ := hchk
  have hb2 : ∀ r < c2s.size, ∀ x xp : Fin L2,
      let dx := (x.val + L2 - xp.val) % L2
      let v := (c2s.getD r #[]).getD x.val 0 * (c2s.getD r #[]).getD xp.val 0 +
               (s2s.getD r #[]).getD x.val 0 * (s2s.getD r #[]).getD xp.val 0
      (lo2.getD r #[]).getD dx 0 ≤ v ∧ v ≤ (hi2.getD r #[]).getD dx 0 := by
    intro r hr x xp
    unfold checkBracket1D at hbr2
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hbr2 r (List.mem_range.mpr hr))
      x.val (List.mem_range.mpr x.isLt)) xp.val (List.mem_range.mpr xp.isLt)
    simpa using this
  have hb1 : ∀ r < c1s.size, ∀ y yp : Fin L1,
      let dy := (y.val + L1 - yp.val) % L1
      let v := (c1s.getD r #[]).getD y.val 0 * (c1s.getD r #[]).getD yp.val 0 +
               (s1s.getD r #[]).getD y.val 0 * (s1s.getD r #[]).getD yp.val 0
      (lo1.getD r #[]).getD dy 0 ≤ v ∧ v ≤ (hi1.getD r #[]).getD dy 0 := by
    intro r hr y yp
    unfold checkBracket1D at hbr1
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hbr1 r (List.mem_range.mpr hr))
      y.val (List.mem_range.mpr y.isLt)) yp.val (List.mem_range.mpr yp.isLt)
    simpa using this
  let terms : List ((Fin L2 → ℤ) × (Fin L2 → ℤ) × (Fin L1 → ℤ) × (Fin L1 → ℤ) × ℕ) :=
    coeffs.map fun t =>
      (fun x => (c2s.getD t.1 #[]).getD x.val 0,
       fun x => (s2s.getD t.1 #[]).getD x.val 0,
       fun y => (c1s.getD t.2.1 #[]).getD y.val 0,
       fun y => (s1s.getD t.2.1 #[]).getD y.val 0,
       t.2.2)
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℤ),
      (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g h; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons]; exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
  have hD_ok : ∀ (x : Fin L2) (y : Fin L1),
      (terms.map fun t => (t.2.2.2.2 : ℤ) *
        (t.1 x * t.1 x + t.2.1 x * t.2.1 x) *
        (t.2.2.1 y * t.2.2.1 y + t.2.2.2.1 y * t.2.2.2.1 y)).sum ≤ D_hi := by
    intro x y
    refine le_trans ?_ hdiag
    simp only [terms, List.map_map]
    apply hsum_le; intro t ht
    have hti := List.all_eq_true.mp hidx t ht; simp only [decide_eq_true_eq] at hti
    have h2 := (hb2 t.1 hti.1 x x).2
    have h1 := (hb1 t.2.1 hti.2 y y).2
    have hz2 : (x.val + L2 - x.val) % L2 = 0 := by rw [show x.val + L2 - x.val = L2 by omega, Nat.mod_self]
    have hz1 : (y.val + L1 - y.val) % L1 = 0 := by rw [show y.val + L1 - y.val = L1 by omega, Nat.mod_self]
    simp only [hz2] at h2; simp only [hz1] at h1
    have hnn2 : 0 ≤ (c2s.getD t.1 #[]).getD x.val 0 * (c2s.getD t.1 #[]).getD x.val 0 +
        (s2s.getD t.1 #[]).getD x.val 0 * (s2s.getD t.1 #[]).getD x.val 0 :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hnn1 : 0 ≤ (c1s.getD t.2.1 #[]).getD y.val 0 * (c1s.getD t.2.1 #[]).getD y.val 0 +
        (s1s.getD t.2.1 #[]).getD y.val 0 * (s1s.getD t.2.1 #[]).getD y.val 0 :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hprod : ((c2s.getD t.1 #[]).getD x.val 0 * (c2s.getD t.1 #[]).getD x.val 0 +
          (s2s.getD t.1 #[]).getD x.val 0 * (s2s.getD t.1 #[]).getD x.val 0) *
        ((c1s.getD t.2.1 #[]).getD y.val 0 * (c1s.getD t.2.1 #[]).getD y.val 0 +
          (s1s.getD t.2.1 #[]).getD y.val 0 * (s1s.getD t.2.1 #[]).getD y.val 0) ≤
        (hi2.getD t.1 #[]).getD 0 0 * (hi1.getD t.2.1 #[]).getD 0 0 :=
      mul_le_mul h2 h1 hnn1 (le_trans hnn2 h2)
    have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg t.2.2)
    simpa [Function.comp, mul_assoc] using hmul
  have hO_ok : ∀ (x x' : Fin L2) (y y' : Fin L1),
      (x ≠ x' ∨ y ≠ y') →
      isForbDelsarte m d1 d2 ((x.val + L2 - x'.val) % L2) ((y.val + L1 - y'.val) % L1) = false →
      (terms.map fun t => (t.2.2.2.2 : ℤ) *
        (t.1 x * t.1 x' + t.2.1 x * t.2.1 x') *
        (t.2.2.1 y * t.2.2.1 y' + t.2.2.2.1 y * t.2.2.2.1 y')).sum ≤ -M1 := by
    intro x x' y y' hne hnf
    let dx := (x.val + L2 - x'.val) % L2
    let dy := (y.val + L1 - y'.val) % L1
    have hne_d : ¬ (dx = 0 ∧ dy = 0) := by
      rintro ⟨hdx, hdy⟩
      have hx : x = x' := Fin.ext (by
        have := x.isLt; have := x'.isLt
        by_cases hle : x'.val ≤ x.val
        · have h1 : (x.val + L2 - x'.val) % L2 = x.val - x'.val := by
            rw [show x.val + L2 - x'.val = (x.val - x'.val) + L2 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have h1 : (x.val + L2 - x'.val) % L2 = x.val + L2 - x'.val := Nat.mod_eq_of_lt (by omega)
          omega)
      have hy : y = y' := Fin.ext (by
        have := y.isLt; have := y'.isLt
        by_cases hle : y'.val ≤ y.val
        · have h1 : (y.val + L1 - y'.val) % L1 = y.val - y'.val := by
            rw [show y.val + L1 - y'.val = (y.val - y'.val) + L1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have h1 : (y.val + L1 - y'.val) % L1 = y.val + L1 - y'.val := Nat.mod_eq_of_lt (by omega)
          omega)
      rcases hne with h | h <;> contradiction
    have hoff_dx : checkDelsarteOffDx m d1 d2 lo2 hi2 lo1 hi1 coeffs M1 dx = true :=
      List.all_eq_true.mp hoff dx (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    unfold checkDelsarteOffDx at hoff_dx
    have hoff_d := List.all_eq_true.mp hoff_dx dy (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    have hcond_f : ¬ ((dx = 0 ∧ dy = 0) ∨ isForbDelsarteC m d1 d2 dx dy = true) := by
      rw [isForbDelsarteC_eq]
      rintro (h | h)
      · exact hne_d h
      · simp [dx, dy, hnf] at h
    simp only [hcond_f, ↓reduceIte, decide_eq_true_eq] at hoff_d
    refine le_trans ?_ hoff_d
    simp only [terms, List.map_map]
    apply hsum_le; intro t ht
    have hti := List.all_eq_true.mp hidx t ht; simp only [decide_eq_true_eq] at hti
    have h2 := hb2 t.1 hti.1 x x'
    have h1 := hb1 t.2.1 hti.2 y y'
    have hmp := mul_le_maxProd4 h2.1 h2.2 h1.1 h1.2
    have hmul := mul_le_mul_of_nonneg_left hmp (Nat.cast_nonneg t.2.2)
    simpa [Function.comp, mul_assoc, dx, dy] using hmul
  exact (hCC.2.2.2.2.2.2.2 m d1 d2 hm hd1 hd12 G hG h1a h1b h2a h2b hmid terms D_hi M1 hM1 hD_ok hO_ok).trans htarget


end

def del_12_1_2_c2 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,9010,6235,2225,-2225,-6235,-9010,-10000,-9010,-6235,-2225,2225,6235,9010],#[10000,6235,-2225,-9010,-9010,-2225,6235,10000,6235,-2225,-9010,-9010,-2225,6235],#[10000,2225,-9010,-6235,6235,9010,-2225,-10000,-2225,9010,6235,-6235,-9010,2225],#[10000,-2225,-9010,6235,6235,-9010,-2225,10000,-2225,-9010,6235,6235,-9010,-2225],#[10000,-6235,-2225,9010,-9010,2225,6235,-10000,6235,2225,-9010,9010,-2225,-6235],#[10000,-9010,6235,-2225,-2225,6235,-9010,10000,-9010,6235,-2225,-2225,6235,-9010],#[10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000]]
def del_12_1_2_s2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4339,7818,9749,9749,7818,4339,0,-4339,-7818,-9749,-9749,-7818,-4339],#[0,7818,9749,4339,-4339,-9749,-7818,0,7818,9749,4339,-4339,-9749,-7818],#[0,9749,4339,-7818,-7818,4339,9749,0,-9749,-4339,7818,7818,-4339,-9749],#[0,9749,-4339,-7818,7818,4339,-9749,0,9749,-4339,-7818,7818,4339,-9749],#[0,7818,-9749,4339,4339,-9749,7818,0,-7818,9749,-4339,-4339,9749,-7818],#[0,4339,-7818,9749,-9749,7818,-4339,0,4339,-7818,9749,-9749,7818,-4339],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def del_12_1_2_lo2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99993626,90090557,62344807,22245899,-22255048,-62353179,-90100000,-100007021,-90100000,-62353179,-22255048,22245899,62344807,90090557],#[99993626,62344807,-22255048,-90100000,-90100000,-22255048,62344807,99993626,62344807,-22255048,-90100000,-90100000,-22255048,62344807],#[99993626,22245899,-90100000,-62353179,62344807,90090557,-22255048,-100007021,-22255048,90090557,62344807,-62353179,-90100000,22245899],#[99993626,-22255048,-90100000,62344807,62344807,-90100000,-22255048,99993626,-22255048,-90100000,62344807,62344807,-90100000,-22255048],#[99993626,-62353179,-22255048,90090557,-90100000,22245899,62344807,-100007021,62344807,22245899,-90100000,90090557,-22255048,-62353179],#[99993626,-90100000,62344807,-22255048,-22255048,62344807,-90100000,99993626,-90100000,62344807,-22255048,-22255048,62344807,-90100000],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_12_1_2_hi2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100007021,90100000,62353179,22255048,-22245899,-62344807,-90090557,-99993626,-90090557,-62344807,-22245899,22255048,62353179,90100000],#[100007021,62353179,-22245899,-90090557,-90090557,-22245899,62353179,100007021,62353179,-22245899,-90090557,-90090557,-22245899,62353179],#[100007021,22255048,-90090557,-62344807,62353179,90100000,-22245899,-99993626,-22245899,90100000,62353179,-62344807,-90090557,22255048],#[100007021,-22245899,-90090557,62353179,62353179,-90090557,-22245899,100007021,-22245899,-90090557,62353179,62353179,-90090557,-22245899],#[100007021,-62344807,-22245899,90100000,-90090557,22255048,62353179,-99993626,62353179,22255048,-90090557,90100000,-22245899,-62344807],#[100007021,-90090557,62353179,-22245899,-22245899,62353179,-90090557,100007021,-90090557,62353179,-22245899,-22245899,62353179,-90090557],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_12_1_2_c1 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,8855,5681,1205,-3546,-7485,-9709,-9709,-7485,-3546,1205,5681,8855],#[10000,5681,-3546,-9709,-7485,1205,8855,8855,1205,-7485,-9709,-3546,5681],#[10000,1205,-9709,-3546,8855,5681,-7485,-7485,5681,8855,-3546,-9709,1205],#[10000,-3546,-7485,8855,1205,-9709,5681,5681,-9709,1205,8855,-7485,-3546],#[10000,-7485,1205,5681,-9709,8855,-3546,-3546,8855,-9709,5681,1205,-7485],#[10000,-9709,8855,-7485,5681,-3546,1205,1205,-3546,5681,-7485,8855,-9709]]
def del_12_1_2_s1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4647,8230,9927,9350,6631,2393,-2393,-6631,-9350,-9927,-8230,-4647],#[0,8230,9350,2393,-6631,-9927,-4647,4647,9927,6631,-2393,-9350,-8230],#[0,9927,2393,-9350,-4647,8230,6631,-6631,-8230,4647,9350,-2393,-9927],#[0,9350,-6631,-4647,9927,-2393,-8230,8230,2393,-9927,4647,6631,-9350],#[0,6631,-9927,8230,-2393,-4647,9350,-9350,4647,2393,-8230,9927,-6631],#[0,2393,-4647,6631,-8230,9350,-9927,9927,-9350,8230,-6631,4647,-2393]]
def del_12_1_2_lo1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99991130,88538232,56801044,12049620,-35465418,-74853605,-97095415,-97095415,-74853605,-35465418,12049620,56801044,88538232],#[99991130,56801044,-35465418,-97095415,-74853605,12049620,88538232,88538232,12049620,-74853605,-97095415,-35465418,56801044],#[99991130,12049620,-97095415,-35465418,88538232,56801044,-74853605,-74853605,56801044,88538232,-35465418,-97095415,12049620],#[99991130,-35465418,-74853605,88538232,12049620,-97095415,56801044,56801044,-97095415,12049620,88538232,-74853605,-35465418],#[99991130,-74853605,12049620,56801044,-97095415,88538232,-35465418,-35465418,88538232,-97095415,56801044,12049620,-74853605],#[99991130,-97095415,88538232,-74853605,56801044,-35465418,12049620,12049620,-35465418,56801044,-74853605,88538232,-97095415]]
def del_12_1_2_hi1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100006661,88550065,56816416,12060445,-35454656,-74845362,-97090000,-97090000,-74845362,-35454656,12060445,56816416,88550065],#[100006661,56816416,-35454656,-97090000,-74845362,12060445,88550065,88550065,12060445,-74845362,-97090000,-35454656,56816416],#[100006661,12060445,-97090000,-35454656,88550065,56816416,-74845362,-74845362,56816416,88550065,-35454656,-97090000,12060445],#[100006661,-35454656,-74845362,88550065,12060445,-97090000,56816416,56816416,-97090000,12060445,88550065,-74845362,-35454656],#[100006661,-74845362,12060445,56816416,-97090000,88550065,-35454656,-35454656,88550065,-97090000,56816416,12060445,-74845362],#[100006661,-97090000,88550065,-74845362,56816416,-35454656,12060445,12060445,-35454656,56816416,-74845362,88550065,-97090000]]
def del_12_1_2_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,7701),(0,2,3571),(0,3,997),(0,5,1398),(1,0,1919),(1,1,9855),(1,2,5632),(1,3,12665),(1,4,7298),(1,6,22453),(2,0,411),(2,1,119),(2,4,6182),(2,5,22593),(2,6,14976),(3,0,10479),(3,1,18058),(3,2,16917),(3,5,3496),(3,6,9515),(4,0,746),(4,1,20196),(4,2,17549),(4,3,2061),(4,5,6177),(5,0,4870),(5,2,971),(5,3,5882),(5,4,6904),(5,5,19085),(5,6,23199),(6,1,8986),(6,2,11275),(6,4,1627),(6,6,23483),(7,0,8484),(7,1,7449),(7,2,2850),(7,3,10147)]
set_option maxRecDepth 2000 in
lemma del_12_1_2_idx : del_12_1_2_coeffs.all (fun t => decide (t.1 < del_12_1_2_c2.size ∧ t.2.1 < del_12_1_2_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_h1 : (decide (0 < (99641872787546309779 : ℤ)) && decide (2 * (1 + ((3582202238861565756674 : ℤ) / (99641872787546309779 : ℤ)).toNat) ≤ 72) && decide ((del_12_1_2_coeffs.map fun t => (t.2.2 : ℤ) * (del_12_1_2_hi2.getD t.1 #[]).getD 0 0 * (del_12_1_2_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (3582202238861565756674 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_br2 : checkBracket1D 14 del_12_1_2_c2 del_12_1_2_s2 del_12_1_2_lo2 del_12_1_2_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_br1 : checkBracket1D 13 del_12_1_2_c1 del_12_1_2_s1 del_12_1_2_lo1 del_12_1_2_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_0 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_1 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_2 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_3 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_4 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_5 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_6 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_7 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_8 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_9 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_10 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_11 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_12 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_2_dx_13 : checkDelsarteOffDx 12 1 2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 99641872787546309779 13 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_12_1_2_ok : checkDelsarteCert 12 1 2 del_12_1_2_c2 del_12_1_2_s2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_c1 del_12_1_2_s1 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 3582202238861565756674 99641872787546309779 72 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_12_1_2_h1 del_12_1_2_br2 del_12_1_2_br1
  intro dx hdx; interval_cases dx
  · exact del_12_1_2_dx_0
  · exact del_12_1_2_dx_1
  · exact del_12_1_2_dx_2
  · exact del_12_1_2_dx_3
  · exact del_12_1_2_dx_4
  · exact del_12_1_2_dx_5
  · exact del_12_1_2_dx_6
  · exact del_12_1_2_dx_7
  · exact del_12_1_2_dx_8
  · exact del_12_1_2_dx_9
  · exact del_12_1_2_dx_10
  · exact del_12_1_2_dx_11
  · exact del_12_1_2_dx_12
  · exact del_12_1_2_dx_13
def del_12_1_3_c2 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,9135,6691,3090,-1045,-5000,-8090,-9781,-9781,-8090,-5000,-1045,3090,6691,9135],#[10000,6691,-1045,-8090,-9781,-5000,3090,9135,9135,3090,-5000,-9781,-8090,-1045,6691],#[10000,3090,-8090,-8090,3090,10000,3090,-8090,-8090,3090,10000,3090,-8090,-8090,3090],#[10000,-1045,-9781,3090,9135,-5000,-8090,6691,6691,-8090,-5000,9135,3090,-9781,-1045],#[10000,-5000,-5000,10000,-5000,-5000,10000,-5000,-5000,10000,-5000,-5000,10000,-5000,-5000],#[10000,-8090,3090,3090,-8090,10000,-8090,3090,3090,-8090,10000,-8090,3090,3090,-8090],#[10000,-9781,9135,-8090,6691,-5000,3090,-1045,-1045,3090,-5000,6691,-8090,9135,-9781]]
def del_12_1_3_s2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4067,7431,9511,9945,8660,5878,2079,-2079,-5878,-8660,-9945,-9511,-7431,-4067],#[0,7431,9945,5878,-2079,-8660,-9511,-4067,4067,9511,8660,2079,-5878,-9945,-7431],#[0,9511,5878,-5878,-9511,0,9511,5878,-5878,-9511,0,9511,5878,-5878,-9511],#[0,9945,-2079,-9511,4067,8660,-5878,-7431,7431,5878,-8660,-4067,9511,2079,-9945],#[0,8660,-8660,0,8660,-8660,0,8660,-8660,0,8660,-8660,0,8660,-8660],#[0,5878,-9511,9511,-5878,0,5878,-9511,9511,-5878,0,5878,-9511,9511,-5878],#[0,2079,-4067,5878,-7431,8660,-9511,9945,-9945,9511,-8660,7431,-5878,4067,-2079]]
def del_12_1_3_lo2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99988714,91344162,66907736,30896800,-10454780,-50002660,-80911021,-97815945,-97815945,-80911021,-50002660,-10454780,30896800,66907736,91344162],#[99988714,66907736,-10454780,-80911021,-97815945,-50002660,30896800,91344162,91344162,30896800,-50002660,-97815945,-80911021,-10454780,66907736],#[99998984,30897216,-80911021,-80911021,30897216,99998984,30897216,-80911021,-80911021,30897216,99998984,30897216,-80911021,-80911021,30897216],#[99988714,-10454780,-97815945,30896800,91344162,-50002660,-80911021,66907736,66907736,-80911021,-50002660,91344162,30896800,-97815945,-10454780],#[99995600,-50000000,-50000000,99995600,-50000000,-50000000,99995600,-50000000,-50000000,99995600,-50000000,-50000000,99995600,-50000000,-50000000],#[99998984,-80911021,30897216,30897216,-80911021,99998984,-80911021,30897216,30897216,-80911021,99998984,-80911021,30897216,30897216,-80911021],#[99988714,-97815945,91344162,-80911021,66907736,-50002660,30896800,-10454780,-10454780,30896800,-50002660,66907736,-80911021,91344162,-97815945]]
def del_12_1_3_hi2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100007221,91357845,66915260,30907558,-10449921,-49992390,-80893390,-97804728,-97804728,-80893390,-49992390,-10449921,30907558,66915260,91357845],#[100007221,66915260,-10449921,-80893390,-97804728,-49992390,30907558,91357845,91357845,30907558,-49992390,-97804728,-80893390,-10449921,66915260],#[100007221,30907558,-80900000,-80900000,30907558,100007221,30907558,-80900000,-80900000,30907558,100007221,30907558,-80900000,-80900000,30907558],#[100007221,-10449921,-97804728,30907558,91357845,-49992390,-80893390,66915260,66915260,-80893390,-49992390,91357845,30907558,-97804728,-10449921],#[100000000,-49995600,-49995600,100000000,-49995600,-49995600,100000000,-49995600,-49995600,100000000,-49995600,-49995600,100000000,-49995600,-49995600],#[100007221,-80900000,30907558,30907558,-80900000,100007221,-80900000,30907558,30907558,-80900000,100007221,-80900000,30907558,30907558,-80900000],#[100007221,-97804728,91357845,-80893390,66915260,-49992390,30907558,-10449921,-10449921,30907558,-49992390,66915260,-80893390,91357845,-97804728]]
def del_12_1_3_c1 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,8855,5681,1205,-3546,-7485,-9709,-9709,-7485,-3546,1205,5681,8855],#[10000,5681,-3546,-9709,-7485,1205,8855,8855,1205,-7485,-9709,-3546,5681],#[10000,1205,-9709,-3546,8855,5681,-7485,-7485,5681,8855,-3546,-9709,1205],#[10000,-3546,-7485,8855,1205,-9709,5681,5681,-9709,1205,8855,-7485,-3546],#[10000,-7485,1205,5681,-9709,8855,-3546,-3546,8855,-9709,5681,1205,-7485],#[10000,-9709,8855,-7485,5681,-3546,1205,1205,-3546,5681,-7485,8855,-9709]]
def del_12_1_3_s1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4647,8230,9927,9350,6631,2393,-2393,-6631,-9350,-9927,-8230,-4647],#[0,8230,9350,2393,-6631,-9927,-4647,4647,9927,6631,-2393,-9350,-8230],#[0,9927,2393,-9350,-4647,8230,6631,-6631,-8230,4647,9350,-2393,-9927],#[0,9350,-6631,-4647,9927,-2393,-8230,8230,2393,-9927,4647,6631,-9350],#[0,6631,-9927,8230,-2393,-4647,9350,-9350,4647,2393,-8230,9927,-6631],#[0,2393,-4647,6631,-8230,9350,-9927,9927,-9350,8230,-6631,4647,-2393]]
def del_12_1_3_lo1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99991130,88538232,56801044,12049620,-35465418,-74853605,-97095415,-97095415,-74853605,-35465418,12049620,56801044,88538232],#[99991130,56801044,-35465418,-97095415,-74853605,12049620,88538232,88538232,12049620,-74853605,-97095415,-35465418,56801044],#[99991130,12049620,-97095415,-35465418,88538232,56801044,-74853605,-74853605,56801044,88538232,-35465418,-97095415,12049620],#[99991130,-35465418,-74853605,88538232,12049620,-97095415,56801044,56801044,-97095415,12049620,88538232,-74853605,-35465418],#[99991130,-74853605,12049620,56801044,-97095415,88538232,-35465418,-35465418,88538232,-97095415,56801044,12049620,-74853605],#[99991130,-97095415,88538232,-74853605,56801044,-35465418,12049620,12049620,-35465418,56801044,-74853605,88538232,-97095415]]
def del_12_1_3_hi1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100006661,88550065,56816416,12060445,-35454656,-74845362,-97090000,-97090000,-74845362,-35454656,12060445,56816416,88550065],#[100006661,56816416,-35454656,-97090000,-74845362,12060445,88550065,88550065,12060445,-74845362,-97090000,-35454656,56816416],#[100006661,12060445,-97090000,-35454656,88550065,56816416,-74845362,-74845362,56816416,88550065,-35454656,-97090000,12060445],#[100006661,-35454656,-74845362,88550065,12060445,-97090000,56816416,56816416,-97090000,12060445,88550065,-74845362,-35454656],#[100006661,-74845362,12060445,56816416,-97090000,88550065,-35454656,-35454656,88550065,-97090000,56816416,12060445,-74845362],#[100006661,-97090000,88550065,-74845362,56816416,-35454656,12060445,12060445,-35454656,56816416,-74845362,88550065,-97090000]]
def del_12_1_3_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,6075),(0,3,7633),(0,4,1782),(1,0,3281),(1,1,706),(1,2,5306),(1,3,13572),(1,4,5835),(1,5,6414),(1,6,18051),(2,0,3407),(2,1,8634),(2,3,1599),(2,4,17186),(2,5,11770),(2,6,12298),(3,0,2380),(3,1,23155),(3,2,21082),(3,4,2929),(3,5,2802),(4,1,5817),(4,2,7912),(4,4,9647),(4,5,22040),(4,6,5734),(5,0,1952),(5,1,2958),(5,2,11521),(5,3,4584),(5,5,19406),(5,6,13526),(6,0,11553),(6,1,15138),(6,2,11383),(6,3,12429),(6,4,4057),(7,0,3482),(7,1,4874),(7,3,10605),(7,4,11433),(7,6,21240)]
set_option maxRecDepth 2000 in
lemma del_12_1_3_idx : del_12_1_3_coeffs.all (fun t => decide (t.1 < del_12_1_3_c2.size ∧ t.2.1 < del_12_1_3_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_h1 : (decide (0 < (99524317838516775125 : ℤ)) && decide (2 * (1 + ((3872350012812598937488 : ℤ) / (99524317838516775125 : ℤ)).toNat) ≤ 78) && decide ((del_12_1_3_coeffs.map fun t => (t.2.2 : ℤ) * (del_12_1_3_hi2.getD t.1 #[]).getD 0 0 * (del_12_1_3_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (3872350012812598937488 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_br2 : checkBracket1D 15 del_12_1_3_c2 del_12_1_3_s2 del_12_1_3_lo2 del_12_1_3_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_br1 : checkBracket1D 13 del_12_1_3_c1 del_12_1_3_s1 del_12_1_3_lo1 del_12_1_3_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_0 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_1 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_2 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_3 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_4 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_5 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_6 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_7 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_8 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_9 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_10 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_11 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_12 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_13 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_1_3_dx_14 : checkDelsarteOffDx 12 1 3 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 99524317838516775125 14 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_12_1_3_ok : checkDelsarteCert 12 1 3 del_12_1_3_c2 del_12_1_3_s2 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_c1 del_12_1_3_s1 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 3872350012812598937488 99524317838516775125 78 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_12_1_3_h1 del_12_1_3_br2 del_12_1_3_br1
  intro dx hdx; interval_cases dx
  · exact del_12_1_3_dx_0
  · exact del_12_1_3_dx_1
  · exact del_12_1_3_dx_2
  · exact del_12_1_3_dx_3
  · exact del_12_1_3_dx_4
  · exact del_12_1_3_dx_5
  · exact del_12_1_3_dx_6
  · exact del_12_1_3_dx_7
  · exact del_12_1_3_dx_8
  · exact del_12_1_3_dx_9
  · exact del_12_1_3_dx_10
  · exact del_12_1_3_dx_11
  · exact del_12_1_3_dx_12
  · exact del_12_1_3_dx_13
  · exact del_12_1_3_dx_14
def del_12_2_2_c2 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,9010,6235,2225,-2225,-6235,-9010,-10000,-9010,-6235,-2225,2225,6235,9010],#[10000,6235,-2225,-9010,-9010,-2225,6235,10000,6235,-2225,-9010,-9010,-2225,6235],#[10000,2225,-9010,-6235,6235,9010,-2225,-10000,-2225,9010,6235,-6235,-9010,2225],#[10000,-2225,-9010,6235,6235,-9010,-2225,10000,-2225,-9010,6235,6235,-9010,-2225],#[10000,-6235,-2225,9010,-9010,2225,6235,-10000,6235,2225,-9010,9010,-2225,-6235],#[10000,-9010,6235,-2225,-2225,6235,-9010,10000,-9010,6235,-2225,-2225,6235,-9010],#[10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000]]
def del_12_2_2_s2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4339,7818,9749,9749,7818,4339,0,-4339,-7818,-9749,-9749,-7818,-4339],#[0,7818,9749,4339,-4339,-9749,-7818,0,7818,9749,4339,-4339,-9749,-7818],#[0,9749,4339,-7818,-7818,4339,9749,0,-9749,-4339,7818,7818,-4339,-9749],#[0,9749,-4339,-7818,7818,4339,-9749,0,9749,-4339,-7818,7818,4339,-9749],#[0,7818,-9749,4339,4339,-9749,7818,0,-7818,9749,-4339,-4339,9749,-7818],#[0,4339,-7818,9749,-9749,7818,-4339,0,4339,-7818,9749,-9749,7818,-4339],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def del_12_2_2_lo2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99993626,90090557,62344807,22245899,-22255048,-62353179,-90100000,-100007021,-90100000,-62353179,-22255048,22245899,62344807,90090557],#[99993626,62344807,-22255048,-90100000,-90100000,-22255048,62344807,99993626,62344807,-22255048,-90100000,-90100000,-22255048,62344807],#[99993626,22245899,-90100000,-62353179,62344807,90090557,-22255048,-100007021,-22255048,90090557,62344807,-62353179,-90100000,22245899],#[99993626,-22255048,-90100000,62344807,62344807,-90100000,-22255048,99993626,-22255048,-90100000,62344807,62344807,-90100000,-22255048],#[99993626,-62353179,-22255048,90090557,-90100000,22245899,62344807,-100007021,62344807,22245899,-90100000,90090557,-22255048,-62353179],#[99993626,-90100000,62344807,-22255048,-22255048,62344807,-90100000,99993626,-90100000,62344807,-22255048,-22255048,62344807,-90100000],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_12_2_2_hi2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100007021,90100000,62353179,22255048,-22245899,-62344807,-90090557,-99993626,-90090557,-62344807,-22245899,22255048,62353179,90100000],#[100007021,62353179,-22245899,-90090557,-90090557,-22245899,62353179,100007021,62353179,-22245899,-90090557,-90090557,-22245899,62353179],#[100007021,22255048,-90090557,-62344807,62353179,90100000,-22245899,-99993626,-22245899,90100000,62353179,-62344807,-90090557,22255048],#[100007021,-22245899,-90090557,62353179,62353179,-90090557,-22245899,100007021,-22245899,-90090557,62353179,62353179,-90090557,-22245899],#[100007021,-62344807,-22245899,90100000,-90090557,22255048,62353179,-99993626,62353179,22255048,-90090557,90100000,-22245899,-62344807],#[100007021,-90090557,62353179,-22245899,-22245899,62353179,-90090557,100007021,-90090557,62353179,-22245899,-22245899,62353179,-90090557],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_12_2_2_c1 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,9010,6235,2225,-2225,-6235,-9010,-10000,-9010,-6235,-2225,2225,6235,9010],#[10000,6235,-2225,-9010,-9010,-2225,6235,10000,6235,-2225,-9010,-9010,-2225,6235],#[10000,2225,-9010,-6235,6235,9010,-2225,-10000,-2225,9010,6235,-6235,-9010,2225],#[10000,-2225,-9010,6235,6235,-9010,-2225,10000,-2225,-9010,6235,6235,-9010,-2225],#[10000,-6235,-2225,9010,-9010,2225,6235,-10000,6235,2225,-9010,9010,-2225,-6235],#[10000,-9010,6235,-2225,-2225,6235,-9010,10000,-9010,6235,-2225,-2225,6235,-9010],#[10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000]]
def del_12_2_2_s1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4339,7818,9749,9749,7818,4339,0,-4339,-7818,-9749,-9749,-7818,-4339],#[0,7818,9749,4339,-4339,-9749,-7818,0,7818,9749,4339,-4339,-9749,-7818],#[0,9749,4339,-7818,-7818,4339,9749,0,-9749,-4339,7818,7818,-4339,-9749],#[0,9749,-4339,-7818,7818,4339,-9749,0,9749,-4339,-7818,7818,4339,-9749],#[0,7818,-9749,4339,4339,-9749,7818,0,-7818,9749,-4339,-4339,9749,-7818],#[0,4339,-7818,9749,-9749,7818,-4339,0,4339,-7818,9749,-9749,7818,-4339],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def del_12_2_2_lo1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99993626,90090557,62344807,22245899,-22255048,-62353179,-90100000,-100007021,-90100000,-62353179,-22255048,22245899,62344807,90090557],#[99993626,62344807,-22255048,-90100000,-90100000,-22255048,62344807,99993626,62344807,-22255048,-90100000,-90100000,-22255048,62344807],#[99993626,22245899,-90100000,-62353179,62344807,90090557,-22255048,-100007021,-22255048,90090557,62344807,-62353179,-90100000,22245899],#[99993626,-22255048,-90100000,62344807,62344807,-90100000,-22255048,99993626,-22255048,-90100000,62344807,62344807,-90100000,-22255048],#[99993626,-62353179,-22255048,90090557,-90100000,22245899,62344807,-100007021,62344807,22245899,-90100000,90090557,-22255048,-62353179],#[99993626,-90100000,62344807,-22255048,-22255048,62344807,-90100000,99993626,-90100000,62344807,-22255048,-22255048,62344807,-90100000],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_12_2_2_hi1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100007021,90100000,62353179,22255048,-22245899,-62344807,-90090557,-99993626,-90090557,-62344807,-22245899,22255048,62353179,90100000],#[100007021,62353179,-22245899,-90090557,-90090557,-22245899,62353179,100007021,62353179,-22245899,-90090557,-90090557,-22245899,62353179],#[100007021,22255048,-90090557,-62344807,62353179,90100000,-22245899,-99993626,-22245899,90100000,62353179,-62344807,-90090557,22255048],#[100007021,-22245899,-90090557,62353179,62353179,-90090557,-22245899,100007021,-22245899,-90090557,62353179,62353179,-90090557,-22245899],#[100007021,-62344807,-22245899,90100000,-90090557,22255048,62353179,-99993626,62353179,22255048,-90090557,90100000,-22245899,-62344807],#[100007021,-90090557,62353179,-22245899,-22245899,62353179,-90090557,100007021,-90090557,62353179,-22245899,-22245899,62353179,-90090557],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_12_2_2_coeffs : List (ℕ × ℕ × ℕ) := [(0,5,9760),(1,1,7052),(1,2,1071),(1,3,6979),(1,4,11952),(1,6,10549),(1,7,8985),(2,0,4362),(2,1,4592),(2,4,4588),(2,5,21036),(2,6,18434),(2,7,3312),(3,0,3960),(3,1,19582),(3,4,8622),(3,5,3215),(3,6,13595),(3,7,3541),(4,1,10113),(4,2,19129),(4,4,2394),(4,5,8588),(5,0,16356),(5,2,1779),(5,5,10348),(5,7,10079),(6,1,21495),(6,2,9287),(6,6,15447),(6,7,4747),(7,0,8017),(7,1,3579),(7,3,10282),(7,4,4707),(7,6,3032)]
set_option maxRecDepth 2000 in
lemma del_12_2_2_idx : del_12_2_2_coeffs.all (fun t => decide (t.1 < del_12_2_2_c2.size ∧ t.2.1 < del_12_2_2_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_h1 : (decide (0 < (99612806940120621321 : ℤ)) && decide (2 * (1 + ((3246043635961779380527 : ℤ) / (99612806940120621321 : ℤ)).toNat) ≤ 66) && decide ((del_12_2_2_coeffs.map fun t => (t.2.2 : ℤ) * (del_12_2_2_hi2.getD t.1 #[]).getD 0 0 * (del_12_2_2_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (3246043635961779380527 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_br2 : checkBracket1D 14 del_12_2_2_c2 del_12_2_2_s2 del_12_2_2_lo2 del_12_2_2_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_br1 : checkBracket1D 14 del_12_2_2_c1 del_12_2_2_s1 del_12_2_2_lo1 del_12_2_2_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_0 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_1 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_2 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_3 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_4 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_5 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_6 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_7 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_8 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_9 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_10 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_11 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_12 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_2_2_dx_13 : checkDelsarteOffDx 12 2 2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 99612806940120621321 13 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_12_2_2_ok : checkDelsarteCert 12 2 2 del_12_2_2_c2 del_12_2_2_s2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_c1 del_12_2_2_s1 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 3246043635961779380527 99612806940120621321 66 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_12_2_2_h1 del_12_2_2_br2 del_12_2_2_br1
  intro dx hdx; interval_cases dx
  · exact del_12_2_2_dx_0
  · exact del_12_2_2_dx_1
  · exact del_12_2_2_dx_2
  · exact del_12_2_2_dx_3
  · exact del_12_2_2_dx_4
  · exact del_12_2_2_dx_5
  · exact del_12_2_2_dx_6
  · exact del_12_2_2_dx_7
  · exact del_12_2_2_dx_8
  · exact del_12_2_2_dx_9
  · exact del_12_2_2_dx_10
  · exact del_12_2_2_dx_11
  · exact del_12_2_2_dx_12
  · exact del_12_2_2_dx_13
def del_12_3_3_c2 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,9135,6691,3090,-1045,-5000,-8090,-9781,-9781,-8090,-5000,-1045,3090,6691,9135],#[10000,6691,-1045,-8090,-9781,-5000,3090,9135,9135,3090,-5000,-9781,-8090,-1045,6691],#[10000,3090,-8090,-8090,3090,10000,3090,-8090,-8090,3090,10000,3090,-8090,-8090,3090],#[10000,-1045,-9781,3090,9135,-5000,-8090,6691,6691,-8090,-5000,9135,3090,-9781,-1045],#[10000,-5000,-5000,10000,-5000,-5000,10000,-5000,-5000,10000,-5000,-5000,10000,-5000,-5000],#[10000,-8090,3090,3090,-8090,10000,-8090,3090,3090,-8090,10000,-8090,3090,3090,-8090],#[10000,-9781,9135,-8090,6691,-5000,3090,-1045,-1045,3090,-5000,6691,-8090,9135,-9781]]
def del_12_3_3_s2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4067,7431,9511,9945,8660,5878,2079,-2079,-5878,-8660,-9945,-9511,-7431,-4067],#[0,7431,9945,5878,-2079,-8660,-9511,-4067,4067,9511,8660,2079,-5878,-9945,-7431],#[0,9511,5878,-5878,-9511,0,9511,5878,-5878,-9511,0,9511,5878,-5878,-9511],#[0,9945,-2079,-9511,4067,8660,-5878,-7431,7431,5878,-8660,-4067,9511,2079,-9945],#[0,8660,-8660,0,8660,-8660,0,8660,-8660,0,8660,-8660,0,8660,-8660],#[0,5878,-9511,9511,-5878,0,5878,-9511,9511,-5878,0,5878,-9511,9511,-5878],#[0,2079,-4067,5878,-7431,8660,-9511,9945,-9945,9511,-8660,7431,-5878,4067,-2079]]
def del_12_3_3_lo2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99988714,91344162,66907736,30896800,-10454780,-50002660,-80911021,-97815945,-97815945,-80911021,-50002660,-10454780,30896800,66907736,91344162],#[99988714,66907736,-10454780,-80911021,-97815945,-50002660,30896800,91344162,91344162,30896800,-50002660,-97815945,-80911021,-10454780,66907736],#[99998984,30897216,-80911021,-80911021,30897216,99998984,30897216,-80911021,-80911021,30897216,99998984,30897216,-80911021,-80911021,30897216],#[99988714,-10454780,-97815945,30896800,91344162,-50002660,-80911021,66907736,66907736,-80911021,-50002660,91344162,30896800,-97815945,-10454780],#[99995600,-50000000,-50000000,99995600,-50000000,-50000000,99995600,-50000000,-50000000,99995600,-50000000,-50000000,99995600,-50000000,-50000000],#[99998984,-80911021,30897216,30897216,-80911021,99998984,-80911021,30897216,30897216,-80911021,99998984,-80911021,30897216,30897216,-80911021],#[99988714,-97815945,91344162,-80911021,66907736,-50002660,30896800,-10454780,-10454780,30896800,-50002660,66907736,-80911021,91344162,-97815945]]
def del_12_3_3_hi2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100007221,91357845,66915260,30907558,-10449921,-49992390,-80893390,-97804728,-97804728,-80893390,-49992390,-10449921,30907558,66915260,91357845],#[100007221,66915260,-10449921,-80893390,-97804728,-49992390,30907558,91357845,91357845,30907558,-49992390,-97804728,-80893390,-10449921,66915260],#[100007221,30907558,-80900000,-80900000,30907558,100007221,30907558,-80900000,-80900000,30907558,100007221,30907558,-80900000,-80900000,30907558],#[100007221,-10449921,-97804728,30907558,91357845,-49992390,-80893390,66915260,66915260,-80893390,-49992390,91357845,30907558,-97804728,-10449921],#[100000000,-49995600,-49995600,100000000,-49995600,-49995600,100000000,-49995600,-49995600,100000000,-49995600,-49995600,100000000,-49995600,-49995600],#[100007221,-80900000,30907558,30907558,-80900000,100007221,-80900000,30907558,30907558,-80900000,100007221,-80900000,30907558,30907558,-80900000],#[100007221,-97804728,91357845,-80893390,66915260,-49992390,30907558,-10449921,-10449921,30907558,-49992390,66915260,-80893390,91357845,-97804728]]
def del_12_3_3_c1 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,9135,6691,3090,-1045,-5000,-8090,-9781,-9781,-8090,-5000,-1045,3090,6691,9135],#[10000,6691,-1045,-8090,-9781,-5000,3090,9135,9135,3090,-5000,-9781,-8090,-1045,6691],#[10000,3090,-8090,-8090,3090,10000,3090,-8090,-8090,3090,10000,3090,-8090,-8090,3090],#[10000,-1045,-9781,3090,9135,-5000,-8090,6691,6691,-8090,-5000,9135,3090,-9781,-1045],#[10000,-5000,-5000,10000,-5000,-5000,10000,-5000,-5000,10000,-5000,-5000,10000,-5000,-5000],#[10000,-8090,3090,3090,-8090,10000,-8090,3090,3090,-8090,10000,-8090,3090,3090,-8090],#[10000,-9781,9135,-8090,6691,-5000,3090,-1045,-1045,3090,-5000,6691,-8090,9135,-9781]]
def del_12_3_3_s1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4067,7431,9511,9945,8660,5878,2079,-2079,-5878,-8660,-9945,-9511,-7431,-4067],#[0,7431,9945,5878,-2079,-8660,-9511,-4067,4067,9511,8660,2079,-5878,-9945,-7431],#[0,9511,5878,-5878,-9511,0,9511,5878,-5878,-9511,0,9511,5878,-5878,-9511],#[0,9945,-2079,-9511,4067,8660,-5878,-7431,7431,5878,-8660,-4067,9511,2079,-9945],#[0,8660,-8660,0,8660,-8660,0,8660,-8660,0,8660,-8660,0,8660,-8660],#[0,5878,-9511,9511,-5878,0,5878,-9511,9511,-5878,0,5878,-9511,9511,-5878],#[0,2079,-4067,5878,-7431,8660,-9511,9945,-9945,9511,-8660,7431,-5878,4067,-2079]]
def del_12_3_3_lo1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99988714,91344162,66907736,30896800,-10454780,-50002660,-80911021,-97815945,-97815945,-80911021,-50002660,-10454780,30896800,66907736,91344162],#[99988714,66907736,-10454780,-80911021,-97815945,-50002660,30896800,91344162,91344162,30896800,-50002660,-97815945,-80911021,-10454780,66907736],#[99998984,30897216,-80911021,-80911021,30897216,99998984,30897216,-80911021,-80911021,30897216,99998984,30897216,-80911021,-80911021,30897216],#[99988714,-10454780,-97815945,30896800,91344162,-50002660,-80911021,66907736,66907736,-80911021,-50002660,91344162,30896800,-97815945,-10454780],#[99995600,-50000000,-50000000,99995600,-50000000,-50000000,99995600,-50000000,-50000000,99995600,-50000000,-50000000,99995600,-50000000,-50000000],#[99998984,-80911021,30897216,30897216,-80911021,99998984,-80911021,30897216,30897216,-80911021,99998984,-80911021,30897216,30897216,-80911021],#[99988714,-97815945,91344162,-80911021,66907736,-50002660,30896800,-10454780,-10454780,30896800,-50002660,66907736,-80911021,91344162,-97815945]]
def del_12_3_3_hi1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100007221,91357845,66915260,30907558,-10449921,-49992390,-80893390,-97804728,-97804728,-80893390,-49992390,-10449921,30907558,66915260,91357845],#[100007221,66915260,-10449921,-80893390,-97804728,-49992390,30907558,91357845,91357845,30907558,-49992390,-97804728,-80893390,-10449921,66915260],#[100007221,30907558,-80900000,-80900000,30907558,100007221,30907558,-80900000,-80900000,30907558,100007221,30907558,-80900000,-80900000,30907558],#[100007221,-10449921,-97804728,30907558,91357845,-49992390,-80893390,66915260,66915260,-80893390,-49992390,91357845,30907558,-97804728,-10449921],#[100000000,-49995600,-49995600,100000000,-49995600,-49995600,100000000,-49995600,-49995600,100000000,-49995600,-49995600,100000000,-49995600,-49995600],#[100007221,-80900000,30907558,30907558,-80900000,100007221,-80900000,30907558,30907558,-80900000,100007221,-80900000,30907558,30907558,-80900000],#[100007221,-97804728,91357845,-80893390,66915260,-49992390,30907558,-10449921,-10449921,30907558,-49992390,66915260,-80893390,91357845,-97804728]]
def del_12_3_3_coeffs : List (ℕ × ℕ × ℕ) := [(0,5,3539),(0,7,3430),(1,1,826),(1,3,12636),(1,4,6253),(1,6,9349),(2,3,2254),(2,4,7163),(2,5,9015),(2,6,2196),(3,1,14499),(3,6,7263),(4,1,3611),(4,2,11847),(4,5,15502),(4,6,2947),(4,7,1707),(5,0,3688),(5,2,10492),(5,4,14427),(5,6,11341),(5,7,4705),(6,1,10813),(6,3,6418),(6,5,15080),(7,0,2950),(7,4,5160),(7,7,4015)]
set_option maxRecDepth 2000 in
lemma del_12_3_3_idx : del_12_3_3_coeffs.all (fun t => decide (t.1 < del_12_3_3_c2.size ∧ t.2.1 < del_12_3_3_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_h1 : (decide (0 < (99787908769542107657 : ℤ)) && decide (2 * (1 + ((2031480142198927526837 : ℤ) / (99787908769542107657 : ℤ)).toNat) ≤ 42) && decide ((del_12_3_3_coeffs.map fun t => (t.2.2 : ℤ) * (del_12_3_3_hi2.getD t.1 #[]).getD 0 0 * (del_12_3_3_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (2031480142198927526837 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_br2 : checkBracket1D 15 del_12_3_3_c2 del_12_3_3_s2 del_12_3_3_lo2 del_12_3_3_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_br1 : checkBracket1D 15 del_12_3_3_c1 del_12_3_3_s1 del_12_3_3_lo1 del_12_3_3_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_0 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_1 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_2 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_3 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_4 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_5 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_6 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_7 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_8 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_9 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_10 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_11 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_12 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_13 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_12_3_3_dx_14 : checkDelsarteOffDx 12 3 3 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 99787908769542107657 14 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_12_3_3_ok : checkDelsarteCert 12 3 3 del_12_3_3_c2 del_12_3_3_s2 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_c1 del_12_3_3_s1 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 2031480142198927526837 99787908769542107657 42 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_12_3_3_h1 del_12_3_3_br2 del_12_3_3_br1
  intro dx hdx; interval_cases dx
  · exact del_12_3_3_dx_0
  · exact del_12_3_3_dx_1
  · exact del_12_3_3_dx_2
  · exact del_12_3_3_dx_3
  · exact del_12_3_3_dx_4
  · exact del_12_3_3_dx_5
  · exact del_12_3_3_dx_6
  · exact del_12_3_3_dx_7
  · exact del_12_3_3_dx_8
  · exact del_12_3_3_dx_9
  · exact del_12_3_3_dx_10
  · exact del_12_3_3_dx_11
  · exact del_12_3_3_dx_12
  · exact del_12_3_3_dx_13
  · exact del_12_3_3_dx_14
def del_13_1_3_c2 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,9239,7071,3827,0,-3827,-7071,-9239,-10000,-9239,-7071,-3827,0,3827,7071,9239],#[10000,7071,0,-7071,-10000,-7071,0,7071,10000,7071,0,-7071,-10000,-7071,0,7071],#[10000,3827,-7071,-9239,0,9239,7071,-3827,-10000,-3827,7071,9239,0,-9239,-7071,3827],#[10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000,0],#[10000,-3827,-7071,9239,0,-9239,7071,3827,-10000,3827,7071,-9239,0,9239,-7071,-3827],#[10000,-7071,0,7071,-10000,7071,0,-7071,10000,-7071,0,7071,-10000,7071,0,-7071],#[10000,-9239,7071,-3827,0,3827,-7071,9239,-10000,9239,-7071,3827,0,-3827,7071,-9239],#[10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000]]
def del_13_1_3_s2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,3827,7071,9239,10000,9239,7071,3827,0,-3827,-7071,-9239,-10000,-9239,-7071,-3827],#[0,7071,10000,7071,0,-7071,-10000,-7071,0,7071,10000,7071,0,-7071,-10000,-7071],#[0,9239,7071,-3827,-10000,-3827,7071,9239,0,-9239,-7071,3827,10000,3827,-7071,-9239],#[0,10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000],#[0,9239,-7071,-3827,10000,-3827,-7071,9239,0,-9239,7071,3827,-10000,3827,7071,-9239],#[0,7071,-10000,7071,0,-7071,10000,-7071,0,7071,-10000,7071,0,-7071,10000,-7071],#[0,3827,-7071,9239,-10000,9239,-7071,3827,0,-3827,7071,-9239,10000,-9239,7071,-3827],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def del_13_1_3_lo2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99998082,92389686,70710000,38268252,0,-38270000,-70715306,-92390000,-100005050,-92390000,-70715306,-38270000,0,38268252,70710000,92389686],#[99998082,70710000,0,-70710000,-100000000,-70710000,0,70710000,99998082,70710000,0,-70710000,-100000000,-70710000,0,70710000],#[99998082,38268252,-70715306,-92390000,0,92389686,70710000,-38270000,-100005050,-38270000,70710000,92389686,0,-92390000,-70715306,38268252],#[100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0],#[99998082,-38270000,-70715306,92389686,0,-92390000,70710000,38268252,-100005050,38268252,70710000,-92390000,0,92389686,-70715306,-38270000],#[99998082,-70710000,0,70710000,-100000000,70710000,0,-70710000,99998082,-70710000,0,70710000,-100000000,70710000,0,-70710000],#[99998082,-92390000,70710000,-38270000,0,38268252,-70715306,92389686,-100005050,92389686,-70715306,38268252,0,-38270000,70710000,-92390000],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_13_1_3_hi2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100005050,92390000,70715306,38270000,0,-38268252,-70710000,-92389686,-99998082,-92389686,-70710000,-38268252,0,38270000,70715306,92390000],#[100000000,70710000,0,-70710000,-99998082,-70710000,0,70710000,100000000,70710000,0,-70710000,-99998082,-70710000,0,70710000],#[100005050,38270000,-70710000,-92389686,0,92390000,70715306,-38268252,-99998082,-38268252,70715306,92390000,0,-92389686,-70710000,38270000],#[100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0],#[100005050,-38268252,-70710000,92390000,0,-92389686,70715306,38270000,-99998082,38270000,70715306,-92389686,0,92390000,-70710000,-38268252],#[100000000,-70710000,0,70710000,-99998082,70710000,0,-70710000,100000000,-70710000,0,70710000,-99998082,70710000,0,-70710000],#[100005050,-92389686,70715306,-38268252,0,38270000,-70710000,92390000,-99998082,92390000,-70710000,38270000,0,-38268252,70715306,-92389686],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_13_1_3_c1 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,9010,6235,2225,-2225,-6235,-9010,-10000,-9010,-6235,-2225,2225,6235,9010],#[10000,6235,-2225,-9010,-9010,-2225,6235,10000,6235,-2225,-9010,-9010,-2225,6235],#[10000,2225,-9010,-6235,6235,9010,-2225,-10000,-2225,9010,6235,-6235,-9010,2225],#[10000,-2225,-9010,6235,6235,-9010,-2225,10000,-2225,-9010,6235,6235,-9010,-2225],#[10000,-6235,-2225,9010,-9010,2225,6235,-10000,6235,2225,-9010,9010,-2225,-6235],#[10000,-9010,6235,-2225,-2225,6235,-9010,10000,-9010,6235,-2225,-2225,6235,-9010],#[10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000]]
def del_13_1_3_s1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,4339,7818,9749,9749,7818,4339,0,-4339,-7818,-9749,-9749,-7818,-4339],#[0,7818,9749,4339,-4339,-9749,-7818,0,7818,9749,4339,-4339,-9749,-7818],#[0,9749,4339,-7818,-7818,4339,9749,0,-9749,-4339,7818,7818,-4339,-9749],#[0,9749,-4339,-7818,7818,4339,-9749,0,9749,-4339,-7818,7818,4339,-9749],#[0,7818,-9749,4339,4339,-9749,7818,0,-7818,9749,-4339,-4339,9749,-7818],#[0,4339,-7818,9749,-9749,7818,-4339,0,4339,-7818,9749,-9749,7818,-4339],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def del_13_1_3_lo1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99993626,90090557,62344807,22245899,-22255048,-62353179,-90100000,-100007021,-90100000,-62353179,-22255048,22245899,62344807,90090557],#[99993626,62344807,-22255048,-90100000,-90100000,-22255048,62344807,99993626,62344807,-22255048,-90100000,-90100000,-22255048,62344807],#[99993626,22245899,-90100000,-62353179,62344807,90090557,-22255048,-100007021,-22255048,90090557,62344807,-62353179,-90100000,22245899],#[99993626,-22255048,-90100000,62344807,62344807,-90100000,-22255048,99993626,-22255048,-90100000,62344807,62344807,-90100000,-22255048],#[99993626,-62353179,-22255048,90090557,-90100000,22245899,62344807,-100007021,62344807,22245899,-90100000,90090557,-22255048,-62353179],#[99993626,-90100000,62344807,-22255048,-22255048,62344807,-90100000,99993626,-90100000,62344807,-22255048,-22255048,62344807,-90100000],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_13_1_3_hi1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100007021,90100000,62353179,22255048,-22245899,-62344807,-90090557,-99993626,-90090557,-62344807,-22245899,22255048,62353179,90100000],#[100007021,62353179,-22245899,-90090557,-90090557,-22245899,62353179,100007021,62353179,-22245899,-90090557,-90090557,-22245899,62353179],#[100007021,22255048,-90090557,-62344807,62353179,90100000,-22245899,-99993626,-22245899,90100000,62353179,-62344807,-90090557,22255048],#[100007021,-22245899,-90090557,62353179,62353179,-90090557,-22245899,100007021,-22245899,-90090557,62353179,62353179,-90090557,-22245899],#[100007021,-62344807,-22245899,90100000,-90090557,22255048,62353179,-99993626,62353179,22255048,-90090557,90100000,-22245899,-62344807],#[100007021,-90090557,62353179,-22245899,-22245899,62353179,-90090557,100007021,-90090557,62353179,-22245899,-22245899,62353179,-90090557],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_13_1_3_coeffs : List (ℕ × ℕ × ℕ) := [(0,1,4911),(0,3,9779),(0,5,660),(0,7,2218),(1,0,4290),(1,1,2614),(1,3,7038),(1,4,18391),(1,6,3985),(1,7,11222),(2,1,3157),(2,3,3802),(2,4,6109),(2,5,7664),(2,6,19215),(3,0,1308),(3,1,22331),(3,2,15471),(3,5,8431),(4,1,3694),(4,2,23873),(4,5,23873),(4,6,3694),(5,2,8431),(5,5,15471),(5,6,22331),(5,7,1308),(6,1,19215),(6,2,7664),(6,3,6109),(6,4,3802),(6,6,3157),(7,0,11222),(7,1,3985),(7,3,18391),(7,4,7038),(7,6,2614),(7,7,4290),(8,0,2218),(8,2,660),(8,4,9779),(8,6,4911),(8,7,10000)]
set_option maxRecDepth 2000 in
lemma del_13_1_3_idx : del_13_1_3_coeffs.all (fun t => decide (t.1 < del_13_1_3_c2.size ∧ t.2.1 < del_13_1_3_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_h1 : (decide (0 < (99710257457406116006 : ℤ)) && decide (2 * (1 + ((3703582289084651858100 : ℤ) / (99710257457406116006 : ℤ)).toNat) ≤ 76) && decide ((del_13_1_3_coeffs.map fun t => (t.2.2 : ℤ) * (del_13_1_3_hi2.getD t.1 #[]).getD 0 0 * (del_13_1_3_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (3703582289084651858100 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_br2 : checkBracket1D 16 del_13_1_3_c2 del_13_1_3_s2 del_13_1_3_lo2 del_13_1_3_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_br1 : checkBracket1D 14 del_13_1_3_c1 del_13_1_3_s1 del_13_1_3_lo1 del_13_1_3_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_0 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_1 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_2 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_3 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_4 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_5 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_6 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_7 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_8 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_9 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_10 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_11 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_12 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_13 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_14 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_1_3_dx_15 : checkDelsarteOffDx 13 1 3 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 99710257457406116006 15 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_13_1_3_ok : checkDelsarteCert 13 1 3 del_13_1_3_c2 del_13_1_3_s2 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_c1 del_13_1_3_s1 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 3703582289084651858100 99710257457406116006 76 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_13_1_3_h1 del_13_1_3_br2 del_13_1_3_br1
  intro dx hdx; interval_cases dx
  · exact del_13_1_3_dx_0
  · exact del_13_1_3_dx_1
  · exact del_13_1_3_dx_2
  · exact del_13_1_3_dx_3
  · exact del_13_1_3_dx_4
  · exact del_13_1_3_dx_5
  · exact del_13_1_3_dx_6
  · exact del_13_1_3_dx_7
  · exact del_13_1_3_dx_8
  · exact del_13_1_3_dx_9
  · exact del_13_1_3_dx_10
  · exact del_13_1_3_dx_11
  · exact del_13_1_3_dx_12
  · exact del_13_1_3_dx_13
  · exact del_13_1_3_dx_14
  · exact del_13_1_3_dx_15
def del_13_3_3_c2 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,9239,7071,3827,0,-3827,-7071,-9239,-10000,-9239,-7071,-3827,0,3827,7071,9239],#[10000,7071,0,-7071,-10000,-7071,0,7071,10000,7071,0,-7071,-10000,-7071,0,7071],#[10000,3827,-7071,-9239,0,9239,7071,-3827,-10000,-3827,7071,9239,0,-9239,-7071,3827],#[10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000,0],#[10000,-3827,-7071,9239,0,-9239,7071,3827,-10000,3827,7071,-9239,0,9239,-7071,-3827],#[10000,-7071,0,7071,-10000,7071,0,-7071,10000,-7071,0,7071,-10000,7071,0,-7071],#[10000,-9239,7071,-3827,0,3827,-7071,9239,-10000,9239,-7071,3827,0,-3827,7071,-9239],#[10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000]]
def del_13_3_3_s2 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,3827,7071,9239,10000,9239,7071,3827,0,-3827,-7071,-9239,-10000,-9239,-7071,-3827],#[0,7071,10000,7071,0,-7071,-10000,-7071,0,7071,10000,7071,0,-7071,-10000,-7071],#[0,9239,7071,-3827,-10000,-3827,7071,9239,0,-9239,-7071,3827,10000,3827,-7071,-9239],#[0,10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000],#[0,9239,-7071,-3827,10000,-3827,-7071,9239,0,-9239,7071,3827,-10000,3827,7071,-9239],#[0,7071,-10000,7071,0,-7071,10000,-7071,0,7071,-10000,7071,0,-7071,10000,-7071],#[0,3827,-7071,9239,-10000,9239,-7071,3827,0,-3827,7071,-9239,10000,-9239,7071,-3827],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def del_13_3_3_lo2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99998082,92389686,70710000,38268252,0,-38270000,-70715306,-92390000,-100005050,-92390000,-70715306,-38270000,0,38268252,70710000,92389686],#[99998082,70710000,0,-70710000,-100000000,-70710000,0,70710000,99998082,70710000,0,-70710000,-100000000,-70710000,0,70710000],#[99998082,38268252,-70715306,-92390000,0,92389686,70710000,-38270000,-100005050,-38270000,70710000,92389686,0,-92390000,-70715306,38268252],#[100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0],#[99998082,-38270000,-70715306,92389686,0,-92390000,70710000,38268252,-100005050,38268252,70710000,-92390000,0,92389686,-70715306,-38270000],#[99998082,-70710000,0,70710000,-100000000,70710000,0,-70710000,99998082,-70710000,0,70710000,-100000000,70710000,0,-70710000],#[99998082,-92390000,70710000,-38270000,0,38268252,-70715306,92389686,-100005050,92389686,-70715306,38268252,0,-38270000,70710000,-92390000],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_13_3_3_hi2 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100005050,92390000,70715306,38270000,0,-38268252,-70710000,-92389686,-99998082,-92389686,-70710000,-38268252,0,38270000,70715306,92390000],#[100000000,70710000,0,-70710000,-99998082,-70710000,0,70710000,100000000,70710000,0,-70710000,-99998082,-70710000,0,70710000],#[100005050,38270000,-70710000,-92389686,0,92390000,70715306,-38268252,-99998082,-38268252,70715306,92390000,0,-92389686,-70710000,38270000],#[100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0],#[100005050,-38268252,-70710000,92390000,0,-92389686,70715306,38270000,-99998082,38270000,70715306,-92389686,0,92390000,-70710000,-38268252],#[100000000,-70710000,0,70710000,-99998082,70710000,0,-70710000,100000000,-70710000,0,70710000,-99998082,70710000,0,-70710000],#[100005050,-92389686,70715306,-38268252,0,38270000,-70710000,92390000,-99998082,92390000,-70710000,38270000,0,-38268252,70715306,-92389686],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_13_3_3_c1 : Array (Array ℤ) := #[#[10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000,10000],#[10000,9239,7071,3827,0,-3827,-7071,-9239,-10000,-9239,-7071,-3827,0,3827,7071,9239],#[10000,7071,0,-7071,-10000,-7071,0,7071,10000,7071,0,-7071,-10000,-7071,0,7071],#[10000,3827,-7071,-9239,0,9239,7071,-3827,-10000,-3827,7071,9239,0,-9239,-7071,3827],#[10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000,0],#[10000,-3827,-7071,9239,0,-9239,7071,3827,-10000,3827,7071,-9239,0,9239,-7071,-3827],#[10000,-7071,0,7071,-10000,7071,0,-7071,10000,-7071,0,7071,-10000,7071,0,-7071],#[10000,-9239,7071,-3827,0,3827,-7071,9239,-10000,9239,-7071,3827,0,-3827,7071,-9239],#[10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000,10000,-10000]]
def del_13_3_3_s1 : Array (Array ℤ) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,3827,7071,9239,10000,9239,7071,3827,0,-3827,-7071,-9239,-10000,-9239,-7071,-3827],#[0,7071,10000,7071,0,-7071,-10000,-7071,0,7071,10000,7071,0,-7071,-10000,-7071],#[0,9239,7071,-3827,-10000,-3827,7071,9239,0,-9239,-7071,3827,10000,3827,-7071,-9239],#[0,10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000,0,10000,0,-10000],#[0,9239,-7071,-3827,10000,-3827,-7071,9239,0,-9239,7071,3827,-10000,3827,7071,-9239],#[0,7071,-10000,7071,0,-7071,10000,-7071,0,7071,-10000,7071,0,-7071,10000,-7071],#[0,3827,-7071,9239,-10000,9239,-7071,3827,0,-3827,7071,-9239,10000,-9239,7071,-3827],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]
def del_13_3_3_lo1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[99998082,92389686,70710000,38268252,0,-38270000,-70715306,-92390000,-100005050,-92390000,-70715306,-38270000,0,38268252,70710000,92389686],#[99998082,70710000,0,-70710000,-100000000,-70710000,0,70710000,99998082,70710000,0,-70710000,-100000000,-70710000,0,70710000],#[99998082,38268252,-70715306,-92390000,0,92389686,70710000,-38270000,-100005050,-38270000,70710000,92389686,0,-92390000,-70715306,38268252],#[100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0],#[99998082,-38270000,-70715306,92389686,0,-92390000,70710000,38268252,-100005050,38268252,70710000,-92390000,0,92389686,-70715306,-38270000],#[99998082,-70710000,0,70710000,-100000000,70710000,0,-70710000,99998082,-70710000,0,70710000,-100000000,70710000,0,-70710000],#[99998082,-92390000,70710000,-38270000,0,38268252,-70715306,92389686,-100005050,92389686,-70715306,38268252,0,-38270000,70710000,-92390000],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_13_3_3_hi1 : Array (Array ℤ) := #[#[100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000,100000000],#[100005050,92390000,70715306,38270000,0,-38268252,-70710000,-92389686,-99998082,-92389686,-70710000,-38268252,0,38270000,70715306,92390000],#[100000000,70710000,0,-70710000,-99998082,-70710000,0,70710000,100000000,70710000,0,-70710000,-99998082,-70710000,0,70710000],#[100005050,38270000,-70710000,-92389686,0,92390000,70715306,-38268252,-99998082,-38268252,70715306,92390000,0,-92389686,-70710000,38270000],#[100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0,100000000,0,-100000000,0],#[100005050,-38268252,-70710000,92390000,0,-92389686,70715306,38270000,-99998082,38270000,70715306,-92389686,0,92390000,-70710000,-38268252],#[100000000,-70710000,0,70710000,-99998082,70710000,0,-70710000,100000000,-70710000,0,70710000,-99998082,70710000,0,-70710000],#[100005050,-92389686,70715306,-38268252,0,38270000,-70710000,92390000,-99998082,92390000,-70710000,38270000,0,-38268252,70715306,-92389686],#[100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000,100000000,-100000000]]
def del_13_3_3_coeffs : List (ℕ × ℕ × ℕ) := [(0,3,5188),(0,5,2846),(0,7,3350),(0,8,294),(1,3,8874),(1,6,19403),(1,8,2374),(2,7,16069),(3,0,5676),(3,1,18580),(4,2,13727),(4,4,6863),(4,6,13727),(5,7,18580),(5,8,5676),(6,1,16069),(7,0,2374),(7,2,19403),(7,5,8874),(8,0,294),(8,1,3350),(8,3,2846),(8,5,5188),(8,8,10001)]
set_option maxRecDepth 2000 in
lemma del_13_3_3_idx : del_13_3_3_coeffs.all (fun t => decide (t.1 < del_13_3_3_c2.size ∧ t.2.1 < del_13_3_3_c1.size)) = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_h1 : (decide (0 < (99889872779892125456 : ℤ)) && decide (2 * (1 + ((2096370913540291270000 : ℤ) / (99889872779892125456 : ℤ)).toNat) ≤ 42) && decide ((del_13_3_3_coeffs.map fun t => (t.2.2 : ℤ) * (del_13_3_3_hi2.getD t.1 #[]).getD 0 0 * (del_13_3_3_hi1.getD t.2.1 #[]).getD 0 0).sum ≤ (2096370913540291270000 : ℤ))) = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_br2 : checkBracket1D 16 del_13_3_3_c2 del_13_3_3_s2 del_13_3_3_lo2 del_13_3_3_hi2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_br1 : checkBracket1D 16 del_13_3_3_c1 del_13_3_3_s1 del_13_3_3_lo1 del_13_3_3_hi1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_0 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 0 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_1 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 1 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_2 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 2 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_3 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 3 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_4 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 4 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_5 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 5 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_6 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 6 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_7 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 7 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_8 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 8 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_9 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 9 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_10 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 10 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_11 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 11 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_12 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 12 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_13 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 13 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_14 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 14 = true := by decide
set_option maxRecDepth 2000 in
lemma del_13_3_3_dx_15 : checkDelsarteOffDx 13 3 3 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 99889872779892125456 15 = true := by decide
set_option maxHeartbeats 1000000 in
lemma del_13_3_3_ok : checkDelsarteCert 13 3 3 del_13_3_3_c2 del_13_3_3_s2 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_c1 del_13_3_3_s1 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 2096370913540291270000 99889872779892125456 42 = true := by
  apply checkDelsarteCert_of_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ del_13_3_3_h1 del_13_3_3_br2 del_13_3_3_br1
  intro dx hdx; interval_cases dx
  · exact del_13_3_3_dx_0
  · exact del_13_3_3_dx_1
  · exact del_13_3_3_dx_2
  · exact del_13_3_3_dx_3
  · exact del_13_3_3_dx_4
  · exact del_13_3_3_dx_5
  · exact del_13_3_3_dx_6
  · exact del_13_3_3_dx_7
  · exact del_13_3_3_dx_8
  · exact del_13_3_3_dx_9
  · exact del_13_3_3_dx_10
  · exact del_13_3_3_dx_11
  · exact del_13_3_3_dx_12
  · exact del_13_3_3_dx_13
  · exact del_13_3_3_dx_14
  · exact del_13_3_3_dx_15

open scoped Classical

lemma e12_deg_bound (m d1 d2 : ℕ) (hm : 5 ≤ m) (hd1 : 1 ≤ d1)
    (hCC : CrossAndChordEngines)
    (G : SimpleGraph (Fin ((m + d1) + (m + d2)) ⊕ Fin ((m + d1) + (m + d2))))
    (h1a : ∀ i : Fin (m + d1), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin (m + d1), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + d1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d1); omega⟩))
    (hmid : ∀ k : ℕ, m ≤ k → k < m + d1 → ¬ (cycleGraph (2 * k) ⊑ G)) :
    (Finset.univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 2 * (m + d2) * dCSharp m d1 := by
  let L1 := m + d1; let L2 := m + d2
  haveI : NeZero L1 := ⟨by omega⟩
  -- Split cross edges into L1-left × L2-right and L2-left × L1-right, each fiber over C2 has size ≤ dCSharp m d1!
  have hS_forb_L : ∀ j : Fin L2,
      (Finset.univ.filter fun i : Fin L1 => G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L1 + j.val, by omega⟩)).card ≤
        dCSharp m d1 := by
    intro j
    let S : Finset (ZMod L1) := (Finset.univ.filter fun i : Fin L1 =>
      G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L1 + j.val, by omega⟩)).image (fun i : Fin L1 => (i.val : ZMod L1))
    have hcard : S.card = (Finset.univ.filter fun i : Fin L1 =>
        G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L1 + j.val, by omega⟩)).card := by
      apply Finset.card_image_of_injOn
      intro a _ b _ hab
      have := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
      exact Fin.ext this
    rw [← hcard]
    apply hCC.1 m d1 hm hd1 S
    intro x hx t ht1 ht2 hxt
    simp only [S, mem_image, mem_filter, mem_univ, true_and] at hx hxt
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, hbeq⟩ := hxt
    have hbv : b.val = (a.val + t) % L1 := by
      have := congrArg ZMod.val hbeq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at this
      rw [this, ← Nat.cast_add, ZMod.val_natCast]
    -- Shorten C_{2L1} by replacing the 2t-edge path from inl a to inl b with the 2-edge path inl a - inr(L1+j) - inl b!
    -- Resulting cycle length = 2*(L1 - t + 1), with m ≤ L1 - t + 1 < L1!
    let k := L1 - t + 1
    apply hmid k (by omega) (by omega)
    let emb : Fin (2 * k) → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun idx =>
      if idx.val = 0 then Sum.inr ⟨L1 + j.val, by omega⟩
      else if idx.val % 2 = 1 then
        Sum.inl ⟨(a.val + t + idx.val / 2) % L1, by have := Nat.mod_lt (a.val + t + idx.val / 2) (by omega : 0 < L1); omega⟩
      else
        Sum.inr ⟨(a.val + t + idx.val / 2 - 1) % L1, by have := Nat.mod_lt (a.val + t + idx.val / 2 - 1) (by omega : 0 < L1); omega⟩
    have hemb_inj : Function.Injective emb := by
      intro u v huv
      by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0
      · exact Fin.ext (by omega)
      · by_cases hv1 : v.val % 2 = 1
        · simp only [emb, hu0, hv0, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hv1, ↓reduceIte] at huv
          have := congrArg Fin.val (Sum.inr.inj huv); dsimp at this
          have := Nat.mod_lt (a.val + t + v.val / 2 - 1) (by omega : 0 < L1); omega
      · by_cases hu1 : u.val % 2 = 1
        · simp only [emb, hu0, hv0, hu1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, ↓reduceIte] at huv
          have := congrArg Fin.val (Sum.inr.inj huv); dsimp at this
          have := Nat.mod_lt (a.val + t + u.val / 2 - 1) (by omega : 0 < L1); omega
      · by_cases hu1 : u.val % 2 = 1 <;> by_cases hv1 : v.val % 2 = 1
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv
          have hmod := congrArg Fin.val (Sum.inl.inj huv); dsimp at hmod
          have h1 : ((a.val + t + u.val / 2 : ℕ) : ZMod L1) = ((a.val + t + v.val / 2 : ℕ) : ZMod L1) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          have h2 : ((u.val / 2 : ℕ) : ZMod L1) = ((v.val / 2 : ℕ) : ZMod L1) := by
            push_cast at h1; exact add_left_cancel h1
          have h3 := congrArg ZMod.val h2
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
          exact Fin.ext (by omega)
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv
          have hmod := congrArg Fin.val (Sum.inr.inj huv); dsimp at hmod
          rw [show a.val + t + u.val / 2 - 1 = (a.val + t - 1) + u.val / 2 by omega,
              show a.val + t + v.val / 2 - 1 = (a.val + t - 1) + v.val / 2 by omega] at hmod
          have h1 : (((a.val + t - 1) + u.val / 2 : ℕ) : ZMod L1) = (((a.val + t - 1) + v.val / 2 : ℕ) : ZMod L1) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          have h2 : ((u.val / 2 : ℕ) : ZMod L1) = ((v.val / 2 : ℕ) : ZMod L1) := by
            push_cast at h1; exact add_left_cancel h1
          have h3 := congrArg ZMod.val h2
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
          exact Fin.ext (by omega)
    have hstep : ∀ u : Fin (2 * k),
        G.Adj (emb u) (emb ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
      intro u
      by_cases hu0 : u.val = 0
      · have hu1 : (u.val + 1) % (2 * k) = 1 := by rw [hu0]; exact Nat.mod_eq_of_lt (by omega)
        simp only [emb, hu1]
        simp only [hu0, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        have heq : (⟨(a.val + t) % L1, by have := Nat.mod_lt (a.val + t) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
            ⟨b.val, by omega⟩ := Fin.ext hbv.symm
        rw [heq]; exact hb.symm
      · by_cases hulast : u.val = 2 * k - 1
        · have hun : (u.val + 1) % (2 * k) = 0 := by rw [show u.val + 1 = 2 * k by omega]; exact Nat.mod_self _
          simp only [emb, hun]; simp only [hu0, ↓reduceIte, show u.val % 2 = 1 by omega]
          have hv : (a.val + t + u.val / 2) % L1 = a.val := by
            rw [show u.val / 2 = L1 - t by omega, show a.val + t + (L1 - t) = a.val + L1 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          have heq : (⟨(a.val + t + u.val / 2) % L1, by have := Nat.mod_lt (a.val + t + u.val / 2) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
              ⟨a.val, by omega⟩ := Fin.ext hv
          rw [heq]; exact ha
        · have hun : (u.val + 1) % (2 * k) = u.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [emb, hun]; simp only [hu0, show u.val + 1 ≠ 0 by omega, ↓reduceIte]
          by_cases hodd : u.val % 2 = 1
          · simp only [hodd, show (u.val + 1) % 2 ≠ 1 by omega, ↓reduceIte]
            convert h1a ⟨(a.val + t + u.val / 2) % L1, Nat.mod_lt _ (by omega)⟩ using 2
            exact Fin.ext (by dsimp; congr 1; omega)
          · simp only [hodd, show (u.val + 1) % 2 = 1 by omega, ↓reduceIte]
            have hmod : (a.val + t + (u.val + 1) / 2) % L1 = ((a.val + t + u.val / 2 - 1) % L1 + 1) % L1 := by
              have hdv : (u.val + 1) / 2 = u.val / 2 := by omega
              rw [hdv, Nat.mod_add_mod,
                show a.val + t + u.val / 2 - 1 + 1 = a.val + t + u.val / 2 by omega]
            have hinst := h1b ⟨(a.val + t + u.val / 2 - 1) % L1, Nat.mod_lt _ (by omega)⟩
            convert hinst using 2; exact Fin.ext hmod
    refine ⟨⟨⟨emb, ?_⟩, hemb_inj⟩⟩
    intro u v huv
    have hcyc : ∀ (n : ℕ) (hn : 3 ≤ n) (x y : Fin n), (cycleGraph n).Adj x y →
        y = ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∨ x = ⟨(y.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro n hn x y hxy'
      cases n with
      | zero => omega
      | succ n1 =>
        cases n1 with
        | zero => omega
        | succ n2 =>
          rw [SimpleGraph.cycleGraph_adj] at hxy'
          rcases hxy' with h1 | h2
          · right
            have hy : x = y + 1 := by rw [← h1, add_sub_cancel]
            have hv : x.val = (y.val + 1) % (n2 + 2) := by
              rw [hy, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n2 + 2)]
            exact Fin.ext hv
          · left
            have hx : y = x + 1 := by rw [← h2, add_sub_cancel]
            have hv : y.val = (x.val + 1) % (n2 + 2) := by
              rw [hx, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n2 + 2)]
            exact Fin.ext hv
    rcases hcyc (2 * k) (by omega) u v huv with hv | hu
    · rw [hv]; exact hstep u
    · rw [hu]; exact (hstep v).symm
  -- Symmetric bound for `inl (L1 + j)` -> `inr i` (swap sides of G with reversed cycle direction):
  have hS_forb_R : ∀ j : Fin L2,
      (Finset.univ.filter fun i : Fin L1 => G.Adj (Sum.inl ⟨L1 + j.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)).card ≤
        dCSharp m d1 := by
    intro j
    let S : Finset (ZMod L1) := (Finset.univ.filter fun i : Fin L1 =>
      G.Adj (Sum.inl ⟨L1 + j.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)).image (fun i : Fin L1 => (i.val : ZMod L1))
    have hcard : S.card = (Finset.univ.filter fun i : Fin L1 =>
        G.Adj (Sum.inl ⟨L1 + j.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)).card := by
      apply Finset.card_image_of_injOn
      intro a _ b _ hab
      have := congrArg ZMod.val hab
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
      exact Fin.ext this
    rw [← hcard]
    apply hCC.1 m d1 hm hd1 S
    intro x hx t ht1 ht2 hxt
    simp only [S, mem_image, mem_filter, mem_univ, true_and] at hx hxt
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, hbeq⟩ := hxt
    have hbv : b.val = (a.val + t) % L1 := by
      have := congrArg ZMod.val hbeq
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt] at this
      rw [this, ← Nat.cast_add, ZMod.val_natCast]
    let k := L1 - t + 1
    apply hmid k (by omega) (by omega)
    let emb : Fin (2 * k) → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun idx =>
      if idx.val = 0 then Sum.inl ⟨L1 + j.val, by omega⟩
      else if idx.val % 2 = 1 then
        Sum.inr ⟨(a.val + t + idx.val / 2) % L1, by have := Nat.mod_lt (a.val + t + idx.val / 2) (by omega : 0 < L1); omega⟩
      else
        Sum.inl ⟨(a.val + t + idx.val / 2) % L1, by have := Nat.mod_lt (a.val + t + idx.val / 2) (by omega : 0 < L1); omega⟩
    have hemb_inj : Function.Injective emb := by
      intro u v huv
      by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0
      · exact Fin.ext (by omega)
      · by_cases hv1 : v.val % 2 = 1
        · simp only [emb, hu0, hv0, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hv1, ↓reduceIte] at huv
          have := congrArg Fin.val (Sum.inl.inj huv); dsimp at this
          have := Nat.mod_lt (a.val + t + v.val / 2) (by omega : 0 < L1); omega
      · by_cases hu1 : u.val % 2 = 1
        · simp only [emb, hu0, hv0, hu1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, ↓reduceIte] at huv
          have := congrArg Fin.val (Sum.inl.inj huv); dsimp at this
          have := Nat.mod_lt (a.val + t + u.val / 2) (by omega : 0 < L1); omega
      · by_cases hu1 : u.val % 2 = 1 <;> by_cases hv1 : v.val % 2 = 1
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv
          have hmod := congrArg Fin.val (Sum.inr.inj huv); dsimp at hmod
          have h1 : ((a.val + t + u.val / 2 : ℕ) : ZMod L1) = ((a.val + t + v.val / 2 : ℕ) : ZMod L1) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          have h2 : ((u.val / 2 : ℕ) : ZMod L1) = ((v.val / 2 : ℕ) : ZMod L1) := by
            push_cast at h1; exact add_left_cancel h1
          have h3 := congrArg ZMod.val h2
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
          exact Fin.ext (by omega)
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv; cases huv
        · simp only [emb, hu0, hv0, hu1, hv1, ↓reduceIte] at huv
          have hmod := congrArg Fin.val (Sum.inl.inj huv); dsimp at hmod
          have h1 : ((a.val + t + u.val / 2 : ℕ) : ZMod L1) = ((a.val + t + v.val / 2 : ℕ) : ZMod L1) := by
            rw [ZMod.natCast_eq_natCast_iff']; exact hmod
          have h2 : ((u.val / 2 : ℕ) : ZMod L1) = ((v.val / 2 : ℕ) : ZMod L1) := by
            push_cast at h1; exact add_left_cancel h1
          have h3 := congrArg ZMod.val h2
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
          exact Fin.ext (by omega)
    have hstep : ∀ u : Fin (2 * k),
        G.Adj (emb u) (emb ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
      intro u
      by_cases hu0 : u.val = 0
      · have hu1 : (u.val + 1) % (2 * k) = 1 := by rw [hu0]; exact Nat.mod_eq_of_lt (by omega)
        simp only [emb, hu1]
        simp only [hu0, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega,
          show (1 : ℕ) / 2 = 0 by omega, Nat.add_zero]
        have heq : (⟨(a.val + t) % L1, by have := Nat.mod_lt (a.val + t) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
            ⟨b.val, by omega⟩ := Fin.ext hbv.symm
        rw [heq]; exact hb
      · by_cases hulast : u.val = 2 * k - 1
        · have hun : (u.val + 1) % (2 * k) = 0 := by rw [show u.val + 1 = 2 * k by omega]; exact Nat.mod_self _
          simp only [emb, hun]; simp only [hu0, ↓reduceIte, show u.val % 2 = 1 by omega]
          have hv : (a.val + t + u.val / 2) % L1 = a.val := by
            rw [show u.val / 2 = L1 - t by omega, show a.val + t + (L1 - t) = a.val + L1 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          have heq : (⟨(a.val + t + u.val / 2) % L1, by have := Nat.mod_lt (a.val + t + u.val / 2) (by omega : 0 < L1); omega⟩ : Fin (L1 + L2)) =
              ⟨a.val, by omega⟩ := Fin.ext hv
          rw [heq]; exact ha.symm
        · have hun : (u.val + 1) % (2 * k) = u.val + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [emb, hun]; simp only [hu0, show u.val + 1 ≠ 0 by omega, ↓reduceIte]
          by_cases hodd : u.val % 2 = 1
          · simp only [hodd, show (u.val + 1) % 2 ≠ 1 by omega, ↓reduceIte]
            have hmod : (a.val + t + (u.val + 1) / 2) % L1 = ((a.val + t + u.val / 2) % L1 + 1) % L1 := by
              rw [show (u.val + 1) / 2 = u.val / 2 + 1 by omega, Nat.mod_add_mod,
                show a.val + t + (u.val / 2 + 1) = a.val + t + u.val / 2 + 1 by omega]
            have hinst := h1b ⟨(a.val + t + u.val / 2) % L1, Nat.mod_lt _ (by omega)⟩
            convert hinst using 2; exact Fin.ext hmod
          · simp only [hodd, show (u.val + 1) % 2 = 1 by omega, ↓reduceIte]
            convert h1a ⟨(a.val + t + u.val / 2) % L1, Nat.mod_lt _ (by omega)⟩ using 2
            exact Fin.ext (by dsimp; congr 1; omega)
    refine ⟨⟨⟨emb, ?_⟩, hemb_inj⟩⟩
    intro u v huv
    have hcyc : ∀ (n : ℕ) (hn : 3 ≤ n) (x y : Fin n), (cycleGraph n).Adj x y →
        y = ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∨ x = ⟨(y.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
      intro n hn x y hxy'
      cases n with
      | zero => omega
      | succ n1 =>
        cases n1 with
        | zero => omega
        | succ n2 =>
          rw [SimpleGraph.cycleGraph_adj] at hxy'
          rcases hxy' with h1 | h2
          · right
            have hy : x = y + 1 := by rw [← h1, add_sub_cancel]
            have hv : x.val = (y.val + 1) % (n2 + 2) := by
              rw [hy, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n2 + 2)]
            exact Fin.ext hv
          · left
            have hx : y = x + 1 := by rw [← h2, add_sub_cancel]
            have hv : y.val = (x.val + 1) % (n2 + 2) := by
              rw [hx, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n2 + 2)]
            exact Fin.ext hv
    rcases hcyc (2 * k) (by omega) u v huv with hv | hu
    · rw [hv]; exact hstep u
    · rw [hu]; exact (hstep v).symm
  -- Combine both sides!
  let A := Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
    p.1.val < L1 ∧ L1 ≤ p.2.val ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let B := Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
    L1 ≤ p.1.val ∧ p.2.val < L1 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hsub : (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
      ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)) ⊆ A ∪ B := by
    intro p hp; simp only [mem_union, A, B, mem_filter, mem_univ, true_and] at hp ⊢
    rcases hp.1 with h | h
    · exact Or.inl ⟨h.1, h.2, hp.2⟩
    · exact Or.inr ⟨h.1, h.2, hp.2⟩
  have hA : A.card ≤ L2 * dCSharp m d1 := by
    have hbij : A.card = ∑ j : Fin L2,
        (Finset.univ.filter fun i : Fin L1 => G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨L1 + j.val, by omega⟩)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun p hp => ⟨⟨p.2.val - L1, by have := p.2.isLt; omega⟩, ⟨p.1.val, (mem_filter.mp hp).2.1⟩⟩)
      · intro p hp; simp only [A, mem_filter, mem_univ, true_and] at hp; simp only [mem_sigma, mem_univ, true_and, mem_filter]
        have heq : (⟨L1 + (p.2.val - L1), by have := p.2.isLt; omega⟩ : Fin (L1 + L2)) = p.2 := Fin.ext (by dsimp; omega)
        rw [heq]; exact hp.2.2
      · intro p1 hp1 p2 hp2 heq
        simp only [A, mem_filter, mem_univ, true_and] at hp1 hp2
        have h1 := congrArg (fun z => z.1.val) heq; have h2 := congrArg (fun z => z.2.val) heq; dsimp at h1 h2
        exact Prod.ext (Fin.ext h2) (Fin.ext (by omega))
      · intro q hq; simp only [mem_sigma, mem_univ, true_and, mem_filter] at hq
        refine ⟨(⟨q.2.val, by omega⟩, ⟨L1 + q.1.val, by omega⟩), ?_, ?_⟩
        · simp only [A, mem_filter, mem_univ, true_and]; exact ⟨q.2.isLt, by omega, hq⟩
        · apply Sigma.ext
          · exact Fin.ext (by simp)
          · apply heq_of_eq; exact Fin.ext (by simp)
    rw [hbij]
    calc ∑ j : Fin L2, _ ≤ ∑ _j : Fin L2, dCSharp m d1 := Finset.sum_le_sum fun j _ => hS_forb_L j
      _ = L2 * dCSharp m d1 := by simp
  have hB : B.card ≤ L2 * dCSharp m d1 := by
    have hbij : B.card = ∑ j : Fin L2,
        (Finset.univ.filter fun i : Fin L1 => G.Adj (Sum.inl ⟨L1 + j.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun p hp => ⟨⟨p.1.val - L1, by have := p.1.isLt; omega⟩, ⟨p.2.val, (mem_filter.mp hp).2.2.1⟩⟩)
      · intro p hp; simp only [B, mem_filter, mem_univ, true_and] at hp; simp only [mem_sigma, mem_univ, true_and, mem_filter]
        have heq : (⟨L1 + (p.1.val - L1), by have := p.1.isLt; omega⟩ : Fin (L1 + L2)) = p.1 := Fin.ext (by dsimp; omega)
        rw [heq]; exact hp.2.2
      · intro p1 hp1 p2 hp2 heq
        simp only [B, mem_filter, mem_univ, true_and] at hp1 hp2
        have h1 := congrArg (fun z => z.1.val) heq; have h2 := congrArg (fun z => z.2.val) heq; dsimp at h1 h2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext h2)
      · intro q hq; simp only [mem_sigma, mem_univ, true_and, mem_filter] at hq
        refine ⟨(⟨L1 + q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), ?_, ?_⟩
        · simp only [B, mem_filter, mem_univ, true_and]; exact ⟨by omega, q.2.isLt, hq⟩
        · apply Sigma.ext
          · exact Fin.ext (by simp)
          · apply heq_of_eq; exact Fin.ext (by simp)
    rw [hbij]
    calc ∑ j : Fin L2, _ ≤ ∑ _j : Fin L2, dCSharp m d1 := Finset.sum_le_sum fun j _ => hS_forb_R j
      _ = L2 * dCSharp m d1 := by simp
  calc _ ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ 2 * L2 * dCSharp m d1 := by linarith


lemma validE12_12_13 (hCB : CycleBounds) (hFE : FiniteEngines) (hCC : CrossAndChordEngines)
    (m : ℕ) (hm1 : 12 ≤ m) (hm2 : m ≤ 13) : ValidE12Bound e12_12_13 m := by
  intro d1 d2 hd1 hd12 hd_hi
  dsimp only
  intro G hbip h1a h1b h2a h2b hmid
  have hbase : (Finset.univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
      ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ eC1C2Base m d1 d2 := by
    let e12 := (Finset.univ.filter fun p : Fin ((m + d1) + (m + d2)) × Fin ((m + d1) + (m + d2)) =>
        ((p.1.val < m + d1 ∧ m + d1 ≤ p.2.val) ∨ (m + d1 ≤ p.1.val ∧ p.2.val < m + d1)) ∧
          G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
    change e12 ≤ eC1C2Base m d1 d2
    have hb_deg := e12_deg_bound m d1 d2 (by omega) hd1 hCC G h1a h1b hmid
    have hb_cb := hCB.2.2 m d1 d2 (by omega) hd1 hd12 G hbip h1a h1b h2a h2b hmid
    have hb0 : e12 ≤ min (2 * (m + d2) * dCSharp m d1)
        ((m + d2) * (2 * ((m + d1) / (d1 + 3)) + min 2 ((m + d1) % (d1 + 3))) + 3 * ((m + d1) + (m + d2))) :=
      le_min hb_deg hb_cb
    unfold eC1C2Base
    by_cases heq : d1 = d2
    · subst heq; simp only [↓reduceIte]
      by_cases hd1_1 : d1 = 1
      · subst hd1_1; simp only [↓reduceIte]
        have hfe2 := hFE.2.1 m (by omega) G hbip h1a h1b h2a h2b (hmid m (le_refl m) (by omega))
        exact le_min hb0 (by split_ifs at hfe2 ⊢ <;> omega)
      · simp only [hd1_1, ↓reduceIte]
        exact le_min hb0 (hCC.2.2.2.2.2.1 m d1 (by omega) (by omega) G hbip h1a h1b h2a h2b hmid)
    · simp only [heq, ↓reduceIte]
      have hH : 4 < m - 1 := by omega
      simp only [hH, ↓reduceIte]
      have h32 := hCC.2.2.2.2.1 m d1 d2 (by omega) hd1 (by omega) (by omega) G hbip h1a h1b h2a h2b hmid
      have h32_1 : e12 ≤ 2 * (((m + d2) * (((m - 1) * dCSharp m d1 + 2 * (m + d1) - 3 * (if (m + d1) % 2 = 0 then 2 else 1)) / 2)) / (m - 1)) := by
        simpa [show m + d1 - d1 - 1 = m - 1 by omega] using h32.1
      have hb1 := le_min hb0 h32_1
      by_cases h12 : d1 = 1 ∧ d2 = 2 ∧ 3 ≤ m - 1 - 1
      · rw [if_pos h12]; rcases h12 with ⟨rfl, rfl, h3⟩
        have h32_2 : e12 ≤ 2 * (((m + 2) * (((m - 1) * (2 * (m + 1) / 5) + 5 * (m + 1) - 6 * (if (m + 1) % 2 = 0 then 2 else 1)) / 2)) / (m - 1)) := by
          simpa [e12, show m + 1 - 1 - 1 = m - 1 by omega] using h32.2.1 rfl rfl (by omega)
        exact le_min hb1 h32_2
      · rw [if_neg h12]
        by_cases h13 : d1 = 1 ∧ d2 = 3 ∧ 4 ≤ m - 1 - 1
        · rw [if_pos h13]; rcases h13 with ⟨rfl, rfl, h4⟩
          have h32_3 : e12 ≤ 2 * (((m + 3) * (((m - 1) * (if (m + 1) % 2 = 0 then 2 * ((m + 1) / 6) else (m + 1) / 3) + 6 * (m + 1) - 7 * (if (m + 1) % 2 = 0 then 2 else 1)) / 2)) / (m - 1)) := by
            simpa [e12, show m + 1 - 1 - 1 = m - 1 by omega] using h32.2.2 rfl rfl (by omega)
          exact le_min hb1 h32_3
        · rw [if_neg h13]; exact hb1
  unfold e12_12_13
  by_cases h1 : m = 12 ∧ d1 = 1 ∧ d2 = 2
  · rw [if_pos h1]; rcases h1 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 12 1 2 (by omega) (by omega) (by omega) del_12_1_2_c2 del_12_1_2_s2 del_12_1_2_lo2 del_12_1_2_hi2 del_12_1_2_c1 del_12_1_2_s1 del_12_1_2_lo1 del_12_1_2_hi1 del_12_1_2_coeffs 3582202238861565756674 99641872787546309779 72 del_12_1_2_idx del_12_1_2_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h1]
  by_cases h2 : m = 12 ∧ d1 = 1 ∧ d2 = 3
  · rw [if_pos h2]; rcases h2 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 12 1 3 (by omega) (by omega) (by omega) del_12_1_3_c2 del_12_1_3_s2 del_12_1_3_lo2 del_12_1_3_hi2 del_12_1_3_c1 del_12_1_3_s1 del_12_1_3_lo1 del_12_1_3_hi1 del_12_1_3_coeffs 3872350012812598937488 99524317838516775125 78 del_12_1_3_idx del_12_1_3_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h2]
  by_cases h3 : m = 12 ∧ d1 = 2 ∧ d2 = 2
  · rw [if_pos h3]; rcases h3 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 12 2 2 (by omega) (by omega) (by omega) del_12_2_2_c2 del_12_2_2_s2 del_12_2_2_lo2 del_12_2_2_hi2 del_12_2_2_c1 del_12_2_2_s1 del_12_2_2_lo1 del_12_2_2_hi1 del_12_2_2_coeffs 3246043635961779380527 99612806940120621321 66 del_12_2_2_idx del_12_2_2_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h3]
  by_cases h4 : m = 12 ∧ d1 = 3 ∧ d2 = 3
  · rw [if_pos h4]; rcases h4 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 12 3 3 (by omega) (by omega) (by omega) del_12_3_3_c2 del_12_3_3_s2 del_12_3_3_lo2 del_12_3_3_hi2 del_12_3_3_c1 del_12_3_3_s1 del_12_3_3_lo1 del_12_3_3_hi1 del_12_3_3_coeffs 2031480142198927526837 99787908769542107657 42 del_12_3_3_idx del_12_3_3_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h4]
  by_cases h5 : m = 13 ∧ d1 = 1 ∧ d2 = 3
  · rw [if_pos h5]; rcases h5 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 13 1 3 (by omega) (by omega) (by omega) del_13_1_3_c2 del_13_1_3_s2 del_13_1_3_lo2 del_13_1_3_hi2 del_13_1_3_c1 del_13_1_3_s1 del_13_1_3_lo1 del_13_1_3_hi1 del_13_1_3_coeffs 3703582289084651858100 99710257457406116006 76 del_13_1_3_idx del_13_1_3_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h5]
  by_cases h6 : m = 13 ∧ d1 = 3 ∧ d2 = 3
  · rw [if_pos h6]; rcases h6 with ⟨rfl, rfl, rfl⟩
    exact delsarte_of_cert 13 3 3 (by omega) (by omega) (by omega) del_13_3_3_c2 del_13_3_3_s2 del_13_3_3_lo2 del_13_3_3_hi2 del_13_3_3_c1 del_13_3_3_s1 del_13_3_3_lo1 del_13_3_3_hi1 del_13_3_3_coeffs 2096370913540291270000 99889872779892125456 42 del_13_3_3_idx del_13_3_3_ok hCC G hbip h1a h1b h2a h2b hmid
  rw [if_neg h6]
  exact hbase

end H12ValidE12

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 :=
  H12ValidE12.validE12_12_13
