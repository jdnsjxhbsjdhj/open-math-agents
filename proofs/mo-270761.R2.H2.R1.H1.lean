import OMAReductions.R_mo_270761_R2_H2_R1

-- Proof of mo-270761.R2.H2.R1.H1 (Exponential Finite-Box Locality)
-- Credit: @Qwert-ly, @bug2k4
-- Source: https://mathoverflow.net/questions/270761/torus-graph-dynamics

/-!
# Module 1: Unified 4-neighbor majority dynamics, monotonicity, and energy termination

Part of the Lean formalization of `mo-270761` (Torus Graph Dynamics), following the
unconditional proof architecture by @bug2k4 (`github.com/bug2k4/lefttosolve-research/mo270761`).
-/

namespace MO270761

open OMA.S_mo_270761

/-- Majority of 5 booleans (equivalent to `SquareLock.vote` and `OMA.S_mo_270761.vote`). -/
def maj5 (old a b c d : Bool) : Bool :=
  decide (3 ≤ old.toNat + a.toNat + b.toNat + c.toNat + d.toNat)

lemma maj5_eq_ite (old a b c d : Bool) :
    maj5 old a b c d =
      let k := [a, b, c, d].count true
      if k = 2 then old else decide (2 < k) := by
  cases old <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma maj5_mono {o₁ o₂ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Bool}
    (ho : o₁ ≤ o₂) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    maj5 o₁ a₁ b₁ c₁ d₁ ≤ maj5 o₂ a₂ b₂ c₂ d₂ := by
  revert ho ha hb hc hd
  cases o₁ <;> cases o₂ <;> cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    cases c₁ <;> cases c₂ <;> cases d₁ <;> cases d₂ <;> decide

lemma maj5_not (old a b c d : Bool) :
    maj5 (!old) (!a) (!b) (!c) (!d) = !maj5 old a b c d := by
  cases old <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma maj5_permanent (u a b : Bool) : maj5 u u u a b = u := by
  cases u <;> cases a <;> cases b <;> rfl

lemma maj5_perm12 (u a b c d : Bool) : maj5 u a b c d = maj5 u b a c d := by
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma maj5_perm23 (u a b c d : Bool) : maj5 u a b c d = maj5 u a c b d := by
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma maj5_perm34 (u a b c d : Bool) : maj5 u a b c d = maj5 u a b d c := by
  cases u <;> cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Abstract 4-regular graph with optional exterior boundary slots (`none` reads exterior color).
Each internal edge is symmetric via `symm`. -/
structure GridGraph (V : Type) where
  nbr : V → Fin 4 → Option V
  /-- Involution on directions: opposite of 0 is 1, opposite of 2 is 3. -/
  symm : ∀ (v u : V) (dir : Fin 4),
    nbr v dir = some u ↔ nbr u (match dir with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2) = some v

/-- Opposite direction on `Fin 4` (0↔1, 2↔3). -/
def oppDir : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

@[simp] lemma oppDir_oppDir (d : Fin 4) : oppDir (oppDir d) = d := by
  fin_cases d <;> rfl

/-- Read a neighbor value in `s`, falling back to exterior color `ext` when `none`. -/
def readNbr {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool) (v : V) (d : Fin 4) : Bool :=
  match G.nbr v d with
  | some u => s u
  | none => ext

/-- Majority vote at site `v` on `G` with fixed exterior color `ext`. -/
def voteG {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool) (v : V) : Bool :=
  maj5 (s v) (readNbr G ext s v 0) (readNbr G ext s v 1)
    (readNbr G ext s v 2) (readNbr G ext s v 3)

lemma voteG_mono {V : Type} (G : GridGraph V) {e₁ e₂ : Bool} (he : e₁ ≤ e₂)
    {s₁ s₂ : V → Bool} (hs : ∀ v, s₁ v ≤ s₂ v) (v : V) :
    voteG G e₁ s₁ v ≤ voteG G e₂ s₂ v := by
  unfold voteG
  have hr : ∀ d, readNbr G e₁ s₁ v d ≤ readNbr G e₂ s₂ v d := fun d => by
    unfold readNbr
    cases G.nbr v d with
    | none => exact he
    | some u => exact hs u
  exact maj5_mono (hs v) (hr 0) (hr 1) (hr 2) (hr 3)

lemma voteG_not {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool) (v : V) :
    voteG G (!ext) (fun u => !s u) v = !voteG G ext s v := by
  unfold voteG
  have hr : ∀ d, readNbr G (!ext) (fun u => !s u) v d = !readNbr G ext s v d := fun d => by
    unfold readNbr
    cases G.nbr v d <;> rfl
  simp only [hr]
  exact maj5_not _ _ _ _ _

/-- Parallel update step given a ring indicator `r : V → Bool`.
When at most one site rings, this coincides with single-site update;
for arbitrary `r`, it remains monotone in `(ext, s)`. -/
def stepClocks {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) (r : V → Bool) : V → Bool :=
  fun v => if r v then voteG G ext s v else s v

lemma stepClocks_mono {V : Type} (G : GridGraph V) {e₁ e₂ : Bool} (he : e₁ ≤ e₂)
    {s₁ s₂ : V → Bool} (hs : ∀ v, s₁ v ≤ s₂ v) (r : V → Bool) (v : V) :
    stepClocks G e₁ s₁ r v ≤ stepClocks G e₂ s₂ r v := by
  unfold stepClocks
  split_ifs
  · exact voteG_mono G he hs v
  · exact hs v

lemma stepClocks_not {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) (r : V → Bool) (v : V) :
    stepClocks G (!ext) (fun u => !s u) r v = !stepClocks G ext s r v := by
  unfold stepClocks
  split_ifs
  · exact voteG_not G ext s v
  · rfl

/-- Execute a finite list of ring masks `rs : List (V → Bool)`. -/
def execList {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) : List (V → Bool) → (V → Bool)
  | [] => s
  | r :: rs => execList G ext (stepClocks G ext s r) rs

lemma execList_mono {V : Type} (G : GridGraph V) {e₁ e₂ : Bool} (he : e₁ ≤ e₂)
    {s₁ s₂ : V → Bool} (hs : ∀ v, s₁ v ≤ s₂ v) (rs : List (V → Bool)) (v : V) :
    execList G e₁ s₁ rs v ≤ execList G e₂ s₂ rs v := by
  induction rs generalizing s₁ s₂ with
  | nil => exact hs v
  | cons r rs ih => exact ih (stepClocks_mono G he hs r)

lemma execList_not {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) (rs : List (V → Bool)) (v : V) :
    execList G (!ext) (fun u => !s u) rs v = !execList G ext s rs v := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [execList]
    have hfun : stepClocks G (!ext) (fun u => !s u) r = fun u => !stepClocks G ext s r u :=
      funext (stepClocks_not G ext s r)
    rw [hfun]
    exact ih _

/-- Sandwich lemma: if `φ : V → W` embeds a subgraph `G` into `H` preserving all internal
neighbors (`G.nbr v d = some u → H.nbr (φ v) d = some (φ u)`), and `rsH` restricts to `rsG`
on `φ`, then any execution on `H` is sandwiched between `ext = false` and `ext = true` on `G`. -/
lemma stepClocks_sandwich {V W : Type} (G : GridGraph V) (H : GridGraph W)
    (φ : V → W) (hφ : ∀ v u d, G.nbr v d = some u → H.nbr (φ v) d = some (φ u))
    (extH : Bool) (sL sH sU : _)
    (hL : ∀ v, sL v ≤ sH (φ v)) (hU : ∀ v, sH (φ v) ≤ sU v)
    (rG : V → Bool) (rH : W → Bool) (hr : ∀ v, rH (φ v) = rG v) (v : V) :
    stepClocks G false sL rG v ≤ stepClocks H extH sH rH (φ v) ∧
    stepClocks H extH sH rH (φ v) ≤ stepClocks G true sU rG v := by
  unfold stepClocks
  rw [hr v]
  split_ifs
  · unfold voteG
    have hnrL : ∀ d, readNbr G false sL v d ≤ readNbr H extH sH (φ v) d := fun d => by
      unfold readNbr
      cases hgd : G.nbr v d with
      | none => exact Bool.false_le _
      | some u => rw [hφ v u d hgd]; exact hL u
    have hnrU : ∀ d, readNbr H extH sH (φ v) d ≤ readNbr G true sU v d := fun d => by
      unfold readNbr
      cases hgd : G.nbr v d with
      | none => exact Bool.le_true _
      | some u => rw [hφ v u d hgd]; exact hU u
    exact ⟨maj5_mono (hL v) (hnrL 0) (hnrL 1) (hnrL 2) (hnrL 3),
           maj5_mono (hU v) (hnrU 0) (hnrU 1) (hnrU 2) (hnrU 3)⟩
  · exact ⟨hL v, hU v⟩

lemma execList_sandwich {V W : Type} (G : GridGraph V) (H : GridGraph W)
    (φ : V → W) (hφ : ∀ v u d, G.nbr v d = some u → H.nbr (φ v) d = some (φ u))
    (extH : Bool) (sL sU : V → Bool) (sH : W → Bool)
    (hL : ∀ v, sL v ≤ sH (φ v)) (hU : ∀ v, sH (φ v) ≤ sU v)
    (rs : List ((V → Bool) × (W → Bool)))
    (hr : ∀ p ∈ rs, ∀ v, p.2 (φ v) = p.1 v) (v : V) :
    execList G false sL (rs.map Prod.fst) v ≤
      execList H extH sH (rs.map Prod.snd) (φ v) ∧
    execList H extH sH (rs.map Prod.snd) (φ v) ≤
      execList G true sU (rs.map Prod.fst) v := by
  induction rs generalizing sL sU sH with
  | nil => exact ⟨hL v, hU v⟩
  | cons p ps ih =>
    simp only [List.map_cons, execList]
    have hstep := fun u => stepClocks_sandwich G H φ hφ extH sL sH sU hL hU p.1 p.2
      (hr p (List.mem_cons_self ..)) u
    exact ih _ _ _ (fun u => (hstep u).1) (fun u => (hstep u).2)
      (fun q hq => hr q (List.mem_cons_of_mem _ hq))

/-- Torus graph of side `n + 3` matching `OMA.S_mo_270761.Site n`. -/
def torusGraph (n : ℕ) : GridGraph (Site n) where
  nbr := fun (i, j) d => match d with
    | 0 => some (i + 1, j)
    | 1 => some (i - 1, j)
    | 2 => some (i, j + 1)
    | 3 => some (i, j - 1)
  symm := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ d
    fin_cases d <;> simp only [Option.some.injEq, Prod.mk.injEq] <;> constructor <;>
      rintro ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;> simp

lemma voteG_torusGraph (n : ℕ) (ext : Bool) (s : State n) (v : Site n) :
    voteG (torusGraph n) ext s v = OMA.S_mo_270761.vote s v := by
  rcases v with ⟨i, j⟩
  unfold voteG OMA.S_mo_270761.vote
  rw [maj5_eq_ite]
  rfl

/-- Box graph of side `m` (`Fin m × Fin m`) with open boundary (`none` outside). -/
def boxGraph (m : ℕ) : GridGraph (Fin m × Fin m) where
  nbr := fun (i, j) d => match d with
    | 0 => if h : i.val + 1 < m then some (⟨i.val + 1, h⟩, j) else none
    | 1 => if h : 0 < i.val then some (⟨i.val - 1, by omega⟩, j) else none
    | 2 => if h : j.val + 1 < m then some (i, ⟨j.val + 1, h⟩) else none
    | 3 => if h : 0 < j.val then some (i, ⟨j.val - 1, by omega⟩) else none
  symm := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ d
    fin_cases d <;> dsimp only
    · constructor
      · intro h; split_ifs at h with h1
        · cases h; simp [show 0 < i₁.val + 1 by omega]
      · intro h; split_ifs at h with h1
        · cases h; simp only [show i₂.val - 1 + 1 < m by omega, ↓reduceDIte, Option.some.injEq,
            Prod.mk.injEq, and_true]; exact Fin.ext (by dsimp; omega)
    · constructor
      · intro h; split_ifs at h with h1
        · cases h; simp only [show i₁.val - 1 + 1 < m by omega, ↓reduceDIte, Option.some.injEq,
            Prod.mk.injEq, and_true]; exact Fin.ext (by dsimp; omega)
      · intro h; split_ifs at h with h1
        · cases h; simp [show 0 < i₂.val + 1 by omega]
    · constructor
      · intro h; split_ifs at h with h1
        · cases h; simp [show 0 < j₁.val + 1 by omega]
      · intro h; split_ifs at h with h1
        · cases h; simp only [show j₂.val - 1 + 1 < m by omega, ↓reduceDIte, Option.some.injEq,
            Prod.mk.injEq, true_and]; exact Fin.ext (by dsimp; omega)
    · constructor
      · intro h; split_ifs at h with h1
        · cases h; simp only [show j₁.val - 1 + 1 < m by omega, ↓reduceDIte, Option.some.injEq,
            Prod.mk.injEq, true_and]; exact Fin.ext (by dsimp; omega)
      · intro h; split_ifs at h with h1
        · cases h; simp [show 0 < j₂.val + 1 by omega]

/-- Weighted edge energy: internal disagreeing oriented edge has weight 1,
exterior disagreeing edge has weight 2. Total energy on a graph with `N` sites is `≤ 8 N`
(and on a torus with no exterior edges, `≤ 4 N`). Every strict single-site flip drops
energy by at least `4` (assuming no self-loops and distinct neighbors). -/
def siteEnergy {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool) (v : V) : ℕ :=
  ∑ d : Fin 4,
    match G.nbr v d with
    | some u => if s v ≠ s u then 1 else 0
    | none => if s v ≠ ext then 2 else 0

def totalEnergy {V : Type} [Fintype V] (G : GridGraph V) (ext : Bool) (s : V → Bool) : ℕ :=
  ∑ v : V, siteEnergy G ext s v

/-- Torus has no self-loops and 4 distinct neighbors at every site (since `n + 3 ≥ 3`). -/
lemma torusGraph_no_self (n : ℕ) (v : Site n) (d : Fin 4) :
    (torusGraph n).nbr v d ≠ some v := by
  rcases v with ⟨i, j⟩
  fin_cases d <;> simp only [torusGraph, ne_eq, Option.some.injEq, Prod.mk.injEq, not_and] <;>
    intro h
  · have : (1 : Fin (n + 3)) = 0 := by simpa using congrArg (· - i) h
    have := congrArg Fin.val this
    simp at this
  · have : (1 : Fin (n + 3)) = 0 := by
      have h' := congrArg (fun x => i - x) h; simp at h'
    have := congrArg Fin.val this
    simp at this
  · intro hj
    have : (1 : Fin (n + 3)) = 0 := by simpa using congrArg (· - j) hj
    have := congrArg Fin.val this
    simp at this
  · intro hj
    have : (1 : Fin (n + 3)) = 0 := by
      have h' := congrArg (fun x => j - x) hj; simp at h'
    have := congrArg Fin.val this
    simp at this

lemma totalEnergy_torus_le (n : ℕ) (ext : Bool) (s : State n) :
    totalEnergy (torusGraph n) ext s ≤ 4 * (n + 3) ^ 2 := by
  unfold totalEnergy siteEnergy
  calc
    ∑ v : Site n, ∑ d : Fin 4, _
        ≤ ∑ _v : Site n, ∑ _d : Fin 4, (1 : ℕ) := by
          apply Finset.sum_le_sum; intro v _
          apply Finset.sum_le_sum; intro d _
          fin_cases d <;> dsimp [torusGraph] <;> split_ifs <;> omega
    _ = 4 * (n + 3) ^ 2 := by
          simp [Site, Fintype.card_prod, Fintype.card_fin]
          ring

/-- On any loopless `GridGraph`, flipping an unstable site `v` strictly decreases `totalEnergy`
by at least `4`! -/
lemma totalEnergy_flip_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : GridGraph V) (hloop : ∀ v d, G.nbr v d ≠ some v)
    (ext : Bool) (s : V → Bool) (v : V) (hflip : voteG G ext s v ≠ s v) :
    totalEnergy G ext (Function.update s v (voteG G ext s v)) + 4 ≤ totalEnergy G ext s := by
  let s' := Function.update s v (voteG G ext s v)
  have hsv : s' v = !s v := by
    simp only [s', Function.update_self]
    cases hs : s v <;> cases hv : voteG G ext s v <;> simp_all
  have hne_s : ∀ u, u ≠ v → s' u = s u := fun u hu => Function.update_of_ne hu _ _
  -- Rewrite totalEnergy as a double sum over (u, d), then split into:
  -- (a) edges incident to v (either u = v, or G.nbr u d = some v), and (b) all other edges.
  let wt (st : V → Bool) (u : V) (d : Fin 4) : ℕ :=
    match G.nbr u d with
    | some w => if st u ≠ st w then 1 else 0
    | none => if st u ≠ ext then 2 else 0
  have hE : ∀ st, totalEnergy G ext st = ∑ u : V, ∑ d : Fin 4, wt st u d := fun _ => rfl
  -- For any u ≠ v and d, wt s' u d = wt s u d unless G.nbr u d = some v.
  -- Pairing (v, d) with (w, oppDir d) when G.nbr v d = some w:
  -- Each direction d from v contributes:
  --   if G.nbr v d = some w: wt at (v,d) + wt at (w, oppDir d) = 2 * (if st v ≠ st w then 1 else 0)
  --   if G.nbr v d = none: wt at (v,d) = 2 * (if st v ≠ ext then 1 else 0)
  -- In both cases, total contribution of direction d to totalEnergy is 2 * (if st v ≠ readNbr G ext st v d then 1 else 0)!
  -- First show that for all u ≠ v:
  have hdiff_u : ∀ u : V, u ≠ v →
      (∑ d : Fin 4, wt s' u d : ℤ) - (∑ d : Fin 4, wt s u d : ℤ) =
        ∑ d : Fin 4, if G.nbr u d = some v then
          (if s' v ≠ s u then (1 : ℤ) else 0) - (if s v ≠ s u then 1 else 0)
        else 0 := by
    intro u hu
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [wt]
    cases hgd : G.nbr u d with
    | none => simp [hne_s u hu]
    | some w =>
      by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte, hne_s u hu]
        split_ifs <;> simp_all [ne_comm]
      · simp [hwv, hne_s u hu, hne_s w hwv]
  -- Sum the incoming edge changes over u ≠ v by reindexing along d ↦ (w, oppDir d):
  have hsum_in :
      (∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4,
        if G.nbr u d = some v then
          ((if s' v ≠ s u then (1 : ℤ) else 0) - (if s v ≠ s u then 1 else 0))
        else 0) =
      ∑ d : Fin 4, match G.nbr v d with
        | some w => (if s' v ≠ s w then (1 : ℤ) else 0) - (if s v ≠ s w then 1 else 0)
        | none => 0 := by
    rw [Finset.sum_comm]
    -- Reindex d ↦ oppDir d on LHS
    have hopp : ∀ f : Fin 4 → ℤ, ∑ d : Fin 4, f d = ∑ d : Fin 4, f (oppDir d) := fun f => by
      simp [Fin.sum_univ_four, oppDir]; ring
    rw [hopp]
    apply Finset.sum_congr rfl
    intro d _
    cases hgd : G.nbr v d with
    | none =>
      apply Finset.sum_eq_zero
      intro u _
      have hno : G.nbr u (oppDir d) ≠ some v := by
        intro h
        have h' := (G.symm v u d).mpr (by simpa [oppDir] using h)
        rw [hgd] at h'; cases h'
      simp [hno]
    | some w =>
      have hwv : w ≠ v := fun hw => hloop v d (by rw [hgd, hw])
      rw [Finset.sum_eq_single w]
      · have hback : G.nbr w (oppDir d) = some v := by
          have := (G.symm v w d).mp hgd
          simpa [oppDir] using this
        simp [hback]
      · intro u _ huw
        have hno : G.nbr u (oppDir d) ≠ some v := by
          intro h
          have h' := (G.symm v u d).mpr (by simpa [oppDir] using h)
          rw [hgd] at h'
          exact huw (Option.some.inj h').symm
        simp [hno]
      · intro hw_not
        exact absurd (Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩) hw_not
  -- Now combine u = v and u ≠ v in ℤ!
  have htot_z : (totalEnergy G ext s' : ℤ) - (totalEnergy G ext s : ℤ) =
      2 * ∑ d : Fin 4,
        ((if s' v ≠ readNbr G ext s v d then (1 : ℤ) else 0) -
         (if s v ≠ readNbr G ext s v d then 1 else 0)) := by
    rw [hE s', hE s]
    push_cast
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hrest :
        (∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s' u d : ℤ)) -
        (∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s u d : ℤ)) =
        ∑ d : Fin 4, match G.nbr v d with
          | some w => (if s' v ≠ s w then (1 : ℤ) else 0) - (if s v ≠ s w then 1 else 0)
          | none => 0 := by
      rw [← Finset.sum_sub_distrib, ← hsum_in]
      apply Finset.sum_congr rfl
      intro u hu
      exact hdiff_u u (Finset.mem_erase.mp hu).1
    have hv_diff :
        (∑ d : Fin 4, (wt s' v d : ℤ)) - (∑ d : Fin 4, (wt s v d : ℤ)) =
        ∑ d : Fin 4, match G.nbr v d with
          | some w => (if s' v ≠ s w then (1 : ℤ) else 0) - (if s v ≠ s w then 1 else 0)
          | none => 2 * ((if s' v ≠ ext then (1 : ℤ) else 0) - (if s v ≠ ext then 1 else 0)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [wt]
      cases hgd : G.nbr v d with
      | none => dsimp; split_ifs <;> norm_num
      | some w =>
        have hwv : w ≠ v := fun hw => hloop v d (by rw [hgd, hw])
        dsimp
        rw [hne_s w hwv]
        split_ifs <;> norm_num
    have hcomb :
        (∑ d : Fin 4, (wt s' v d : ℤ) + ∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s' u d : ℤ)) -
        (∑ d : Fin 4, (wt s v d : ℤ) + ∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s u d : ℤ)) =
        ((∑ d : Fin 4, (wt s' v d : ℤ)) - (∑ d : Fin 4, (wt s v d : ℤ))) +
        ((∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s' u d : ℤ)) -
         (∑ u ∈ Finset.univ.erase v, ∑ d : Fin 4, (wt s u d : ℤ))) := by ring
    rw [hcomb, hv_diff, hrest, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    unfold readNbr
    cases G.nbr v d <;> ring
  -- Finally, since voteG G ext s v ≠ s v, at least 3 of the 4 readNbrs disagree with s v!
  have hmaj : (∑ d : Fin 4,
      ((if (!s v) ≠ readNbr G ext s v d then (1 : ℤ) else 0) -
       (if s v ≠ readNbr G ext s v d then 1 else 0))) ≤ -2 := by
    rw [Fin.sum_univ_four]
    unfold voteG at hflip
    generalize s v = o at hflip ⊢
    generalize readNbr G ext s v 0 = a at hflip ⊢
    generalize readNbr G ext s v 1 = b at hflip ⊢
    generalize readNbr G ext s v 2 = c at hflip ⊢
    generalize readNbr G ext s v 3 = d at hflip ⊢
    cases o <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [maj5] at hflip ⊢
  rw [hsv] at htot_z
  have hle : (totalEnergy G ext s' : ℤ) - (totalEnergy G ext s : ℤ) ≤ -4 := by linarith
  exact_mod_cast (show (totalEnergy G ext s' : ℤ) + 4 ≤ (totalEnergy G ext s : ℤ) by linarith)

end MO270761


/-!
# Module 2: Finite Bernoulli-clock product probability space, chronological path bound,
exact finite-sum integral formulas for `countLaw`/`ratioLaw`, and TV bridge to `OMA.S_mo_270761.run`.
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators
open OMA.S_mo_270761

/-! ## 1. Finite product Bernoulli weights -/

/-- Product Bernoulli(`p`) weight on a single-tick ring mask `r : V → Bool`. -/
def bernWeight {V : Type} [Fintype V] (p : ℝ) (r : V → Bool) : ℝ :=
  ∏ v : V, if r v then p else 1 - p

lemma bernWeight_nonneg {V : Type} [Fintype V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : V → Bool) : 0 ≤ bernWeight p r := by
  apply Finset.prod_nonneg
  intro v _
  split_ifs <;> linarith

lemma sum_bernWeight_eq_one {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) :
    ∑ r : V → Bool, bernWeight p r = 1 := by
  unfold bernWeight
  rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) => if b then p else 1 - p)]
  simp

/-- Marginalizing `bernWeight` over sites outside a subset `A : Finset V`. -/
lemma sum_bernWeight_filter_eqOn {V : Type} [Fintype V] [DecidableEq V]
    (p : ℝ) (A : Finset V) (r₀ : V → Bool) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => ∀ v ∈ A, r v = r₀ v), bernWeight p r =
      ∏ v ∈ A, if r₀ v then p else 1 - p := by
  let e : (V → Bool) ≃ ({v // v ∈ A} → Bool) × ({v // v ∉ A} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ A) (fun _ => Bool)
  rw [Finset.sum_filter]
  have hsplit : ∀ r : V → Bool,
      bernWeight p r =
        (∏ v : {v // v ∈ A}, if r v.1 then p else 1 - p) *
        (∏ v : {v // v ∉ A}, if r v.1 then p else 1 - p) := by
    intro r
    unfold bernWeight
    convert (Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ A)
      (fun v => if r v then p else 1 - p)).symm
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (f : {v // v ∈ A} → Bool) (g : {v // v ∉ A} → Bool),
      (if ∀ v ∈ A, e.symm (f, g) v = r₀ v then bernWeight p (e.symm (f, g)) else 0) =
      (if f = fun v => r₀ v.1 then ∏ v : {v // v ∈ A}, if f v then p else 1 - p else 0) *
      (∏ v : {v // v ∉ A}, if g v then p else 1 - p) := by
    intro f g
    have hcond : (∀ v ∈ A, e.symm (f, g) v = r₀ v) ↔ f = fun v => r₀ v.1 := by
      constructor
      · intro h; ext ⟨v, hv⟩; simpa [e, hv] using h v hv
      · intro h v hv; subst h; simp [e, hv]
    rw [hsplit (e.symm (f, g))]
    have hA : (∏ v : {v // v ∈ A}, if e.symm (f, g) v.1 then p else 1 - p) =
        ∏ v : {v // v ∈ A}, if f v then p else 1 - p := by
      apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _; simp [e, hv]
    have hAc : (∏ v : {v // v ∉ A}, if e.symm (f, g) v.1 then p else 1 - p) =
        ∏ v : {v // v ∉ A}, if g v then p else 1 - p := by
      apply Finset.prod_congr rfl; intro ⟨v, hv⟩ _; simp [e, hv]
    rw [hA, hAc]
    by_cases hf : f = fun v => r₀ v.1
    · rw [if_pos (hcond.mpr hf), if_pos hf]
    · rw [if_neg (fun hc => hf (hcond.mp hc)), if_neg hf, zero_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  have hgsum : ∑ g : {v // v ∉ A} → Bool, ∏ v : {v // v ∉ A}, (if g v then p else 1 - p) = 1 := by
    simpa [bernWeight] using sum_bernWeight_eq_one (V := {v // v ∉ A}) p
  simp_rw [hgsum, mul_one]
  rw [Finset.sum_ite_eq' Finset.univ (fun v : {v // v ∈ A} => r₀ v.1)]
  simp only [Finset.mem_univ, ↓reduceIte]
  exact Finset.prod_coe_sort A (fun v => if r₀ v then p else 1 - p)

lemma sum_bernWeight_site_true {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (v : V) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => r v = true), bernWeight p r = p := by
  simpa using sum_bernWeight_filter_eqOn p {v} (fun _ => true)

lemma sum_bernWeight_pair_true {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) {u v : V}
    (huv : u ≠ v) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => r u = true ∧ r v = true), bernWeight p r =
      p ^ 2 := by
  have h := sum_bernWeight_filter_eqOn p {u, v} (fun _ => true)
  have hfilt :
      Finset.univ.filter (fun r : V → Bool => ∀ w ∈ ({u, v} : Finset V), r w = true) =
      Finset.univ.filter (fun r : V → Bool => r u = true ∧ r v = true) := by
    ext r; simp
  rw [hfilt] at h
  rw [h, Finset.prod_pair huv]
  simp [sq]

lemma sum_bernWeight_none_in {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (A : Finset V) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => ∀ v ∈ A, r v = false), bernWeight p r =
      (1 - p) ^ A.card := by
  simpa using sum_bernWeight_filter_eqOn p A (fun _ => false)

lemma sum_bernWeight_only_one_in {V : Type} [Fintype V] [DecidableEq V] (p : ℝ)
    (A : Finset V) {v : V} (hv : v ∈ A) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => ∀ u ∈ A, r u = decide (u = v)),
      bernWeight p r = p * (1 - p) ^ (A.card - 1) := by
  have h := sum_bernWeight_filter_eqOn p A (fun u => decide (u = v))
  rw [h, ← Finset.mul_prod_erase A _ hv]
  simp only [decide_true, ↓reduceIte]
  congr 1
  have hrest : ∏ u ∈ A.erase v, (if decide (u = v) then p else 1 - p) =
      ∏ _u ∈ A.erase v, (1 - p) := by
    apply Finset.prod_congr rfl
    intro u hu
    simp [(Finset.mem_erase.mp hu).1]
  rw [hrest, Finset.prod_const, Finset.card_erase_of_mem hv]

lemma sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hint : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg (fun b _ => hf b)
    linarith

lemma sum_bernWeight_multi_le {V : Type} [Fintype V] [DecidableEq V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset V) :
    ∑ r ∈ Finset.univ.filter (fun r : V → Bool => 2 ≤ (A.filter (fun v => r v = true)).card),
      bernWeight p r ≤ (A.card : ℝ) ^ 2 * p ^ 2 := by
  let S := Finset.univ.filter (fun r : V → Bool => 2 ≤ (A.filter (fun v => r v = true)).card)
  let pairs := A.offDiag
  have hsub : S ⊆ pairs.biUnion (fun uv =>
      Finset.univ.filter (fun r : V → Bool => r uv.1 = true ∧ r uv.2 = true)) := by
    intro r hr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (A.filter (fun v => r v = true)).card)
    simp only [Finset.mem_filter] at hu hv
    exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu.1, hv.1, huv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hu.2, hv.2⟩⟩
  calc
    ∑ r ∈ S, bernWeight p r
        ≤ ∑ r ∈ pairs.biUnion (fun uv =>
            Finset.univ.filter (fun r : V → Bool => r uv.1 = true ∧ r uv.2 = true)),
            bernWeight p r :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => bernWeight_nonneg hp0 hp1 r)
    _ ≤ ∑ uv ∈ pairs, ∑ r ∈ Finset.univ.filter (fun r : V → Bool => r uv.1 = true ∧ r uv.2 = true),
            bernWeight p r :=
          sum_biUnion_le pairs _ _ (bernWeight_nonneg hp0 hp1)
    _ = ∑ _uv ∈ pairs, p ^ 2 := by
          apply Finset.sum_congr rfl
          intro uv huv
          exact sum_bernWeight_pair_true p (Finset.mem_offDiag.mp huv).2.2
    _ = (pairs.card : ℝ) * p ^ 2 := by simp
    _ ≤ (A.card : ℝ) ^ 2 * p ^ 2 := by
          have hcard : pairs.card ≤ A.card ^ 2 := by
            have hoff : pairs ⊆ A ×ˢ A := fun x hx =>
              Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hx).1, (Finset.mem_offDiag.mp hx).2.1⟩
            calc pairs.card ≤ (A ×ˢ A).card := Finset.card_le_card hoff
              _ = A.card * A.card := Finset.card_product A A
              _ = A.card ^ 2 := (sq A.card).symm
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg p)

/-! ## 2. Multi-tick clock product weight `clockWeight` -/

def clockWeight {V : Type} [Fintype V] (p : ℝ) (K : ℕ) (ω : Fin K → V → Bool) : ℝ :=
  ∏ t : Fin K, bernWeight p (ω t)

lemma clockWeight_nonneg {V : Type} [Fintype V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : ℕ) (ω : Fin K → V → Bool) : 0 ≤ clockWeight p K ω :=
  Finset.prod_nonneg (fun t _ => bernWeight_nonneg hp0 hp1 (ω t))

lemma sum_clockWeight_eq_one {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ) :
    ∑ ω : Fin K → V → Bool, clockWeight p K ω = 1 := by
  unfold clockWeight
  rw [← Fintype.prod_sum (fun (_ : Fin K) (r : V → Bool) => bernWeight p r)]
  simp [sum_bernWeight_eq_one]

lemma sum_clockWeight_succ {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ)
    (f : (Fin (K + 1) → V → Bool) → ℝ) :
    ∑ ω : Fin (K + 1) → V → Bool, clockWeight p (K + 1) ω * f ω =
    ∑ r : V → Bool, bernWeight p r *
      ∑ ω' : Fin K → V → Bool, clockWeight p K ω' * f (Fin.cons r ω') := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (K + 1) => V → Bool))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω' _
  change clockWeight p (K + 1) (Fin.cons r ω') * f (Fin.cons r ω') =
    bernWeight p r * (clockWeight p K ω' * f (Fin.cons r ω'))
  simp only [clockWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

lemma sum_clockWeight_distinct_ticks {V : Type} [Fintype V] [DecidableEq V]
    (p : ℝ) (K : ℕ) (S : Finset (Fin K)) (u : Fin K → V) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (u t) = true),
      clockWeight p K ω = p ^ S.card := by
  let P (t : Fin K) (r : V → Bool) : ℝ :=
    if t ∈ S then (if r (u t) = true then bernWeight p r else 0) else bernWeight p r
  have h1 :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (u t) = true),
        clockWeight p K ω =
      ∑ ω : Fin K → V → Bool, ∏ t : Fin K, P t (ω t) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : ∀ t ∈ S, ω t (u t) = true
    · rw [if_pos h]
      unfold clockWeight
      apply Finset.prod_congr rfl
      intro t _
      dsimp only [P]
      split_ifs with ht htu
      · rfl
      · exact absurd (h t ht) htu
      · rfl
    · rw [if_neg h]
      push Not at h
      obtain ⟨t, htS, htu⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      simp [P, htS, htu]
  rw [h1, ← Fintype.prod_sum P]
  have hfactor : ∀ t : Fin K, ∑ r : V → Bool, P t r = if t ∈ S then p else 1 := by
    intro t
    dsimp only [P]
    split_ifs with ht
    · rw [← Finset.sum_filter]
      exact sum_bernWeight_site_true p (u t)
    · exact sum_bernWeight_eq_one p
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  simp

lemma sum_clockWeight_no_ring_site {V : Type} [Fintype V] [DecidableEq V]
    (p : ℝ) (K : ℕ) (S : Finset (Fin K)) (v : V) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t v = false),
      clockWeight p K ω = (1 - p) ^ S.card := by
  let P (t : Fin K) (r : V → Bool) : ℝ :=
    if t ∈ S then (if r v = false then bernWeight p r else 0) else bernWeight p r
  have h1 :
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t v = false),
        clockWeight p K ω =
      ∑ ω : Fin K → V → Bool, ∏ t : Fin K, P t (ω t) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : ∀ t ∈ S, ω t v = false
    · rw [if_pos h]
      unfold clockWeight
      apply Finset.prod_congr rfl
      intro t _
      dsimp only [P]
      split_ifs with ht htv
      · rfl
      · exact absurd (h t ht) htv
      · rfl
    · rw [if_neg h]
      push Not at h
      obtain ⟨t, htS, htv⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ t)
      simp [P, htS, htv]
  rw [h1, ← Fintype.prod_sum P]
  have hfactor : ∀ t : Fin K, ∑ r : V → Bool, P t r = if t ∈ S then 1 - p else 1 := by
    intro t
    dsimp only [P]
    split_ifs with ht
    · rw [← Finset.sum_filter]
      simpa using sum_bernWeight_none_in p {v}
    · exact sum_bernWeight_eq_one p
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 1
  simp

/-! ## 3. Chronological path bound (zero Poisson machinery!) -/

/-- Follow a sequence of directions `dirs : Fin D → Fin 4` starting from `v₀` in `G`.
Returns `none` if the walk ever exits the graph. -/
def walkVertex {V : Type} (G : GridGraph V) (v₀ : V) : List (Fin 4) → Option V
  | [] => some v₀
  | d :: ds => (walkVertex G v₀ ds).bind (fun u => G.nbr u d)

/-- `HasChronoPath G K D ω v₀` holds if there exist a `D`-element set of ticks `S ⊆ Fin K`
and a walk of `D` axial steps from `v₀` such that the `i`-th vertex along the walk
rings at the `i`-th tick of `S` (ordered in increasing time). -/
def HasChronoPath {V : Type} (G : GridGraph V) (K D : ℕ) (ω : Fin K → V → Bool) (v₀ : V) : Prop :=
  ∃ (S : Finset (Fin K)) (hS : S.card = D) (dirs : Fin D → Fin 4),
    ∀ i : Fin D, ∃ u : V,
      walkVertex G v₀ ((List.ofFn dirs).take i.val) = some u ∧
      ω (S.orderEmbOfFin hS i) u = true

open scoped Classical in
lemma prob_chrono_path_le {V : Type} [Fintype V] [DecidableEq V]
    (G : GridGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K D : ℕ) (v₀ : V) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => HasChronoPath G K D ω v₀),
      clockWeight p K ω ≤ (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D := by
  let E := Finset.univ.filter (fun ω : Fin K → V → Bool => HasChronoPath G K D ω v₀)
  let sets := (Finset.univ : Finset (Fin K)).powersetCard D
  let idx := sets ×ˢ (Finset.univ : Finset (Fin D → Fin 4))
  let cell (sd : Finset (Fin K) × (Fin D → Fin 4)) : Finset (Fin K → V → Bool) :=
    if hS : sd.1.card = D then
      Finset.univ.filter (fun ω =>
        ∀ i : Fin D, ∃ u : V,
          walkVertex G v₀ ((List.ofFn sd.2).take i.val) = some u ∧
          ω (sd.1.orderEmbOfFin hS i) u = true)
    else ∅
  have hsub : E ⊆ idx.biUnion cell := by
    intro ω hω
    have hω' : HasChronoPath G K D ω v₀ := (Finset.mem_filter.mp hω).2
    obtain ⟨S, hS, dirs, h⟩ := hω'
    refine Finset.mem_biUnion.mpr ⟨(S, dirs), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩,
        Finset.mem_univ dirs⟩
    · simp only [cell, hS, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
  have hcell_le : ∀ sd ∈ idx, ∑ ω ∈ cell sd, clockWeight p K ω ≤ p ^ D := by
    intro ⟨S, dirs⟩ hsd
    have hS : S.card = D := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hsd).1).2
    simp only [cell, hS, ↓reduceDIte]
    by_cases hall : ∀ i : Fin D, (walkVertex G v₀ ((List.ofFn dirs).take i.val)).isSome
    · let uFun : Fin K → V := fun t =>
        if ht : t ∈ S then
          (walkVertex G v₀ ((List.ofFn dirs).take ((S.orderIsoOfFin hS).symm ⟨t, ht⟩).val)).get
            (hall _)
        else v₀
      have hsub_u :
          Finset.univ.filter (fun ω : Fin K → V → Bool =>
            ∀ i : Fin D, ∃ u : V,
              walkVertex G v₀ ((List.ofFn dirs).take i.val) = some u ∧
              ω (S.orderEmbOfFin hS i) u = true) ⊆
          Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (uFun t) = true) := by
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        intro t ht
        let i : Fin D := (S.orderIsoOfFin hS).symm ⟨t, ht⟩
        obtain ⟨u, hu, hring⟩ := hω i
        have ht_eq : S.orderEmbOfFin hS i = t := by
          change ((S.orderIsoOfFin hS) ((S.orderIsoOfFin hS).symm ⟨t, ht⟩) : Fin K) = t
          simp
        have hu_eq : uFun t = u := by
          simp only [uFun, ht, ↓reduceDIte]
          change (walkVertex G v₀ ((List.ofFn dirs).take i.val)).get _ = u
          simp [hu]
        rw [hu_eq, ← ht_eq]
        exact hring
      calc
        _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (uFun t) = true),
              clockWeight p K ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_u
              (fun ω _ _ => clockWeight_nonneg hp0 hp1 K ω)
        _ = p ^ S.card := sum_clockWeight_distinct_ticks p K S uFun
        _ = p ^ D := by rw [hS]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hemp :
          Finset.univ.filter (fun ω : Fin K → V → Bool =>
            ∀ j : Fin D, ∃ u : V,
              walkVertex G v₀ ((List.ofFn dirs).take j.val) = some u ∧
              ω (S.orderEmbOfFin hS j) u = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _ h
        obtain ⟨u, hu, _⟩ := h i
        simp [hu] at hi
      rw [hemp, Finset.sum_empty]
      exact pow_nonneg hp0 D
  calc
    ∑ ω ∈ E, clockWeight p K ω
        ≤ ∑ ω ∈ idx.biUnion cell, clockWeight p K ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => clockWeight_nonneg hp0 hp1 K ω)
    _ ≤ ∑ sd ∈ idx, ∑ ω ∈ cell sd, clockWeight p K ω :=
          sum_biUnion_le idx cell _ (clockWeight_nonneg hp0 hp1 K)
    _ ≤ ∑ _sd ∈ idx, p ^ D := Finset.sum_le_sum hcell_le
    _ = (idx.card : ℝ) * p ^ D := by simp
    _ = (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D := by
          have hcard : idx.card = Nat.choose K D * 4 ^ D := by
            simp [idx, sets, Finset.card_product, Finset.card_powersetCard, Fintype.card_fin]
          rw [hcard]
          push_cast
          ring

open scoped Classical in
lemma chrono_path_factorial_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : GridGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K D : ℕ) (v₀ : V) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => HasChronoPath G K D ω v₀),
      clockWeight p K ω ≤ (4 * (K : ℝ) * p) ^ D / (Nat.factorial D : ℝ) := by
  refine (prob_chrono_path_le G hp0 hp1 K D v₀).trans ?_
  have hch : (Nat.choose K D : ℝ) * (Nat.factorial D : ℝ) ≤ (K : ℝ) ^ D := by
    have hnat : Nat.choose K D * Nat.factorial D ≤ K ^ D := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow K D
    exact_mod_cast hnat
  have hfac : (0 : ℝ) < (Nat.factorial D : ℝ) := by exact_mod_cast Nat.factorial_pos D
  rw [le_div_iff₀ hfac]
  calc
    (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D * (Nat.factorial D : ℝ)
        = (4 : ℝ) ^ D * p ^ D * ((Nat.choose K D : ℝ) * (Nat.factorial D : ℝ)) := by ring
    _ ≤ (4 : ℝ) ^ D * p ^ D * (K : ℝ) ^ D :=
        mul_le_mul_of_nonneg_left hch (by positivity)
    _ = (4 * (K : ℝ) * p) ^ D := by ring

/-! ## 4. Exact TV bridge from `execFin` to `OMA.S_mo_270761.run` -/

/-- Execute `K` ticks `ω : Fin K → V → Bool` starting from state `s`. -/
def execFin {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) {K : ℕ} (ω : Fin K → V → Bool) : V → Bool :=
  execList G ext s (List.ofFn ω)

lemma execFin_zero {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) (ω : Fin 0 → V → Bool) :
    execFin G ext s ω = s := rfl

lemma execFin_cons {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) {K : ℕ} (r : V → Bool) (ω' : Fin K → V → Bool) :
    execFin G ext s (Fin.cons r ω') = execFin G ext (stepClocks G ext s r) ω' := by
  simp [execFin, List.ofFn_succ, execList]

/-- Probability distribution of `execFin` over terminal states `t : State n`. -/
def execProb (n : ℕ) (p : ℝ) (K : ℕ) (s t : State n) : ℝ :=
  ∑ ω : Fin K → Site n → Bool,
    clockWeight p K ω * (if execFin (torusGraph n) false s ω = t then 1 else 0)

lemma execProb_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : ℕ) (s t : State n) : 0 ≤ execProb n p K s t := by
  apply Finset.sum_nonneg
  intro ω _
  have := clockWeight_nonneg hp0 hp1 K ω
  split_ifs <;> linarith

lemma sum_execProb_eq_one (n : ℕ) (p : ℝ) (K : ℕ) (s : State n) :
    ∑ t : State n, execProb n p K s t = 1 := by
  unfold execProb
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]
  exact sum_clockWeight_eq_one p K

/-- If no active site of `s` rings in mask `r`, `stepClocks` leaves `s` unchanged! -/
lemma stepClocks_eq_self_of_no_active (n : ℕ) (s : State n) (r : Site n → Bool)
    (h : ∀ v, vote s v ≠ s v → r v = false) :
    stepClocks (torusGraph n) false s r = s := by
  ext v
  unfold stepClocks
  rw [voteG_torusGraph]
  by_cases hv : vote s v = s v
  · split_ifs <;> [exact hv; rfl]
  · rw [h v hv]; rfl

/-- If ONLY `v` among active sites of `s` rings in mask `r`, `stepClocks` equals `Function.update s v (vote s v)`! -/
lemma stepClocks_eq_update_of_only_active (n : ℕ) (s : State n) (r : Site n → Bool)
    (v : Site n) (h : ∀ u, vote s u ≠ s u → r u = decide (u = v)) :
    stepClocks (torusGraph n) false s r = Function.update s v (vote s v) := by
  ext u
  unfold stepClocks
  rw [voteG_torusGraph]
  by_cases huv : u = v
  · subst huv
    by_cases hv : vote s u = s u
    · simp [hv]
    · simp [h u hv]
  · simp only [Function.update_of_ne huv]
    by_cases hu : vote s u = s u
    · split_ifs <;> [exact hu; rfl]
    · simp [h u hu, huv]

/-- If `s` is already frozen (`∀ v, vote s v = s v`), `run k s = PMF.pure s` and `execProb n p K s t = if s = t then 1 else 0`. -/
lemma run_eq_pure_of_frozen (n : ℕ) (k : ℕ) (s : State n) (hf : ∀ v, vote s v = s v) :
    run k s = PMF.pure s := by
  induction k with
  | zero => rfl
  | succ k _ =>
    unfold run
    have hemp : (Finset.univ.filter (fun v : Site n => vote s v ≠ s v)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _ hne; exact hne (hf v)
    simp [hemp]

lemma execFin_eq_self_of_frozen (n : ℕ) (s : State n) (hf : ∀ v, vote s v = s v)
    {K : ℕ} (ω : Fin K → Site n → Bool) :
    execFin (torusGraph n) false s ω = s := by
  induction K with
  | zero => rfl
  | succ K ih =>
    have hcons : ω = Fin.cons (ω 0) (fun i => ω i.succ) := (Fin.cons_self_tail ω).symm
    rw [hcons, execFin_cons, stepClocks_eq_self_of_no_active n s (ω 0) (fun v hv => (hv (hf v)).elim)]
    exact ih _

/-- One-step decomposition of `execProb n p (K + 1) s t` when `s` has active set `A`! -/
lemma execProb_succ (n : ℕ) (p : ℝ) (K : ℕ) (s t : State n) :
    execProb n p (K + 1) s t =
      ∑ r : Site n → Bool, bernWeight p r * execProb n p K (stepClocks (torusGraph n) false s r) t := by
  unfold execProb
  rw [sum_clockWeight_succ]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro ω' _
  rw [execFin_cons]

/-- Total variation distance between two probability distributions on `State n`. -/
def tvDist (n : ℕ) (P Q : State n → ℝ) : ℝ :=
  ∑ t : State n, |P t - Q t|

lemma tvDist_le_two (n : ℕ) {P Q : State n → ℝ}
    (hP0 : ∀ t, 0 ≤ P t) (hP1 : ∑ t, P t = 1)
    (hQ0 : ∀ t, 0 ≤ Q t) (hQ1 : ∑ t, Q t = 1) :
    tvDist n P Q ≤ 2 := by
  calc
    ∑ t : State n, |P t - Q t|
        ≤ ∑ t : State n, (P t + Q t) := by
          apply Finset.sum_le_sum; intro t _
          have := hP0 t; have := hQ0 t
          rw [abs_le]; constructor <;> linarith
    _ = ∑ t, P t + ∑ t, Q t := Finset.sum_add_distrib
    _ = 2 := by rw [hP1, hQ1]; norm_num

set_option maxHeartbeats 800000 in
/-- **EXACT BRIDGE THEOREM**: For any fuel `k : ℕ`, any `s : State n` with `totalEnergy ≤ 4 * k`,
any `0 < p < 1`, any block length `L_blk : ℕ`, and any `K ≥ k * L_blk`:
`tvDist n (execProb n p K s) (fun t => (run k s t).toReal) ≤ 2 * K * N^2 * p^2 + 2 * k * (1 - p)^L_blk`,
where `N = (n + 3)^2`! -/
theorem bridge_tv (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L_blk : ℕ) :
    ∀ (k : ℕ) (s : State n),
      totalEnergy (torusGraph n) false s ≤ 4 * k →
      ∀ K : ℕ, k * L_blk ≤ K →
        tvDist n (execProb n p K s) (fun t => (run k s t).toReal) ≤
          2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
          2 * (k : ℝ) * (1 - p) ^ L_blk := by
  let N := (n + 3) ^ 2
  have hcardSite : Fintype.card (Site n) = N := by
    simp [Site, N, Fintype.card_prod, Fintype.card_fin, sq]
  -- Helper: `run k s` sums to 1 in `.toReal`.
  have hrun_sum : ∀ (k : ℕ) (s : State n), ∑ t : State n, (run k s t).toReal = 1 := by
    intro k s
    have hts := (run k s).tsum_coe
    rw [tsum_fintype] at hts
    have hne : ∀ t : State n, run k s t ≠ ⊤ := fun t => PMF.apply_ne_top (run k s) t
    have h1 : (∑ t : State n, (run k s t).toReal) = (∑ t : State n, run k s t).toReal :=
      (ENNReal.toReal_sum (fun t _ => hne t)).symm
    rw [h1, hts]; simp
  intro k
  induction k with
  | zero =>
    intro s hE K _
    -- totalEnergy ≤ 0 implies frozen!
    have hfrozen : ∀ v : Site n, vote s v = s v := by
      intro v
      by_contra hne
      have hdrop := totalEnergy_flip_lt (torusGraph n) (torusGraph_no_self n) false s v
        (by rw [voteG_torusGraph]; exact hne)
      omega
    have htv0 : tvDist n (execProb n p K s) (fun t => (run 0 s t).toReal) = 0 := by
      unfold tvDist
      apply Finset.sum_eq_zero
      intro t _
      have hex : execProb n p K s t = if s = t then 1 else 0 := by
        unfold execProb
        simp_rw [execFin_eq_self_of_frozen n s hfrozen]
        split_ifs
        · simpa using sum_clockWeight_eq_one (V := Site n) p K
        · simp
      have hru : (run 0 s t).toReal = if s = t then 1 else 0 := by
        simp only [run, PMF.pure_apply, eq_comm]
        split_ifs <;> simp
      dsimp only
      rw [hex, hru, sub_self, abs_zero]
    rw [htv0]
    positivity
  | succ k ih =>
    intro s hE K hK
    let A := Finset.univ.filter (fun v : Site n => vote s v ≠ s v)
    by_cases hA : A.Nonempty
    · -- Non-frozen case: prove by inner induction on `L ≤ L_blk` (ticks left in current block)
      -- Wait: even cleaner! Prove by induction on `m : ℕ` (with `m ≤ L_blk` and `k * L_blk + m ≤ K`)
      -- Wait: direct induction on `m` for `K = K_rem + m` where `K_rem ≥ k * L_blk`:
      have hstep_gen :
          ∀ (m K_rem : ℕ), k * L_blk ≤ K_rem →
            tvDist n (execProb n p (K_rem + m) s) (fun t => (run (k + 1) s t).toReal) ≤
              2 * ((K_rem + m : ℕ) : ℝ) * (N : ℝ) ^ 2 * p ^ 2 +
              2 * (k : ℝ) * (1 - p) ^ L_blk +
              2 * (1 - p) ^ m := by
        intro m
        induction m with
        | zero =>
          intro K_rem _
          simp only [Nat.add_zero, pow_zero, mul_one]
          have h2 : tvDist n (execProb n p K_rem s) (fun t => (run (k + 1) s t).toReal) ≤ 2 :=
            tvDist_le_two n (execProb_nonneg n hp0 hp1 K_rem s) (sum_execProb_eq_one n p K_rem s)
              (fun t => ENNReal.toReal_nonneg) (hrun_sum (k + 1) s)
          have hpos1 : 0 ≤ 2 * (K_rem : ℝ) * (N : ℝ) ^ 2 * p ^ 2 := by positivity
          have hpos2 : 0 ≤ 2 * (k : ℝ) * (1 - p) ^ L_blk := by
            have : 0 ≤ 1 - p := by linarith
            positivity
          linarith
        | succ m ihm =>
          intro K_rem hKrem
          rw [show K_rem + (m + 1) = (K_rem + m) + 1 by omega]
          -- Partition `r : Site n → Bool` into:
          -- R0: no active site rings; R1(v): only v ∈ A rings; Rm: ≥ 2 active sites ring!
          let R0 := Finset.univ.filter (fun r : Site n → Bool => ∀ v ∈ A, r v = false)
          let R1 (v : Site n) := Finset.univ.filter (fun r : Site n → Bool => ∀ u ∈ A, r u = decide (u = v))
          let Rm := Finset.univ.filter (fun r : Site n → Bool => 2 ≤ (A.filter (fun v => r v = true)).card)
          -- Show every `r` lies in exactly one of R0, R1(v) (v ∈ A), Rm:
          have hcard_part : ∀ r : Site n → Bool,
              (r ∈ R0) ∨ (∃ v ∈ A, r ∈ R1 v) ∨ (r ∈ Rm) := by
            intro r
            have hc := Nat.lt_trichotomy (A.filter (fun v => r v = true)).card 1
            rcases hc with h0 | h1 | h2
            · left
              have hemp : A.filter (fun v => r v = true) = ∅ :=
                Finset.card_eq_zero.mp (by omega)
              simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and]
              intro v hv
              cases hrv : r v with
              | false => rfl
              | true =>
                have : v ∈ A.filter (fun v => r v = true) := Finset.mem_filter.mpr ⟨hv, hrv⟩
                rw [hemp] at this; simp at this
            · right; left
              obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
              have hv_mem : v ∈ A.filter (fun v => r v = true) := by rw [hv_eq]; simp
              have hvA : v ∈ A := (Finset.mem_filter.mp hv_mem).1
              refine ⟨v, hvA, ?_⟩
              simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and]
              intro u hu
              by_cases huv : u = v
              · subst huv; simp [(Finset.mem_filter.mp hv_mem).2]
              · simp only [huv, decide_false]
                cases hru : r u with
                | false => rfl
                | true =>
                  have : u ∈ A.filter (fun v => r v = true) := Finset.mem_filter.mpr ⟨hu, hru⟩
                  rw [hv_eq, Finset.mem_singleton] at this
                  exact absurd this huv
            · right; right
              simp only [Rm, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
          -- Exact probability formulas for R0 and R1(v):
          have hP0 : ∑ r ∈ R0, bernWeight p r = (1 - p) ^ A.card :=
            sum_bernWeight_none_in p A
          have hP1 : ∀ v ∈ A, ∑ r ∈ R1 v, bernWeight p r = p * (1 - p) ^ (A.card - 1) :=
            fun v hv => sum_bernWeight_only_one_in p A hv
          have hPm : ∑ r ∈ Rm, bernWeight p r ≤ (A.card : ℝ) ^ 2 * p ^ 2 :=
            sum_bernWeight_multi_le hp0 hp1 A
          have hA_le_N : A.card ≤ N := by
            rw [← hcardSite]
            exact Finset.card_le_univ A
          have hA_pos : 1 ≤ A.card := Finset.one_le_card.mpr hA
          -- Exact `run (k + 1) s t` formula: average over `v ∈ A` of `run k (update s v (vote s v)) t`!
          have hrun_succ : ∀ t : State n,
              (run (k + 1) s t).toReal =
                (A.card : ℝ)⁻¹ * ∑ v ∈ A, (run k (Function.update s v (vote s v)) t).toReal := by
            intro t
            have hdef : run (k + 1) s = (PMF.uniformOfFinset A hA).bind
                (fun v => run k (Function.update s v (vote s v))) := by
              rw [run]
              simp only [A, hA, ↓reduceDIte]
            rw [hdef, PMF.bind_apply, tsum_fintype]
            rw [ENNReal.toReal_sum (fun v _ => ENNReal.mul_ne_top
              (PMF.apply_ne_top _ v) (PMF.apply_ne_top _ t))]
            simp_rw [ENNReal.toReal_mul]
            have hsum_eq :
                ∑ v : Site n, (PMF.uniformOfFinset A hA v).toReal *
                  (run k (Function.update s v (vote s v)) t).toReal =
                ∑ v : Site n,
                  if v ∈ A then (A.card : ℝ)⁻¹ * (run k (Function.update s v (vote s v)) t).toReal else 0 := by
              apply Finset.sum_congr rfl
              intro v _
              rw [PMF.uniformOfFinset_apply]
              by_cases hv : v ∈ A
              · rw [if_pos hv, if_pos hv, ENNReal.toReal_inv, ENNReal.toReal_natCast]
              · rw [if_neg hv, if_neg hv, ENNReal.toReal_zero, zero_mul]
            rw [hsum_eq, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              ← Finset.mul_sum]
          let q0 : ℝ := (1 - p) ^ A.card
          let q1 : ℝ := (A.card : ℝ) * (p * (1 - p) ^ (A.card - 1))
          let qm : ℝ := ∑ r ∈ Rm, bernWeight p r
          -- Split `∑ r : Site n → Bool, bernWeight p r * g r` over `R0`, `R1 v`, `Rm`!
          have hsplit_sum : ∀ g : (Site n → Bool) → ℝ,
              ∑ r : Site n → Bool, bernWeight p r * g r =
                (∑ r ∈ R0, bernWeight p r * g r) +
                (∑ v ∈ A, ∑ r ∈ R1 v, bernWeight p r * g r) +
                (∑ r ∈ Rm, bernWeight p r * g r) := by
            intro g
            -- Disjointness of R0, R1 v, Rm:
            have hd01 : ∀ v ∈ A, Disjoint R0 (R1 v) := by
              intro v hv
              rw [Finset.disjoint_left]
              intro r hr0 hr1
              have h1 := (Finset.mem_filter.mp hr0).2 v hv
              have h2 := (Finset.mem_filter.mp hr1).2 v hv
              simp [h1] at h2
            have hd0m : Disjoint R0 Rm := by
              rw [Finset.disjoint_left]
              intro r hr0 hrm
              have h0 := (Finset.mem_filter.mp hr0).2
              have hm := (Finset.mem_filter.mp hrm).2
              have hemp : A.filter (fun v => r v = true) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro v hv hrv; rw [h0 v hv] at hrv; cases hrv
              rw [hemp] at hm; simp at hm
            have hd1m : ∀ v ∈ A, Disjoint (R1 v) Rm := by
              intro v hv
              rw [Finset.disjoint_left]
              intro r hr1 hrm
              have h1 := (Finset.mem_filter.mp hr1).2
              have hm := (Finset.mem_filter.mp hrm).2
              have hsub : A.filter (fun u => r u = true) ⊆ {v} := by
                intro u hu
                simp only [Finset.mem_filter] at hu
                rw [h1 u hu.1] at hu
                simp [Finset.mem_singleton] at hu ⊢
                exact hu.2
              have hc := Finset.card_le_card hsub
              simp at hc; omega
            have hd11 : (A : Set (Site n)).PairwiseDisjoint R1 := by
              intro v hv w hw hvw
              change Disjoint (R1 v) (R1 w)
              rw [Finset.disjoint_left]
              intro r hrv hrw
              have h1 := (Finset.mem_filter.mp hrv).2 v hv
              have h2 := (Finset.mem_filter.mp hrw).2 v hv
              simp [hvw] at h1 h2; rw [h1] at h2; cases h2
            have huniv : (Finset.univ : Finset (Site n → Bool)) = R0 ∪ A.biUnion R1 ∪ Rm := by
              ext r
              simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_iff]
              rcases hcard_part r with h | ⟨v, hv, h⟩ | h
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr ⟨v, hv, h⟩)
              · exact Or.inr h
            have hd_0_bi : Disjoint R0 (A.biUnion R1) := by
              rw [Finset.disjoint_left]
              intro r hr0 hrbi
              obtain ⟨v, hv, hrv⟩ := Finset.mem_biUnion.mp hrbi
              exact Finset.disjoint_left.mp (hd01 v hv) hr0 hrv
            have hd_01_m : Disjoint (R0 ∪ A.biUnion R1) Rm := by
              rw [Finset.disjoint_left]
              intro r hr01 hrm
              rcases Finset.mem_union.mp hr01 with hr0 | hrbi
              · exact Finset.disjoint_left.mp hd0m hr0 hrm
              · obtain ⟨v, hv, hrv⟩ := Finset.mem_biUnion.mp hrbi
                exact Finset.disjoint_left.mp (hd1m v hv) hrv hrm
            rw [huniv, Finset.sum_union hd_01_m, Finset.sum_union hd_0_bi,
                Finset.sum_biUnion hd11]
          have hq_sum : q0 + q1 + qm = 1 := by
            have h := hsplit_sum (fun _ => 1)
            simp only [mul_one] at h
            rw [sum_bernWeight_eq_one, hP0] at h
            have h1 : ∑ v ∈ A, ∑ r ∈ R1 v, bernWeight p r = q1 := by
              calc
                ∑ v ∈ A, ∑ r ∈ R1 v, bernWeight p r
                    = ∑ _v ∈ A, p * (1 - p) ^ (A.card - 1) := Finset.sum_congr rfl hP1
                _ = q1 := by simp [q1]
            rw [h1] at h
            exact h.symm
          -- Now evaluate `execProb n p ((K_rem + m) + 1) s t` using `hsplit_sum`:
          have hex_split : ∀ t : State n,
              execProb n p ((K_rem + m) + 1) s t =
                q0 * execProb n p (K_rem + m) s t +
                q1 * ((A.card : ℝ)⁻¹ * ∑ v ∈ A, execProb n p (K_rem + m) (Function.update s v (vote s v)) t) +
                ∑ r ∈ Rm, bernWeight p r * execProb n p (K_rem + m) (stepClocks (torusGraph n) false s r) t := by
            intro t
            rw [execProb_succ, hsplit_sum]
            congr 1
            congr 1
            · -- R0 term
              have h0 : ∀ r ∈ R0,
                  bernWeight p r * execProb n p (K_rem + m) (stepClocks (torusGraph n) false s r) t =
                  bernWeight p r * execProb n p (K_rem + m) s t := by
                intro r hr
                rw [stepClocks_eq_self_of_no_active n s r (fun v hv =>
                  (Finset.mem_filter.mp hr).2 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))]
              rw [Finset.sum_congr rfl h0, ← Finset.sum_mul, hP0]
            · -- R1 term
              have h1 : ∀ v ∈ A,
                  ∑ r ∈ R1 v, bernWeight p r * execProb n p (K_rem + m) (stepClocks (torusGraph n) false s r) t =
                  (p * (1 - p) ^ (A.card - 1)) * execProb n p (K_rem + m) (Function.update s v (vote s v)) t := by
                intro v hv
                have hv' : ∀ r ∈ R1 v,
                    bernWeight p r * execProb n p (K_rem + m) (stepClocks (torusGraph n) false s r) t =
                    bernWeight p r * execProb n p (K_rem + m) (Function.update s v (vote s v)) t := by
                  intro r hr
                  rw [stepClocks_eq_update_of_only_active n s r v (fun u hu =>
                    (Finset.mem_filter.mp hr).2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩))]
                rw [Finset.sum_congr rfl hv', ← Finset.sum_mul, hP1 v hv]
              rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
              have hA0 : (A.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : A.card ≠ 0)
              dsimp only [q1]
              field_simp [hA0]
          -- Now apply triangle inequality across the convex combination `q0 + q1 + qm = 1`!
          have hq0_nn : 0 ≤ q0 := pow_nonneg (by linarith) _
          have hq1_nn : 0 ≤ q1 := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp0 (pow_nonneg (by linarith) _))
          have htv_tri :
              tvDist n (execProb n p ((K_rem + m) + 1) s) (fun t => (run (k + 1) s t).toReal) ≤
                q0 * tvDist n (execProb n p (K_rem + m) s) (fun t => (run (k + 1) s t).toReal) +
                q1 * ((A.card : ℝ)⁻¹ * ∑ v ∈ A,
                  tvDist n (execProb n p (K_rem + m) (Function.update s v (vote s v)))
                    (fun t => (run k (Function.update s v (vote s v)) t).toReal)) +
                2 * qm := by
            unfold tvDist
            calc
              ∑ t : State n, |execProb n p ((K_rem + m) + 1) s t - (run (k + 1) s t).toReal|
                  ≤ ∑ t : State n, (
                      q0 * |execProb n p (K_rem + m) s t - (run (k + 1) s t).toReal| +
                      q1 * ((A.card : ℝ)⁻¹ * ∑ v ∈ A,
                        |execProb n p (K_rem + m) (Function.update s v (vote s v)) t -
                         (run k (Function.update s v (vote s v)) t).toReal|) +
                      ∑ r ∈ Rm, bernWeight p r *
                        |execProb n p (K_rem + m) (stepClocks (torusGraph n) false s r) t -
                         (run (k + 1) s t).toReal|) := by
                    apply Finset.sum_le_sum
                    intro t _
                    have hsplit_Q : (run (k + 1) s t).toReal =
                        q0 * (run (k + 1) s t).toReal +
                        q1 * (run (k + 1) s t).toReal +
                        ∑ r ∈ Rm, bernWeight p r * (run (k + 1) s t).toReal := by
                      rw [← Finset.sum_mul]; change _ = q0 * _ + q1 * _ + qm * _
                      linear_combination -(run (k + 1) s t).toReal * hq_sum
                    have hsub3 : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ℝ,
                        |(a₁ + a₂ + a₃) - (b₁ + b₂ + b₃)| ≤ |a₁ - b₁| + |a₂ - b₂| + |a₃ - b₃| := by
                      intro a₁ a₂ a₃ b₁ b₂ b₃
                      have h1 := abs_add_le ((a₁ - b₁) + (a₂ - b₂)) (a₃ - b₃)
                      have h2 := abs_add_le (a₁ - b₁) (a₂ - b₂)
                      have heq : (a₁ + a₂ + a₃) - (b₁ + b₂ + b₃) = ((a₁ - b₁) + (a₂ - b₂)) + (a₃ - b₃) := by ring
                      rw [heq]; linarith
                    have hlhs :
                        |execProb n p ((K_rem + m) + 1) s t - (run (k + 1) s t).toReal| ≤
                          |q0 * execProb n p (K_rem + m) s t - q0 * (run (k + 1) s t).toReal| +
                          |q1 * ((A.card : ℝ)⁻¹ * ∑ v ∈ A, execProb n p (K_rem + m) (Function.update s v (vote s v)) t) -
                            q1 * (run (k + 1) s t).toReal| +
                          |(∑ r ∈ Rm, bernWeight p r * execProb n p (K_rem + m) (stepClocks (torusGraph n) false s r) t) -
                            (∑ r ∈ Rm, bernWeight p r * (run (k + 1) s t).toReal)| := by
                      conv_lhs => rw [hex_split t, hsplit_Q]
                      exact hsub3 _ _ _ _ _ _
                    refine hlhs.trans (add_le_add (add_le_add ?_ ?_) ?_)
                    · rw [← mul_sub, abs_mul, abs_of_nonneg hq0_nn]
                    · rw [hrun_succ t, ← mul_sub, abs_mul, abs_of_nonneg hq1_nn]
                      apply mul_le_mul_of_nonneg_left _ hq1_nn
                      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
                      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
                      rw [← Finset.sum_sub_distrib]
                      exact Finset.abs_sum_le_sum_abs _ _
                    · rw [← Finset.sum_sub_distrib]
                      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                      apply Finset.sum_le_sum; intro r _
                      rw [← mul_sub, abs_mul, abs_of_nonneg (bernWeight_nonneg hp0 hp1 r)]
              _ = q0 * (∑ t, |execProb n p (K_rem + m) s t - (run (k + 1) s t).toReal|) +
                  q1 * ((A.card : ℝ)⁻¹ * ∑ v ∈ A,
                    ∑ t, |execProb n p (K_rem + m) (Function.update s v (vote s v)) t -
                          (run k (Function.update s v (vote s v)) t).toReal|) +
                  ∑ r ∈ Rm, bernWeight p r *
                    (∑ t, |execProb n p (K_rem + m) (stepClocks (torusGraph n) false s r) t -
                          (run (k + 1) s t).toReal|) := by
                    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
                    congr 1
                    · congr 1
                      · rw [← Finset.mul_sum]
                      · rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
                    · rw [Finset.sum_comm]
                      apply Finset.sum_congr rfl; intro r _
                      rw [← Finset.mul_sum]
              _ ≤ _ := by
                    gcongr
                    calc
                      ∑ r ∈ Rm, bernWeight p r *
                          tvDist n (execProb n p (K_rem + m) (stepClocks (torusGraph n) false s r))
                            (fun t => (run (k + 1) s t).toReal)
                          ≤ ∑ r ∈ Rm, bernWeight p r * 2 := by
                            apply Finset.sum_le_sum; intro r _
                            exact mul_le_mul_of_nonneg_left
                              (tvDist_le_two n (execProb_nonneg n hp0 hp1 _ _)
                                (sum_execProb_eq_one n p _ _) (fun _ => ENNReal.toReal_nonneg)
                                (hrun_sum (k + 1) s))
                              (bernWeight_nonneg hp0 hp1 r)
                      _ = 2 * qm := by rw [← Finset.sum_mul, mul_comm]
          -- Bound the `q0` term by `ihm`, and the `q1` term by `ih`!
          have hih0 := ihm K_rem hKrem
          have hih1 : ∀ v ∈ A,
              tvDist n (execProb n p (K_rem + m) (Function.update s v (vote s v)))
                (fun t => (run k (Function.update s v (vote s v)) t).toReal) ≤
                2 * ((K_rem + m : ℕ) : ℝ) * (N : ℝ) ^ 2 * p ^ 2 +
                2 * (k : ℝ) * (1 - p) ^ L_blk := by
            intro v hv
            have hflip : voteG (torusGraph n) false s v ≠ s v := by
              rw [voteG_torusGraph]
              exact (Finset.mem_filter.mp hv).2
            have hEv : totalEnergy (torusGraph n) false (Function.update s v (vote s v)) ≤ 4 * k := by
              have hdrop := totalEnergy_flip_lt (torusGraph n) (torusGraph_no_self n) false s v hflip
              rw [voteG_torusGraph] at hdrop
              omega
            exact ih (Function.update s v (vote s v)) hEv (K_rem + m) (by omega)
          have havg1 :
              (A.card : ℝ)⁻¹ * ∑ v ∈ A,
                tvDist n (execProb n p (K_rem + m) (Function.update s v (vote s v)))
                  (fun t => (run k (Function.update s v (vote s v)) t).toReal) ≤
              2 * ((K_rem + m : ℕ) : ℝ) * (N : ℝ) ^ 2 * p ^ 2 +
              2 * (k : ℝ) * (1 - p) ^ L_blk := by
            have hA0 : (A.card : ℝ) ≠ 0 := by exact_mod_cast (by omega : A.card ≠ 0)
            calc
              (A.card : ℝ)⁻¹ * ∑ v ∈ A, _
                  ≤ (A.card : ℝ)⁻¹ * ∑ _v ∈ A,
                      (2 * ((K_rem + m : ℕ) : ℝ) * (N : ℝ) ^ 2 * p ^ 2 +
                       2 * (k : ℝ) * (1 - p) ^ L_blk) := by
                    apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum hih1)
                      (inv_nonneg.mpr (Nat.cast_nonneg _))
              _ = _ := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    field_simp [hA0]
          have hq0_le : q0 ≤ 1 - p := by
            dsimp only [q0]
            calc (1 - p) ^ A.card ≤ (1 - p) ^ 1 :=
                  pow_le_pow_of_le_one (by linarith) (by linarith) hA_pos
              _ = 1 - p := pow_one _
          have hqm_le : qm ≤ (N : ℝ) ^ 2 * p ^ 2 := by
            refine hPm.trans ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hA_le_N) 2) (sq_nonneg p)
          have hq01_le : q0 + q1 ≤ 1 := by
            have hqm_nn : 0 ≤ qm := Finset.sum_nonneg (fun r _ => bernWeight_nonneg hp0 hp1 r)
            linarith
          have hbase_nn : 0 ≤ 2 * ((K_rem + m : ℕ) : ℝ) * (N : ℝ) ^ 2 * p ^ 2 +
              2 * (k : ℝ) * (1 - p) ^ L_blk := by
            have : 0 ≤ 1 - p := by linarith
            positivity
          calc
            tvDist n (execProb n p ((K_rem + m) + 1) s) (fun t => (run (k + 1) s t).toReal)
                ≤ q0 * (2 * ((K_rem + m : ℕ) : ℝ) * (N : ℝ) ^ 2 * p ^ 2 +
                        2 * (k : ℝ) * (1 - p) ^ L_blk + 2 * (1 - p) ^ m) +
                  q1 * (2 * ((K_rem + m : ℕ) : ℝ) * (N : ℝ) ^ 2 * p ^ 2 +
                        2 * (k : ℝ) * (1 - p) ^ L_blk) +
                  2 * qm := by
                    refine htv_tri.trans ?_
                    gcongr
            _ = (q0 + q1) * (2 * ((K_rem + m : ℕ) : ℝ) * (N : ℝ) ^ 2 * p ^ 2 +
                  2 * (k : ℝ) * (1 - p) ^ L_blk) + q0 * (2 * (1 - p) ^ m) + 2 * qm := by ring
            _ ≤ 1 * (2 * ((K_rem + m : ℕ) : ℝ) * (N : ℝ) ^ 2 * p ^ 2 +
                  2 * (k : ℝ) * (1 - p) ^ L_blk) + (1 - p) * (2 * (1 - p) ^ m) +
                  2 * ((N : ℝ) ^ 2 * p ^ 2) := by
                    have hpow_nn : 0 ≤ 2 * (1 - p) ^ m := by
                      have : 0 ≤ 1 - p := by linarith
                      positivity
                    gcongr
            _ = 2 * (((K_rem + m) + 1 : ℕ) : ℝ) * (N : ℝ) ^ 2 * p ^ 2 +
                2 * (k : ℝ) * (1 - p) ^ L_blk + 2 * (1 - p) ^ (m + 1) := by
                  push_cast; rw [pow_succ]; ring
      -- Instantiate `hstep_gen` at `m = L_blk`, `K_rem = K - L_blk`!
      have hK_eq : K - L_blk + L_blk = K := by
        have : L_blk ≤ K := by nlinarith
        omega
      have hKrem : k * L_blk ≤ K - L_blk := by
        have : (k + 1) * L_blk = k * L_blk + L_blk := by ring
        omega
      have h := hstep_gen L_blk (K - L_blk) hKrem
      rw [hK_eq] at h
      refine h.trans_eq ?_
      dsimp only [N]
      push_cast; ring
    · -- Frozen case: `A = ∅`
      have hfrozen : ∀ v : Site n, vote s v = s v := by
        intro v
        by_contra hne
        exact hA ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩⟩
      have htv0 : tvDist n (execProb n p K s) (fun t => (run (k + 1) s t).toReal) = 0 := by
        unfold tvDist
        apply Finset.sum_eq_zero
        intro t _
        have hex : execProb n p K s t = if s = t then 1 else 0 := by
          unfold execProb
          simp_rw [execFin_eq_self_of_frozen n s hfrozen]
          split_ifs
          · simpa using sum_clockWeight_eq_one (V := Site n) p K
          · simp
        have hru : (run (k + 1) s t).toReal = if s = t then 1 else 0 := by
          rw [run_eq_pure_of_frozen n (k + 1) s hfrozen]
          simp only [PMF.pure_apply, eq_comm]
          split_ifs <;> simp
        dsimp only
        rw [hex, hru, sub_self, abs_zero]
      rw [htv0]
      have : 0 ≤ 1 - p := by linarith
      positivity

/-! ## 5. Exact finite-sum integral identities for `countLaw` and `ratioLaw` -/

lemma pmf_map_toMeasure_eq_sum_dirac {α : Type*} [Fintype α]
    (q : PMF α) (g : α → ℝ) :
    (q.map g).toMeasure = ∑ x : α, q x • Measure.dirac (g x) := by
  classical
  ext S hS
  rw [PMF.toMeasure_apply (p := q.map g) (s := S) hS, Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul, Set.indicator, Pi.one_apply,
    mul_ite, mul_one, mul_zero]
  have hsupp : ∀ y ∉ (Finset.univ : Finset α).image g, (if y ∈ S then (q.map g) y else 0) = 0 := by
    intro y hy
    by_cases hys : y ∈ S
    · rw [if_pos hys, PMF.map_apply, tsum_fintype]
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with hx
      · exfalso; exact hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx.symm⟩)
      · rfl
    · rw [if_neg hys]
  rw [tsum_eq_sum hsupp]
  have hfib :
      ∑ y ∈ (Finset.univ : Finset α).image g, (if y ∈ S then (q.map g) y else 0) =
      ∑ y ∈ (Finset.univ : Finset α).image g,
        ∑ x ∈ Finset.univ.filter (fun x : α => g x = y), (if g x ∈ S then q x else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hys : y ∈ S
    · rw [if_pos hys, PMF.map_apply, tsum_fintype]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hgx : g x = y
      · simp [hgx, hys]
      · simp [hgx, Ne.symm hgx]
    · rw [if_neg hys]
      symm
      apply Finset.sum_eq_zero
      intro x hx
      have hgx : g x = y := (Finset.mem_filter.mp hx).2
      simp [hgx, hys]
  rw [hfib, ← Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem g (Finset.mem_univ x))]

lemma pmf_map_toMeasure_integral {α : Type*} [Fintype α]
    (q : PMF α) (g : α → ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(q.map g).toMeasure = ∑ x : α, (q x).toReal * f (g x) := by
  rw [pmf_map_toMeasure_eq_sum_dirac]
  have hint : ∀ x : α, Integrable f (q x • Measure.dirac (g x)) := fun x =>
    (integrable_dirac (by norm_num)).smul_measure (PMF.apply_ne_top q x)
  rw [integral_finsetSum_measure (fun x _ => hint x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_smul_measure, integral_dirac, smul_eq_mul]

/-- Exact finite-sum integral identity for `countLaw n`! -/
lemma integral_countLaw (n : ℕ) (f : ℝ → ℝ) :
    ∫ y, f y ∂countLaw n =
      (Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal * f (ones t : ℝ) := by
  unfold countLaw
  have hrew :
      ((PMF.uniformOfFintype (State n)).bind fun s =>
        (run ((n + 3) ^ 2) s).map (fun t => (ones t : ℝ))) =
      ((PMF.uniformOfFintype (State n)).bind fun s =>
        (run ((n + 3) ^ 2) s).map (fun t => (s, t))).map (fun p => (ones p.2 : ℝ)) := by
    ext y
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hrew, pmf_map_toMeasure_integral, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hval :
      (((PMF.uniformOfFintype (State n)).bind fun s' =>
          (run ((n + 3) ^ 2) s').map (fun t' => (s', t'))) (s, t)).toReal =
      (Fintype.card (State n) : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal := by
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
    · rw [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype, Finset.sum_eq_single t]
      · simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
      · intro t' _ ht'; simp [Ne.symm ht']
      · simp
    · intro s' _ hs'
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
      · simp
      · intro t' _; simp [Ne.symm hs']
    · simp
  rw [hval, mul_assoc]

/-- Exact finite-sum integral identity for `ratioLaw n`! -/
lemma integral_ratioLaw (n : ℕ) (f : ℝ → ℝ) :
    ∫ y, f y ∂ratioLaw n =
      ((nonemptyStarts n).card : ℝ)⁻¹ *
        ∑ s ∈ nonemptyStarts n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal * f ((ones t : ℝ) / (ones s : ℝ)) := by
  unfold ratioLaw
  let hne : (nonemptyStarts n).Nonempty := ⟨fun _ => true, by
    simp [nonemptyStarts, ones, Finset.card_pos]⟩
  have hrew :
      ((PMF.uniformOfFinset (nonemptyStarts n) hne).bind fun s =>
        (run ((n + 3) ^ 2) s).map (fun t => (ones t : ℝ) / (ones s : ℝ))) =
      ((PMF.uniformOfFinset (nonemptyStarts n) hne).bind fun s =>
        (run ((n + 3) ^ 2) s).map (fun t => (s, t))).map (fun p => (ones p.2 : ℝ) / (ones p.1 : ℝ)) := by
    ext y
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hrew, pmf_map_toMeasure_integral, Fintype.sum_prod_type]
  have hterm : ∀ s : State n,
      ∑ t : State n,
        (((PMF.uniformOfFinset (nonemptyStarts n) hne).bind fun s' =>
            (run ((n + 3) ^ 2) s').map (fun t' => (s', t'))) (s, t)).toReal *
          f ((ones t : ℝ) / (ones s : ℝ)) =
      if s ∈ nonemptyStarts n then
        ((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * f ((ones t : ℝ) / (ones s : ℝ))
      else 0 := by
    intro s
    by_cases hs : s ∈ nonemptyStarts n
    · rw [if_pos hs, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      have hval :
          (((PMF.uniformOfFinset (nonemptyStarts n) hne).bind fun s' =>
              (run ((n + 3) ^ 2) s').map (fun t' => (s', t'))) (s, t)).toReal =
          ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal := by
        rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
        · rw [PMF.uniformOfFinset_apply, if_pos hs, PMF.map_apply, tsum_fintype,
              Finset.sum_eq_single t]
          · simp [ENNReal.toReal_mul, ENNReal.toReal_inv]
          · intro t' _ ht'; simp [Ne.symm ht']
          · simp
        · intro s' _ hs'
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
          · simp
          · intro t' _; simp [Ne.symm hs']
        · simp
      rw [hval, mul_assoc]
    · rw [if_neg hs]
      apply Finset.sum_eq_zero
      intro t _
      have hval :
          ((PMF.uniformOfFinset (nonemptyStarts n) hne).bind fun s' =>
              (run ((n + 3) ^ 2) s').map (fun t' => (s', t'))) (s, t) = 0 := by
        rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
        · rw [PMF.uniformOfFinset_apply, if_neg hs, zero_mul]
        · intro s' _ hs'
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
          · simp
          · intro t' _; simp [Ne.symm hs']
        · simp
      simp [hval]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.mul_sum]

end MO270761


/-!
# Shared Locality Interface for `mo-270761` (`R2.H1` & `R2.H2`)

Defines the finite-box local approximation `localFinal`, periodic Chebyshev distance
`torusDist`, product weight `torusWeight`, and the exact exponential locality contract
`LocalApproxSpec` proved by `Locality.lean` and consumed by both `Coupling.lean`/`RatioLaw.lean`
(`R2.H1`) and `MomentsH2.lean` (`R2.H2`).
-/

namespace MO270761

open OMA.S_mo_270761

/-- Product probability weight on `(initial state, K-tick Bernoulli clocks)` on the torus `Site n`. -/
noncomputable def torusWeight (n : ℕ) (p : ℝ) (K : ℕ) (_s : State n)
    (ω : Fin K → Site n → Bool) : ℝ :=
  (Fintype.card (State n) : ℝ)⁻¹ * clockWeight p K ω

lemma torusWeight_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : ℕ) (s : State n) (ω : Fin K → Site n → Bool) :
    0 ≤ torusWeight n p K s ω := by
  unfold torusWeight
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (clockWeight_nonneg hp0 hp1 K ω)

lemma sum_torusWeight_eq_one (n : ℕ) (p : ℝ) (K : ℕ) :
    ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω = 1 := by
  have h1 : ∀ s : State n,
      ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω =
      (Fintype.card (State n) : ℝ)⁻¹ := by
    intro s
    unfold torusWeight
    rw [← Finset.mul_sum, sum_clockWeight_eq_one, mul_one]
  rw [Finset.sum_congr rfl (fun s _ => h1 s), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card (State n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_inv_cancel₀ hpos

/-- Periodic distance between two coordinates on `Fin m`. -/
def finDist {m : ℕ} (a b : Fin m) : ℕ :=
  min ((a.val + m - b.val) % m) ((b.val + m - a.val) % m)

lemma finDist_symm {m : ℕ} (a b : Fin m) : finDist a b = finDist b a := by
  unfold finDist; exact min_comm _ _

lemma finDist_self {m : ℕ} (a : Fin m) : finDist a a = 0 := by
  unfold finDist
  simp

/-- Periodic Chebyshev (`L∞`) distance on `Site n = Fin (n + 3) × Fin (n + 3)`. -/
def torusDist (n : ℕ) (u v : Site n) : ℕ :=
  max (finDist u.1 v.1) (finDist u.2 v.2)

lemma torusDist_symm (n : ℕ) (u v : Site n) : torusDist n u v = torusDist n v u := by
  unfold torusDist; rw [finDist_symm u.1 v.1, finDist_symm u.2 v.2]

lemma torusDist_self (n : ℕ) (u : Site n) : torusDist n u u = 0 := by
  unfold torusDist; simp [finDist_self]

/-- Embed the `(2*L + 1) × (2*L + 1)` square `Fin (2*L + 1) × Fin (2*L + 1)` into `Site n`,
centered at `v : Site n` so that `(L, L)` maps to `v`. -/
def embedBox (n L : ℕ) (v : Site n) (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site n :=
  let m := n + 3
  let dx : Fin m := ⟨(v.1.val + u.1.val + m - (L % m)) % m, Nat.mod_lt _ (by omega)⟩
  let dy : Fin m := ⟨(v.2.val + u.2.val + m - (L % m)) % m, Nat.mod_lt _ (by omega)⟩
  (dx, dy)

/-- Center coordinate `(L, L)` of the `(2*L + 1) × (2*L + 1)` box. -/
def boxCenter (L : ℕ) : Fin (2 * L + 1) × Fin (2 * L + 1) :=
  (⟨L, by omega⟩, ⟨L, by omega⟩)

lemma embedBox_center (n L : ℕ) (v : Site n) :
    embedBox n L v (boxCenter L) = v := by
  unfold embedBox boxCenter
  ext <;> dsimp only
  · have hdm := Nat.div_add_mod L (n + 3)
    have h1 : v.1.val + L + (n + 3) - L % (n + 3) = v.1.val + (n + 3) * (L / (n + 3) + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.1.isLt]
  · have hdm := Nat.div_add_mod L (n + 3)
    have h1 : v.2.val + L + (n + 3) - L % (n + 3) = v.2.val + (n + 3) * (L / (n + 3) + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.2.isLt]

/-- Local approximation of the terminal bit at `v : Site n`: restrict `(s, ω)` to the
`(2*L + 1) × (2*L + 1)` square centered at `v`, run `boxGraph (2*L + 1)` with fixed `false`
exterior, and read the center site `(L, L)`. -/
def localFinal (n L K : ℕ) (v : Site n) (s : State n)
    (ω : Fin K → Site n → Bool) : Bool :=
  execFin (boxGraph (2 * L + 1)) false
    (fun u => s (embedBox n L v u))
    (fun t u => ω t (embedBox n L v u))
    (boxCenter L)

/-- **Master Exponential Locality Contract**:
There exist universal constants `C, c, p₀, T₀ > 0` (with `p₀ ≤ 1`) such that for every
torus size `n`, every radius `L` with `4 * L + 4 ≤ n + 3`, every site `v : Site n`,
every `0 < p ≤ p₀`, and every `K : ℕ` with `T₀ ≤ K * p`, the torus terminal bit at `v`
agrees with `localFinal n L K v` except with probability at most `C * exp (-c * L)`. -/
structure LocalApproxSpec where
  C : ℝ
  c : ℝ
  p₀ : ℝ
  T₀ : ℝ
  hC : 0 < C
  hc : 0 < c
  hp₀ : 0 < p₀
  hp₀_le : p₀ ≤ 1
  hT₀ : 0 < T₀
  approx : ∀ (n L : ℕ), 4 * L + 4 ≤ n + 3 → ∀ (v : Site n) {p : ℝ},
    0 < p → p ≤ p₀ → ∀ (K : ℕ), T₀ ≤ (K : ℝ) * p →
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω *
          (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0)
        ≤ C * Real.exp (-c * (L : ℝ))

end MO270761


/-!
Covariance for an adaptive search for frozen squares. Each disjoint 2 × 2
block is a uniform letter with sixteen possible values. Letter zero denotes
the all-favored block, with either color chosen as the favored one.
Prepared for bug2k4 using OpenAI Codex with GPT-6.3 Astra.
-/

namespace BlockSearch

abbrev Letter := Fin 16
abbrev Input (ι : Type) := ι → Letter

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Exchange an independent uniform letter with one coordinate. -/
def swapAt (i : ι) : Equiv.Perm (Input ι × Letter) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv := by
    rintro ⟨x, a⟩
    simp
  right_inv := by
    rintro ⟨x, a⟩
    simp

/-- Finite product summation with one coordinate resampled. -/
theorem resample (i : ι) (g : Input ι → Letter → ℝ) :
    (∑ x : Input ι, ∑ a : Letter, g (Function.update x i a) (x i)) =
    ∑ x : Input ι, ∑ a : Letter, g x a := by
  have h := Equiv.sum_comp (swapAt i) (fun p => g p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h

def weight (a : Letter) : ℝ := if a = 0 then 15 else -1

/-- The factor h must not look at coordinate i. Multiplying by the
centered score for i has the same expectation as forcing i to zero and
taking the change in f, with the original factor h held fixed. -/
theorem coordinate_identity (i : ι) (f h : Input ι → ℝ)
    (blind : ∀ (x : Input ι) (a : Letter), h (Function.update x i a) = h x) :
    (∑ x : Input ι, h x * f x * weight (x i)) =
    ∑ x : Input ι, h x * (f (Function.update x i 0) - f x) := by
  have step := resample i (fun x _ => if x i = 0 then h x * f x else 0)
  simp only [blind, Function.update_self, Finset.sum_ite_eq', Finset.mem_univ, if_true] at step
  have eq : (∑ x : Input ι, if x i = 0 then (16 : ℝ) * (h x * f x) else 0) =
      ∑ x : Input ι, h x * f (Function.update x i 0) := by
    rw [step]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x i = 0 <;> simp [hx]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold weight
  split <;> ring

theorem centered (i : ι) (h : Input ι → ℝ)
    (blind : ∀ (x : Input ι) (a : Letter), h (Function.update x i a) = h x) :
    (∑ x : Input ι, h x * weight (x i)) = 0 := by
  simpa using coordinate_identity i (fun _ => 1) h blind

theorem variance (i : ι) (h : Input ι → ℝ)
    (blind : ∀ (x : Input ι) (a : Letter), h (Function.update x i a) = h x) :
    (∑ x : Input ι, h x * weight (x i) ^ 2) = 15 * ∑ x, h x := by
  have local_eq (x : Input ι) :
      h x * weight (x i)^2 = 15 * h x + 14 * (h x * weight (x i)) := by
    unfold weight
    split <;> ring
  simp_rw [local_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, centered i h blind]
  ring

/-- A deterministic algorithm reading distinct blocks, with at most M queries.
The next address depends only on the values at addresses previously read.
A missing address is a blank time slot, allowing early stopping. -/
structure Search (ι : Type) (M : ℕ) where
  ask : Fin M → Input ι → Option ι
  fresh : ∀ {s t : Fin M} {x : Input ι} {i : ι}, s < t →
    ask s x = some i → ask t x = some i → False
  causal : ∀ (t : Fin M) (x y : Input ι),
    (∀ s : Fin M, s < t → ∀ i, ask s x = some i → y i = x i) →
    ask t y = ask t x

namespace Search

variable {M : ℕ} (q : Search ι M)

def hit (t : Fin M) (i : ι) (x : Input ι) : ℝ :=
  if q.ask t x = some i then 1 else 0

def inc (t : Fin M) (x : Input ι) : ℝ :=
  ∑ i : ι, q.hit t i x * weight (x i)

def score (x : Input ι) : ℝ := ∑ t, q.inc t x

omit [Fintype ι] in
/-- All addresses through the query of i are insensitive to the letter at i. -/
theorem stable {t : Fin M} {x : Input ι} {i : ι}
    (ht : q.ask t x = some i) (a : Letter) {s : Fin M} (hs : s ≤ t) :
    q.ask s (Function.update x i a) = q.ask s x := by
  apply q.causal
  intro u hu j hj
  have hn : j ≠ i := by
    rintro rfl
    exact q.fresh (lt_of_lt_of_le hu hs) hj ht
  exact Function.update_of_ne hn _ _

omit [Fintype ι] in
theorem hit_blind (t : Fin M) (i : ι) (x : Input ι) (a : Letter) :
    q.hit t i (Function.update x i a) = q.hit t i x := by
  by_cases ht : q.ask t x = some i
  · simp [hit, q.stable ht a le_rfl]
  · have hn : q.ask t (Function.update x i a) ≠ some i := by
      intro h
      have hh := q.stable h (x i) le_rfl
      apply ht
      simpa using hh.trans h
    simp [hit, hn, ht]

theorem past_blind {s t : Fin M} (hst : s < t) (i : ι) (x : Input ι) (a : Letter) :
    q.hit t i (Function.update x i a) * q.inc s (Function.update x i a) =
      q.hit t i x * q.inc s x := by
  rw [q.hit_blind]
  by_cases ht : q.ask t x = some i
  · congr 1
    unfold inc
    apply Finset.sum_congr rfl
    intro j _
    unfold hit
    rw [q.stable ht a hst.le]
    by_cases hj : q.ask s x = some j
    · have hne : j ≠ i := by
        rintro rfl
        exact q.fresh hst hj ht
      rw [Function.update_of_ne hne]
    · simp [hj]
  · simp [hit, ht]

/-- Earlier scores are orthogonal to the next centered score. -/
theorem orthogonal_lt {s t : Fin M} (hst : s < t) :
    (∑ x : Input ι, q.inc s x * q.inc t x) = 0 := by
  calc
    _ = ∑ x : Input ι, ∑ i : ι, (q.hit t i x * q.inc s x) * weight (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold inc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      exact centered i (fun x => q.hit t i x * q.inc s x) (q.past_blind hst i)

theorem orthogonal {s t : Fin M} (hst : s ≠ t) :
    (∑ x : Input ι, q.inc s x * q.inc t x) = 0 := by
  rcases lt_or_gt_of_ne hst with h | h
  · exact q.orthogonal_lt h
  · simp_rw [mul_comm (q.inc s _)]
    exact q.orthogonal_lt h

lemma hit_bound (t : Fin M) (x : Input ι) : (∑ i, q.hit t i x) ≤ 1 := by
  cases h : q.ask t x with
  | none => simp [hit, h]
  | some i => simp [hit, h]

lemma inc_sq (t : Fin M) (x : Input ι) :
    (q.inc t x)^2 = ∑ i, q.hit t i x * weight (x i)^2 := by
  cases h : q.ask t x with
  | none => simp [inc, hit, h]
  | some i => simp [inc, hit, h, ite_mul]

theorem one_slot (t : Fin M) :
    (∑ x : Input ι, (q.inc t x)^2) ≤ 15 * (Fintype.card (Input ι) : ℝ) := by
  simp_rw [q.inc_sq]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, (15 : ℝ) * ∑ x, q.hit t i x := by
      apply Finset.sum_congr rfl
      intro i _
      exact variance i (q.hit t i) (q.hit_blind t i)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => q.hit_bound t x)

/-- A finite-sum version of the stopped score second-moment bound. -/
theorem score_bound :
    (∑ x : Input ι, q.score x ^ 2) ≤ 15 * M * (Fintype.card (Input ι) : ℝ) := by
  calc
    _ = ∑ s : Fin M, ∑ t : Fin M, ∑ x : Input ι, q.inc s x * q.inc t x := by
      simp_rw [score, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = ∑ s : Fin M, ∑ x : Input ι, (q.inc s x)^2 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_eq_single s]
      · simp_rw [sq]
      · intro t _ h
        exact q.orthogonal (Ne.symm h)
      · simp
    _ ≤ ∑ _s : Fin M, 15 * (Fintype.card (Input ι) : ℝ) :=
      Finset.sum_le_sum (fun s _ => q.one_slot s)
    _ = _ := by simp; ring


def increase (f : Input ι → Bool) : Prop :=
  ∀ (x : Input ι) (i : ι), f x = true → f (Function.update x i 0) = true

def event (f : Input ι → Bool) (x : Input ι) : ℝ := if f x then 1 else 0

def raises (f : Input ι → Bool) (t : Fin M) (x : Input ι) : Bool :=
  match q.ask t x with
  | none => false
  | some i => !f x && f (Function.update x i 0)

/-- Each query address occurs at most once, so counting pivotal slots
counts the distinct queried blocks whose promotion would force f. -/
def pivots (f : Input ι → Bool) (x : Input ι) : Finset (Fin M) :=
  Finset.univ.filter fun t => q.raises f t x = true

variable {f : Input ι → Bool}

lemma pivot_eq (hf : increase f) (t : Fin M) (x : Input ι) :
    (if q.raises f t x then (1 : ℝ) else 0) =
    ∑ i, q.hit t i x * (event f (Function.update x i 0) - event f x) := by
  cases h : q.ask t x with
  | none => simp [raises, hit, h]
  | some i =>
    rw [Finset.sum_eq_single i]
    · cases hx : f x with
      | true => simp [raises, hit, h, hx, event, hf x i hx]
      | false => simp [raises, hit, h, hx, event]
    · intro j _ hj
      simp [hit, h, Ne.symm hj]
    · simp

lemma slot_covariance (hf : increase f) (t : Fin M) :
    (∑ x : Input ι, if q.raises f t x then (1 : ℝ) else 0) =
    ∑ x : Input ι, event f x * q.inc t x := by
  simp_rw [q.pivot_eq hf]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i, ∑ x : Input ι, q.hit t i x * event f x * weight (x i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (coordinate_identity i (event f) (q.hit t i) (q.hit_blind t i)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      unfold inc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem pivot_covariance (hf : increase f) :
    (∑ x : Input ι, ((q.pivots f x).card : ℝ)) =
    ∑ x : Input ι, event f x * q.score x := by
  unfold pivots score
  simp_rw [← Finset.sum_boole, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun x t => event f x * q.inc t x)]
  exact Finset.sum_congr rfl (fun t _ => q.slot_covariance hf t)

/-- The square of the expected number of queried upward pivotals is
at most 15 M under the uniform product law. Here 15 = (1-p)/p for p=1/16.
No assumption that the algorithm determines f is needed. -/
theorem pivotal_bound (hf : increase f) :
    (∑ x : Input ι, ((q.pivots f x).card : ℝ)) ^ 2 ≤
      15 * M * (Fintype.card (Input ι) : ℝ)^2 := by
  rw [q.pivot_covariance hf]
  have he : (∑ x : Input ι, event f x ^ 2) ≤ (Fintype.card (Input ι) : ℝ) := by
    have hu (x : Input ι) : event f x ^ 2 ≤ 1 := by
      unfold event
      split <;> norm_num
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => hu x)
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (event f) q.score).trans ?_
  refine (mul_le_mul he q.score_bound (by positivity) (by positivity)).trans_eq ?_
  ring


/-- The expected score vanishes also for an adaptive algorithm. -/
theorem score_zero : (∑ x : Input ι, q.score x) = 0 := by
  simp_rw [score, inc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  exact centered i (q.hit t i) (q.hit_blind t i)

/-- The signed indicator 2 f - 1 has square one. Centering in this way
gives a factor of four in the squared estimate for Boolean events. -/
theorem signed_pivotal_bound (hf : increase f) :
    (2 * ∑ x : Input ι, ((q.pivots f x).card : ℝ)) ^ 2 ≤
      15 * M * (Fintype.card (Input ι) : ℝ)^2 := by
  have he (x : Input ι) : (2 * event f x - 1)^2 = 1 := by
    unfold event
    split <;> norm_num
  have eq : (2 * ∑ x : Input ι, ((q.pivots f x).card : ℝ)) =
      ∑ x : Input ι, (2 * event f x - 1) * q.score x := by
    rw [q.pivot_covariance hf]
    simp_rw [sub_mul, one_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, q.score_zero, sub_zero, Finset.mul_sum]
  rw [eq]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => 2 * event f x - 1) q.score).trans ?_
  simp_rw [he]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left q.score_bound (by positivity)).trans_eq ?_
  ring

/-- If every input in A has at least k queried upward pivotals, then
4 k² P(A)² ≤ 15 M. No measurability of A at the stopping time is needed. -/
theorem stage_bound (hf : increase f) (A : Finset (Input ι)) (k : ℕ)
    (many : ∀ x ∈ A, k ≤ (q.pivots f x).card) :
    (2 * k * (A.card : ℝ))^2 ≤ 15 * M * (Fintype.card (Input ι) : ℝ)^2 := by
  have hsum : (∑ _x ∈ A, (k : ℝ)) ≤ ∑ x : Input ι, ((q.pivots f x).card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ A, ((q.pivots f x).card : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        exact_mod_cast many x hx
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  refine le_trans ?_ (q.signed_pivotal_bound hf)
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_assoc, mul_comm (k : ℝ)]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)


end Search



end BlockSearch


/-!
# Module 3A: Triggered-flip square lock, permanence after first ring, and unanchored chains

Formalizes Sections 1 and 2 of @bug2k4's `Proof.md` on `boxGraph m` with discrete
single-ring Bernoulli trajectories, reusing `SquareLock` (credit: @bug2k4, OpenAI Codex GPT-6.3 Astra).
-/

namespace MO270761

open BigOperators

/-! ## 1. SquareLock combinatorics (credit: @bug2k4) -/

namespace SquareLock

theorem first : ∀ a b c : Bool,
    maj5 false false a b c = true → a = true ∧ b = true := by
  decide

theorem last : ∀ a b c : Bool,
    maj5 false true a b c = true → a = true ∨ b = true := by
  decide

inductive During : Bool → Bool → Prop
  | start (u : Bool) : During u true
  | atU {u z : Bool} (h : During u z) (a b : Bool) :
      During (maj5 u false z a b) z
  | atZ {u z : Bool} (h : During u z) (a b : Bool) :
      During u (maj5 z true u a b)

theorem invariant {u z : Bool} (h : During u z) : u = true → z = true := by
  induction h with
  | start => simp
  | @atU u z h a b ih =>
    revert ih; clear h; revert b a z u; decide
  | @atZ u z h a b ih =>
    revert ih; clear h; revert b a z u; decide

theorem completion {u z u' z' c : Bool}
    (h : During u z) (h' : During u' z')
    (hv : maj5 false true u u' c = true) :
    (u = true ∧ z = true) ∨ (u' = true ∧ z' = true) := by
  rcases last u u' c hv with hu | hu'
  · exact Or.inl ⟨hu, invariant h hu⟩
  · exact Or.inr ⟨hu', invariant h' hu'⟩

end SquareLock

/-! ## 2. Box coordinates in `ℤ × ℤ` and discrete trajectories -/

abbrev Box (m : ℕ) := Fin m × Fin m

/-- Extend a box state `s : Box m → Bool` to `ℤ × ℤ` by fixed exterior color `ext`. -/
def readBox {m : ℕ} (ext : Bool) (s : Box m → Bool) (x y : ℤ) : Bool :=
  if h : 0 ≤ x ∧ x < (m : ℤ) ∧ 0 ≤ y ∧ y < (m : ℤ) then
    s (⟨x.toNat, by omega⟩, ⟨y.toNat, by omega⟩)
  else ext

lemma readBox_in {m : ℕ} (ext : Bool) (s : Box m → Bool) (v : Box m) :
    readBox ext s (v.1.val : ℤ) (v.2.val : ℤ) = s v := by
  rcases v with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  unfold readBox
  have hcond : (0 : ℤ) ≤ i ∧ (i : ℤ) < m ∧ (0 : ℤ) ≤ j ∧ (j : ℤ) < m := by omega
  rw [dif_pos hcond]
  simp

lemma readBox_out {m : ℕ} (ext : Bool) (s : Box m → Bool) {x y : ℤ}
    (h : ¬ (0 ≤ x ∧ x < (m : ℤ) ∧ 0 ≤ y ∧ y < (m : ℤ))) :
    readBox ext s x y = ext := by
  unfold readBox
  rw [dif_neg h]

lemma readBox_not {m : ℕ} (ext : Bool) (s : Box m → Bool) (x y : ℤ) :
    readBox (!ext) (fun v => !s v) x y = !readBox ext s x y := by
  unfold readBox
  split_ifs <;> rfl

lemma readNbr_boxGraph {m : ℕ} (ext : Bool) (s : Box m → Bool) (v : Box m) (d : Fin 4) :
    readNbr (boxGraph m) ext s v d =
      match d with
      | 0 => readBox ext s (v.1.val + 1 : ℤ) (v.2.val : ℤ)
      | 1 => readBox ext s (v.1.val - 1 : ℤ) (v.2.val : ℤ)
      | 2 => readBox ext s (v.1.val : ℤ) (v.2.val + 1 : ℤ)
      | 3 => readBox ext s (v.1.val : ℤ) (v.2.val - 1 : ℤ) := by
  rcases v with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  fin_cases d <;> unfold readNbr boxGraph readBox <;> dsimp only
  · by_cases h : i + 1 < m
    · rw [dif_pos h, dif_pos (by omega)]; simp [show ((i : ℤ) + 1).toNat = i + 1 by omega]
    · rw [dif_neg h, dif_neg (by omega)]
  · by_cases h : 0 < i
    · rw [dif_pos h, dif_pos (by omega)]; simp [show ((i : ℤ) - 1).toNat = i - 1 by omega]
    · rw [dif_neg h, dif_neg (by omega)]
  · by_cases h : j + 1 < m
    · rw [dif_pos h, dif_pos (by omega)]; simp [show ((j : ℤ) + 1).toNat = j + 1 by omega]
    · rw [dif_neg h, dif_neg (by omega)]
  · by_cases h : 0 < j
    · rw [dif_pos h, dif_pos (by omega)]; simp [show ((j : ℤ) - 1).toNat = j - 1 by omega]
    · rw [dif_neg h, dif_neg (by omega)]

lemma voteG_boxGraph_eq {m : ℕ} (ext : Bool) (s : Box m → Bool) (v : Box m) :
    voteG (boxGraph m) ext s v =
      maj5 (readBox ext s v.1.val v.2.val)
           (readBox ext s (v.1.val + 1) v.2.val)
           (readBox ext s (v.1.val - 1) v.2.val)
           (readBox ext s v.1.val (v.2.val + 1))
           (readBox ext s v.1.val (v.2.val - 1)) := by
  unfold voteG
  rw [readBox_in, readNbr_boxGraph, readNbr_boxGraph, readNbr_boxGraph, readNbr_boxGraph]

/-- Helper: `maj5` is invariant under permuting its 4 neighbor arguments. -/
lemma maj5_eq_of_neighbors {o a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Bool}
    (h : a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat = b₁.toNat + b₂.toNat + b₃.toNat + b₄.toNat) :
    maj5 o a₁ a₂ a₃ a₄ = maj5 o b₁ b₂ b₃ b₄ := by
  unfold maj5
  have : o.toNat + a₁.toNat + a₂.toNat + a₃.toNat + a₄.toNat =
         o.toNat + b₁.toNat + b₂.toNat + b₃.toNat + b₄.toNat := by omega
  rw [this]

/-- Trajectory of `execList` at tick `t : ℕ` on `boxGraph m`. -/
def boxTraj {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (t : ℕ) : Box m → Bool :=
  execList (boxGraph m) ext s ((List.ofFn ω).take t)

lemma boxTraj_zero {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) :
    boxTraj ext s ω 0 = s := rfl

lemma boxTraj_succ {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) {t : ℕ} (ht : t < K) :
    boxTraj ext s ω (t + 1) =
      stepClocks (boxGraph m) ext (boxTraj ext s ω t) (ω ⟨t, ht⟩) := by
  unfold boxTraj
  have htake : (List.ofFn ω).take (t + 1) = (List.ofFn ω).take t ++ [ω ⟨t, ht⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [ht])]
    simp
  rw [htake]
  have happ : ∀ (st : Box m → Bool) (l : List (Box m → Bool)) (r : Box m → Bool),
      execList (boxGraph m) ext st (l ++ [r]) = stepClocks (boxGraph m) ext (execList (boxGraph m) ext st l) r := by
    intro st l r
    induction l generalizing st with
    | nil => rfl
    | cons a l ih => exact ih _
  exact happ s _ _

lemma boxTraj_not {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (t : ℕ) (v : Box m) :
    boxTraj (!ext) (fun u => !s u) ω t v = !boxTraj ext s ω t v :=
  execList_not (boxGraph m) ext s _ v

/-- No-collision clock property: at every tick `t`, at most one site in `Box m` rings. -/
def NoCollision {V : Type} [Fintype V] {K : ℕ} (ω : Fin K → V → Bool) : Prop :=
  ∀ t : Fin K, ∀ u v : V, ω t u = true → ω t v = true → u = v

open scoped Classical in
lemma prob_not_noCollision_le {V : Type} [Fintype V] [DecidableEq V]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ¬ NoCollision ω),
      clockWeight p K ω ≤ (K : ℝ) * (Fintype.card V : ℝ) ^ 2 * p ^ 2 := by
  let E := Finset.univ.filter (fun ω : Fin K → V → Bool => ¬ NoCollision ω)
  let badAt (t : Fin K) :=
    Finset.univ.filter (fun ω : Fin K → V → Bool =>
      2 ≤ ((Finset.univ : Finset V).filter (fun v => ω t v = true)).card)
  have hsub : E ⊆ (Finset.univ : Finset (Fin K)).biUnion badAt := by
    intro ω hω
    have hnot : ¬ NoCollision ω := (Finset.mem_filter.mp hω).2
    unfold NoCollision at hnot
    push Not at hnot
    obtain ⟨t, u, v, hu, hv, huv⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ?_⟩
    simp only [badAt, Finset.mem_filter, Finset.mem_univ, true_and]
    have hpair : ({u, v} : Finset V) ⊆ Finset.univ.filter (fun w => ω t w = true) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [hu, hv]
    have hc := Finset.card_le_card hpair
    rw [Finset.card_pair huv] at hc
    exact hc
  have hbad_le : ∀ t : Fin K, ∑ ω ∈ badAt t, clockWeight p K ω ≤ (Fintype.card V : ℝ) ^ 2 * p ^ 2 := by
    intro t
    let P (s : Fin K) (r : V → Bool) : ℝ :=
      if s = t then
        (if 2 ≤ ((Finset.univ : Finset V).filter (fun v => r v = true)).card then bernWeight p r else 0)
      else bernWeight p r
    have heq : ∑ ω ∈ badAt t, clockWeight p K ω = ∑ ω : Fin K → V → Bool, ∏ s : Fin K, P s (ω s) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : 2 ≤ ((Finset.univ : Finset V).filter (fun v => ω t v = true)).card
      · rw [if_pos h]
        unfold clockWeight
        apply Finset.prod_congr rfl
        intro s _; dsimp only [P]
        split_ifs with hst h2
        · rfl
        · subst hst; exact absurd h h2
        · rfl
      · rw [if_neg h]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ t)
        simp [P, h]
    rw [heq, ← Fintype.prod_sum P]
    have hfac : ∀ s : Fin K, ∑ r : V → Bool, P s r =
        if s = t then
          ∑ r ∈ Finset.univ.filter (fun r : V → Bool =>
            2 ≤ ((Finset.univ : Finset V).filter (fun v => r v = true)).card), bernWeight p r
        else 1 := by
      intro s; dsimp only [P]
      split_ifs with hst
      · rw [← Finset.sum_filter]
      · exact sum_bernWeight_eq_one p
    simp_rw [hfac]
    rw [Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    simpa [Finset.card_univ] using sum_bernWeight_multi_le hp0 hp1 (Finset.univ : Finset V)
  calc
    ∑ ω ∈ E, clockWeight p K ω
        ≤ ∑ ω ∈ (Finset.univ : Finset (Fin K)).biUnion badAt, clockWeight p K ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => clockWeight_nonneg hp0 hp1 K ω)
    _ ≤ ∑ t : Fin K, ∑ ω ∈ badAt t, clockWeight p K ω :=
          sum_biUnion_le Finset.univ badAt _ (clockWeight_nonneg hp0 hp1 K)
    _ ≤ ∑ _t : Fin K, (Fintype.card V : ℝ) ^ 2 * p ^ 2 := Finset.sum_le_sum (fun t _ => hbad_le t)
    _ = (K : ℝ) * (Fintype.card V : ℝ) ^ 2 * p ^ 2 := by simp [mul_assoc]

/-! ## 3. Permanence of 2×2 monochromatic squares and triggered flips -/

/-- Under ANY trajectory (even with collisions!), a 2×2 unit square in `ℤ × ℤ`
whose 4 corners all have `readBox = c` stays `c` at all future ticks! -/
lemma unit_square_permanent {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (x y dx dy : ℤ)
    (hdx : dx = 1 ∨ dx = -1) (hdy : dy = 1 ∨ dy = -1) (c : Bool)
    {t₀ : ℕ}
    (h00 : readBox ext (boxTraj ext s ω t₀) x y = c)
    (h10 : readBox ext (boxTraj ext s ω t₀) (x + dx) y = c)
    (h01 : readBox ext (boxTraj ext s ω t₀) x (y + dy) = c)
    (h11 : readBox ext (boxTraj ext s ω t₀) (x + dx) (y + dy) = c) :
    ∀ t ≥ t₀, t ≤ K →
      readBox ext (boxTraj ext s ω t) x y = c ∧
      readBox ext (boxTraj ext s ω t) (x + dx) y = c ∧
      readBox ext (boxTraj ext s ω t) x (y + dy) = c ∧
      readBox ext (boxTraj ext s ω t) (x + dx) (y + dy) = c := by
  -- Helper: if a site (a,b) has color c and two axial neighbors (a+ux,b), (a,b+uy) have color c,
  -- then after one stepClocks its readBox value is still c.
  have hkeep : ∀ (st : Box m → Bool) (r : Box m → Bool) (a b ux uy : ℤ),
      (ux = 1 ∨ ux = -1) → (uy = 1 ∨ uy = -1) →
      readBox ext st a b = c →
      readBox ext st (a + ux) b = c →
      readBox ext st a (b + uy) = c →
      readBox ext (stepClocks (boxGraph m) ext st r) a b = c := by
    intro st r a b ux uy hux huy hab hax hay
    unfold readBox
    split_ifs with h
    · let v : Box m := (⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩)
      have hvx : (v.1.val : ℤ) = a := by dsimp [v]; omega
      have hvy : (v.2.val : ℤ) = b := by dsimp [v]; omega
      change stepClocks (boxGraph m) ext st r v = c
      unfold stepClocks
      have hst : st v = c := by
        have h1 := readBox_in ext st v
        rw [hvx, hvy] at h1; exact h1.symm.trans hab
      split_ifs
      · rw [voteG_boxGraph_eq, hvx, hvy, hab]
        rcases hux with rfl | rfl <;> rcases huy with rfl | rfl
        · rw [hax, hay, maj5_perm23]; exact maj5_permanent c _ _
        · rw [show b + -1 = b - 1 by ring] at hay; rw [hax, hay]
          rw [maj5_perm23, maj5_perm34, maj5_perm23]; exact maj5_permanent c _ _
        · rw [show a + -1 = a - 1 by ring] at hax; rw [hax, hay]
          rw [maj5_perm12, maj5_perm23]; exact maj5_permanent c _ _
        · rw [show a + -1 = a - 1 by ring] at hax; rw [show b + -1 = b - 1 by ring] at hay
          rw [hax, hay, maj5_perm12, maj5_perm23, maj5_perm34, maj5_perm23]; exact maj5_permanent c _ _
      · exact hst
    · unfold readBox at hab; simp only [h, ↓reduceDIte] at hab; exact hab
  intro t ht htK
  induction t, ht using Nat.le_induction with
  | base => exact ⟨h00, h10, h01, h11⟩
  | succ t ht ih =>
    obtain ⟨p00, p10, p01, p11⟩ := ih (by omega)
    rw [boxTraj_succ ext s ω (by omega : t < K)]
    have hdx' : -dx = 1 ∨ -dx = -1 := by rcases hdx with rfl | rfl <;> [right; left] <;> norm_num
    have hdy' : -dy = 1 ∨ -dy = -1 := by rcases hdy with rfl | rfl <;> [right; left] <;> norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hkeep _ _ x y dx dy hdx hdy p00 p10 p01
    · exact hkeep _ _ (x + dx) y (-dx) dy hdx' hdy p10 (by simpa using p00) p11
    · exact hkeep _ _ x (y + dy) dx (-dy) hdx hdy' p01 p11 (by simpa using p00)
    · exact hkeep _ _ (x + dx) (y + dy) (-dx) (-dy) hdx' hdy' p11 (by simpa using p01) (by simpa using p10)

/-- At a tick `t < K` with `NoCollision ω`, if site `v` does NOT ring (`ω t v = false`),
then `boxTraj (t + 1) v = boxTraj t v`. And if `v` DOES ring, no other site changes! -/
lemma boxTraj_succ_of_ne {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (hnc : NoCollision ω)
    {t : ℕ} (ht : t < K) {v u : Box m} (hvr : ω ⟨t, ht⟩ v = true) (huv : u ≠ v) :
    boxTraj ext s ω (t + 1) u = boxTraj ext s ω t u := by
  rw [boxTraj_succ ext s ω ht]
  unfold stepClocks
  have hu : ω ⟨t, ht⟩ u = false := by
    cases h : ω ⟨t, ht⟩ u
    · rfl
    · exact absurd (hnc ⟨t, ht⟩ u v h hvr) huv
  simp [hu]

/-- If `v` flips at tick `t` (`boxTraj (t+1) v ≠ boxTraj t v`), then `ω t v = true`,
`voteG (boxTraj t) v = !boxTraj t v`, and under `NoCollision` all other sites are unchanged! -/
lemma flip_implies_ring {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) {t : ℕ} (ht : t < K) {v : Box m}
    (hf : boxTraj ext s ω (t + 1) v ≠ boxTraj ext s ω t v) :
    ω ⟨t, ht⟩ v = true ∧
    voteG (boxGraph m) ext (boxTraj ext s ω t) v = !boxTraj ext s ω t v ∧
    boxTraj ext s ω (t + 1) v = !boxTraj ext s ω t v := by
  rw [boxTraj_succ ext s ω ht] at hf ⊢
  unfold stepClocks at hf ⊢
  cases hr : ω ⟨t, ht⟩ v with
  | false => simp [hr] at hf
  | true =>
    simp only [hr, ↓reduceIte] at hf ⊢
    refine ⟨trivial, ?_, ?_⟩
    · cases h1 : boxTraj ext s ω t v <;> cases h2 : voteG (boxGraph m) ext (boxTraj ext s ω t) v <;>
        simp_all
    · cases h1 : boxTraj ext s ω t v <;> cases h2 : voteG (boxGraph m) ext (boxTraj ext s ω t) v <;>
        simp_all

/-- Every flip from `false` to `true` after the site has already rung at least once is PERMANENT! -/
theorem flip_false_to_true_permanent {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (hnc : NoCollision ω)
    {t₁ : ℕ} (ht₁ : t₁ < K) {v : Box m}
    (hflip : boxTraj ext s ω t₁ v = false ∧ boxTraj ext s ω (t₁ + 1) v = true)
    (hrang : ∃ (t₀ : ℕ) (_ht₀ : t₀ < t₁), ω ⟨t₀, by omega⟩ v = true) :
    ∀ t ≥ t₁ + 1, t ≤ K → boxTraj ext s ω t v = true := by
  -- Find the start `t_start ≤ t₁` of `v`'s uninterrupted spell of `false` ending at `t₁`.
  classical
  have hex_spell : ∃ ts ≤ t₁, ∀ t, ts ≤ t → t ≤ t₁ → boxTraj ext s ω t v = false :=
    ⟨t₁, le_rfl, fun t h1 h2 => by rw [show t = t₁ by omega]; exact hflip.1⟩
  let ts := Nat.find hex_spell
  have hts_le : ts ≤ t₁ := (Nat.find_spec hex_spell).1
  have hts_false : ∀ t, ts ≤ t → t ≤ t₁ → boxTraj ext s ω t v = false :=
    (Nat.find_spec hex_spell).2
  have hts_min : ∀ ts' < ts, ∃ t, ts' ≤ t ∧ t ≤ t₁ ∧ boxTraj ext s ω t v = true := by
    intro ts' hlt
    have hnot := Nat.find_min hex_spell hlt
    push Not at hnot
    obtain ⟨t, h1, h2, h3⟩ := hnot (by omega)
    exact ⟨t, h1, h2, Bool.eq_true_of_not_eq_false h3⟩
  let x : ℤ := v.1.val
  let y : ℤ := v.2.val
  -- Helper: the 4 axial displacements from `v`
  let adj (d : Fin 4) : ℤ × ℤ :=
    match d with | 0 => (1, 0) | 1 => (-1, 0) | 2 => (0, 1) | 3 => (0, -1)
  -- Case split: did some axial neighbor of `v` switch to `true` during `[ts, t₁)` (and stay `true` at `t₁`)?
  by_cases htrig : ∃ d : Fin 4,
      readBox ext (boxTraj ext s ω t₁) (x + (adj d).1) (y + (adj d).2) = true ∧
      ∃ t, ts ≤ t ∧ t < t₁ ∧
        readBox ext (boxTraj ext s ω t) (x + (adj d).1) (y + (adj d).2) = false
  · -- Case 1: Triggered flip! Pick a direction `d` and the LAST tick `tw ∈ [ts, t₁)` where that neighbor was `false`.
    obtain ⟨d, hd_true, t_ex, htex_ge, htex_lt, htex_false⟩ := htrig
    let dx := (adj d).1
    let dy := (adj d).2
    -- Maximize `tw < t₁` with `readBox (traj tw) (x + dx) (y + dy) = false`
    have hS_ne : (Finset.filter (fun tw => ts ≤ tw ∧
        readBox ext (boxTraj ext s ω tw) (x + dx) (y + dy) = false) (Finset.range t₁)).Nonempty :=
      ⟨t_ex, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htex_lt, htex_ge, htex_false⟩⟩
    let tw := (Finset.filter (fun tw => ts ≤ tw ∧
        readBox ext (boxTraj ext s ω tw) (x + dx) (y + dy) = false) (Finset.range t₁)).max' hS_ne
    have htw_mem := Finset.max'_mem _ hS_ne
    simp only [Finset.mem_filter, Finset.mem_range] at htw_mem
    obtain ⟨htw_lt, htw_ge, htw_false⟩ := htw_mem
    -- For all `t` with `tw + 1 ≤ t ≤ t₁`, neighbor `(x+dx, y+dy)` is `true`!
    have htw_after : ∀ t, tw + 1 ≤ t → t ≤ t₁ →
        readBox ext (boxTraj ext s ω t) (x + dx) (y + dy) = true := by
      intro t ht1 ht2
      by_cases hteq : t = t₁
      · subst hteq; exact hd_true
      · cases hc : readBox ext (boxTraj ext s ω t) (x + dx) (y + dy) with
        | true => rfl
        | false =>
          have hmem : t ∈ Finset.filter (fun tw => ts ≤ tw ∧
              readBox ext (boxTraj ext s ω tw) (x + dx) (y + dy) = false) (Finset.range t₁) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hc⟩
          have hle := Finset.le_max' _ t hmem
          omega
    -- Since `(x+dx, y+dy)` flipped from `false` at `tw` to `true` at `tw + 1`, it MUST be an interior Box site `w`!
    have hw_in : 0 ≤ x + dx ∧ x + dx < (m : ℤ) ∧ 0 ≤ y + dy ∧ y + dy < (m : ℤ) := by
      by_contra hout
      have h1 := readBox_out ext (boxTraj ext s ω tw) hout
      have h2 := readBox_out ext (boxTraj ext s ω (tw + 1)) hout
      have htr := htw_after (tw + 1) le_rfl (by omega)
      rw [h1] at htw_false; rw [h2] at htr
      rw [htw_false] at htr; cases htr
    let w : Box m := (⟨(x + dx).toNat, by omega⟩, ⟨(y + dy).toNat, by omega⟩)
    have hwx : (w.1.val : ℤ) = x + dx := by dsimp [w]; omega
    have hwy : (w.2.val : ℤ) = y + dy := by dsimp [w]; omega
    have hw_flip : boxTraj ext s ω (tw + 1) w ≠ boxTraj ext s ω tw w := by
      have h1 : boxTraj ext s ω tw w = false := by
        rw [← readBox_in ext (boxTraj ext s ω tw) w, hwx, hwy]; exact htw_false
      have h2 : boxTraj ext s ω (tw + 1) w = true := by
        rw [← readBox_in ext (boxTraj ext s ω (tw + 1)) w, hwx, hwy]; exact htw_after (tw + 1) le_rfl (by omega)
      rw [h1, h2]; decide
    have hw_info := flip_implies_ring ext s ω (by omega : tw < K) hw_flip
    -- Two perpendicular directions `(px, py)` and `(-px, -py)`
    let px : ℤ := dy
    let py : ℤ := dx
    -- Note: if (dx, dy) = (±1, 0), then (px, py) = (0, ±1); if (0, ±1), then (±1, 0)!
    -- Helper: at tick `tw`, since `w` flipped from `false` to `true` while `v` was `false`,
    -- both diagonal corners `z₁ = (x+dx+px, y+dy+py)` and `z₂ = (x+dx-px, y+dy-py)` were `true` at `tw` (and hence at `tw+1` by `NoCollision`)!
    have hdiag_true : ∀ (sx sy : ℤ), (sx = px ∧ sy = py) ∨ (sx = -px ∧ sy = -py) →
        readBox ext (boxTraj ext s ω (tw + 1)) (x + dx + sx) (y + dy + sy) = true := by
      -- First prove at `tw` via `SquareLock.first`, then transfer to `tw + 1` since `z ≠ w`!
      intro sx sy hsxy
      have hvote_w : voteG (boxGraph m) ext (boxTraj ext s ω tw) w = true := by
        have h1 : boxTraj ext s ω tw w = false := by
          rw [← readBox_in ext (boxTraj ext s ω tw) w, hwx, hwy]; exact htw_false
        rw [hw_info.2.1, h1]; rfl
      have hv_false_tw : readBox ext (boxTraj ext s ω tw) x y = false := by
        rw [readBox_in]; exact hts_false tw htw_ge (by omega)
      have hz_tw : readBox ext (boxTraj ext s ω tw) (x + dx + sx) (y + dy + sy) = true := by
        rw [voteG_boxGraph_eq, hwx, hwy] at hvote_w
        have hw_f : readBox ext (boxTraj ext s ω tw) (x + dx) (y + dy) = false := htw_false
        rw [hw_f] at hvote_w
        -- Case split on `d : Fin 4` and the sign of `(sx, sy)`!
        fin_cases d <;> dsimp only [adj, dx, dy, px, py] at hvote_w hsxy ⊢
        · -- d = 0: (dx,dy) = (1,0), (px,py) = (0,1)
          have hv' : readBox ext (boxTraj ext s ω tw) (x + 1 - 1) (y + 0) = false := by simpa using hv_false_tw
          rw [hv', maj5_perm12] at hvote_w
          have hpair := SquareLock.first _ _ _ (by rw [maj5_perm23, maj5_perm34]; exact hvote_w)
          -- Wait: exact neighbor order: a0=(x+2,y), a1=(x,y)=false, a2=(x+1,y+1), a3=(x+1,y-1)
          -- Let's use `maj5_eq_of_neighbors` cleanly!
          have hreord : maj5 false false
              (readBox ext (boxTraj ext s ω tw) (x + 1) (y + 0 + 1))
              (readBox ext (boxTraj ext s ω tw) (x + 1) (y + 0 - 1))
              (readBox ext (boxTraj ext s ω tw) (x + 1 + 1) (y + 0)) = true := by
            rw [← hvote_w]; apply maj5_eq_of_neighbors; omega
          have hres := SquareLock.first _ _ _ hreord
          rcases hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using hres.1
          · simpa [sub_eq_add_neg] using hres.2
        · -- d = 1: (dx,dy) = (-1,0), (px,py) = (0,-1)
          have hv' : readBox ext (boxTraj ext s ω tw) (x + -1 + 1) (y + 0) = false := by simpa using hv_false_tw
          rw [hv'] at hvote_w
          have hreord : maj5 false false
              (readBox ext (boxTraj ext s ω tw) (x + -1) (y + 0 - 1))
              (readBox ext (boxTraj ext s ω tw) (x + -1) (y + 0 + 1))
              (readBox ext (boxTraj ext s ω tw) (x + -1 - 1) (y + 0)) = true := by
            rw [← hvote_w]; apply maj5_eq_of_neighbors; omega
          have hres := SquareLock.first _ _ _ hreord
          rcases hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [sub_eq_add_neg] using hres.1
          · simpa using hres.2
        · -- d = 2: (dx,dy) = (0,1), (px,py) = (1,0)
          have hv' : readBox ext (boxTraj ext s ω tw) (x + 0) (y + 1 - 1) = false := by simpa using hv_false_tw
          rw [hv'] at hvote_w
          have hreord : maj5 false false
              (readBox ext (boxTraj ext s ω tw) (x + 0 + 1) (y + 1))
              (readBox ext (boxTraj ext s ω tw) (x + 0 - 1) (y + 1))
              (readBox ext (boxTraj ext s ω tw) (x + 0) (y + 1 + 1)) = true := by
            rw [← hvote_w]; apply maj5_eq_of_neighbors; omega
          have hres := SquareLock.first _ _ _ hreord
          rcases hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using hres.1
          · simpa [sub_eq_add_neg] using hres.2
        · -- d = 3: (dx,dy) = (0,-1), (px,py) = (-1,0)
          have hv' : readBox ext (boxTraj ext s ω tw) (x + 0) (y + -1 + 1) = false := by simpa using hv_false_tw
          rw [hv'] at hvote_w
          have hreord : maj5 false false
              (readBox ext (boxTraj ext s ω tw) (x + 0 - 1) (y + -1))
              (readBox ext (boxTraj ext s ω tw) (x + 0 + 1) (y + -1))
              (readBox ext (boxTraj ext s ω tw) (x + 0) (y + -1 - 1)) = true := by
            rw [← hvote_w]; apply maj5_eq_of_neighbors; omega
          have hres := SquareLock.first _ _ _ hreord
          rcases hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [sub_eq_add_neg] using hres.1
          · simpa using hres.2
      -- Transfer from `tw` to `tw + 1` because `(x + dx + sx, y + dy + sy) ≠ (x + dx, y + dy)`:
      have hne_z : (x + dx + sx, y + dy + sy) ≠ (x + dx, y + dy) := by
        fin_cases d <;> dsimp only [adj, dx, dy, px, py] at hsxy ⊢ <;>
          rcases hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      unfold readBox
      split_ifs with hzin
      · let zsite : Box m := (⟨(x + dx + sx).toNat, by omega⟩, ⟨(y + dy + sy).toNat, by omega⟩)
        have hzw : zsite ≠ w := by
          intro heq
          apply hne_z
          have h1 := congrArg (fun p : Box m => (p.1.val : ℤ)) heq
          have h2 := congrArg (fun p : Box m => (p.2.val : ℤ)) heq
          dsimp [zsite] at h1 h2
          rw [hwx] at h1; rw [hwy] at h2
          exact Prod.ext (by omega) (by omega)
        rw [boxTraj_succ_of_ne ext s ω hnc (by omega : tw < K) hw_info.1 hzw]
        unfold readBox at hz_tw; simp only [hzin] at hz_tw; exact hz_tw
      · unfold readBox at hz_tw; simp only [hzin, ↓reduceDIte] at hz_tw; exact hz_tw
    -- Now prove `SquareLock.During` holds at tick `t₁` for BOTH perpendicular sides `(sx, sy)`!
    have hDuring : ∀ (sx sy : ℤ), (sx = px ∧ sy = py) ∨ (sx = -px ∧ sy = -py) →
        ∀ t, tw + 1 ≤ t → t ≤ t₁ →
          SquareLock.During
            (readBox ext (boxTraj ext s ω t) (x + sx) (y + sy))
            (readBox ext (boxTraj ext s ω t) (x + dx + sx) (y + dy + sy)) := by
      intro sx sy hsxy t ht_lo ht_hi
      induction t, ht_lo using Nat.le_induction with
      | base =>
        rw [hdiag_true sx sy hsxy]
        exact SquareLock.During.start _
      | succ t ht ih =>
        have hih := ih (by omega)
        -- Look at whether any site rings at tick `t`:
        by_cases hring_u : ∃ (hu : 0 ≤ x + sx ∧ x + sx < (m : ℤ) ∧ 0 ≤ y + sy ∧ y + sy < (m : ℤ)),
            ω ⟨t, by omega⟩ (⟨(x + sx).toNat, by omega⟩, ⟨(y + sy).toNat, by omega⟩) = true
        · obtain ⟨hu, hru⟩ := hring_u
          let usite : Box m := (⟨(x + sx).toNat, by omega⟩, ⟨(y + sy).toNat, by omega⟩)
          have hux : (usite.1.val : ℤ) = x + sx := by dsimp [usite]; omega
          have huy : (usite.2.val : ℤ) = y + sy := by dsimp [usite]; omega
          have hne_uz : (x + dx + sx, y + dy + sy) ≠ (x + sx, y + sy) := by
            fin_cases d <;> dsimp only [adj, dx, dy] <;> simp
          -- z does not change at tick t
          have hz_same : readBox ext (boxTraj ext s ω (t + 1)) (x + dx + sx) (y + dy + sy) =
              readBox ext (boxTraj ext s ω t) (x + dx + sx) (y + dy + sy) := by
            unfold readBox
            split_ifs with hz
            · let zsite : Box m := (⟨(x + dx + sx).toNat, by omega⟩, ⟨(y + dy + sy).toNat, by omega⟩)
              have hzu : zsite ≠ usite := by
                intro heq; apply hne_uz
                have h1 := congrArg (fun p : Box m => (p.1.val : ℤ)) heq
                have h2 := congrArg (fun p : Box m => (p.2.val : ℤ)) heq
                dsimp [zsite] at h1 h2; rw [hux] at h1; rw [huy] at h2
                exact Prod.ext (by omega) (by omega)
              exact boxTraj_succ_of_ne ext s ω hnc (by omega : t < K) hru hzu
            · rfl
          -- u updates via maj5 with two neighbors v (= false) and z!
          have hu_upd : ∃ a b : Bool,
              readBox ext (boxTraj ext s ω (t + 1)) (x + sx) (y + sy) =
              maj5 (readBox ext (boxTraj ext s ω t) (x + sx) (y + sy)) false
                   (readBox ext (boxTraj ext s ω t) (x + dx + sx) (y + dy + sy)) a b := by
            have hv_f : readBox ext (boxTraj ext s ω t) x y = false := by
              rw [readBox_in]; exact hts_false t (by omega) (by omega)
            have hstep_u : readBox ext (boxTraj ext s ω (t + 1)) (x + sx) (y + sy) =
                voteG (boxGraph m) ext (boxTraj ext s ω t) usite := by
              rw [← hux, ← huy, readBox_in, boxTraj_succ ext s ω (by omega : t < K)]
              unfold stepClocks; dsimp only [usite]; rw [if_pos hru]
            rw [hstep_u, voteG_boxGraph_eq, hux, huy]
            fin_cases d <;> dsimp only [adj, dx, dy, px, py] at hsxy ⊢ <;>
              rcases hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try simp only [neg_neg, neg_zero]
            · refine ⟨readBox ext (boxTraj ext s ω t) (x - 1) (y + 1),
                      readBox ext (boxTraj ext s ω t) x (y + 2), ?_⟩
              have hv' : readBox ext (boxTraj ext s ω t) (x + 0) (y + 1 - 1) = false := by simpa using hv_f
              have hz' : readBox ext (boxTraj ext s ω t) (x + 0 + 1) (y + 1) =
                  readBox ext (boxTraj ext s ω t) (x + 1 + 0) (y + 0 + 1) := by congr 1 <;> ring
              have ha' : readBox ext (boxTraj ext s ω t) (x + 0 - 1) (y + 1) =
                  readBox ext (boxTraj ext s ω t) (x - 1) (y + 1) := by congr 1 <;> ring
              have hb' : readBox ext (boxTraj ext s ω t) (x + 0) (y + 1 + 1) =
                  readBox ext (boxTraj ext s ω t) x (y + 2) := by congr 1 <;> ring
              rw [hv', hz', ha', hb']; apply maj5_eq_of_neighbors; omega
            · refine ⟨readBox ext (boxTraj ext s ω t) (x - 1) (y - 1),
                      readBox ext (boxTraj ext s ω t) x (y - 2), ?_⟩
              have hv' : readBox ext (boxTraj ext s ω t) (x + 0) (y + -1 + 1) = false := by simpa using hv_f
              have hz' : readBox ext (boxTraj ext s ω t) (x + 0 + 1) (y + -1) =
                  readBox ext (boxTraj ext s ω t) (x + 1 + 0) (y + 0 + -1) := by congr 1 <;> ring
              have ha' : readBox ext (boxTraj ext s ω t) (x + 0 - 1) (y + -1) =
                  readBox ext (boxTraj ext s ω t) (x - 1) (y - 1) := by congr 1 <;> ring
              have hb' : readBox ext (boxTraj ext s ω t) (x + 0) (y + -1 - 1) =
                  readBox ext (boxTraj ext s ω t) x (y - 2) := by congr 1 <;> ring
              rw [hv', hz', ha', hb']; apply maj5_eq_of_neighbors; omega
            · refine ⟨readBox ext (boxTraj ext s ω t) (x + 1) (y - 1),
                      readBox ext (boxTraj ext s ω t) x (y - 2), ?_⟩
              have hv' : readBox ext (boxTraj ext s ω t) (x + 0) (y + -1 + 1) = false := by simpa using hv_f
              have hz' : readBox ext (boxTraj ext s ω t) (x + 0 - 1) (y + -1) =
                  readBox ext (boxTraj ext s ω t) (x + -1 + 0) (y + 0 + -1) := by congr 1 <;> ring
              have ha' : readBox ext (boxTraj ext s ω t) (x + 0 + 1) (y + -1) =
                  readBox ext (boxTraj ext s ω t) (x + 1) (y - 1) := by congr 1 <;> ring
              have hb' : readBox ext (boxTraj ext s ω t) (x + 0) (y + -1 - 1) =
                  readBox ext (boxTraj ext s ω t) x (y - 2) := by congr 1 <;> ring
              rw [hv', hz', ha', hb']; apply maj5_eq_of_neighbors; omega
            · refine ⟨readBox ext (boxTraj ext s ω t) (x + 1) (y + 1),
                      readBox ext (boxTraj ext s ω t) x (y + 2), ?_⟩
              have hv' : readBox ext (boxTraj ext s ω t) (x + 0) (y + 1 - 1) = false := by simpa using hv_f
              have hz' : readBox ext (boxTraj ext s ω t) (x + 0 - 1) (y + 1) =
                  readBox ext (boxTraj ext s ω t) (x + -1 + 0) (y + 0 + 1) := by congr 1 <;> ring
              have ha' : readBox ext (boxTraj ext s ω t) (x + 0 + 1) (y + 1) =
                  readBox ext (boxTraj ext s ω t) (x + 1) (y + 1) := by congr 1 <;> ring
              have hb' : readBox ext (boxTraj ext s ω t) (x + 0) (y + 1 + 1) =
                  readBox ext (boxTraj ext s ω t) x (y + 2) := by congr 1 <;> ring
              rw [hv', hz', ha', hb']; apply maj5_eq_of_neighbors; omega
            · refine ⟨readBox ext (boxTraj ext s ω t) (x + 2) y,
                      readBox ext (boxTraj ext s ω t) (x + 1) (y - 1), ?_⟩
              have hv' : readBox ext (boxTraj ext s ω t) (x + 1 - 1) (y + 0) = false := by simpa using hv_f
              have hz' : readBox ext (boxTraj ext s ω t) (x + 1) (y + 0 + 1) =
                  readBox ext (boxTraj ext s ω t) (x + 0 + 1) (y + 1 + 0) := by congr 1 <;> ring
              have ha' : readBox ext (boxTraj ext s ω t) (x + 1 + 1) (y + 0) =
                  readBox ext (boxTraj ext s ω t) (x + 2) y := by congr 1 <;> ring
              have hb' : readBox ext (boxTraj ext s ω t) (x + 1) (y + 0 - 1) =
                  readBox ext (boxTraj ext s ω t) (x + 1) (y - 1) := by congr 1 <;> ring
              rw [hv', hz', ha', hb']; apply maj5_eq_of_neighbors; omega
            · refine ⟨readBox ext (boxTraj ext s ω t) (x - 2) y,
                      readBox ext (boxTraj ext s ω t) (x - 1) (y - 1), ?_⟩
              have hv' : readBox ext (boxTraj ext s ω t) (x + -1 + 1) (y + 0) = false := by simpa using hv_f
              have hz' : readBox ext (boxTraj ext s ω t) (x + -1) (y + 0 + 1) =
                  readBox ext (boxTraj ext s ω t) (x + 0 + -1) (y + 1 + 0) := by congr 1 <;> ring
              have ha' : readBox ext (boxTraj ext s ω t) (x + -1 - 1) (y + 0) =
                  readBox ext (boxTraj ext s ω t) (x - 2) y := by congr 1 <;> ring
              have hb' : readBox ext (boxTraj ext s ω t) (x + -1) (y + 0 - 1) =
                  readBox ext (boxTraj ext s ω t) (x - 1) (y - 1) := by congr 1 <;> ring
              rw [hv', hz', ha', hb']; apply maj5_eq_of_neighbors; omega
            · refine ⟨readBox ext (boxTraj ext s ω t) (x - 2) y,
                      readBox ext (boxTraj ext s ω t) (x - 1) (y + 1), ?_⟩
              have hv' : readBox ext (boxTraj ext s ω t) (x + -1 + 1) (y + 0) = false := by simpa using hv_f
              have hz' : readBox ext (boxTraj ext s ω t) (x + -1) (y + 0 - 1) =
                  readBox ext (boxTraj ext s ω t) (x + 0 + -1) (y + -1 + 0) := by congr 1 <;> ring
              have ha' : readBox ext (boxTraj ext s ω t) (x + -1 - 1) (y + 0) =
                  readBox ext (boxTraj ext s ω t) (x - 2) y := by congr 1 <;> ring
              have hb' : readBox ext (boxTraj ext s ω t) (x + -1) (y + 0 + 1) =
                  readBox ext (boxTraj ext s ω t) (x - 1) (y + 1) := by congr 1 <;> ring
              rw [hv', hz', ha', hb']; apply maj5_eq_of_neighbors; omega
            · refine ⟨readBox ext (boxTraj ext s ω t) (x + 2) y,
                      readBox ext (boxTraj ext s ω t) (x + 1) (y + 1), ?_⟩
              have hv' : readBox ext (boxTraj ext s ω t) (x + 1 - 1) (y + 0) = false := by simpa using hv_f
              have hz' : readBox ext (boxTraj ext s ω t) (x + 1) (y + 0 - 1) =
                  readBox ext (boxTraj ext s ω t) (x + 0 + 1) (y + -1 + 0) := by congr 1 <;> ring
              have ha' : readBox ext (boxTraj ext s ω t) (x + 1 + 1) (y + 0) =
                  readBox ext (boxTraj ext s ω t) (x + 2) y := by congr 1 <;> ring
              have hb' : readBox ext (boxTraj ext s ω t) (x + 1) (y + 0 + 1) =
                  readBox ext (boxTraj ext s ω t) (x + 1) (y + 1) := by congr 1 <;> ring
              rw [hv', hz', ha', hb']; apply maj5_eq_of_neighbors; omega
          obtain ⟨a, b, hu_eq⟩ := hu_upd
          rw [hu_eq, hz_same]
          exact SquareLock.During.atU hih a b
        · -- u does NOT ring at tick t! Check if z rings at tick t!
          have hu_same : readBox ext (boxTraj ext s ω (t + 1)) (x + sx) (y + sy) =
              readBox ext (boxTraj ext s ω t) (x + sx) (y + sy) := by
            unfold readBox
            split_ifs with hu
            · rw [boxTraj_succ ext s ω (by omega : t < K)]
              unfold stepClocks
              have hnr : ω ⟨t, by omega⟩ (⟨(x + sx).toNat, by omega⟩, ⟨(y + sy).toNat, by omega⟩) = false := by
                cases h : ω ⟨t, by omega⟩ (⟨(x + sx).toNat, by omega⟩, ⟨(y + sy).toNat, by omega⟩)
                · rfl
                · exfalso; exact hring_u ⟨hu, h⟩
              simp [hnr]
            · rfl
          by_cases hring_z : ∃ (hz : 0 ≤ x + dx + sx ∧ x + dx + sx < (m : ℤ) ∧
              0 ≤ y + dy + sy ∧ y + dy + sy < (m : ℤ)),
              ω ⟨t, by omega⟩ (⟨(x + dx + sx).toNat, by omega⟩, ⟨(y + dy + sy).toNat, by omega⟩) = true
          · obtain ⟨hz, hrz⟩ := hring_z
            let zsite : Box m := (⟨(x + dx + sx).toNat, by omega⟩, ⟨(y + dy + sy).toNat, by omega⟩)
            have hzx : (zsite.1.val : ℤ) = x + dx + sx := by dsimp [zsite]; omega
            have hzy : (zsite.2.val : ℤ) = y + dy + sy := by dsimp [zsite]; omega
            have hz_upd : ∃ a b : Bool,
                readBox ext (boxTraj ext s ω (t + 1)) (x + dx + sx) (y + dy + sy) =
                maj5 (readBox ext (boxTraj ext s ω t) (x + dx + sx) (y + dy + sy)) true
                     (readBox ext (boxTraj ext s ω t) (x + sx) (y + sy)) a b := by
              have hw_t : readBox ext (boxTraj ext s ω t) (x + dx) (y + dy) = true :=
                htw_after t ht (by omega)
              have hstep_z : readBox ext (boxTraj ext s ω (t + 1)) (x + dx + sx) (y + dy + sy) =
                  voteG (boxGraph m) ext (boxTraj ext s ω t) zsite := by
                rw [← hzx, ← hzy, readBox_in, boxTraj_succ ext s ω (by omega : t < K)]
                unfold stepClocks; dsimp only [zsite]; rw [if_pos hrz]
              rw [hstep_z, voteG_boxGraph_eq, hzx, hzy]
              fin_cases d <;> dsimp only [adj, dx, dy, px, py] at hsxy hw_t ⊢ <;>
                rcases hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> try simp only [neg_neg, neg_zero]
              · refine ⟨readBox ext (boxTraj ext s ω t) (x + 1 + 0 + 1) (y + 0 + 1),
                        readBox ext (boxTraj ext s ω t) (x + 1 + 0) (y + 0 + 1 + 1), ?_⟩
                have hw' : readBox ext (boxTraj ext s ω t) (x + 1 + 0) (y + 0 + 1 - 1) = true := by simpa using hw_t
                have hu' : readBox ext (boxTraj ext s ω t) (x + 1 + 0 - 1) (y + 0 + 1) =
                    readBox ext (boxTraj ext s ω t) (x + 0) (y + 1) := by congr 1 <;> ring
                rw [hw', hu']; apply maj5_eq_of_neighbors; omega
              · refine ⟨readBox ext (boxTraj ext s ω t) (x + 1 + 0 + 1) (y + 0 + -1),
                        readBox ext (boxTraj ext s ω t) (x + 1 + 0) (y + 0 + -1 - 1), ?_⟩
                have hw' : readBox ext (boxTraj ext s ω t) (x + 1 + 0) (y + 0 + -1 + 1) = true := by simpa using hw_t
                have hu' : readBox ext (boxTraj ext s ω t) (x + 1 + 0 - 1) (y + 0 + -1) =
                    readBox ext (boxTraj ext s ω t) (x + 0) (y + -1) := by congr 1 <;> ring
                rw [hw', hu']; apply maj5_eq_of_neighbors; omega
              · refine ⟨readBox ext (boxTraj ext s ω t) (x + -1 + 0 - 1) (y + 0 + -1),
                        readBox ext (boxTraj ext s ω t) (x + -1 + 0) (y + 0 + -1 - 1), ?_⟩
                have hw' : readBox ext (boxTraj ext s ω t) (x + -1 + 0) (y + 0 + -1 + 1) = true := by simpa using hw_t
                have hu' : readBox ext (boxTraj ext s ω t) (x + -1 + 0 + 1) (y + 0 + -1) =
                    readBox ext (boxTraj ext s ω t) (x + 0) (y + -1) := by congr 1 <;> ring
                rw [hw', hu']; apply maj5_eq_of_neighbors; omega
              · refine ⟨readBox ext (boxTraj ext s ω t) (x + -1 + 0 - 1) (y + 0 + 1),
                        readBox ext (boxTraj ext s ω t) (x + -1 + 0) (y + 0 + 1 + 1), ?_⟩
                have hw' : readBox ext (boxTraj ext s ω t) (x + -1 + 0) (y + 0 + 1 - 1) = true := by simpa using hw_t
                have hu' : readBox ext (boxTraj ext s ω t) (x + -1 + 0 + 1) (y + 0 + 1) =
                    readBox ext (boxTraj ext s ω t) (x + 0) (y + 1) := by congr 1 <;> ring
                rw [hw', hu']; apply maj5_eq_of_neighbors; omega
              · refine ⟨readBox ext (boxTraj ext s ω t) (x + 0 + 1 + 1) (y + 1 + 0),
                        readBox ext (boxTraj ext s ω t) (x + 0 + 1) (y + 1 + 0 + 1), ?_⟩
                have hw' : readBox ext (boxTraj ext s ω t) (x + 0 + 1 - 1) (y + 1 + 0) = true := by simpa using hw_t
                have hu' : readBox ext (boxTraj ext s ω t) (x + 0 + 1) (y + 1 + 0 - 1) =
                    readBox ext (boxTraj ext s ω t) (x + 1) (y + 0) := by congr 1 <;> ring
                rw [hw', hu']; apply maj5_eq_of_neighbors; omega
              · refine ⟨readBox ext (boxTraj ext s ω t) (x + 0 + -1 - 1) (y + 1 + 0),
                        readBox ext (boxTraj ext s ω t) (x + 0 + -1) (y + 1 + 0 + 1), ?_⟩
                have hw' : readBox ext (boxTraj ext s ω t) (x + 0 + -1 + 1) (y + 1 + 0) = true := by simpa using hw_t
                have hu' : readBox ext (boxTraj ext s ω t) (x + 0 + -1) (y + 1 + 0 - 1) =
                    readBox ext (boxTraj ext s ω t) (x + -1) (y + 0) := by congr 1 <;> ring
                rw [hw', hu']; apply maj5_eq_of_neighbors; omega
              · refine ⟨readBox ext (boxTraj ext s ω t) (x + 0 + -1 - 1) (y + -1 + 0),
                        readBox ext (boxTraj ext s ω t) (x + 0 + -1) (y + -1 + 0 - 1), ?_⟩
                have hw' : readBox ext (boxTraj ext s ω t) (x + 0 + -1 + 1) (y + -1 + 0) = true := by simpa using hw_t
                have hu' : readBox ext (boxTraj ext s ω t) (x + 0 + -1) (y + -1 + 0 + 1) =
                    readBox ext (boxTraj ext s ω t) (x + -1) (y + 0) := by congr 1 <;> ring
                rw [hw', hu']; apply maj5_eq_of_neighbors; omega
              · refine ⟨readBox ext (boxTraj ext s ω t) (x + 0 + 1 + 1) (y + -1 + 0),
                        readBox ext (boxTraj ext s ω t) (x + 0 + 1) (y + -1 + 0 - 1), ?_⟩
                have hw' : readBox ext (boxTraj ext s ω t) (x + 0 + 1 - 1) (y + -1 + 0) = true := by simpa using hw_t
                have hu' : readBox ext (boxTraj ext s ω t) (x + 0 + 1) (y + -1 + 0 + 1) =
                    readBox ext (boxTraj ext s ω t) (x + 1) (y + 0) := by congr 1 <;> ring
                rw [hw', hu']; apply maj5_eq_of_neighbors; omega
            obtain ⟨a, b, hz_eq⟩ := hz_upd
            rw [hu_same, hz_eq]
            exact SquareLock.During.atZ hih a b
          · -- Neither u nor z rings at tick t: both unchanged!
            have hz_same : readBox ext (boxTraj ext s ω (t + 1)) (x + dx + sx) (y + dy + sy) =
                readBox ext (boxTraj ext s ω t) (x + dx + sx) (y + dy + sy) := by
              unfold readBox
              split_ifs with hz
              · rw [boxTraj_succ ext s ω (by omega : t < K)]
                unfold stepClocks
                have hnr : ω ⟨t, by omega⟩ (⟨(x + dx + sx).toNat, by omega⟩, ⟨(y + dy + sy).toNat, by omega⟩) = false := by
                  cases h : ω ⟨t, by omega⟩ (⟨(x + dx + sx).toNat, by omega⟩, ⟨(y + dy + sy).toNat, by omega⟩)
                  · rfl
                  · exfalso; exact hring_z ⟨hz, h⟩
                simp [hnr]
              · rfl
            rw [hu_same, hz_same]
            exact hih
    -- Apply `SquareLock.completion` at tick `t₁`!
    have hv_info := flip_implies_ring ext s ω ht₁ (by rw [hflip.1, hflip.2]; decide)
    have hvote_v : voteG (boxGraph m) ext (boxTraj ext s ω t₁) v = true := by
      rw [hv_info.2.1, hflip.1]; rfl
    have hD1 := hDuring px py (Or.inl ⟨rfl, rfl⟩) t₁ (by omega) le_rfl
    have hD2 := hDuring (-px) (-py) (Or.inr ⟨rfl, rfl⟩) t₁ (by omega) le_rfl
    have hv_maj : maj5 false true
        (readBox ext (boxTraj ext s ω t₁) (x + px) (y + py))
        (readBox ext (boxTraj ext s ω t₁) (x + -px) (y + -py))
        (readBox ext (boxTraj ext s ω t₁) (x - dx) (y - dy)) = true := by
      rw [voteG_boxGraph_eq] at hvote_v
      have hvf : readBox ext (boxTraj ext s ω t₁) x y = false := by rw [readBox_in]; exact hflip.1
      rw [hvf] at hvote_v
      fin_cases d <;> dsimp only [adj, dx, dy, px, py] at hd_true ⊢
      · have hwt : readBox ext (boxTraj ext s ω t₁) (x + 1) y = true := by simpa using hd_true
        rw [hwt] at hvote_v; refine Eq.trans ?_ hvote_v; apply maj5_eq_of_neighbors
        simp only [x, y, sub_eq_add_neg, add_zero, neg_zero]; omega
      · have hwt : readBox ext (boxTraj ext s ω t₁) (x - 1) y = true := by simpa [sub_eq_add_neg] using hd_true
        rw [hwt] at hvote_v; refine Eq.trans ?_ hvote_v; apply maj5_eq_of_neighbors
        simp only [x, y, sub_eq_add_neg, add_zero, neg_zero, neg_neg]; omega
      · have hwt : readBox ext (boxTraj ext s ω t₁) x (y + 1) = true := by simpa using hd_true
        rw [hwt] at hvote_v; refine Eq.trans ?_ hvote_v; apply maj5_eq_of_neighbors
        simp only [x, y, sub_eq_add_neg, add_zero, neg_zero]; omega
      · have hwt : readBox ext (boxTraj ext s ω t₁) x (y - 1) = true := by simpa [sub_eq_add_neg] using hd_true
        rw [hwt] at hvote_v; refine Eq.trans ?_ hvote_v; apply maj5_eq_of_neighbors
        simp only [x, y, sub_eq_add_neg, add_zero, neg_zero, neg_neg]; omega
    have hcomp := SquareLock.completion hD1 hD2 hv_maj
    -- Helper: transfer any site `(a, b) ≠ (x, y)` from `t₁` to `t₁ + 1` via `NoCollision`!
    have hsame_t1 : ∀ a b : ℤ, (a, b) ≠ (x, y) →
        readBox ext (boxTraj ext s ω (t₁ + 1)) a b = readBox ext (boxTraj ext s ω t₁) a b := by
      intro a b hab
      unfold readBox
      split_ifs with h
      · let site : Box m := (⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩)
        have hne : site ≠ v := by
          intro heq; apply hab
          have h1 := congrArg (fun p : Box m => (p.1.val : ℤ)) heq
          have h2 := congrArg (fun p : Box m => (p.2.val : ℤ)) heq
          dsimp [site] at h1 h2; exact Prod.ext (by omega) (by omega)
        exact boxTraj_succ_of_ne ext s ω hnc ht₁ hv_info.1 hne
      · rfl
    -- Conclude permanence via `unit_square_permanent`!
    have hfinish : ∀ (sx sy : ℤ), (sx = px ∧ sy = py) ∨ (sx = -px ∧ sy = -py) →
        readBox ext (boxTraj ext s ω t₁) (x + sx) (y + sy) = true →
        readBox ext (boxTraj ext s ω t₁) (x + dx + sx) (y + dy + sy) = true →
        ∀ t ≥ t₁ + 1, t ≤ K → boxTraj ext s ω t v = true := by
      intro sx sy hsxy hu_t hz_t t ht htK
      have hv_t1 : readBox ext (boxTraj ext s ω (t₁ + 1)) x y = true := by
        rw [readBox_in]; exact hflip.2
      have hw_t1 : readBox ext (boxTraj ext s ω (t₁ + 1)) (x + dx) (y + dy) = true := by
        rw [hsame_t1 _ _ (by fin_cases d <;> dsimp only [adj, dx, dy] <;> simp)]
        exact hd_true
      have hu_t1 : readBox ext (boxTraj ext s ω (t₁ + 1)) (x + sx) (y + sy) = true := by
        rw [hsame_t1 _ _ (by fin_cases d <;> dsimp only [adj, dx, dy, px, py] at hsxy ⊢ <;>
          rcases hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)]
        exact hu_t
      have hz_t1 : readBox ext (boxTraj ext s ω (t₁ + 1)) (x + dx + sx) (y + dy + sy) = true := by
        rw [hsame_t1 _ _ (by fin_cases d <;> dsimp only [adj, dx, dy, px, py] at hsxy ⊢ <;>
          rcases hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)]
        exact hz_t
      -- Apply `unit_square_permanent` with `(dx+sx, dy+sy)` as the two ±1 axes!
      have hsq : readBox ext (boxTraj ext s ω t) x y = true := by
        fin_cases d <;> dsimp only [adj, dx, dy, px, py] at hsxy hw_t1 hu_t1 hz_t1 ⊢ <;>
          rcases hsxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (unit_square_permanent ext s ω x y 1 1 (Or.inl rfl) (Or.inl rfl) true
            hv_t1 (by simpa using hw_t1) (by simpa using hu_t1) (by simpa using hz_t1) t ht htK).1
        · exact (unit_square_permanent ext s ω x y 1 (-1) (Or.inl rfl) (Or.inr rfl) true
            hv_t1 (by simpa using hw_t1) (by simpa using hu_t1) (by simpa using hz_t1) t ht htK).1
        · exact (unit_square_permanent ext s ω x y (-1) (-1) (Or.inr rfl) (Or.inr rfl) true
            hv_t1 (by simpa using hw_t1) (by simpa using hu_t1) (by simpa using hz_t1) t ht htK).1
        · exact (unit_square_permanent ext s ω x y (-1) 1 (Or.inr rfl) (Or.inl rfl) true
            hv_t1 (by simpa using hw_t1) (by simpa using hu_t1) (by simpa using hz_t1) t ht htK).1
        · exact (unit_square_permanent ext s ω x y 1 1 (Or.inl rfl) (Or.inl rfl) true
            hv_t1 (by simpa using hu_t1) (by simpa using hw_t1) (by simpa using hz_t1) t ht htK).1
        · exact (unit_square_permanent ext s ω x y (-1) 1 (Or.inr rfl) (Or.inl rfl) true
            hv_t1 (by simpa using hu_t1) (by simpa using hw_t1) (by simpa using hz_t1) t ht htK).1
        · exact (unit_square_permanent ext s ω x y (-1) (-1) (Or.inr rfl) (Or.inr rfl) true
            hv_t1 (by simpa using hu_t1) (by simpa using hw_t1) (by simpa using hz_t1) t ht htK).1
        · exact (unit_square_permanent ext s ω x y 1 (-1) (Or.inl rfl) (Or.inr rfl) true
            hv_t1 (by simpa using hu_t1) (by simpa using hw_t1) (by simpa using hz_t1) t ht htK).1
      rw [readBox_in] at hsq
      exact hsq
    rcases hcomp with ⟨hu, hz⟩ | ⟨hu, hz⟩
    · exact hfinish px py (Or.inl ⟨rfl, rfl⟩) hu hz
    · exact hfinish (-px) (-py) (Or.inr ⟨rfl, rfl⟩) hu hz
  · -- Case 2: No axial neighbor switched to `true` during `[ts, t₁)`. Contradiction!
    exfalso
    push Not at htrig
    have hnbr_always : ∀ d : Fin 4,
        readBox ext (boxTraj ext s ω t₁) (x + (adj d).1) (y + (adj d).2) = true →
        ∀ t, ts ≤ t → t ≤ t₁ →
          readBox ext (boxTraj ext s ω t) (x + (adj d).1) (y + (adj d).2) = true := by
      intro d hd t ht1 ht2
      by_cases hteq : t = t₁
      · subst hteq; exact hd
      · exact Bool.eq_true_of_not_eq_false (htrig d hd t ht1 (by omega))
    -- Hence `voteG (traj t) v = true` for all `t ∈ [ts, t₁]`!
    have hvote_always : ∀ t, ts ≤ t → t ≤ t₁ →
        voteG (boxGraph m) ext (boxTraj ext s ω t) v = true := by
      intro t ht1 ht2
      have hv_info := flip_implies_ring ext s ω ht₁ (by rw [hflip.1, hflip.2]; decide)
      have hvt1 : voteG (boxGraph m) ext (boxTraj ext s ω t₁) v = true := by
        rw [hv_info.2.1, hflip.1]; rfl
      have hle_nbr : ∀ d : Fin 4,
          readNbr (boxGraph m) ext (boxTraj ext s ω t₁) v d ≤
          readNbr (boxGraph m) ext (boxTraj ext s ω t) v d := by
        intro d
        cases h1 : readNbr (boxGraph m) ext (boxTraj ext s ω t₁) v d with
        | false => exact Bool.false_le _
        | true =>
          have h1' : readBox ext (boxTraj ext s ω t₁) (x + (adj d).1) (y + (adj d).2) = true := by
            rw [readNbr_boxGraph] at h1
            fin_cases d <;> simpa [adj, x, y, sub_eq_add_neg] using h1
          have h2' := hnbr_always d h1' t ht1 ht2
          rw [readNbr_boxGraph]
          fin_cases d <;> (dsimp only [adj, x, y] at h2' ⊢; simpa [sub_eq_add_neg] using h2'.ge)
      have hmono : voteG (boxGraph m) ext (boxTraj ext s ω t₁) v ≤
          voteG (boxGraph m) ext (boxTraj ext s ω t) v := by
        unfold voteG
        rw [hflip.1, hts_false t ht1 ht2]
        exact maj5_mono le_rfl (hle_nbr 0) (hle_nbr 1) (hle_nbr 2) (hle_nbr 3)
      rw [hvt1] at hmono
      exact Bool.eq_true_of_true_le hmono
    -- Subcase 2a: `ts > 0` is impossible because `v` flipped `true → false` at `ts - 1`!
    have hts_zero : ts = 0 := by
      by_contra hpos
      have hlt : ts - 1 < ts := by omega
      obtain ⟨t', ht'1, ht'2, ht'_true⟩ := hts_min (ts - 1) hlt
      have ht'_eq : t' = ts - 1 := by
        by_contra hne
        have := hts_false t' (by omega) ht'2
        rw [this] at ht'_true; cases ht'_true
      subst ht'_eq
      have hflip_down : boxTraj ext s ω (ts - 1 + 1) v ≠ boxTraj ext s ω (ts - 1) v := by
        rw [show ts - 1 + 1 = ts by omega, hts_false ts le_rfl hts_le, ht'_true]; decide
      have hinfo_down := flip_implies_ring ext s ω (by omega : ts - 1 < K) hflip_down
      -- By `NoCollision`, all 4 neighbors of `v` did not change between `ts - 1` and `ts`!
      have hnbr_same : ∀ d : Fin 4,
          readNbr (boxGraph m) ext (boxTraj ext s ω ts) v d =
          readNbr (boxGraph m) ext (boxTraj ext s ω (ts - 1)) v d := by
        intro d
        unfold readNbr
        cases hgd : (boxGraph m).nbr v d with
        | none => rfl
        | some u =>
          have huv : u ≠ v := by
            rcases v with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
            fin_cases d <;> unfold boxGraph at hgd <;> dsimp only at hgd <;>
              split_ifs at hgd <;> cases hgd <;> intro heq <;>
              (have hx := congrArg (fun p : Box m => p.1.val) heq;
               have hy := congrArg (fun p : Box m => p.2.val) heq;
               dsimp only at hx hy; omega)
          rw [show ts = ts - 1 + 1 by omega]
          exact boxTraj_succ_of_ne ext s ω hnc (by omega : ts - 1 < K) hinfo_down.1 huv
      -- Now at `ts - 1`, `voteG = false` (from `true`), while at `ts`, `voteG = true` (from `false`),
      -- with identical 4 neighbors — impossible!
      have hv_up := hvote_always ts le_rfl hts_le
      have hv_dn : voteG (boxGraph m) ext (boxTraj ext s ω (ts - 1)) v = false := by
        rw [hinfo_down.2.1, ht'_true]; rfl
      unfold voteG at hv_up hv_dn
      rw [hts_false ts le_rfl hts_le, hnbr_same 0, hnbr_same 1, hnbr_same 2, hnbr_same 3] at hv_up
      rw [ht'_true] at hv_dn
      generalize readNbr (boxGraph m) ext (boxTraj ext s ω (ts - 1)) v 0 = a at hv_up hv_dn
      generalize readNbr (boxGraph m) ext (boxTraj ext s ω (ts - 1)) v 1 = b at hv_up hv_dn
      generalize readNbr (boxGraph m) ext (boxTraj ext s ω (ts - 1)) v 2 = c at hv_up hv_dn
      generalize readNbr (boxGraph m) ext (boxTraj ext s ω (ts - 1)) v 3 = e at hv_up hv_dn
      cases a <;> cases b <;> cases c <;> cases e <;> simp [maj5] at hv_up hv_dn
    -- Subcase 2b: `ts = 0`, so `v` rang at some `t₀ < t₁` while `voteG = true`, contradicting `hts_false (t₀ + 1)`!
    obtain ⟨t₀, ht₀_lt, ht₀_ring⟩ := hrang
    have hstep0 : boxTraj ext s ω (t₀ + 1) v = true := by
      rw [boxTraj_succ ext s ω (by omega : t₀ < K)]
      unfold stepClocks
      simp only [ht₀_ring, ↓reduceIte]
      exact hvote_always t₀ (by omega) (by omega)
    have hf0 := hts_false (t₀ + 1) (by omega) (by omega)
    rw [hstep0] at hf0; cases hf0

/-- Symmetry corollary: EVERY flip (either direction!) after a site has rung at least once is permanent! -/
theorem flip_after_first_ring_permanent {m K : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K → Box m → Bool) (hnc : NoCollision ω)
    {t₁ : ℕ} (ht₁ : t₁ < K) {v : Box m}
    (hflip : boxTraj ext s ω (t₁ + 1) v ≠ boxTraj ext s ω t₁ v)
    (hrang : ∃ (t₀ : ℕ) (_ht₀ : t₀ < t₁), ω ⟨t₀, by omega⟩ v = true) :
    ∀ t ≥ t₁ + 1, t ≤ K → boxTraj ext s ω t v = boxTraj ext s ω (t₁ + 1) v := by
  cases hcur : boxTraj ext s ω t₁ v with
  | false =>
    have hnxt : boxTraj ext s ω (t₁ + 1) v = true := by
      rw [hcur] at hflip; exact Bool.eq_true_of_not_eq_false hflip
    intro t ht htK
    rw [hnxt]
    exact flip_false_to_true_permanent ext s ω hnc ht₁ ⟨hcur, hnxt⟩ hrang t ht htK
  | true =>
    have hnxt : boxTraj ext s ω (t₁ + 1) v = false := by
      rw [hcur] at hflip; exact Bool.eq_false_of_not_eq_true hflip
    have hflip' : boxTraj (!ext) (fun u => !s u) ω t₁ v = false ∧
        boxTraj (!ext) (fun u => !s u) ω (t₁ + 1) v = true := by
      rw [boxTraj_not, boxTraj_not, hcur, hnxt]; exact ⟨rfl, rfl⟩
    intro t ht htK
    have hres := flip_false_to_true_permanent (!ext) (fun u => !s u) ω hnc ht₁ hflip' hrang t ht htK
    rw [boxTraj_not] at hres
    rw [hnxt]
    cases hc : boxTraj ext s ω t v <;> simp_all

end MO270761


/-!
# Tile Percolation & Master Exponential Locality (`TilePercolation.lean`)

Proves `localApproxSpec_of_H : HypH → LocalApproxSpec`:
Given a single finite scale `r ≥ 2` (even) and horizon `T₀ > 0` where the coupled `2r × 2r`
test box fails to stabilize and agree on its central `r × r` tile with probability `≤ b < 1/9`,
we establish uniform exponential local approximation on every torus `Site n` (`4*L + 4 ≤ n + 3`).

Incorporates the exit-move and relaxed-walk count `12 * 9^{k-1}` from `@bug2k4`'s `Paths.lean`.
-/

namespace MO270761

open OMA.S_mo_270761

/-! ## 1. Finite-test hypothesis (H) and box probability weights -/

/-- A `2r × 2r` box site `u` lies in the central `r × r` tile. -/
def inCenter (r : ℕ) (u : Fin (2 * r) × Fin (2 * r)) : Prop :=
  r / 2 ≤ u.1.val ∧ u.1.val < r / 2 + r ∧ r / 2 ≤ u.2.val ∧ u.2.val < r / 2 + r

instance (r : ℕ) (u : Fin (2 * r) × Fin (2 * r)) : Decidable (inCenter r u) := by
  unfold inCenter; infer_instance

/-- A `2r × 2r` box is **good** at horizon `K₀` if both `ext = false` and `ext = true`
evolutions are completely frozen on `Box (2*r)` at tick `K₀` and agree on the central `r × r` tile. -/
def isGoodBox (r K₀ : ℕ) (s : Fin (2 * r) × Fin (2 * r) → Bool)
    (ω : Fin K₀ → Fin (2 * r) × Fin (2 * r) → Bool) : Prop :=
  let s0 := execFin (boxGraph (2 * r)) false s ω
  let s1 := execFin (boxGraph (2 * r)) true s ω
  (∀ u, voteG (boxGraph (2 * r)) false s0 u = s0 u) ∧
  (∀ u, voteG (boxGraph (2 * r)) true s1 u = s1 u) ∧
  (∀ u, inCenter r u → s0 u = s1 u)

instance (r K₀ : ℕ) (s : Fin (2 * r) × Fin (2 * r) → Bool)
    (ω : Fin K₀ → Fin (2 * r) × Fin (2 * r) → Bool) : Decidable (isGoodBox r K₀ s ω) := by
  unfold isGoodBox; infer_instance

/-- Product weight on any finite vertex set `V` for `(initial state, K ticks)`. -/
noncomputable def prodWeight (V : Type) [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ)
    (_s : V → Bool) (ω : Fin K → V → Bool) : ℝ :=
  (Fintype.card (V → Bool) : ℝ)⁻¹ * clockWeight p K ω

lemma prodWeight_nonneg {V : Type} [Fintype V] [DecidableEq V] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K : ℕ) (s : V → Bool) (ω : Fin K → V → Bool) :
    0 ≤ prodWeight V p K s ω := by
  unfold prodWeight
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (clockWeight_nonneg hp0 hp1 K ω)

lemma sum_prodWeight_eq_one {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ) :
    ∑ s : V → Bool, ∑ ω : Fin K → V → Bool, prodWeight V p K s ω = 1 := by
  unfold prodWeight
  simp_rw [← Finset.mul_sum, sum_clockWeight_eq_one]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (Fintype.card (V → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact inv_mul_cancel₀ hpos

/-- Bad probability of the `2r × 2r` test box at parameters `(p, K₀)`. -/
noncomputable def badBoxProb (r : ℕ) (p : ℝ) (K₀ : ℕ) : ℝ :=
  ∑ s : Fin (2 * r) × Fin (2 * r) → Bool,
    ∑ ω : Fin K₀ → Fin (2 * r) × Fin (2 * r) → Bool,
      prodWeight (Fin (2 * r) × Fin (2 * r)) p K₀ s ω *
        (if isGoodBox r K₀ s ω then 0 else 1)

/-- Finite-test hypothesis (H): there exist even `r ≥ 2`, `T₀ > 0`, `p₀ ∈ (0, 1]`, and `b < 1/9`
such that for all `0 < p ≤ p₀` and `K₀ = ⌈T₀ / p⌉`, the bad-box probability is `≤ b`. -/
structure HypH where
  r : ℕ
  hr_even : Even r
  hr_ge : 2 ≤ r
  T₀ : ℝ
  hT₀ : 0 < T₀
  p₀ : ℝ
  hp₀ : 0 < p₀
  hp₀_le : p₀ ≤ 1
  b : ℝ
  hb0 : 0 ≤ b
  hb9 : 9 * b < 1
  hbad : ∀ {p : ℝ}, 0 < p → p ≤ p₀ →
    badBoxProb r p (Nat.ceil (T₀ / p)) ≤ b

/-! ## 2. Product-measure factorization on prefixes and disjoint subsets -/

/-- Restricting clocks from `K` ticks to the first `K₀ ≤ K` ticks integrates out the tail. -/
lemma sum_clockWeight_prefix {V : Type} [Fintype V] [DecidableEq V]
    (p : ℝ) {K₀ K : ℕ} (hK : K₀ ≤ K)
    (g : (Fin K₀ → V → Bool) → ℝ) :
    (∑ ω : Fin K → V → Bool, clockWeight p K ω * g (fun t => ω ⟨t.val, by omega⟩)) =
    ∑ ω₀ : Fin K₀ → V → Bool, clockWeight p K₀ ω₀ * g ω₀ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction d with
  | zero =>
    simp
  | succ d ih =>
    -- Split off the last tick `K₀ + d`
    let e : (Fin (K₀ + (d + 1)) → V → Bool) ≃ (Fin (K₀ + d) → V → Bool) × (V → Bool) :=
      { toFun := fun ω => (fun t => ω ⟨t.val, by omega⟩, ω ⟨K₀ + d, by omega⟩)
        invFun := fun p t => if h : t.val < K₀ + d then p.1 ⟨t.val, h⟩ else p.2
        left_inv := fun ω => by
          funext t
          dsimp only
          split_ifs with ht
          · rfl
          · congr 1; ext; dsimp only; have hlt : t.val < K₀ + d + 1 := t.isLt; omega
        right_inv := fun ⟨ω₁, r⟩ => by
          ext t v
          · simp [t.isLt]
          · simp }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type]
    have hcw : ∀ (ω₁ : Fin (K₀ + d) → V → Bool) (r : V → Bool),
        clockWeight p (K₀ + (d + 1)) (e.symm (ω₁, r)) =
        clockWeight p (K₀ + d) ω₁ * bernWeight p r := by
      intro ω₁ r
      unfold clockWeight
      change (∏ t : Fin ((K₀ + d) + 1), bernWeight p (e.symm (ω₁, r) t)) =
        (∏ t : Fin (K₀ + d), bernWeight p (ω₁ t)) * bernWeight p r
      rw [Fin.prod_univ_castSucc]
      congr 1
      · apply Finset.prod_congr rfl; intro t _
        simp [e, t.isLt]
      · simp [e]
    have hg : ∀ (ω₁ : Fin (K₀ + d) → V → Bool) (r : V → Bool),
        g (fun t => e.symm (ω₁, r) ⟨t.val, by have := t.isLt; omega⟩) =
        g (fun t => ω₁ ⟨t.val, by have := t.isLt; omega⟩) := by
      intro ω₁ r
      congr 1; funext t
      have ht : t.val < K₀ + d := Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right K₀ d)
      simp [e, ht]
    simp_rw [hcw, hg]
    calc
      ∑ ω₁ : Fin (K₀ + d) → V → Bool, ∑ r : V → Bool,
          clockWeight p (K₀ + d) ω₁ * bernWeight p r * g (fun t => ω₁ ⟨t.val, by omega⟩)
          = ∑ ω₁ : Fin (K₀ + d) → V → Bool,
              clockWeight p (K₀ + d) ω₁ * g (fun t => ω₁ ⟨t.val, by omega⟩) *
              (∑ r : V → Bool, bernWeight p r) := by
            apply Finset.sum_congr rfl; intro ω₁ _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro r _; ring
      _ = ∑ ω₁ : Fin (K₀ + d) → V → Bool,
            clockWeight p (K₀ + d) ω₁ * g (fun t => ω₁ ⟨t.val, by omega⟩) := by
            simp_rw [sum_bernWeight_eq_one, mul_one]
      _ = ∑ ω₀ : Fin K₀ → V → Bool, clockWeight p K₀ ω₀ * g ω₀ := ih (Nat.le_add_right K₀ d)

/-- Reversing ticks preserves `clockWeight`. -/
lemma clockWeight_rev {V : Type} [Fintype V] (p : ℝ) (K : ℕ) (ω : Fin K → V → Bool) :
    clockWeight p K (fun t => ω t.rev) = clockWeight p K ω := by
  unfold clockWeight
  exact Equiv.prod_comp Fin.revPerm (fun t => bernWeight p (ω t))

/-- Factorization of `prodWeight` across a subset `S ⊆ V` and its complement `Sᶜ`. -/
lemma sum_prodWeight_split {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (p : ℝ) (K : ℕ)
    (f₁ : ({v // v ∈ S} → Bool) → (Fin K → {v // v ∈ S} → Bool) → ℝ)
    (f₂ : ({v // v ∉ S} → Bool) → (Fin K → {v // v ∉ S} → Bool) → ℝ) :
    (∑ s : V → Bool, ∑ ω : Fin K → V → Bool,
      prodWeight V p K s ω *
        (f₁ (fun v => s v.1) (fun t v => ω t v.1) *
         f₂ (fun v => s v.1) (fun t v => ω t v.1))) =
    (∑ s₁ : {v // v ∈ S} → Bool, ∑ ω₁ : Fin K → {v // v ∈ S} → Bool,
      prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
    (∑ s₂ : {v // v ∉ S} → Bool, ∑ ω₂ : Fin K → {v // v ∉ S} → Bool,
      prodWeight {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := by
  let eS : (V → Bool) ≃ ({v // v ∈ S} → Bool) × ({v // v ∉ S} → Bool) :=
    { toFun := fun s => (fun v => s v.1, fun v => s v.1)
      invFun := fun p v => if h : v ∈ S then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
      left_inv := fun s => by funext v; by_cases h : v ∈ S <;> simp [h]
      right_inv := fun ⟨s₁, s₂⟩ => by ext ⟨v, hv⟩ <;> simp [hv] }
  let eW : (Fin K → V → Bool) ≃
      (Fin K → {v // v ∈ S} → Bool) × (Fin K → {v // v ∉ S} → Bool) :=
    { toFun := fun ω => (fun t v => ω t v.1, fun t v => ω t v.1)
      invFun := fun p t v => if h : v ∈ S then p.1 t ⟨v, h⟩ else p.2 t ⟨v, h⟩
      left_inv := fun ω => by funext t v; by_cases h : v ∈ S <;> simp [h]
      right_inv := fun ⟨ω₁, ω₂⟩ => by ext t ⟨v, hv⟩ <;> simp [hv] }
  have hcard : (Fintype.card (V → Bool) : ℝ) =
      (Fintype.card ({v // v ∈ S} → Bool) : ℝ) * (Fintype.card ({v // v ∉ S} → Bool) : ℝ) := by
    exact_mod_cast (Fintype.card_congr eS).trans (Fintype.card_prod _ _)
  have hbern : ∀ (r₁ : {v // v ∈ S} → Bool) (r₂ : {v // v ∉ S} → Bool),
      bernWeight p (eS.symm (r₁, r₂)) = bernWeight p r₁ * bernWeight p r₂ := by
    intro r₁ r₂
    unfold bernWeight
    rw [← Finset.prod_mul_prod_compl S]
    congr 1
    · rw [← Finset.prod_attach S]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [eS, v.2]
    · rw [← Finset.prod_coe_sort Sᶜ]
      let ec : {v // v ∉ S} ≃ {v // v ∈ Sᶜ} :=
        ⟨fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩,
         fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩,
         fun _ => rfl, fun _ => rfl⟩
      rw [← Equiv.prod_comp ec]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [eS, ec, v.2]
  have hcw : ∀ (ω₁ : Fin K → {v // v ∈ S} → Bool) (ω₂ : Fin K → {v // v ∉ S} → Bool),
      clockWeight p K (eW.symm (ω₁, ω₂)) = clockWeight p K ω₁ * clockWeight p K ω₂ := by
    intro ω₁ ω₂
    unfold clockWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    exact hbern (ω₁ t) (ω₂ t)
  rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
  have hsimp : ∀ (s₁ : {v // v ∈ S} → Bool) (s₂ : {v // v ∉ S} → Bool)
      (ω₁ : Fin K → {v // v ∈ S} → Bool) (ω₂ : Fin K → {v // v ∉ S} → Bool),
      prodWeight V p K (eS.symm (s₁, s₂)) (eW.symm (ω₁, ω₂)) *
        (f₁ (fun v => eS.symm (s₁, s₂) v.1) (fun t v => eW.symm (ω₁, ω₂) t v.1) *
         f₂ (fun v => eS.symm (s₁, s₂) v.1) (fun t v => eW.symm (ω₁, ω₂) t v.1)) =
      (prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
      (prodWeight {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := by
    intro s₁ s₂ ω₁ ω₂
    have h1 : (fun v : {v // v ∈ S} => eS.symm (s₁, s₂) v.1) = s₁ := by
      funext v; simp [eS, v.2]
    have h2 : (fun v : {v // v ∉ S} => eS.symm (s₁, s₂) v.1) = s₂ := by
      funext v; simp [eS, v.2]
    have h3 : (fun t (v : {v // v ∈ S}) => eW.symm (ω₁, ω₂) t v.1) = ω₁ := by
      funext t v; simp [eW, v.2]
    have h4 : (fun t (v : {v // v ∉ S}) => eW.symm (ω₁, ω₂) t v.1) = ω₂ := by
      funext t v; simp [eW, v.2]
    rw [h1, h2, h3, h4]
    unfold prodWeight
    rw [hcard, mul_inv, hcw]
    ring
  simp_rw [hsimp]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s₁ _
  rw [Finset.sum_mul]
  calc
    ∑ s₂, ∑ ω₁, ∑ ω₂, (prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
        (prodWeight {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂)
        = ∑ ω₁, ∑ s₂, ∑ ω₂, (prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
            (prodWeight {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := Finset.sum_comm
    _ = ∑ ω₁, (prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) *
          (∑ s₂, ∑ ω₂, prodWeight {v // v ∉ S} p K s₂ ω₂ * f₂ s₂ ω₂) := by
          apply Finset.sum_congr rfl; intro ω₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s₂ _
          rw [Finset.mul_sum]

/-- Reindexing `prodWeight` along an equivalence `e : W ≃ V`. -/
lemma sum_prodWeight_equiv {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : W ≃ V) (p : ℝ) (K : ℕ)
    (f : (V → Bool) → (Fin K → V → Bool) → ℝ) :
    (∑ s : V → Bool, ∑ ω : Fin K → V → Bool, prodWeight V p K s ω * f s ω) =
    ∑ s' : W → Bool, ∑ ω' : Fin K → W → Bool,
      prodWeight W p K s' ω' * f (fun v => s' (e.symm v)) (fun t v => ω' t (e.symm v)) := by
  let eS : (W → Bool) ≃ (V → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let eW : (Fin K → W → Bool) ≃ (Fin K → V → Bool) :=
    Equiv.arrowCongr (Equiv.refl (Fin K)) eS
  rw [← Equiv.sum_comp eS]
  apply Finset.sum_congr rfl; intro s' _
  rw [← Equiv.sum_comp eW]
  apply Finset.sum_congr rfl; intro ω' _
  have hcard : Fintype.card (V → Bool) = Fintype.card (W → Bool) :=
    Fintype.card_congr eS.symm
  have hcw : clockWeight p K (eW ω') = clockWeight p K ω' := by
    unfold clockWeight bernWeight
    apply Finset.prod_congr rfl; intro t _
    exact (Equiv.prod_comp e (fun v => if ω' t (e.symm v) then p else 1 - p)).symm.trans (by
      apply Finset.prod_congr rfl; intro w _; simp)
  unfold prodWeight
  rw [hcard, hcw]
  rfl

/-- Product bound for `k` pairwise disjoint injective embeddings of a domain `B` into `V`. -/
lemma sum_prodWeight_disjoint_all {V B : Type} [Fintype V] [DecidableEq V]
    [Fintype B] [DecidableEq B] (p : ℝ) (K : ℕ)
    (P : (B → Bool) → (Fin K → B → Bool) → Prop) [∀ s ω, Decidable (P s ω)]
    {k : ℕ} (φ : Fin k → B → V)
    (hinj : ∀ i, Function.Injective (φ i))
    (hdisj : ∀ i j, i ≠ j → ∀ a b, φ i a ≠ φ j b) :
    (∑ s : V → Bool, ∑ ω : Fin K → V → Bool,
      prodWeight V p K s ω *
        (if ∀ i : Fin k, P (fun b => s (φ i b)) (fun t b => ω t (φ i b)) then 1 else 0)) =
    (∑ s : B → Bool, ∑ ω : Fin K → B → Bool,
      prodWeight B p K s ω * (if P s ω then 1 else 0)) ^ k := by
  induction k generalizing V with
  | zero =>
    simp [sum_prodWeight_eq_one]
  | succ k ih =>
    let S : Finset V := Finset.univ.image (φ 0)
    have hmem0 : ∀ b : B, φ 0 b ∈ S := fun b => Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    have hnotmem : ∀ (i : Fin k) (b : B), φ i.succ b ∉ S := by
      intro i b hmem
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
      exact hdisj 0 i.succ (Fin.succ_ne_zero i).symm a b ha
    let e0 : B ≃ {v // v ∈ S} :=
      Equiv.ofBijective (fun b => ⟨φ 0 b, hmem0 b⟩)
        ⟨fun a b h => hinj 0 (congrArg Subtype.val h),
         fun ⟨v, hv⟩ => by
           obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
           exact ⟨b, rfl⟩⟩
    let φ' : Fin k → B → {v // v ∉ S} := fun i b => ⟨φ i.succ b, hnotmem i b⟩
    have hinj' : ∀ i, Function.Injective (φ' i) := fun i a b h =>
      hinj i.succ (congrArg Subtype.val h)
    have hdisj' : ∀ i j, i ≠ j → ∀ a b, φ' i a ≠ φ' j b := fun i j hij a b h =>
      hdisj i.succ j.succ (fun heq => hij (Fin.succ_injective _ heq)) a b (congrArg Subtype.val h)
    let f₁ : ({v // v ∈ S} → Bool) → (Fin K → {v // v ∈ S} → Bool) → ℝ :=
      fun s₁ ω₁ => if P (fun b => s₁ (e0 b)) (fun t b => ω₁ t (e0 b)) then 1 else 0
    let f₂ : ({v // v ∉ S} → Bool) → (Fin K → {v // v ∉ S} → Bool) → ℝ :=
      fun s₂ ω₂ => if ∀ i : Fin k, P (fun b => s₂ (φ' i b)) (fun t b => ω₂ t (φ' i b)) then 1 else 0
    have hsplit : ∀ (s : V → Bool) (ω : Fin K → V → Bool),
        (if ∀ i : Fin (k + 1), P (fun b => s (φ i b)) (fun t b => ω t (φ i b)) then (1 : ℝ) else 0) =
        f₁ (fun v => s v.1) (fun t v => ω t v.1) *
        f₂ (fun v => s v.1) (fun t v => ω t v.1) := by
      intro s ω
      have hall : (∀ i : Fin (k + 1), P (fun b => s (φ i b)) (fun t b => ω t (φ i b))) ↔
          P (fun b => s (φ 0 b)) (fun t b => ω t (φ 0 b)) ∧
          (∀ i : Fin k, P (fun b => s (φ i.succ b)) (fun t b => ω t (φ i.succ b))) :=
        Fin.forall_fin_succ
      have he0 : ∀ b : B, (e0 b).1 = φ 0 b := fun _ => rfl
      simp only [f₁, f₂, he0, φ']
      by_cases h0 : P (fun b => s (φ 0 b)) (fun t b => ω t (φ 0 b))
      · by_cases hk : ∀ i : Fin k, P (fun b => s (φ i.succ b)) (fun t b => ω t (φ i.succ b))
        · rw [if_pos (hall.mpr ⟨h0, hk⟩), if_pos h0, if_pos hk, mul_one]
        · rw [if_neg (fun h => hk (hall.mp h).2), if_pos h0, if_neg hk, mul_zero]
      · rw [if_neg (fun h => h0 (hall.mp h).1), if_neg h0, zero_mul]
    simp_rw [hsplit]
    rw [sum_prodWeight_split S p K f₁ f₂]
    have hfirst : (∑ s₁ : {v // v ∈ S} → Bool, ∑ ω₁ : Fin K → {v // v ∈ S} → Bool,
        prodWeight {v // v ∈ S} p K s₁ ω₁ * f₁ s₁ ω₁) =
        ∑ s : B → Bool, ∑ ω : Fin K → B → Bool,
          prodWeight B p K s ω * (if P s ω then 1 else 0) := by
      rw [sum_prodWeight_equiv e0 p K f₁]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro ω _
      simp [f₁]
    rw [hfirst, ih φ' hinj' hdisj', pow_succ']

/-! ## 3. Exit geometry & relaxed walk count `12 * 9^{k-1}` (from `@bug2k4`'s `Paths.lean`) -/

abbrev Step := ℤ × ℤ

def moves : List Step :=
  [(2,-1),(2,0),(2,1),(-2,-1),(-2,0),(-2,1),
   (-1,2),(0,2),(1,2),(-1,-2),(0,-2),(1,-2)]

def outside (x y : ℤ) : Prop := x < -1 ∨ 1 < x ∨ y < -1 ∨ 1 < y

instance (x y : ℤ) : Decidable (outside x y) := by
  unfold outside; infer_instance

lemma exit_move (x y a b : ℤ) (h : ¬ outside x y)
    (step : (a = x ∧ (b = y + 1 ∨ b = y - 1)) ∨
            (b = y ∧ (a = x + 1 ∨ a = x - 1))) (e : outside a b) :
    (a, b) ∈ moves := by
  unfold outside at h e
  have form : ((a = 2 ∨ a = -2) ∧ (b = -1 ∨ b = 0 ∨ b = 1)) ∨
      ((b = 2 ∨ b = -2) ∧ (a = -1 ∨ a = 0 ∨ a = 1)) := by omega
  rcases form with ⟨rfl | rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl | rfl⟩ <;>
    decide

def allowed (u v : Step) : Bool :=
  decide (2 ≤ (u.1 + v.1).natAbs ∨ 2 ≤ (u.2 + v.2).natAbs)

lemma allowed_iff (u v : Step) :
    allowed u v = true ↔ outside (u.1 + v.1) (u.2 + v.2) := by
  simp only [allowed, decide_eq_true_eq, outside]
  omega

def nextMoves (u : Step) : List Step := moves.filter (allowed u)

lemma choices : ∀ u ∈ moves, (nextMoves u).length = 9 := by
  decide +kernel

/-- Explicit list of all relaxed `k`-step move lists (`k ≥ 1`) starting from a move in `moves`. -/
def relaxedTail : ℕ → Step → List (List Step)
  | 0, _ => [[]]
  | n + 1, u => (nextMoves u).flatMap (fun v => (relaxedTail n v).map (fun l => v :: l))

def relaxedWalks : ℕ → List (List Step)
  | 0 => [[]]
  | k + 1 => moves.flatMap (fun u => (relaxedTail k u).map (fun l => u :: l))

lemma relaxedTail_length (n : ℕ) : ∀ u ∈ moves, (relaxedTail n u).length = 9 ^ n := by
  induction n with
  | zero => intro u _; rfl
  | succ n ih =>
    intro u hu
    rw [relaxedTail, List.length_flatMap]
    have hmap : ∀ v ∈ nextMoves u, ((relaxedTail n v).map (fun l => v :: l)).length = 9 ^ n := by
      intro v hv
      rw [List.length_map]
      exact ih v (List.mem_filter.mp hv).1
    have hsum : ∀ (l : List Step), (∀ v ∈ l, ((relaxedTail n v).map (fun r => v :: r)).length = 9 ^ n) →
        (l.map (fun v => ((relaxedTail n v).map (fun r => v :: r)).length)).sum = l.length * 9 ^ n := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.map_cons, List.sum_cons, hl a (by simp),
            iht (fun v hv => hl v (by simp [hv])), List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [hsum _ hmap, choices u hu, Nat.pow_succ, Nat.mul_comm]

lemma relaxedWalks_length (k : ℕ) : (relaxedWalks (k + 1)).length = 12 * 9 ^ k := by
  rw [relaxedWalks, List.length_flatMap]
  have hsum : ∀ (l : List Step), (∀ u ∈ l, ((relaxedTail k u).map (fun r => u :: r)).length = 9 ^ k) →
      (l.map (fun u => ((relaxedTail k u).map (fun r => u :: r)).length)).sum = l.length * 9 ^ k := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t iht =>
      rw [List.map_cons, List.sum_cons, hl a (by simp),
          iht (fun v hv => hl v (by simp [hv])), List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [hsum moves (fun u hu => by rw [List.length_map]; exact relaxedTail_length k u hu)]
  rfl

def AllowedChain : List Step → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => allowed a b = true ∧ AllowedChain (b :: t)

lemma allowedChain_of_getElem {l : List Step}
    (h : ∀ i : ℕ, (hi : i + 1 < l.length) → allowed (l[i]'(by omega)) (l[i + 1]'hi) = true) :
    AllowedChain l := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs =>
      refine ⟨h 0 (by simp), ih (fun i hi => ?_)⟩
      have := h (i + 1) (by simpa using hi)
      simpa using this

lemma mem_relaxedTail : ∀ {n : ℕ} {u : Step} {l : List Step},
    l.length = n →
    (∀ d ∈ l, d ∈ moves) →
    (match l with | [] => True | v :: _ => allowed u v = true) →
    AllowedChain l →
    l ∈ relaxedTail n u
  | 0, _, [], _, _, _, _ => by simp [relaxedTail]
  | n + 1, u, v :: rest, hlen, hmem, hall0, hch => by
    rw [relaxedTail, List.mem_flatMap]
    refine ⟨v, List.mem_filter.mpr ⟨hmem v (by simp), hall0⟩, ?_⟩
    rw [List.mem_map]
    refine ⟨rest, mem_relaxedTail (by simpa using hlen)
      (fun d hd => hmem d (by simp [hd])) ?_ ?_, rfl⟩
    · cases rest with
      | nil => trivial
      | cons w ws => exact hch.1
    · cases rest with
      | nil => trivial
      | cons w ws => exact hch.2

lemma mem_relaxedWalks {k : ℕ} {l : List Step} (hlen : l.length = k + 1)
    (hmem : ∀ d ∈ l, d ∈ moves)
    (hch : AllowedChain l) :
    l ∈ relaxedWalks (k + 1) := by
  cases l with
  | nil => simp at hlen
  | cons u rest =>
    rw [relaxedWalks, List.mem_flatMap]
    refine ⟨u, hmem u (by simp), List.mem_map.mpr ⟨rest, ?_, rfl⟩⟩
    refine mem_relaxedTail (by simpa using hlen) (fun d hd => hmem d (by simp [hd])) ?_ ?_
    · cases rest with
      | nil => trivial
      | cons v vs => exact hch.1
    · cases rest with
      | nil => trivial
      | cons v vs => exact hch.2

/-! ## 4. Greedy exit-subsequence extraction from a 4-connected lattice path -/

/-- Partial sums of a list of steps starting at `(0, 0)`. -/
def walkPos (l : List Step) (i : ℕ) : Step :=
  ((l.take i).foldl (fun acc d => (acc.1 + d.1, acc.2 + d.2)) (0, 0))

lemma walkPos_zero (l : List Step) : walkPos l 0 = (0, 0) := rfl

lemma walkPos_succ (l : List Step) {i : ℕ} (hi : i < l.length) :
    walkPos l (i + 1) = ((walkPos l i).1 + (l[i]).1, (walkPos l i).2 + (l[i]).2) := by
  unfold walkPos
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

/-- Two lattice points are 4-adjacent. -/
def adj4 (p q : Step) : Prop :=
  (q.1 = p.1 ∧ (q.2 = p.2 + 1 ∨ q.2 = p.2 - 1)) ∨
  (q.2 = p.2 ∧ (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1))

/-- Greedy extraction on a 4-connected path `g : Fin m → Step` (`m ≥ 1`) starting at `(0, 0)`
and ending at Chebyshev distance `≥ R` (`R ≥ 2`): extracts `k = (R - 1) / 2 ≥ 1` increments in
`relaxedWalks k` whose `k + 1` vertices all lie in the range of `g` and have pairwise Chebyshev
distance `≥ 2`. -/
lemma greedy_extract {m R : ℕ} (hm : 0 < m) (hR : 3 ≤ R) (g : Fin m → Step)
    (hstart : g ⟨0, hm⟩ = (0, 0))
    (hstep : ∀ i : ℕ, (hi : i + 1 < m) → adj4 (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩))
    (hend : (R : ℤ) ≤ max (g ⟨m - 1, by omega⟩).1.natAbs (g ⟨m - 1, by omega⟩).2.natAbs) :
    let k := (R - 1) / 2
    ∃ l ∈ relaxedWalks k,
      l.length = k ∧
      (∀ i : Fin (k + 1), ∃ j : Fin m, walkPos l i.val = g j) ∧
      (∀ i j : Fin (k + 1), i ≠ j →
        outside ((walkPos l j.val).1 - (walkPos l i.val).1)
                ((walkPos l j.val).2 - (walkPos l i.val).2)) := by
  -- Step 1: construct greedy index list by strong induction on `fuel = m - idx.val`.
  have hbuild : ∀ (fuel : ℕ) (idx : Fin m), m - idx.val ≤ fuel →
      ∃ (idxs : List (Fin m)),
        ∃ (hne : idxs ≠ []),
          idxs.head hne = idx ∧
          idxs.Pairwise (· < ·) ∧
          (∀ a ∈ idxs, ∀ b ∈ idxs, a < b →
            outside ((g b).1 - (g a).1) ((g b).2 - (g a).2)) ∧
          (∀ t : ℕ, (ht : t + 1 < idxs.length) →
            ((g (idxs[t + 1])).1 - (g (idxs[t])).1,
             (g (idxs[t + 1])).2 - (g (idxs[t])).2) ∈ moves) ∧
          ¬ outside ((g ⟨m - 1, by omega⟩).1 - (g (idxs.getLast hne)).1)
                    ((g ⟨m - 1, by omega⟩).2 - (g (idxs.getLast hne)).2) := by
    intro fuel
    induction fuel with
    | zero =>
      intro idx hle
      exfalso; have := idx.isLt; omega
    | succ fuel ih =>
      intro idx hle
      let S : Finset (Fin m) :=
        Finset.univ.filter (fun j : Fin m => idx ≤ j ∧ ¬ outside ((g j).1 - (g idx).1) ((g j).2 - (g idx).2))
      have hidxS : idx ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩
        simp [outside]
      let jmax : Fin m := S.max' ⟨idx, hidxS⟩
      have hjmaxS : jmax ∈ S := Finset.max'_mem S ⟨idx, hidxS⟩
      have hjmax_ge : idx ≤ jmax := (Finset.mem_filter.mp hjmaxS).2.1
      have hjmax_in : ¬ outside ((g jmax).1 - (g idx).1) ((g jmax).2 - (g idx).2) :=
        (Finset.mem_filter.mp hjmaxS).2.2
      by_cases hlast : jmax.val + 1 < m
      · let nxt : Fin m := ⟨jmax.val + 1, hlast⟩
        have hgt_out : ∀ j : Fin m, nxt ≤ j → outside ((g j).1 - (g idx).1) ((g j).2 - (g idx).2) := by
          intro j hj
          by_contra hnot
          have hjS : j ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_trans hjmax_ge (le_trans (show jmax ≤ nxt by exact Nat.le_succ _) hj), hnot⟩
          have hle_max := Finset.le_max' S j hjS
          have : j.val ≤ jmax.val := hle_max
          have : jmax.val + 1 ≤ j.val := hj
          omega
        have hmove : ((g nxt).1 - (g idx).1, (g nxt).2 - (g idx).2) ∈ moves := by
          have hs : adj4 (g jmax) (g nxt) := hstep jmax.val hlast
          have hs' : ((g nxt).1 - (g idx).1 = (g jmax).1 - (g idx).1 ∧
              ((g nxt).2 - (g idx).2 = ((g jmax).2 - (g idx).2) + 1 ∨
               (g nxt).2 - (g idx).2 = ((g jmax).2 - (g idx).2) - 1)) ∨
              ((g nxt).2 - (g idx).2 = (g jmax).2 - (g idx).2 ∧
              ((g nxt).1 - (g idx).1 = ((g jmax).1 - (g idx).1) + 1 ∨
               (g nxt).1 - (g idx).1 = ((g jmax).1 - (g idx).1) - 1)) := by
            rcases hs with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
            · left; exact ⟨by omega, Or.inl (by omega)⟩
            · left; exact ⟨by omega, Or.inr (by omega)⟩
            · right; exact ⟨by omega, Or.inl (by omega)⟩
            · right; exact ⟨by omega, Or.inr (by omega)⟩
          exact exit_move _ _ _ _ hjmax_in hs' (hgt_out nxt le_rfl)
        have hfuel' : m - nxt.val ≤ fuel := by
          have : idx.val ≤ jmax.val := hjmax_ge
          dsimp only [nxt]; omega
        obtain ⟨rest, hrest_ne, hrest_head, hrest_pw, hrest_out, hrest_mv, hrest_last⟩ :=
          ih nxt hfuel'
        have hrest_ge : ∀ b ∈ rest, nxt ≤ b := by
          cases rest with
          | nil => contradiction
          | cons r rs =>
            simp only [List.head_cons] at hrest_head
            subst hrest_head
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact le_rfl
            · exact le_of_lt ((List.pairwise_cons.mp hrest_pw).1 b hb')
        refine ⟨idx :: rest, List.cons_ne_nil _ _, rfl, ?_, ?_, ?_, ?_⟩
        · exact List.pairwise_cons.mpr ⟨fun b hb => lt_of_le_of_lt hjmax_ge
            (lt_of_lt_of_le (show jmax < nxt by exact Nat.lt_succ_self _) (hrest_ge b hb)), hrest_pw⟩
        · intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact absurd hab (lt_irrefl _)
            · exact hgt_out b (hrest_ge b hb')
          · rcases List.mem_cons.mp hb with hb_eq | hb'
            · rw [hb_eq] at hab
              have hlt : idx < a := lt_of_le_of_lt hjmax_ge
                (lt_of_lt_of_le (show jmax < nxt by exact Nat.lt_succ_self _) (hrest_ge a ha'))
              exact absurd (lt_trans hab hlt) (lt_irrefl _)
            · exact hrest_out a ha' b hb' hab
        · intro t ht
          cases t with
          | zero =>
            cases rest with
            | nil => contradiction
            | cons r rs =>
              simp only [List.head_cons] at hrest_head
              subst hrest_head
              simpa using hmove
          | succ t =>
            simpa using hrest_mv t (by simpa using ht)
        · simpa [List.getLast_cons hrest_ne] using hrest_last
      · -- `jmax = m - 1`
        have hjmax_eq : jmax = ⟨m - 1, by omega⟩ := by
          ext; dsimp only; have := jmax.isLt; omega
        refine ⟨[idx], List.cons_ne_nil _ _, rfl, List.pairwise_singleton _ _, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          simp only [List.mem_singleton] at ha hb; subst ha; subst hb
          exact absurd hab (lt_irrefl _)
        · intro t ht; simp at ht
        · simpa [hjmax_eq] using hjmax_in
  -- Apply `hbuild` at `idx = 0`
  obtain ⟨idxs, hne, hhead, hpw, hout, hmv, hlast⟩ := hbuild m ⟨0, hm⟩ (by omega)
  -- Build the full increment list `L_full`
  let Llen := idxs.length - 1
  have hlen_pos : 0 < idxs.length := List.length_pos_of_ne_nil hne
  let Lfull : List Step := List.ofFn (fun t : Fin Llen =>
    ((g (idxs[t.val + 1]'(by have := t.isLt; dsimp only [Llen] at this; omega))).1 -
     (g (idxs[t.val]'(by have := t.isLt; dsimp only [Llen] at this; omega))).1,
     (g (idxs[t.val + 1]'(by have := t.isLt; dsimp only [Llen] at this; omega))).2 -
     (g (idxs[t.val]'(by have := t.isLt; dsimp only [Llen] at this; omega))).2))
  have hLfull_len : Lfull.length = Llen := by simp [Lfull]
  have hwalk_eq : ∀ i : ℕ, (hi : i < idxs.length) → walkPos Lfull i = g (idxs[i]'hi) := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [walkPos_zero]
      have h0 : idxs[0]'hi = idxs.head hne := by
        cases idxs with
        | nil => exact absurd rfl hne
        | cons a as => rfl
      rw [h0, hhead, hstart]
    | succ i ih =>
      intro hi
      have hi' : i < Lfull.length := by rw [hLfull_len]; omega
      rw [walkPos_succ Lfull hi', ih (by omega)]
      simp only [Lfull, List.getElem_ofFn]
      ext <;> dsimp only <;> ring
  -- Bound `R ≤ 2 * Llen + 1`
  have hstep_le2 : ∀ d ∈ Lfull, d.1.natAbs ≤ 2 ∧ d.2.natAbs ≤ 2 := by
    intro d hd
    rw [List.mem_ofFn] at hd
    obtain ⟨t, rfl⟩ := hd
    have hmem := hmv t.val (by omega)
    revert hmem
    generalize ((g (idxs[t.val + 1]'(by omega))).1 - (g (idxs[t.val]'(by omega))).1,
                (g (idxs[t.val + 1]'(by omega))).2 - (g (idxs[t.val]'(by omega))).2) = p
    intro hmem
    fin_cases hmem <;> decide
  have hpos_bound : ∀ i : ℕ, i ≤ Lfull.length →
      (walkPos Lfull i).1.natAbs ≤ 2 * i ∧ (walkPos Lfull i).2.natAbs ≤ 2 * i := by
    intro i
    induction i with
    | zero => intro _; simp [walkPos_zero]
    | succ i ih =>
      intro hi
      rw [walkPos_succ Lfull (by omega)]
      have hprev := ih (by omega)
      have hcur := hstep_le2 (Lfull[i]'(by omega)) (List.getElem_mem _)
      constructor <;> omega
  have hlast_idx : idxs[Llen]'(by omega) = idxs.getLast hne := by
    rw [List.getLast_eq_getElem]
  have hR_le : R ≤ 2 * Llen + 1 := by
    have hb := hpos_bound Llen (by rw [hLfull_len])
    rw [hwalk_eq Llen (by omega), hlast_idx] at hb
    rcases hb with ⟨hb1, hb2⟩
    have hend' : R ≤ max (g ⟨m - 1, by omega⟩).1.natAbs (g ⟨m - 1, by omega⟩).2.natAbs := by
      exact_mod_cast hend
    unfold outside at hlast
    omega
  -- Truncate to `k = (R - 1) / 2 ≥ 1`
  intro k
  have hk_pos : 1 ≤ k := by dsimp only [k]; omega
  have hk_le : k ≤ Llen := by dsimp only [k]; omega
  let l := Lfull.take k
  have hl_len : l.length = k := by simp [l, hLfull_len, hk_le]
  have hl_walk : ∀ i : ℕ, i ≤ k → walkPos l i = walkPos Lfull i := by
    intro i hi
    unfold walkPos
    rw [List.take_take, Nat.min_eq_left hi]
  have hl_mem : ∀ d ∈ l, d ∈ moves := by
    intro d hd
    have hd' := List.mem_of_mem_take hd
    rw [List.mem_ofFn] at hd'
    obtain ⟨t, rfl⟩ := hd'
    exact hmv t.val (by omega)
  have hl_chain : AllowedChain l := by
    apply allowedChain_of_getElem
    intro i hi
    rw [allowed_iff]
    have hi_k : i + 1 < k := by rw [hl_len] at hi; exact hi
    have heq1 : l[i]'(by omega) = Lfull[i]'(by omega) := List.getElem_take
    have heq2 : l[i + 1]'hi = Lfull[i + 1]'(by omega) := List.getElem_take
    rw [heq1, heq2]
    simp only [Lfull, List.getElem_ofFn]
    have hlt : idxs[i]'(by omega) < idxs[i + 2]'(by omega) :=
      List.pairwise_iff_getElem.mp hpw i (i + 2) (by omega) (by omega) (by omega)
    have hsum1 : ((g (idxs[i + 1]'(by omega))).1 - (g (idxs[i]'(by omega))).1) +
        ((g (idxs[i + 2]'(by omega))).1 - (g (idxs[i + 1]'(by omega))).1) =
        (g (idxs[i + 2]'(by omega))).1 - (g (idxs[i]'(by omega))).1 := by ring
    have hsum2 : ((g (idxs[i + 1]'(by omega))).2 - (g (idxs[i]'(by omega))).2) +
        ((g (idxs[i + 2]'(by omega))).2 - (g (idxs[i + 1]'(by omega))).2) =
        (g (idxs[i + 2]'(by omega))).2 - (g (idxs[i]'(by omega))).2 := by ring
    rw [hsum1, hsum2]
    exact hout _ (List.getElem_mem _) _ (List.getElem_mem _) hlt
  have hl_in : l ∈ relaxedWalks k := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hk'] at hl_len ⊢
    exact mem_relaxedWalks hl_len hl_mem hl_chain
  refine ⟨l, hl_in, hl_len, ?_, ?_⟩
  · intro i
    refine ⟨idxs[i.val]'(by omega), ?_⟩
    rw [hl_walk i.val (by omega), hwalk_eq i.val (by omega)]
  · intro i j hij
    rw [hl_walk i.val (by omega), hl_walk j.val (by omega),
        hwalk_eq i.val (by omega), hwalk_eq j.val (by omega)]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hout _ (List.getElem_mem _) _ (List.getElem_mem _)
        (List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hlt)
    · have ho := hout _ (List.getElem_mem _) _ (List.getElem_mem _)
        (List.pairwise_iff_getElem.mp hpw j.val i.val (by omega) (by omega) hgt)
      unfold outside at ho ⊢; omega

/-! ## 5. Time-sliced trajectory, backward chronological agreement, and good-tile permanence -/

/-- Trajectory of `execFin` up to tick `t ≤ K`. -/
def graphTraj {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K : ℕ} (ω : Fin K → V → Bool) (t : ℕ) : V → Bool :=
  execList G ext s ((List.ofFn ω).take t)

lemma graphTraj_zero {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K : ℕ} (ω : Fin K → V → Bool) :
    graphTraj G ext s ω 0 = s := rfl

lemma graphTraj_end {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K : ℕ} (ω : Fin K → V → Bool) :
    graphTraj G ext s ω K = execFin G ext s ω := by
  unfold graphTraj execFin
  rw [List.take_of_length_le (by simp)]

lemma graphTraj_succ {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K : ℕ} (ω : Fin K → V → Bool) {t : ℕ} (ht : t < K) :
    graphTraj G ext s ω (t + 1) = stepClocks G ext (graphTraj G ext s ω t) (ω ⟨t, ht⟩) := by
  unfold graphTraj
  have hlt : t < (List.ofFn ω).length := by simp [ht]
  rw [List.take_succ_eq_append_getElem hlt]
  have hel : (List.ofFn ω)[t]'hlt = ω ⟨t, ht⟩ := by simp
  rw [hel]
  -- `execList` over `l ++ [r]`
  have h_app : ∀ (l : List (V → Bool)) (st : V → Bool) (r : V → Bool),
      execList G ext st (l ++ [r]) = stepClocks G ext (execList G ext st l) r := by
    intro l
    induction l with
    | nil => intro st r; rfl
    | cons a as ih => intro st r; simp [execList, ih]
  exact h_app _ s _

/-- If `s` is frozen on `G`, `execList` leaves `s` unchanged forever. -/
lemma execList_eq_of_frozen {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    (hf : ∀ v, voteG G ext s v = s v) (rs : List (V → Bool)) :
    execList G ext s rs = s := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hstep : stepClocks G ext s r = s := by
      funext v; unfold stepClocks; split_ifs <;> [exact hf v; rfl]
    simp [execList, hstep, ih]

/-- `graphTraj` is invariant after a frozen tick `K₀`. -/
lemma graphTraj_eq_of_frozen {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K : ℕ} (ω : Fin K → V → Bool) {K₀ : ℕ} (hK₀ : K₀ ≤ K)
    (hf : ∀ v, voteG G ext (graphTraj G ext s ω K₀) v = graphTraj G ext s ω K₀ v)
    {t : ℕ} (ht1 : K₀ ≤ t) (ht2 : t ≤ K) :
    graphTraj G ext s ω t = graphTraj G ext s ω K₀ := by
  induction t with
  | zero =>
    have : K₀ = 0 := by omega
    subst this
    rfl
  | succ t ih =>
    by_cases heq : K₀ = t + 1
    · rw [heq]
    · rw [graphTraj_succ G ext s ω (by omega : t < K), ih (by omega) (by omega)]
      funext v; unfold stepClocks; split_ifs <;> [exact hf v; rfl]

/-- Prefix of `graphTraj` agrees with `execFin` on the truncated clock vector. -/
lemma graphTraj_eq_execFin_prefix {V : Type} (G : GridGraph V) (ext : Bool) (s : V → Bool)
    {K₀ K : ℕ} (hK : K₀ ≤ K) (ω : Fin K → V → Bool) :
    graphTraj G ext s ω K₀ = execFin G ext s (fun t : Fin K₀ => ω ⟨t.val, by omega⟩) := by
  unfold graphTraj execFin
  congr 1
  apply List.ext_getElem
  · simp [hK]
  · intro i h1 h2
    simp

/-- **Good-box permanence lemma**: If an embedding `φ : Box (2*r) → V` preserves all internal
neighbors of `boxGraph (2*r)` inside `G`, and `(s ∘ φ, ω|_{0..K₀} ∘ φ)` satisfies `isGoodBox`,
then for ALL ticks `t ∈ [K₀, K]` and ALL central sites `u` (`inCenter r u`),
`graphTraj G ext s ω t (φ u)` equals `execFin (boxGraph (2*r)) false (s ∘ φ) (ω|_{0..K₀} ∘ φ) u`! -/
lemma goodBox_permanent {V : Type} (G : GridGraph V) (ext : Bool)
    (r K₀ K : ℕ) (hK : K₀ ≤ K)
    (φ : Fin (2 * r) × Fin (2 * r) → V)
    (hmap : ∀ (u w : Fin (2 * r) × Fin (2 * r)) (d : Fin 4),
      (boxGraph (2 * r)).nbr u d = some w → G.nbr (φ u) d = some (φ w))
    (s : V → Bool) (ω : Fin K → V → Bool)
    (hgood : isGoodBox r K₀ (fun u => s (φ u))
      (fun t u => ω ⟨t.val, Nat.lt_of_lt_of_le t.isLt hK⟩ (φ u)))
    {t : ℕ} (ht1 : K₀ ≤ t) (ht2 : t ≤ K)
    {u : Fin (2 * r) × Fin (2 * r)} (hu : inCenter r u) :
    graphTraj G ext s ω t (φ u) =
      execFin (boxGraph (2 * r)) false (fun w => s (φ w))
        (fun k w => ω ⟨k.val, Nat.lt_of_lt_of_le k.isLt hK⟩ (φ w)) u := by
  let s_box := fun w => s (φ w)
  let ω_box : Fin K → Fin (2 * r) × Fin (2 * r) → Bool := fun k w => ω k (φ w)
  let rs : List ((Fin (2 * r) × Fin (2 * r) → Bool) × (V → Bool)) :=
    ((List.ofFn ω).take t).map (fun r => (fun w => r (φ w), r))
  have hsand := execList_sandwich (boxGraph (2 * r)) G φ hmap ext
    s_box s_box s (fun _ => le_rfl) (fun _ => le_rfl) rs
    (fun p hp w => by rcases List.mem_map.mp hp with ⟨r, _, rfl⟩; rfl) u
  have hfst : rs.map Prod.fst = (List.ofFn ω_box).take t := by
    apply List.ext_getElem
    · simp [rs]
    · intro i h1 h2; simp [rs, ω_box]
  have hsnd : rs.map Prod.snd = (List.ofFn ω).take t := by
    apply List.ext_getElem
    · simp [rs]
    · intro i h1 h2; simp [rs]
  rw [hfst, hsnd] at hsand
  have hlo : graphTraj (boxGraph (2 * r)) false s_box ω_box t u ≤ graphTraj G ext s ω t (φ u) :=
    hsand.1
  have hhi : graphTraj G ext s ω t (φ u) ≤ graphTraj (boxGraph (2 * r)) true s_box ω_box t u :=
    hsand.2
  have hf0 : ∀ w, voteG (boxGraph (2 * r)) false (graphTraj (boxGraph (2 * r)) false s_box ω_box K₀) w =
      graphTraj (boxGraph (2 * r)) false s_box ω_box K₀ w := by
    rw [graphTraj_eq_execFin_prefix _ _ _ hK]; exact hgood.1
  have hf1 : ∀ w, voteG (boxGraph (2 * r)) true (graphTraj (boxGraph (2 * r)) true s_box ω_box K₀) w =
      graphTraj (boxGraph (2 * r)) true s_box ω_box K₀ w := by
    rw [graphTraj_eq_execFin_prefix _ _ _ hK]; exact hgood.2.1
  rw [graphTraj_eq_of_frozen _ _ _ _ hK hf0 ht1 ht2,
      graphTraj_eq_execFin_prefix _ _ _ hK] at hlo
  rw [graphTraj_eq_of_frozen _ _ _ _ hK hf1 ht1 ht2,
      graphTraj_eq_execFin_prefix _ _ _ hK] at hhi
  have heq : execFin (boxGraph (2 * r)) false s_box (fun k => ω_box ⟨k.val, Nat.lt_of_lt_of_le k.isLt hK⟩) u =
      execFin (boxGraph (2 * r)) true s_box (fun k => ω_box ⟨k.val, Nat.lt_of_lt_of_le k.isLt hK⟩) u :=
    hgood.2.2 u hu
  rw [← heq] at hhi
  exact le_antisymm hhi hlo

/-- Axial offset of direction `d : Fin 4` in `boxGraph`. -/
def dirDelta : Fin 4 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | 3 => (0, -1)

/-- On an interior vertex of `boxGraph m` at distance `≥ ds.length` from the boundary,
`walkVertex` equals exact coordinate addition `u + ∑ dirDelta`. -/
lemma walkVertex_boxGraph_interior {m : ℕ} (u : Fin m × Fin m) (ds : List (Fin 4))
    (hx1 : ds.length ≤ u.1.val) (hx2 : u.1.val + ds.length < m)
    (hy1 : ds.length ≤ u.2.val) (hy2 : u.2.val + ds.length < m) :
    ∃ w : Fin m × Fin m,
      walkVertex (boxGraph m) u ds = some w ∧
      (w.1.val : ℤ) = (u.1.val : ℤ) + (ds.map (fun d => (dirDelta d).1)).sum ∧
      (w.2.val : ℤ) = (u.2.val : ℤ) + (ds.map (fun d => (dirDelta d).2)).sum := by
  induction ds with
  | nil =>
    exact ⟨u, rfl, by simp, by simp⟩
  | cons d rest ih =>
    simp only [List.length_cons] at hx1 hx2 hy1 hy2
    obtain ⟨w', hw', hwx, hwy⟩ := ih (by omega) (by omega) (by omega) (by omega)
    have hsum_le : ∀ (l : List (Fin 4)),
        |(l.map (fun d => (dirDelta d).1)).sum| ≤ (l.length : ℤ) ∧
        |(l.map (fun d => (dirDelta d).2)).sum| ≤ (l.length : ℤ) := by
      intro l
      induction l with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ha : |(dirDelta a).1| ≤ 1 ∧ |(dirDelta a).2| ≤ 1 := by
          fin_cases a <;> decide
        constructor <;> exact (abs_add_le _ _).trans (by linarith)
    have hbd := hsum_le rest
    have hwx_bd : 1 ≤ w'.1.val ∧ w'.1.val + 1 < m := by
      have h1 := (abs_le.mp hbd.1).1
      have h2 := (abs_le.mp hbd.1).2
      omega
    have hwy_bd : 1 ≤ w'.2.val ∧ w'.2.val + 1 < m := by
      have h1 := (abs_le.mp hbd.2).1
      have h2 := (abs_le.mp hbd.2).2
      omega
    rcases hwx_bd with ⟨hwx1, hwx2⟩
    rcases hwy_bd with ⟨hwy1, hwy2⟩
    rw [walkVertex, hw', Option.bind_some]
    fin_cases d
    · refine ⟨(⟨w'.1.val + 1, by omega⟩, w'.2), ?_, ?_, ?_⟩
      · unfold boxGraph; dsimp only; rw [dif_pos (by omega)]
      · dsimp only; rw [List.map_cons, List.sum_cons]; change ((w'.1.val + 1 : ℕ) : ℤ) = (u.1.val : ℤ) + (1 + _); push_cast; omega
      · dsimp only; rw [List.map_cons, List.sum_cons]; change (w'.2.val : ℤ) = (u.2.val : ℤ) + (0 + _); omega
    · refine ⟨(⟨w'.1.val - 1, by omega⟩, w'.2), ?_, ?_, ?_⟩
      · unfold boxGraph; dsimp only; rw [dif_pos (by omega)]
      · dsimp only; rw [List.map_cons, List.sum_cons]; change ((w'.1.val - 1 : ℕ) : ℤ) = (u.1.val : ℤ) + (-1 + _)
        have : ((w'.1.val - 1 : ℕ) : ℤ) = (w'.1.val : ℤ) - 1 := by omega
        omega
      · dsimp only; rw [List.map_cons, List.sum_cons]; change (w'.2.val : ℤ) = (u.2.val : ℤ) + (0 + _); omega
    · refine ⟨(w'.1, ⟨w'.2.val + 1, by omega⟩), ?_, ?_, ?_⟩
      · unfold boxGraph; dsimp only; rw [dif_pos (by omega)]
      · dsimp only; rw [List.map_cons, List.sum_cons]; change (w'.1.val : ℤ) = (u.1.val : ℤ) + (0 + _); omega
      · dsimp only; rw [List.map_cons, List.sum_cons]; change ((w'.2.val + 1 : ℕ) : ℤ) = (u.2.val : ℤ) + (1 + _); push_cast; omega
    · refine ⟨(w'.1, ⟨w'.2.val - 1, by omega⟩), ?_, ?_, ?_⟩
      · unfold boxGraph; dsimp only; rw [dif_pos (by omega)]
      · dsimp only; rw [List.map_cons, List.sum_cons]; change (w'.1.val : ℤ) = (u.1.val : ℤ) + (0 + _); omega
      · dsimp only; rw [List.map_cons, List.sum_cons]; change ((w'.2.val - 1 : ℕ) : ℤ) = (u.2.val : ℤ) + (-1 + _)
        have : ((w'.2.val - 1 : ℕ) : ℤ) = (w'.2.val : ℤ) - 1 := by omega
        omega

/-- Disagreement between two graphs agreeing on `Box M` up to tick `t ≤ K₀` at a site `u`
at distance `≥ D` from the boundary forces `HasChronoPath (boxGraph M) K₀ D ω_rev u`! -/
lemma disagree_implies_rev_chrono {V : Type} (G : GridGraph V) (extG extB : Bool)
    (M K₀ : ℕ) (φ : Fin M × Fin M → V)
    (hmap : ∀ (u w : Fin M × Fin M) (d : Fin 4),
      (boxGraph M).nbr u d = some w → G.nbr (φ u) d = some (φ w))
    (s : V → Bool) (ω : Fin K₀ → V → Bool) :
    ∀ (D : ℕ) (t : ℕ), t ≤ K₀ →
    ∀ (u : Fin M × Fin M),
      D ≤ u.1.val → u.1.val + D < M → D ≤ u.2.val → u.2.val + D < M →
      graphTraj G extG s ω t (φ u) ≠
        graphTraj (boxGraph M) extB (fun w => s (φ w)) (fun k w => ω k (φ w)) t u →
      ∃ (S : Finset (Fin K₀)) (hS : S.card = D) (dirs : Fin D → Fin 4),
        (∀ i : Fin D, (S.orderEmbOfFin hS i).val ≥ K₀ - t) ∧
        ∀ i : Fin D, ∃ w : Fin M × Fin M,
          walkVertex (boxGraph M) u ((List.ofFn dirs).take i.val) = some w ∧
          ω (S.orderEmbOfFin hS i).rev (φ w) = true := by
  intro D
  induction D with
  | zero =>
    intro t _ u _ _ _ _ _
    exact ⟨∅, rfl, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ D ih =>
    intro t htK u hx1 hx2 hy1 hy2 hneq
    let sB := fun w => s (φ w)
    let ωB : Fin K₀ → Fin M × Fin M → Bool := fun k w => ω k (φ w)
    -- Find the smallest `t₁ < t` where they disagree at `t₁ + 1` (so they agree at `t₁`).
    have hex_first : ∃ t₁ < t,
        graphTraj G extG s ω t₁ (φ u) = graphTraj (boxGraph M) extB sB ωB t₁ u ∧
        graphTraj G extG s ω (t₁ + 1) (φ u) ≠ graphTraj (boxGraph M) extB sB ωB (t₁ + 1) u := by
      have h0 : graphTraj G extG s ω 0 (φ u) = graphTraj (boxGraph M) extB sB ωB 0 u := rfl
      induction t with
      | zero => exact absurd h0 hneq
      | succ t' iht =>
        by_cases heq : graphTraj G extG s ω t' (φ u) = graphTraj (boxGraph M) extB sB ωB t' u
        · exact ⟨t', Nat.lt_succ_self _, heq, hneq⟩
        · obtain ⟨t₁, ht₁, h1, h2⟩ := iht (by omega) heq
          exact ⟨t₁, by omega, h1, h2⟩
    obtain ⟨t₁, ht₁_lt, hagree_t₁, hdis_t₁⟩ := hex_first
    have ht₁K : t₁ < K₀ := by omega
    -- At tick `t₁`, `u` must ring (`ω ⟨t₁, ht₁K⟩ (φ u) = true`)!
    have hring : ω ⟨t₁, ht₁K⟩ (φ u) = true := by
      rw [graphTraj_succ G extG s ω ht₁K, graphTraj_succ (boxGraph M) extB sB ωB ht₁K] at hdis_t₁
      unfold stepClocks at hdis_t₁
      by_contra hno
      have hfalse : ω ⟨t₁, ht₁K⟩ (φ u) = false := Bool.eq_false_iff.mpr hno
      simp [ωB, hfalse, hagree_t₁] at hdis_t₁
    -- Since `u` is interior (`D + 1 ≥ 1`), all 4 neighbors exist in `boxGraph M` and match in `G`;
    -- so at least one neighbor `u'` disagrees at `t₁`!
    have hnbr_exists : ∀ d : Fin 4, ∃ u' : Fin M × Fin M,
        (boxGraph M).nbr u d = some u' ∧
        (u'.1.val : ℤ) = (u.1.val : ℤ) + (dirDelta d).1 ∧
        (u'.2.val : ℤ) = (u.2.val : ℤ) + (dirDelta d).2 := by
      intro d
      obtain ⟨w, hw, hwx, hwy⟩ := walkVertex_boxGraph_interior u [d] (by simp; omega) (by simp; omega)
        (by simp; omega) (by simp; omega)
      simp only [walkVertex, Option.bind_some, List.map_singleton, List.sum_singleton] at hw hwx hwy
      exact ⟨w, hw, hwx, hwy⟩
    have hex_nbr : ∃ d₀ : Fin 4, ∃ u' : Fin M × Fin M,
        (boxGraph M).nbr u d₀ = some u' ∧
        (u'.1.val : ℤ) = (u.1.val : ℤ) + (dirDelta d₀).1 ∧
        (u'.2.val : ℤ) = (u.2.val : ℤ) + (dirDelta d₀).2 ∧
        graphTraj G extG s ω t₁ (φ u') ≠ graphTraj (boxGraph M) extB sB ωB t₁ u' := by
      by_contra hall
      push_neg at hall
      rw [graphTraj_succ G extG s ω ht₁K, graphTraj_succ (boxGraph M) extB sB ωB ht₁K] at hdis_t₁
      unfold stepClocks at hdis_t₁
      simp only [ωB, hring, ↓reduceIte] at hdis_t₁
      apply hdis_t₁
      unfold voteG
      rw [hagree_t₁]
      have hr : ∀ d : Fin 4,
          readNbr G extG (graphTraj G extG s ω t₁) (φ u) d =
          readNbr (boxGraph M) extB (graphTraj (boxGraph M) extB sB ωB t₁) u d := by
        intro d
        obtain ⟨u', hu', hux, huy⟩ := hnbr_exists d
        unfold readNbr
        rw [hu', hmap u u' d hu']
        exact hall d u' hu' hux huy
      rw [hr 0, hr 1, hr 2, hr 3]
    obtain ⟨d₀, u', hu', hux, huy, hdis_u'⟩ := hex_nbr
    have hd0 : |(dirDelta d₀).1| ≤ 1 ∧ |(dirDelta d₀).2| ≤ 1 := by fin_cases d₀ <;> decide
    have hu'x1 : D ≤ u'.1.val := by have := (abs_le.mp hd0.1).1; omega
    have hu'x2 : u'.1.val + D < M := by have := (abs_le.mp hd0.1).2; omega
    have hu'y1 : D ≤ u'.2.val := by have := (abs_le.mp hd0.2).1; omega
    have hu'y2 : u'.2.val + D < M := by have := (abs_le.mp hd0.2).2; omega
    obtain ⟨S', hS', dirs', hS'_ge, hwalk'⟩ := ih t₁ (by omega) u' hu'x1 hu'x2 hu'y1 hu'y2 hdis_u'
    -- Prepend `t_rev := (⟨t₁, ht₁K⟩ : Fin K₀).rev` (strictly smaller than every element of `S'`)!
    let t_rev : Fin K₀ := (⟨t₁, ht₁K⟩ : Fin K₀).rev
    have ht_rev_val : t_rev.val = K₀ - 1 - t₁ := by
      simp only [t_rev, Fin.val_rev]; omega
    have ht_lt_S' : ∀ x ∈ S', t_rev < x := by
      intro x hx
      have hx' : x ∈ Set.range (S'.orderEmbOfFin hS') := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hx'
      have hge := hS'_ge j
      show t_rev.val < (S'.orderEmbOfFin hS' j).val
      rw [ht_rev_val]; omega
    have ht_notmem : t_rev ∉ S' := fun h => lt_irrefl _ (ht_lt_S' t_rev h)
    let S : Finset (Fin K₀) := insert t_rev S'
    have hS : S.card = D + 1 := by rw [Finset.card_insert_of_notMem ht_notmem, hS']
    let dirs : Fin (D + 1) → Fin 4 := Fin.cons d₀ dirs'
    -- Order embedding of `insert t_rev S'` sends `0 ↦ t_rev` and `i.succ ↦ S'.orderEmbOfFin hS' i`!
    have hemb0 : S.orderEmbOfFin hS 0 = t_rev := by
      have hmem : S.orderEmbOfFin hS 0 ∈ S := Finset.orderEmbOfFin_mem S hS 0
      rcases Finset.mem_insert.mp hmem with h0 | h0
      · exact h0
      · exfalso
        have hlt := ht_lt_S' _ h0
        have hle : S.orderEmbOfFin hS 0 ≤ t_rev := by
          have ht_in : t_rev ∈ Set.range (S.orderEmbOfFin hS) := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self t_rev S'
          obtain ⟨j, hj⟩ := ht_in
          rw [← hj]
          exact (S.orderEmbOfFin hS).monotone (Fin.zero_le j)
        exact not_lt_of_ge hle hlt
    have hemb_succ : ∀ i : Fin D, S.orderEmbOfFin hS i.succ = S'.orderEmbOfFin hS' i := by
      -- Two strictly monotone maps `f, g : Fin D → Fin K₀` with the same range `S'` are equal.
      let f : Fin D → Fin K₀ := fun i => S.orderEmbOfFin hS i.succ
      let g : Fin D → Fin K₀ := fun i => S'.orderEmbOfFin hS' i
      have hf_mono : StrictMono f := fun a b hab =>
        (S.orderEmbOfFin hS).strictMono (Fin.succ_lt_succ_iff.mpr hab)
      have hg_mono : StrictMono g := (S'.orderEmbOfFin hS').strictMono
      have hrange : ∀ x, (∃ i, f i = x) ↔ (∃ i, g i = x) := by
        intro x
        constructor
        · rintro ⟨i, rfl⟩
          have hm : f i ∈ S := Finset.orderEmbOfFin_mem S hS i.succ
          have hm' : f i ∈ S' := by
            rcases Finset.mem_insert.mp hm with heq | hm'
            · exfalso
              have := (S.orderEmbOfFin hS).strictMono (Fin.succ_pos i)
              dsimp only [f] at heq
              rw [hemb0, heq] at this; exact lt_irrefl _ this
            · exact hm'
          have hmem_rg : f i ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hm'
          exact hmem_rg
        · rintro ⟨i, rfl⟩
          have hm : g i ∈ S := Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem S' hS' i)
          have hmem_rg : g i ∈ Set.range (S.orderEmbOfFin hS) := by
            rw [Finset.range_orderEmbOfFin]; exact hm
          obtain ⟨j, hj⟩ := hmem_rg
          cases j using Fin.cases with
          | zero =>
            rw [hemb0] at hj
            exact absurd (hj ▸ Finset.orderEmbOfFin_mem S' hS' i) ht_notmem
          | succ k => exact ⟨k, hj⟩
      have hfg : ∀ n : ℕ, (hn : n < D) → f ⟨n, hn⟩ = g ⟨n, hn⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          intro hn
          rcases lt_trichotomy (f ⟨n, hn⟩) (g ⟨n, hn⟩) with hlt | heq | hgt
          · exfalso
            obtain ⟨j, hj⟩ := (hrange (f ⟨n, hn⟩)).mp ⟨⟨n, hn⟩, rfl⟩
            have hjlt : j.val < n := by
              by_contra hge
              have hle : (⟨n, hn⟩ : Fin D) ≤ j := Nat.le_of_not_lt hge
              have := hg_mono.monotone hle
              rw [hj] at this; exact not_lt_of_ge this hlt
            have hprev := ih j.val hjlt j.isLt
            have hlt2 : f j < f ⟨n, hn⟩ := hf_mono hjlt
            rw [hprev, hj] at hlt2; exact lt_irrefl _ hlt2
          · exact heq
          · exfalso
            obtain ⟨j, hj⟩ := (hrange (g ⟨n, hn⟩)).mpr ⟨⟨n, hn⟩, rfl⟩
            have hjlt : j.val < n := by
              by_contra hge
              have hle : (⟨n, hn⟩ : Fin D) ≤ j := Nat.le_of_not_lt hge
              have := hf_mono.monotone hle
              rw [hj] at this; exact not_lt_of_ge this hgt
            have hprev := ih j.val hjlt j.isLt
            have hlt2 : g j < g ⟨n, hn⟩ := hg_mono hjlt
            rw [← hprev, hj] at hlt2; exact lt_irrefl _ hlt2
      intro i
      exact hfg i.val i.isLt
    refine ⟨S, hS, dirs, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [hemb0]; omega
      | succ i => rw [hemb_succ i]; have := hS'_ge i; omega
    · intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨u, rfl, ?_⟩
        rw [hemb0]
        simpa [t_rev, Fin.rev_rev] using hring
      | succ i =>
        rw [hemb_succ i]
        obtain ⟨w', hw'_walk, hw'_ring⟩ := hwalk' i
        have hlen1 : ((List.ofFn dirs).take (i.val + 1)).length = i.val + 1 := by simp
        have hlen2 : ((List.ofFn dirs').take i.val).length = i.val := by simp
        obtain ⟨w1, hw1, hw1x, hw1y⟩ := walkVertex_boxGraph_interior u
          ((List.ofFn dirs).take (i.val + 1)) (by omega) (by omega) (by omega) (by omega)
        obtain ⟨w2, hw2, hw2x, hw2y⟩ := walkVertex_boxGraph_interior u'
          ((List.ofFn dirs').take i.val) (by omega) (by omega) (by omega) (by omega)
        have htake_eq : (List.ofFn dirs).take (i.val + 1) = d₀ :: (List.ofFn dirs').take i.val := by
          simp [dirs, List.ofFn_succ]
        rw [htake_eq, List.map_cons, List.sum_cons] at hw1x hw1y
        have hw1_eq_w2 : w1 = w2 := by
          ext <;> omega
        have hw2_eq_w' : w2 = w' := Option.some.inj (hw2.symm.trans hw'_walk)
        exact ⟨w1, hw1, by rwa [hw1_eq_w2, hw2_eq_w']⟩

/-! ## 6. Embedding tiles inside `Box (2*L + 1)` and proving `localApproxSpec_of_H` -/

/-- `embedBox` preserves all internal neighbors of `boxGraph (2*L + 1)` into `torusGraph n`. -/
lemma embedBox_nbr (n L : ℕ) (v : Site n) (hL : 2 * L + 1 ≤ n + 3)
    (u w : Fin (2 * L + 1) × Fin (2 * L + 1)) (d : Fin 4)
    (h : (boxGraph (2 * L + 1)).nbr u d = some w) :
    (torusGraph n).nbr (embedBox n L v u) d = some (embedBox n L v w) := by
  have hm : 0 < n + 3 := by omega
  have hLmod : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
  have add_one_mod : ∀ a b : ℕ,
      (⟨(a + (b + 1)) % (n + 3), Nat.mod_lt _ hm⟩ : Fin (n + 3)) =
      ⟨(a + b) % (n + 3), Nat.mod_lt _ hm⟩ + 1 := by
    intro a b
    ext
    have h1 : (1 : Fin (n + 3)).val = 1 := by
      rw [Fin.val_one' (n := n + 3)]; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1]
    simp only [Nat.mod_add_mod, Nat.add_assoc]
  have sub_one_mod : ∀ a b : ℕ, 1 ≤ b →
      (⟨(a + (b - 1)) % (n + 3), Nat.mod_lt _ hm⟩ : Fin (n + 3)) =
      ⟨(a + b) % (n + 3), Nat.mod_lt _ hm⟩ - 1 := by
    intro a b hb
    have h1 := add_one_mod a (b - 1)
    rw [show b - 1 + 1 = b by omega] at h1
    exact eq_sub_of_add_eq h1.symm
  fin_cases d <;> unfold boxGraph at h <;> dsimp only at h <;> split_ifs at h with hc <;> cases h
  · -- d = 0: +x
    unfold torusGraph; dsimp only; congr 1
    refine Prod.ext ?_ rfl
    have heq := add_one_mod (v.1.val + (n + 3) - L) u.1.val
    apply Fin.ext
    have h1 : (embedBox n L v u + (1, 0)).1.val = ((embedBox n L v u).1 + 1).val := rfl
    have heq1 : (embedBox n L v u).1 = ⟨(v.1.val + (n + 3) - L + u.1.val) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    have heq2 : (embedBox n L v (⟨u.1.val + 1, hc⟩, u.2)).1 =
        ⟨(v.1.val + (n + 3) - L + (u.1.val + 1)) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    rw [heq1, heq2]; exact congrArg Fin.val heq.symm
  · -- d = 1: -x
    unfold torusGraph; dsimp only; congr 1
    refine Prod.ext ?_ rfl
    have heq := sub_one_mod (v.1.val + (n + 3) - L) u.1.val (by omega)
    have heq1 : (embedBox n L v u).1 = ⟨(v.1.val + (n + 3) - L + u.1.val) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    have heq2 : (embedBox n L v (⟨u.1.val - 1, by omega⟩, u.2)).1 =
        ⟨(v.1.val + (n + 3) - L + (u.1.val - 1)) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    rw [heq1, heq2]; exact heq.symm
  · -- d = 2: +y
    unfold torusGraph; dsimp only; congr 1
    refine Prod.ext rfl ?_
    have heq := add_one_mod (v.2.val + (n + 3) - L) u.2.val
    have heq1 : (embedBox n L v u).2 = ⟨(v.2.val + (n + 3) - L + u.2.val) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    have heq2 : (embedBox n L v (u.1, ⟨u.2.val + 1, hc⟩)).2 =
        ⟨(v.2.val + (n + 3) - L + (u.2.val + 1)) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    rw [heq1, heq2]; exact heq.symm
  · -- d = 3: -y
    unfold torusGraph; dsimp only; congr 1
    refine Prod.ext rfl ?_
    have heq := sub_one_mod (v.2.val + (n + 3) - L) u.2.val (by omega)
    have heq1 : (embedBox n L v u).2 = ⟨(v.2.val + (n + 3) - L + u.2.val) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    have heq2 : (embedBox n L v (u.1, ⟨u.2.val - 1, by omega⟩)).2 =
        ⟨(v.2.val + (n + 3) - L + (u.2.val - 1)) % (n + 3), Nat.mod_lt _ hm⟩ := by
      ext; simp only [embedBox, hLmod]; congr 1; omega
    rw [heq1, heq2]; exact heq.symm

/-- `embedBox` is injective whenever `2 * L + 1 ≤ n + 3`. -/
lemma embedBox_injective (n L : ℕ) (v : Site n) (hL : 2 * L + 1 ≤ n + 3) :
    Function.Injective (embedBox n L v) := by
  have hLmod : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
  intro a b hab
  unfold embedBox at hab
  have hx := congrArg (fun p : Site n => p.1.val) hab
  have hy := congrArg (fun p : Site n => p.2.val) hab
  dsimp only at hx hy
  rw [hLmod] at hx hy
  have mod_inj : ∀ c x y : ℕ, x < 2 * L + 1 → y < 2 * L + 1 →
      (c + x) % (n + 3) = (c + y) % (n + 3) → x = y := by
    intro c x y hxlt hylt hmod
    have hd1 : (c + x) % (n + 3) = (c % (n + 3) + x) % (n + 3) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : x < n + 3)]
    have hd2 : (c + y) % (n + 3) = (c % (n + 3) + y) % (n + 3) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : y < n + 3)]
    rw [hd1, hd2] at hmod
    have hc : c % (n + 3) < n + 3 := Nat.mod_lt c (by omega)
    by_cases h1 : c % (n + 3) + x < n + 3 <;> by_cases h2 : c % (n + 3) + y < n + 3
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
    · have hge2 : n + 3 ≤ c % (n + 3) + y := by omega
      have hsub : c % (n + 3) + y - (n + 3) < n + 3 := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hsub] at hmod
      omega
    · have hge1 : n + 3 ≤ c % (n + 3) + x := by omega
      have hsub : c % (n + 3) + x - (n + 3) < n + 3 := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub, Nat.mod_eq_of_lt h2] at hmod
      omega
    · have hge1 : n + 3 ≤ c % (n + 3) + x := by omega
      have hge2 : n + 3 ≤ c % (n + 3) + y := by omega
      have hsub1 : c % (n + 3) + x - (n + 3) < n + 3 := by omega
      have hsub2 : c % (n + 3) + y - (n + 3) < n + 3 := by omega
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hsub1,
          Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt hsub2] at hmod
      omega
  have ha1 : v.1.val + a.1.val + (n + 3) - L = (v.1.val + (n + 3) - L) + a.1.val := by omega
  have hb1 : v.1.val + b.1.val + (n + 3) - L = (v.1.val + (n + 3) - L) + b.1.val := by omega
  have ha2 : v.2.val + a.2.val + (n + 3) - L = (v.2.val + (n + 3) - L) + a.2.val := by omega
  have hb2 : v.2.val + b.2.val + (n + 3) - L = (v.2.val + (n + 3) - L) + b.2.val := by omega
  rw [ha1, hb1] at hx
  rw [ha2, hb2] at hy
  ext
  · exact mod_inj _ a.1.val b.1.val a.1.isLt b.1.isLt hx
  · exact mod_inj _ a.2.val b.2.val a.2.isLt b.2.isLt hy

lemma int_mul_natAbs_bounds (z : ℤ) (r : ℕ) :
    -((z.natAbs * r : ℕ) : ℤ) ≤ z * (r : ℤ) ∧ z * (r : ℤ) ≤ ((z.natAbs * r : ℕ) : ℤ) := by
  push_cast
  have hr : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
  have h1 := neg_abs_le z
  have h2 := le_abs_self z
  exact ⟨by nlinarith, by nlinarith⟩

/-- Embed the `2r × 2r` test square of tile `(a, b)` into `Box (2*L + 1)` (valid when
`(max(|a|, |b|) + 1) * r ≤ L`). -/
def tileBoxEmb (r L : ℕ) (τ : Step) (hτ : (max τ.1.natAbs τ.2.natAbs + 1) * r ≤ L)
    (u : Fin (2 * r) × Fin (2 * r)) : Fin (2 * L + 1) × Fin (2 * L + 1) :=
  let ox : ℕ := ((L : ℤ) + τ.1 * (r : ℤ) - (r : ℤ) + (u.1.val : ℤ)).toNat
  let oy : ℕ := ((L : ℤ) + τ.2 * (r : ℤ) - (r : ℤ) + (u.2.val : ℤ)).toNat
  (⟨ox, by
      have ha : τ.1.natAbs * r + r ≤ L := by
        have := le_max_left τ.1.natAbs τ.2.natAbs; nlinarith
      have hba := int_mul_natAbs_bounds τ.1 r
      have hu1 := u.1.isLt
      have hhi : (L : ℤ) + τ.1 * (r : ℤ) - (r : ℤ) + (u.1.val : ℤ) < 2 * L + 1 := by omega
      have hlo : 0 ≤ (L : ℤ) + τ.1 * (r : ℤ) - (r : ℤ) + (u.1.val : ℤ) := by omega
      omega⟩,
   ⟨oy, by
      have hb : τ.2.natAbs * r + r ≤ L := by
        have := le_max_right τ.1.natAbs τ.2.natAbs; nlinarith
      have hbb := int_mul_natAbs_bounds τ.2 r
      have hu2 := u.2.isLt
      have hhi : (L : ℤ) + τ.2 * (r : ℤ) - (r : ℤ) + (u.2.val : ℤ) < 2 * L + 1 := by omega
      have hlo : 0 ≤ (L : ℤ) + τ.2 * (r : ℤ) - (r : ℤ) + (u.2.val : ℤ) := by omega
      omega⟩)

lemma tileBoxEmb_val (r L : ℕ) (τ : Step) (hτ : (max τ.1.natAbs τ.2.natAbs + 1) * r ≤ L)
    (u : Fin (2 * r) × Fin (2 * r)) :
    ((tileBoxEmb r L τ hτ u).1.val : ℤ) = (L : ℤ) + τ.1 * (r : ℤ) - (r : ℤ) + (u.1.val : ℤ) ∧
    ((tileBoxEmb r L τ hτ u).2.val : ℤ) = (L : ℤ) + τ.2 * (r : ℤ) - (r : ℤ) + (u.2.val : ℤ) := by
  have ha : τ.1.natAbs * r + r ≤ L := by have := le_max_left τ.1.natAbs τ.2.natAbs; nlinarith
  have hb : τ.2.natAbs * r + r ≤ L := by have := le_max_right τ.1.natAbs τ.2.natAbs; nlinarith
  have hba := int_mul_natAbs_bounds τ.1 r
  have hbb := int_mul_natAbs_bounds τ.2 r
  unfold tileBoxEmb
  constructor <;> dsimp only <;> omega

lemma tileBoxEmb_injective (r L : ℕ) (τ : Step) (hτ : (max τ.1.natAbs τ.2.natAbs + 1) * r ≤ L) :
    Function.Injective (tileBoxEmb r L τ hτ) := by
  intro a b hab
  have ha := tileBoxEmb_val r L τ hτ a
  have hb := tileBoxEmb_val r L τ hτ b
  have h1 := congrArg (fun p : Fin (2 * L + 1) × Fin (2 * L + 1) => (p.1.val : ℤ)) hab
  have h2 := congrArg (fun p : Fin (2 * L + 1) × Fin (2 * L + 1) => (p.2.val : ℤ)) hab
  ext <;> omega

lemma tileBoxEmb_disjoint (r L : ℕ) (τ₁ τ₂ : Step)
    (h1 : (max τ₁.1.natAbs τ₁.2.natAbs + 1) * r ≤ L)
    (h2 : (max τ₂.1.natAbs τ₂.2.natAbs + 1) * r ≤ L)
    (hout : outside (τ₂.1 - τ₁.1) (τ₂.2 - τ₁.2))
    (a b : Fin (2 * r) × Fin (2 * r)) :
    tileBoxEmb r L τ₁ h1 a ≠ tileBoxEmb r L τ₂ h2 b := by
  intro heq
  have ha := tileBoxEmb_val r L τ₁ h1 a
  have hb := tileBoxEmb_val r L τ₂ h2 b
  have hx := congrArg (fun p : Fin (2 * L + 1) × Fin (2 * L + 1) => (p.1.val : ℤ)) heq
  have hy := congrArg (fun p : Fin (2 * L + 1) × Fin (2 * L + 1) => (p.2.val : ℤ)) heq
  have ha1 := a.1.isLt; have ha2 := a.2.isLt
  have hb1 := b.1.isLt; have hb2 := b.2.isLt
  unfold outside at hout
  rcases hout with h | h | h | h
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

lemma tileBoxEmb_nbr (r L : ℕ) (τ : Step) (hτ : (max τ.1.natAbs τ.2.natAbs + 1) * r ≤ L)
    (u w : Fin (2 * r) × Fin (2 * r)) (d : Fin 4)
    (h : (boxGraph (2 * r)).nbr u d = some w) :
    (boxGraph (2 * L + 1)).nbr (tileBoxEmb r L τ hτ u) d = some (tileBoxEmb r L τ hτ w) := by
  have hu := tileBoxEmb_val r L τ hτ u
  have hw := tileBoxEmb_val r L τ hτ w
  rcases hu with ⟨hu1, hu2⟩
  rcases hw with ⟨hw1, hw2⟩
  have hba := int_mul_natAbs_bounds τ.1 r
  have hbb := int_mul_natAbs_bounds τ.2 r
  have ha : τ.1.natAbs * r + r ≤ L := by have := le_max_left τ.1.natAbs τ.2.natAbs; nlinarith
  have hb : τ.2.natAbs * r + r ≤ L := by have := le_max_right τ.1.natAbs τ.2.natAbs; nlinarith
  have hu1lt := u.1.isLt; have hu2lt := u.2.isLt
  have hw1lt := w.1.isLt; have hw2lt := w.2.isLt
  fin_cases d <;> unfold boxGraph at h ⊢ <;> dsimp only at h ⊢ <;> split_ifs at h with hc <;> cases h
  · rw [dif_pos (by omega)]; congr 1; ext <;> dsimp only at hw1 hw2 ⊢ <;> omega
  · rw [dif_pos (by omega)]; congr 1; ext <;> dsimp only at hw1 hw2 ⊢ <;> omega
  · rw [dif_pos (by omega)]; congr 1; ext <;> dsimp only at hw1 hw2 ⊢ <;> omega
  · rw [dif_pos (by omega)]; congr 1; ext <;> dsimp only at hw1 hw2 ⊢ <;> omega

/-- Elementary factorial bound: for any `M ≥ 0` and `D : ℕ`, `M^D / D! ≤ exp(2*M) * (1/2)^D`. -/
lemma pow_div_factorial_le_exp_half (M : ℝ) (hM : 0 ≤ M) (D : ℕ) :
    M ^ D / (Nat.factorial D : ℝ) ≤ Real.exp (2 * M) * (1 / 2 : ℝ) ^ D := by
  have h1 : (2 * M) ^ D / (Nat.factorial D : ℝ) ≤ Real.exp (2 * M) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) (D + 1)
    have hmem : D ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_self D)
    have hle : (2 * M) ^ D / (Nat.factorial D : ℝ) ≤
        ∑ i ∈ Finset.range (D + 1), (2 * M) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => (2 * M) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) hmem
    exact hle.trans hsum
  have hpow : M ^ D = (2 * M) ^ D * (1 / 2 : ℝ) ^ D := by
    rw [← mul_pow]; congr 1; ring
  rw [hpow, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Polynomial-vs-exponential bound: `(2*L + 1)^2 * (1/2)^(L/2) ≤ 2048 * exp (-(log 2 / 4) * L)`. -/
lemma poly_mul_half_le_exp (L : ℕ) :
    ((2 * (L : ℝ) + 1) ^ 2) * (1 / 2 : ℝ) ^ (L / 2) ≤
      2048 * Real.exp (-(Real.log 2 / 4) * (L : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : (1 / 2 : ℝ) ^ (L / 2) ≤ 2 * Real.exp (-(Real.log 2 / 2) * (L : ℝ)) := by
    have h1 : (1 / 2 : ℝ) ^ (L / 2) = Real.exp (-(Real.log 2) * ((L / 2 : ℕ) : ℝ)) := by
      rw [show -(Real.log 2) * ((L / 2 : ℕ) : ℝ) = ((L / 2 : ℕ) : ℝ) * (-Real.log 2) by ring,
          Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    have h2 : (2 : ℝ) * Real.exp (-(Real.log 2 / 2) * (L : ℝ)) =
        Real.exp (Real.log 2 - (Real.log 2 / 2) * (L : ℝ)) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          show -(Real.log 2 / 2) * (L : ℝ) = -((Real.log 2 / 2) * (L : ℝ)) by ring,
          Real.exp_neg, ← div_eq_mul_inv]
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have hdiv : (L : ℝ) ≤ 2 * ((L / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show L ≤ 2 * (L / 2) + 1 by omega)
    nlinarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  -- Use `1 + x ≤ exp x` at `x = (log 2 / 8) * L ≥ L / 16`:
  -- `2*L + 1 ≤ 32 * (1 + L/16) ≤ 32 * exp((log 2 / 8) * L)`, so `(2*L+1)^2 ≤ 1024 * exp((log 2 / 4) * L)`!
  have hlin : (2 * (L : ℝ) + 1) ≤ 32 * Real.exp ((Real.log 2 / 8) * (L : ℝ)) := by
    have h1 := Real.add_one_le_exp ((Real.log 2 / 8) * (L : ℝ))
    have h2 : (L : ℝ) / 16 ≤ (Real.log 2 / 8) * (L : ℝ) := by nlinarith
    linarith
  have hsq : (2 * (L : ℝ) + 1) ^ 2 ≤ 1024 * Real.exp ((Real.log 2 / 4) * (L : ℝ)) := by
    have h0 : 0 ≤ 2 * (L : ℝ) + 1 := by positivity
    have hpow := pow_le_pow_left₀ h0 hlin 2
    have hexp2 : (Real.exp ((Real.log 2 / 8) * (L : ℝ))) ^ 2 = Real.exp ((Real.log 2 / 4) * (L : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [mul_pow, hexp2] at hpow
    linarith
  calc
    (2 * (L : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (L / 2)
        ≤ (1024 * Real.exp ((Real.log 2 / 4) * (L : ℝ))) *
          (2 * Real.exp (-(Real.log 2 / 2) * (L : ℝ))) :=
          mul_le_mul hsq hhalf (by positivity) (by positivity)
    _ = 2048 * (Real.exp ((Real.log 2 / 4) * (L : ℝ)) * Real.exp (-(Real.log 2 / 2) * (L : ℝ))) := by
          ring
    _ = 2048 * Real.exp (-(Real.log 2 / 4) * (L : ℝ)) := by
          rw [← Real.exp_add]; congr 2; ring

/-- **Master Theorem of `TilePercolation.lean`**: Hypothesis (H) implies `LocalApproxSpec`! -/
noncomputable def localApproxSpec_of_H (H : HypH) : LocalApproxSpec := by
  -- Use `b' = max H.b (1/18)` so `0 < b'` and `9 * b' < 1` cleanly.
  let b' : ℝ := max H.b (1 / 18)
  have hb'_pos : 0 < b' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hb'_ge : H.b ≤ b' := le_max_left _ _
  have hb'_9 : 9 * b' < 1 := by
    unfold b'
    rcases max_cases H.b (1 / 18 : ℝ) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact H.hb9
    · rw [h]; norm_num
  have hlog9b : Real.log (9 * b') < 0 := Real.log_neg (by positivity) hb'_9
  let c₁ : ℝ := -Real.log (9 * b') / (16 * (H.r : ℝ))
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]
    have hrpos : (0 : ℝ) < 16 * (H.r : ℝ) := by
      have := H.hr_ge; positivity
    exact div_pos (neg_pos.mpr hlog9b) hrpos
  let c : ℝ := min c₁ (Real.log 2 / 4)
  have hc : 0 < c := lt_min hc₁ (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  -- Explicit constants `C_A`, `C_B`, `C`
  let C_A : ℝ := (12 / 9 : ℝ) * b' * Real.exp (-Real.log (9 * b'))
  let C_B : ℝ := 2048 * Real.exp (8 * (H.T₀ + 1))
  let C : ℝ := max (C_A + C_B) (Real.exp (c * (12 * (H.r : ℝ))))
  have hC : 0 < C := lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)
  refine ⟨C, c, H.p₀, H.T₀, hC, hc, H.hp₀, H.hp₀_le, H.hT₀, ?_⟩
  intro n L h4L v p hp0 hp_le K hKp
  have hp1 : p ≤ 1 := hp_le.trans H.hp₀_le
  -- Case 1: Small `L < 12 * H.r`: probability ≤ 1 ≤ C * exp(-c * L)
  by_cases hL_small : L < 12 * H.r
  · have hle1 : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω *
          (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0)) ≤ 1 := by
      calc
        _ ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω := by
          apply Finset.sum_le_sum; intro s _
          apply Finset.sum_le_sum; intro ω _
          have hw := torusWeight_nonneg n hp0.le hp1 K s ω
          split_ifs <;> linarith
        _ = 1 := sum_torusWeight_eq_one n p K
    have hCge : 1 ≤ C * Real.exp (-c * (L : ℝ)) := by
      have h1 : Real.exp (c * (12 * (H.r : ℝ))) ≤ C := le_max_right _ _
      calc
        (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (c * (12 * (H.r : ℝ)) + (-c * (L : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hLr : (L : ℝ) ≤ 12 * (H.r : ℝ) := by exact_mod_cast hL_small.le
          nlinarith
        _ = Real.exp (c * (12 * (H.r : ℝ))) * Real.exp (-c * (L : ℝ)) := Real.exp_add _ _
        _ ≤ C * Real.exp (-c * (L : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    exact hle1.trans hCge
  -- Case 2: Large `L ≥ 12 * H.r`
  push Not at hL_small
  let K₀ : ℕ := Nat.ceil (H.T₀ / p)
  have hK₀_le : K₀ ≤ K := by
    exact Nat.ceil_le.mpr ((div_le_iff₀ hp0).mpr hKp)
  have hK₀p_le : (K₀ : ℝ) * p ≤ H.T₀ + 1 := by
    have hT0 := H.hT₀
    have hlt : (K₀ : ℝ) < H.T₀ / p + 1 := Nat.ceil_lt_add_one (by positivity)
    have hmul : (K₀ : ℝ) * p < (H.T₀ / p + 1) * p := mul_lt_mul_of_pos_right hlt hp0
    rw [add_mul, div_mul_cancel₀ _ hp0.ne', one_mul] at hmul
    linarith
  let R : ℕ := L / (4 * H.r)
  have hR_ge3 : 3 ≤ R := by
    dsimp only [R]
    have hrpos : 0 < 4 * H.r := by have := H.hr_ge; omega
    exact (Nat.le_div_iff_mul_le hrpos).mpr (by omega)
  have hR_ge : 2 ≤ R := by omega
  have hRr_le : (R + 1) * H.r ≤ L / 2 := by
    have h1 : R * (4 * H.r) ≤ L := Nat.div_mul_le_self L (4 * H.r)
    have hr := H.hr_ge
    have h2 : 2 * ((R + 1) * H.r) ≤ L := by nlinarith
    omega
  have hR_emb : ∀ τ : Step, max τ.1.natAbs τ.2.natAbs ≤ R →
      (max τ.1.natAbs τ.2.natAbs + 1) * H.r ≤ L := by
    intro τ hτ
    have := Nat.mul_le_mul_right H.r (Nat.add_le_add_right hτ 1)
    omega
  -- Define tile predicate `goodTile s ω τ` on `State n × (Fin K → Site n → Bool)` for `max |τ| ≤ R`
  let φB := embedBox n L v
  have h2L : 2 * L + 1 ≤ n + 3 := by omega
  let tileGood (s : State n) (ω : Fin K → Site n → Bool) (τ : Step) : Prop :=
    ∃ hτ : (max τ.1.natAbs τ.2.natAbs + 1) * H.r ≤ L,
      isGoodBox H.r K₀
        (fun u => s (φB (tileBoxEmb H.r L τ hτ u)))
        (fun t u => ω ⟨t.val, by omega⟩ (φB (tileBoxEmb H.r L τ hτ u)))
  -- Event A: there exists a 4-connected path of bad tiles from `(0, 0)` to `max |τ| = R`
  let evA (s : State n) (ω : Fin K → Site n → Bool) : Prop :=
    ∃ (m : ℕ) (hm : 0 < m) (g : Fin m → Step),
      g ⟨0, hm⟩ = (0, 0) ∧
      (∀ i : ℕ, (hi : i + 1 < m) → adj4 (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)) ∧
      (∀ i : Fin m, max (g i).1.natAbs (g i).2.natAbs ≤ R ∧ ¬ tileGood s ω (g i)) ∧
      (R : ℤ) ≤ max (g ⟨m - 1, by omega⟩).1.natAbs (g ⟨m - 1, by omega⟩).2.natAbs
  -- Event B: there exists an inner site `u` of `Box (2*L + 1)` with a backward chronological path
  -- of length `D = L / 2` in `ω|_{0..K₀}`
  let D : ℕ := L / 2
  let inInner (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Prop :=
    D ≤ u.1.val ∧ u.1.val + D < 2 * L + 1 ∧ D ≤ u.2.val ∧ u.2.val + D < 2 * L + 1
  let evB (ω : Fin K → Site n → Bool) : Prop :=
    ∃ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u ∧
      HasChronoPath (boxGraph (2 * L + 1)) K₀ D
        (fun t w => ω ⟨t.rev.val, by omega⟩ (φB w)) u
  -- Deterministic containment: `disagree → evA ∨ evB`!
  have hdet : ∀ (s : State n) (ω : Fin K → Site n → Bool),
      execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω →
      evA s ω ∨ evB ω := by
    intro s ω hdis
    by_contra hnot
    push Not at hnot
    obtain ⟨hnoA, hnoB⟩ := hnot
    let ω₀ : Fin K₀ → Site n → Bool := fun t => ω ⟨t.val, by omega⟩
    let sB := fun w => s (φB w)
    let ωB : Fin K → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool := fun t w => ω t (φB w)
    -- Step A: By `¬ evB`, at tick `K₀` the torus and `Box (2*L + 1)` agree on every `u` with `inInner u`!
    have hagree_K₀ : ∀ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u →
        graphTraj (torusGraph n) false s ω K₀ (φB u) =
        graphTraj (boxGraph (2 * L + 1)) false sB ωB K₀ u := by
      intro u hu
      by_contra hne
      rw [graphTraj_eq_execFin_prefix _ _ _ hK₀_le, graphTraj_eq_execFin_prefix _ _ _ hK₀_le] at hne
      rw [← graphTraj_end, ← graphTraj_end] at hne
      obtain ⟨S, hS, dirs, _, hwalk⟩ := disagree_implies_rev_chrono (torusGraph n) false false
        (2 * L + 1) K₀ φB (embedBox_nbr n L v h2L) s ω₀ D K₀ le_rfl u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 hne
      exact hnoB ⟨u, hu, S, hS, dirs, hwalk⟩
    -- Step B: For any tile `τ` with `tileGood s ω τ`, BOTH torus and `Box (2*L + 1)` agree on
    -- every central site of `τ` for ALL `t ∈ [K₀, K]`!
    have hgood_agree : ∀ (τ : Step) (hgood : tileGood s ω τ)
        (u : Fin (2 * H.r) × Fin (2 * H.r)) (hu : inCenter H.r u)
        {t : ℕ} (ht1 : K₀ ≤ t) (ht2 : t ≤ K),
        graphTraj (torusGraph n) false s ω t (φB (tileBoxEmb H.r L τ hgood.1 u)) =
        graphTraj (boxGraph (2 * L + 1)) false sB ωB t (tileBoxEmb H.r L τ hgood.1 u) := by
      intro τ ⟨hτ, hgb⟩ u hu t ht1 ht2
      have hmapB : ∀ a b d, (boxGraph (2 * H.r)).nbr a d = some b →
          (boxGraph (2 * L + 1)).nbr (tileBoxEmb H.r L τ hτ a) d = some (tileBoxEmb H.r L τ hτ b) :=
        tileBoxEmb_nbr H.r L τ hτ
      have hmapT : ∀ a b d, (boxGraph (2 * H.r)).nbr a d = some b →
          (torusGraph n).nbr (φB (tileBoxEmb H.r L τ hτ a)) d = some (φB (tileBoxEmb H.r L τ hτ b)) :=
        fun a b d h => embedBox_nbr n L v h2L _ _ d (hmapB a b d h)
      have h1 := goodBox_permanent (torusGraph n) false H.r K₀ K hK₀_le
        (fun w => φB (tileBoxEmb H.r L τ hτ w)) hmapT s ω hgb ht1 ht2 hu
      have h2 := goodBox_permanent (boxGraph (2 * L + 1)) false H.r K₀ K hK₀_le
        (tileBoxEmb H.r L τ hτ) hmapB sB ωB hgb ht1 ht2 hu
      exact h1.trans h2.symm
    -- Step C: Define `tileOf w` mapping every site `w` in the inner region to its unique tile `τ`,
    -- and `BadReach τ` = reachable from `(0, 0)` by a 4-connected path of bad tiles in `[-R, R]²`.
    -- Show every tile center site in `BadReach` agrees at all `t ∈ [K₀, K]`!
    let BadReach (τ : Step) : Prop :=
      ∃ (m : ℕ) (hm : 0 < m) (g : Fin m → Step),
        g ⟨0, hm⟩ = (0, 0) ∧ g ⟨m - 1, by omega⟩ = τ ∧
        (∀ i : ℕ, (hi : i + 1 < m) → adj4 (g ⟨i, by omega⟩) (g ⟨i + 1, hi⟩)) ∧
        (∀ i : Fin m, max (g i).1.natAbs (g i).2.natAbs ≤ R ∧ ¬ tileGood s ω (g i))
    have hbad_lt : ∀ τ, BadReach τ → max τ.1.natAbs τ.2.natAbs < R := by
      intro τ ⟨m, hm, g, h0, hend, hst, hbd⟩
      have hle := (hbd ⟨m - 1, by omega⟩).1
      rw [hend] at hle
      by_contra hnotlt
      have heq : (R : ℤ) ≤ max τ.1.natAbs τ.2.natAbs := by omega
      exact hnoA ⟨m, hm, g, h0, hst, hbd, by rwa [hend]⟩
    -- Coordinate characterization of `tileCenter`: `w` belongs to tile `τ` iff
    -- `(w.1 - L) ∈ [τ.1 * r - r/2, τ.1 * r + r/2)` and same for `w.2`.
    let inTile (τ : Step) (w : Fin (2 * L + 1) × Fin (2 * L + 1)) : Prop :=
      τ.1 * (H.r : ℤ) - (H.r / 2 : ℕ) ≤ (w.1.val : ℤ) - (L : ℤ) ∧
      (w.1.val : ℤ) - (L : ℤ) < τ.1 * (H.r : ℤ) + (H.r / 2 : ℕ) ∧
      τ.2 * (H.r : ℤ) - (H.r / 2 : ℕ) ≤ (w.2.val : ℤ) - (L : ℤ) ∧
      (w.2.val : ℤ) - (L : ℤ) < τ.2 * (H.r : ℤ) + (H.r / 2 : ℕ)
    have hr_half : 2 * (H.r / 2) = H.r := by
      obtain ⟨k, hk⟩ := H.hr_even; omega
    -- Any site `w` with `inTile τ w` and `max |τ| ≤ R` is the `tileBoxEmb` image of a central site `u`!
    have hinTile_emb : ∀ (τ : Step) (hτ : (max τ.1.natAbs τ.2.natAbs + 1) * H.r ≤ L)
        (w : Fin (2 * L + 1) × Fin (2 * L + 1)), inTile τ w →
        ∃ u : Fin (2 * H.r) × Fin (2 * H.r), inCenter H.r u ∧ tileBoxEmb H.r L τ hτ u = w := by
      intro τ hτ w hw
      have ux_lt : ((w.1.val : ℤ) - (L : ℤ) - τ.1 * (H.r : ℤ) + (H.r : ℤ)).toNat < 2 * H.r := by
        unfold inTile at hw; omega
      have uy_lt : ((w.2.val : ℤ) - (L : ℤ) - τ.2 * (H.r : ℤ) + (H.r : ℤ)).toNat < 2 * H.r := by
        unfold inTile at hw; omega
      let u : Fin (2 * H.r) × Fin (2 * H.r) :=
        (⟨((w.1.val : ℤ) - (L : ℤ) - τ.1 * (H.r : ℤ) + (H.r : ℤ)).toNat, ux_lt⟩,
         ⟨((w.2.val : ℤ) - (L : ℤ) - τ.2 * (H.r : ℤ) + (H.r : ℤ)).toNat, uy_lt⟩)
      refine ⟨u, ?_, ?_⟩
      · unfold inTile at hw; unfold inCenter; dsimp only [u]; omega
      · have hv := tileBoxEmb_val H.r L τ hτ u
        unfold inTile at hw; dsimp only [u] at hv ⊢
        ext <;> omega
    -- Any site `w` with `inTile τ w` and `max |τ| ≤ R` lies in `inInner w`!
    have hinTile_inner : ∀ (τ : Step), max τ.1.natAbs τ.2.natAbs ≤ R →
        ∀ w, inTile τ w → inInner w := by
      intro τ hτ w hw
      have ha : τ.1.natAbs * H.r ≤ R * H.r := Nat.mul_le_mul_right H.r ((le_max_left _ _).trans hτ)
      have hb : τ.2.natAbs * H.r ≤ R * H.r := Nat.mul_le_mul_right H.r ((le_max_right _ _).trans hτ)
      have hba := int_mul_natAbs_bounds τ.1 H.r
      have hbb := int_mul_natAbs_bounds τ.2 H.r
      rcases hba with ⟨hba1, hba2⟩
      rcases hbb with ⟨hbb1, hbb2⟩
      have hRr' : R * H.r + H.r ≤ L / 2 := by nlinarith
      unfold inTile at hw
      unfold inInner
      dsimp only [D]
      omega
    -- Every neighbor `w'` of `w ∈ inTile τ` (with `max |τ| < R`) lies in `inTile τ'` for some
    -- `τ'` with `τ' = τ ∨ adj4 τ τ'` (hence `max |τ'| ≤ R`)!
    have hnbr_tile : ∀ (τ : Step), max τ.1.natAbs τ.2.natAbs < R →
        ∀ w, inTile τ w → ∀ (d : Fin 4) (w' : Fin (2 * L + 1) × Fin (2 * L + 1)),
        (boxGraph (2 * L + 1)).nbr w d = some w' →
        ∃ τ' : Step, (τ' = τ ∨ adj4 τ τ') ∧ inTile τ' w' := by
      intro τ hτ w hw d w' hnbr
      have hinner := hinTile_inner τ (le_of_lt hτ) w hw
      have hbd : 1 ≤ w.1.val ∧ w.1.val + 1 < 2 * L + 1 ∧ 1 ≤ w.2.val ∧ w.2.val + 1 < 2 * L + 1 := by
        unfold inInner at hinner; dsimp only [D] at hinner; have := H.hr_ge; omega
      have htxp : (τ.1 + 1) * (H.r : ℤ) = τ.1 * (H.r : ℤ) + (H.r : ℤ) := by ring
      have htxm : (τ.1 - 1) * (H.r : ℤ) = τ.1 * (H.r : ℤ) - (H.r : ℤ) := by ring
      have htyp : (τ.2 + 1) * (H.r : ℤ) = τ.2 * (H.r : ℤ) + (H.r : ℤ) := by ring
      have htym : (τ.2 - 1) * (H.r : ℤ) = τ.2 * (H.r : ℤ) - (H.r : ℤ) := by ring
      fin_cases d <;> unfold boxGraph at hnbr <;> dsimp only at hnbr <;> split_ifs at hnbr <;> cases hnbr
      · -- +x
        by_cases hcross : (w.1.val : ℤ) + 1 - (L : ℤ) < τ.1 * (H.r : ℤ) + (H.r / 2 : ℕ)
        · exact ⟨τ, Or.inl rfl, by unfold inTile at hw ⊢; dsimp only; omega⟩
        · exact ⟨(τ.1 + 1, τ.2), Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩), by unfold inTile at hw ⊢; dsimp only; omega⟩
      · -- -x
        by_cases hcross : τ.1 * (H.r : ℤ) - (H.r / 2 : ℕ) ≤ (w.1.val : ℤ) - 1 - (L : ℤ)
        · exact ⟨τ, Or.inl rfl, by unfold inTile at hw ⊢; dsimp only; omega⟩
        · exact ⟨(τ.1 - 1, τ.2), Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩), by unfold inTile at hw ⊢; dsimp only; omega⟩
      · -- +y
        by_cases hcross : (w.2.val : ℤ) + 1 - (L : ℤ) < τ.2 * (H.r : ℤ) + (H.r / 2 : ℕ)
        · exact ⟨τ, Or.inl rfl, by unfold inTile at hw ⊢; dsimp only; omega⟩
        · exact ⟨(τ.1, τ.2 + 1), Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), by unfold inTile at hw ⊢; dsimp only; omega⟩
      · -- -y
        by_cases hcross : τ.2 * (H.r : ℤ) - (H.r / 2 : ℕ) ≤ (w.2.val : ℤ) - 1 - (L : ℤ)
        · exact ⟨τ, Or.inl rfl, by unfold inTile at hw ⊢; dsimp only; omega⟩
        · exact ⟨(τ.1, τ.2 - 1), Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩), by unfold inTile at hw ⊢; dsimp only; omega⟩
    -- Induction on `t ∈ [K₀, K]`: torus and `Box (2*L + 1)` agree on every `w` in any `BadReach` tile!
    have hbad_agree : ∀ t : ℕ, K₀ ≤ t → t ≤ K →
        ∀ τ : Step, BadReach τ → ∀ w, inTile τ w →
          graphTraj (torusGraph n) false s ω t (φB w) =
          graphTraj (boxGraph (2 * L + 1)) false sB ωB t w := by
      intro t ht1 ht2
      induction t with
      | zero =>
        intro τ hbr w hw
        have h0 : 0 = K₀ := by omega
        rw [h0]
        exact hagree_K₀ w (hinTile_inner τ (le_of_lt (hbad_lt τ hbr)) w hw)
      | succ t ih =>
        by_cases hbase : K₀ = t + 1
        · intro τ hbr w hw
          rw [← hbase]
          exact hagree_K₀ w (hinTile_inner τ (le_of_lt (hbad_lt τ hbr)) w hw)
        · have ht1' : K₀ ≤ t := by omega
          have ht_lt : t < K := by omega
          intro τ hbr w hw
          rw [graphTraj_succ (torusGraph n) false s ω ht_lt,
              graphTraj_succ (boxGraph (2 * L + 1)) false sB ωB ht_lt]
          unfold stepClocks
          dsimp only [ωB]
          split_ifs with hring
          · unfold voteG
            rw [ih ht1' (by omega) τ hbr w hw]
            have hread : ∀ d : Fin 4,
                readNbr (torusGraph n) false (graphTraj (torusGraph n) false s ω t) (φB w) d =
                readNbr (boxGraph (2 * L + 1)) false (graphTraj (boxGraph (2 * L + 1)) false sB ωB t) w d := by
              intro d
              have hinner := hinTile_inner τ (le_of_lt (hbad_lt τ hbr)) w hw
              have hbd : 1 ≤ w.1.val ∧ w.1.val + 1 < 2 * L + 1 ∧ 1 ≤ w.2.val ∧ w.2.val + 1 < 2 * L + 1 := by
                unfold inInner at hinner; dsimp only [D] at hinner; have := H.hr_ge; omega
              obtain ⟨w', hw', _, _⟩ := walkVertex_boxGraph_interior w [d] (by simp; omega)
                (by simp; omega) (by simp; omega) (by simp; omega)
              simp only [walkVertex, Option.bind_some] at hw'
              unfold readNbr
              rw [hw', embedBox_nbr n L v h2L w w' d hw']
              obtain ⟨τ', hτ'adj, hw'in⟩ := hnbr_tile τ (hbad_lt τ hbr) w hw d w' hw'
              rcases hτ'adj with rfl | hadj
              · exact ih ht1' (by omega) τ' hbr w' hw'in
              · by_cases hgood' : tileGood s ω τ'
                · obtain ⟨u', hu'c, hu'eq⟩ := hinTile_emb τ' hgood'.1 w' hw'in
                  rw [← hu'eq]
                  exact hgood_agree τ' hgood' u' hu'c ht1' (by omega)
                · -- Extend `BadReach τ` by `τ'`!
                  have hτ'_le : max τ'.1.natAbs τ'.2.natAbs ≤ R := by
                    have hlt := hbad_lt τ hbr
                    unfold adj4 at hadj; omega
                  have hbr' : BadReach τ' := by
                    obtain ⟨m, hm, g, hg0, hgend, hgst, hgbd⟩ := hbr
                    refine ⟨m + 1, by omega,
                      fun i => if hi : i.val < m then g ⟨i.val, hi⟩ else τ', ?_, ?_, ?_, ?_⟩
                    · simp [hm, hg0]
                    · simp
                    · intro i hi
                      by_cases hi' : i + 1 < m
                      · simp only [hi', ↓reduceDIte, show i < m by omega]; exact hgst i hi'
                      · have hieq : i = m - 1 := by omega
                        simp only [show i < m by omega, ↓reduceDIte, show ¬(i + 1 < m) by omega]
                        have : (⟨i, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; exact hieq
                        rw [this, hgend]; exact hadj
                    · intro i
                      by_cases hi : i.val < m
                      · simp only [hi, ↓reduceDIte]; exact hgbd ⟨i.val, hi⟩
                      · simp only [hi, ↓reduceDIte]; exact ⟨hτ'_le, hgood'⟩
                  exact ih ht1' (by omega) τ' hbr' w' hw'in
            rw [hread 0, hread 1, hread 2, hread 3]
          · exact ih ht1' (by omega) τ hbr w hw
    -- Conclude at `boxCenter L` (which lies in tile `(0, 0)`)!
    have hcenter_in : inTile (0, 0) (boxCenter L) := by
      unfold inTile boxCenter; dsimp only; have := H.hr_ge; omega
    have hfinal : graphTraj (torusGraph n) false s ω K (φB (boxCenter L)) =
        graphTraj (boxGraph (2 * L + 1)) false sB ωB K (boxCenter L) := by
      by_cases h0 : tileGood s ω (0, 0)
      · obtain ⟨u0, hu0c, hu0eq⟩ := hinTile_emb (0, 0) h0.1 (boxCenter L) hcenter_in
        rw [← hu0eq]
        exact hgood_agree (0, 0) h0 u0 hu0c hK₀_le le_rfl
      · have hbr0 : BadReach (0, 0) :=
          ⟨1, Nat.one_pos, fun _ => (0, 0), rfl, rfl, fun i hi => by omega,
           fun _ => ⟨by simp, h0⟩⟩
        exact hbad_agree K hK₀_le le_rfl (0, 0) hbr0 (boxCenter L) hcenter_in
    rw [graphTraj_end, graphTraj_end] at hfinal
    dsimp only [φB] at hfinal
    rw [embedBox_center] at hfinal
    exact hdis hfinal
  -- Now bound `Pr(disagree) ≤ Pr(evA) + Pr(evB) ≤ C_A * exp(-c * L) + C_B * exp(-c * L) ≤ C * exp(-c * L)`!
  open scoped Classical in
  have hsplit_AB : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω *
        (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0)) ≤
      (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (if evA s ω then 1 else 0)) +
      (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (if evB ω then 1 else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro s _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ω _
    have hw := torusWeight_nonneg n hp0.le hp1 K s ω
    by_cases hd : execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω
    · rcases hdet s ω hd with hA | hB
      · by_cases hB' : evB ω <;> simp [hd, hA, hB'] <;> linarith
      · by_cases hA' : evA s ω <;> simp [hd, hA', hB] <;> linarith
    · simp only [hd, ↓reduceIte, mul_zero]
      have h1 : 0 ≤ torusWeight n p K s ω * (if evA s ω then 1 else 0) := by
        split_ifs <;> linarith
      have h2 : 0 ≤ torusWeight n p K s ω * (if evB ω then 1 else 0) := by
        split_ifs <;> linarith
      linarith
  -- Bound `Pr(evA) ≤ C_A * exp(-c * L)`
  have hPrA : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * (if evA s ω then 1 else 0)) ≤ C_A * Real.exp (-c * (L : ℝ)) := by
    let k : ℕ := (R - 1) / 2
    have hk_pos : 1 ≤ k := by dsimp only [k]; omega
    -- Valid move lists in `relaxedWalks k` whose `k + 1` vertices stay in `[-R, R]²` and are pairwise `outside`
    let goodList (l : List Step) : Prop :=
      l.length = k ∧
      (∀ i : Fin (k + 1), max (walkPos l i.val).1.natAbs (walkPos l i.val).2.natAbs ≤ R) ∧
      (∀ i j : Fin (k + 1), i ≠ j →
        outside ((walkPos l j.val).1 - (walkPos l i.val).1)
                ((walkPos l j.val).2 - (walkPos l i.val).2))
    let candLists : Finset (List Step) :=
      (relaxedWalks k).toFinset.filter goodList
    have hcand_card : (candLists.card : ℝ) ≤ 12 * 9 ^ (k - 1) := by
      have h1 : candLists.card ≤ (relaxedWalks k).length := by
        calc candLists.card ≤ (relaxedWalks k).toFinset.card := Finset.card_filter_le _ _
          _ ≤ (relaxedWalks k).length := List.toFinset_card_le _
      have hlen : (relaxedWalks k).length = 12 * 9 ^ (k - 1) := by
        obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [hk', Nat.add_sub_cancel]; exact relaxedWalks_length k'
      exact_mod_cast (h1.trans_eq hlen)
    -- Union bound over `l ∈ candLists`
    have hA_sub : ∀ (s : State n) (ω : Fin K → Site n → Bool),
        (if evA s ω then (1 : ℝ) else 0) ≤
        ∑ l ∈ candLists,
          if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0 := by
      intro s ω
      by_cases hA : evA s ω
      · rw [if_pos hA]
        obtain ⟨m, hm, g, hg0, hgst, hgbd, hgend⟩ := hA
        obtain ⟨l, hl_mem, hl_len, hl_in, hl_out⟩ := greedy_extract hm hR_ge3 g hg0 hgst hgend
        have hgl : goodList l := by
          refine ⟨hl_len, fun i => ?_, hl_out⟩
          obtain ⟨j, hj⟩ := hl_in i
          rw [hj]; exact (hgbd j).1
        have hl_cand : l ∈ candLists :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hl_mem, hgl⟩
        have hall_bad : ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) := by
          intro i
          obtain ⟨j, hj⟩ := hl_in i
          rw [hj]; exact (hgbd j).2
        calc (1 : ℝ) = (if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0) := by
                rw [if_pos hall_bad]
          _ ≤ _ := Finset.single_le_sum
                (f := fun l => if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hl_cand
      · rw [if_neg hA]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    -- Each `l ∈ candLists` has probability `≤ b'^(k + 1)` by `sum_prodWeight_disjoint_all`!
    have hsingle : ∀ l ∈ candLists,
        (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω *
            (if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0)) ≤
        b' ^ (k + 1) := by
      intro l hl
      have hgl := (Finset.mem_filter.mp hl).2
      let emb : Fin (k + 1) → Fin (2 * H.r) × Fin (2 * H.r) → Site n :=
        fun i u => φB (tileBoxEmb H.r L (walkPos l i.val) (hR_emb _ (hgl.2.1 i)) u)
      have hinj : ∀ i, Function.Injective (emb i) := fun i =>
        (embedBox_injective n L v h2L).comp (tileBoxEmb_injective H.r L _ _)
      have hdisj : ∀ i j, i ≠ j → ∀ a b, emb i a ≠ emb j b := by
        intro i j hij a b heq
        have h1 := embedBox_injective n L v h2L heq
        exact tileBoxEmb_disjoint H.r L _ _ _ _ (hgl.2.2 i j hij) a b h1
      -- Rewrite `¬ tileGood s ω (walkPos l i)` as `¬ isGoodBox H.r K₀` on `emb i`
      have hiff : ∀ (s : State n) (ω : Fin K → Site n → Bool),
          (∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val)) ↔
          (∀ i : Fin (k + 1), ¬ isGoodBox H.r K₀
            (fun u => s (emb i u))
            (fun t u => ω ⟨t.val, by omega⟩ (emb i u))) := by
        intro s ω
        constructor
        · intro h i hgb
          exact h i ⟨hR_emb _ (hgl.2.1 i), hgb⟩
        · intro h i ⟨hτ, hgb⟩
          exact h i hgb
      simp_rw [hiff]
      -- Restrict from `K` ticks to `K₀` ticks using `sum_clockWeight_prefix`
      have hpref : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω *
            (if ∀ i : Fin (k + 1), ¬ isGoodBox H.r K₀ (fun u => s (emb i u))
                (fun t u => ω ⟨t.val, by omega⟩ (emb i u)) then 1 else 0)) =
          ∑ s : State n, ∑ ω₀ : Fin K₀ → Site n → Bool,
            prodWeight (Site n) p K₀ s ω₀ *
              (if ∀ i : Fin (k + 1), ¬ isGoodBox H.r K₀ (fun u => s (emb i u))
                  (fun t u => ω₀ t (emb i u)) then 1 else 0) := by
        apply Finset.sum_congr rfl; intro s _
        unfold torusWeight prodWeight
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        exact sum_clockWeight_prefix p hK₀_le
          (fun ω₀ => if ∀ i : Fin (k + 1), ¬ isGoodBox H.r K₀ (fun u => s (emb i u))
              (fun t u => ω₀ t (emb i u)) then 1 else 0)
      rw [hpref, sum_prodWeight_disjoint_all p K₀ (fun s ω => ¬ isGoodBox H.r K₀ s ω) emb hinj hdisj]
      have hbad_eq : (∑ s : Fin (2 * H.r) × Fin (2 * H.r) → Bool,
          ∑ ω : Fin K₀ → Fin (2 * H.r) × Fin (2 * H.r) → Bool,
            prodWeight (Fin (2 * H.r) × Fin (2 * H.r)) p K₀ s ω *
              (if ¬ isGoodBox H.r K₀ s ω then 1 else 0)) = badBoxProb H.r p K₀ := by
        unfold badBoxProb
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro ω _
        by_cases h : isGoodBox H.r K₀ s ω <;> simp [h]
      rw [hbad_eq]
      have hbad_nonneg : 0 ≤ badBoxProb H.r p K₀ := by
        unfold badBoxProb
        apply Finset.sum_nonneg; intro s _
        apply Finset.sum_nonneg; intro ω _
        have := prodWeight_nonneg (V := Fin (2 * H.r) × Fin (2 * H.r)) hp0.le hp1 K₀ s ω
        split_ifs <;> linarith
      exact pow_le_pow_left₀ hbad_nonneg ((H.hbad hp0 hp_le).trans hb'_ge) (k + 1)
    -- Combine union bound and exponential decay
    calc
      (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * (if evA s ω then 1 else 0))
          ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
              torusWeight n p K s ω *
                (∑ l ∈ candLists, if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0) := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro ω _
            exact mul_le_mul_of_nonneg_left (hA_sub s ω) (torusWeight_nonneg n hp0.le hp1 K s ω)
      _ = ∑ l ∈ candLists, ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω *
              (if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0) := by
            simp_rw [Finset.mul_sum]
            trans (∑ s : State n, ∑ l ∈ candLists, ∑ ω : Fin K → Site n → Bool,
              torusWeight n p K s ω *
                (if ∀ i : Fin (k + 1), ¬ tileGood s ω (walkPos l i.val) then 1 else 0))
            · apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm
            · exact Finset.sum_comm
      _ ≤ ∑ _l ∈ candLists, b' ^ (k + 1) := Finset.sum_le_sum hsingle
      _ = (candLists.card : ℝ) * b' ^ (k + 1) := by simp
      _ ≤ (12 * 9 ^ (k - 1)) * b' ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hcand_card (by positivity)
      _ = (12 / 9 : ℝ) * b' * (9 * b') ^ k := by
            obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            rw [hk', Nat.add_sub_cancel]; ring
      _ ≤ C_A * Real.exp (-c * (L : ℝ)) := by
            -- `(9 * b') ^ k = exp (k * log (9 * b')) ≤ exp (-log(9*b')) * exp (-c₁ * L) ≤ exp (-log(9*b')) * exp (-c * L)`
            have hk_lb : (L : ℝ) / (16 * (H.r : ℝ)) - 1 ≤ (k : ℝ) := by
              have h1 : L ≤ 16 * H.r * (k + 1) := by
                have hR1 : L < (R + 1) * (4 * H.r) := by
                  have hrpos : 0 < 4 * H.r := by have := H.hr_ge; omega
                  exact (Nat.div_lt_iff_lt_mul hrpos).mp (Nat.lt_succ_self R)
                have hk1 : R - 1 < 2 * (k + 1) := by dsimp only [k]; omega
                have hR_le : R + 1 ≤ 4 * (k + 1) := by omega
                have h2 : (R + 1) * (4 * H.r) ≤ (4 * (k + 1)) * (4 * H.r) :=
                  Nat.mul_le_mul_right _ hR_le
                have h3 : (4 * (k + 1)) * (4 * H.r) = 16 * H.r * (k + 1) := by ring
                omega
              have hrpos : (0 : ℝ) < 16 * (H.r : ℝ) := by have := H.hr_ge; positivity
              rw [sub_le_iff_le_add, div_le_iff₀ hrpos]
              have h1r : (L : ℝ) ≤ 16 * (H.r : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h1
              nlinarith
            have hpow_eq : (9 * b') ^ k = Real.exp ((k : ℝ) * Real.log (9 * b')) := by
              conv_lhs => rw [← Real.exp_log (by positivity : 0 < 9 * b')]
              rw [← Real.exp_nat_mul]
            have hexp_le : Real.exp ((k : ℝ) * Real.log (9 * b')) ≤
                Real.exp (-Real.log (9 * b')) * Real.exp (-c * (L : ℝ)) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hc_le : c ≤ c₁ := min_le_left _ _
              have h1 : (k : ℝ) * Real.log (9 * b') ≤ ((L : ℝ) / (16 * (H.r : ℝ)) - 1) * Real.log (9 * b') :=
                mul_le_mul_of_nonpos_right hk_lb hlog9b.le
              have h2 : ((L : ℝ) / (16 * (H.r : ℝ)) - 1) * Real.log (9 * b') =
                  -Real.log (9 * b') + (-c₁ * (L : ℝ)) := by
                dsimp only [c₁]; ring
              nlinarith
            rw [hpow_eq]
            dsimp only [C_A]
            rw [mul_assoc ((12 / 9 : ℝ) * b')]
            exact mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ (12 / 9 : ℝ) * b')
  -- Bound `Pr(evB) ≤ C_B * exp(-c * L)`
  have hPrB : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * (if evB ω then 1 else 0)) ≤ C_B * Real.exp (-c * (L : ℝ)) := by
    -- Integrate out `s` and tail ticks `K₀..K`, then union bound over `u : Box (2*L + 1)`
    have hsum_s : (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (if evB ω then 1 else 0)) =
        ∑ ω : Fin K → Site n → Bool, clockWeight p K ω * (if evB ω then 1 else 0) := by
      unfold torusWeight
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      have hpos : (Fintype.card (State n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [inv_mul_cancel₀ hpos, one_mul]
    rw [hsum_s]
    -- Restrict to prefix `K₀` ticks
    have hB_pref : (∑ ω : Fin K → Site n → Bool, clockWeight p K ω * (if evB ω then 1 else 0)) =
        ∑ ω₀ : Fin K₀ → Site n → Bool, clockWeight p K₀ ω₀ *
          (if ∃ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u ∧
              HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u
           then 1 else 0) := by
      exact sum_clockWeight_prefix p hK₀_le
        (fun ω₀ => if ∃ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u ∧
            HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u
          then 1 else 0)
    rw [hB_pref]
    -- Union bound over `u : Box (2*L + 1)`
    have hB_le : ∀ ω₀ : Fin K₀ → Site n → Bool,
        (if ∃ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u ∧
            HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u
         then (1 : ℝ) else 0) ≤
        ∑ u : Fin (2 * L + 1) × Fin (2 * L + 1),
          if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u then 1 else 0 := by
      intro ω₀
      by_cases h : ∃ u, inInner u ∧
          HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u
      · rw [if_pos h]
        obtain ⟨u, _, hu⟩ := h
        calc (1 : ℝ) = (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D
                (fun t w => ω₀ t.rev (φB w)) u then 1 else 0) := by rw [if_pos hu]
          _ ≤ _ := Finset.single_le_sum
                (f := fun u => if HasChronoPath (boxGraph (2 * L + 1)) K₀ D
                    (fun t w => ω₀ t.rev (φB w)) u then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u)
      · rw [if_neg h]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    -- For each `u`, bound `∑ ω₀, clockWeight p K₀ ω₀ * indicator(HasChronoPath ω₀_rev|_Box u)`
    -- by restricting to `Box (2*L + 1)` (using `sum_prodWeight_split` + `embedBox_injective`) + `clockWeight_rev` + `chrono_path_factorial_bound`!
    have hsingle_u : ∀ u : Fin (2 * L + 1) × Fin (2 * L + 1),
        (∑ ω₀ : Fin K₀ → Site n → Bool, clockWeight p K₀ ω₀ *
          (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u then 1 else 0)) ≤
        (4 * (K₀ : ℝ) * p) ^ D / (Nat.factorial D : ℝ) := by
      intro u
      -- Lift to `prodWeight` over `Site n` (with dummy `s`), apply `sum_prodWeight_disjoint_all` with `k = 1`!
      have h1 : (∑ ω₀ : Fin K₀ → Site n → Bool, clockWeight p K₀ ω₀ *
            (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u then 1 else 0)) =
          ∑ s : State n, ∑ ω₀ : Fin K₀ → Site n → Bool, prodWeight (Site n) p K₀ s ω₀ *
            (if ∀ _ : Fin 1, HasChronoPath (boxGraph (2 * L + 1)) K₀ D
                (fun t w => ω₀ t.rev (φB w)) u then 1 else 0) := by
        unfold prodWeight
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hpos : (Fintype.card (State n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [inv_mul_cancel₀ hpos, one_mul]
        apply Finset.sum_congr rfl; intro ω₀ _; simp
      rw [h1]
      have hdisj1 := sum_prodWeight_disjoint_all (V := Site n) (B := Fin (2 * L + 1) × Fin (2 * L + 1))
        p K₀ (fun _ ωB => HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ωB t.rev w) u)
        (k := 1) (fun _ => φB) (fun _ => embedBox_injective n L v h2L)
        (fun i j hij => absurd (Subsingleton.elim i j) hij)
      rw [hdisj1, pow_one]
      -- Drop dummy `s` on `Box (2*L + 1)`
      have hdrop : (∑ s : Fin (2 * L + 1) × Fin (2 * L + 1) → Bool,
          ∑ ωB : Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool,
            prodWeight (Fin (2 * L + 1) × Fin (2 * L + 1)) p K₀ s ωB *
              (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ωB t.rev w) u then 1 else 0)) =
          ∑ ωB : Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool,
            clockWeight p K₀ ωB *
              (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ωB t.rev w) u then 1 else 0) := by
        unfold prodWeight
        simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        have hpos : (Fintype.card (Fin (2 * L + 1) × Fin (2 * L + 1) → Bool) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [inv_mul_cancel₀ hpos, one_mul]
      rw [hdrop]
      -- Reindex by time reversal `ωB ↦ fun t => ωB t.rev`!
      let revE : (Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool) ≃
          (Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool) :=
        Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
      rw [← Equiv.sum_comp revE]
      have hrew : ∀ ωB : Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool,
          clockWeight p K₀ (revE ωB) *
            (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => revE ωB t.rev w) u then 1 else 0) =
          clockWeight p K₀ ωB *
            (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D ωB u then 1 else 0) := by
        intro ωB
        have hcw : clockWeight p K₀ (revE ωB) = clockWeight p K₀ ωB := clockWeight_rev p K₀ ωB
        have hfn : (fun t w => revE ωB t.rev w) = ωB := by
          funext t w; simp [revE, Fin.revPerm]
        rw [hcw, hfn]
      simp_rw [hrew]
      have hfilt : (∑ ωB : Fin K₀ → Fin (2 * L + 1) × Fin (2 * L + 1) → Bool,
            clockWeight p K₀ ωB *
              (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D ωB u then 1 else 0)) =
          ∑ ωB ∈ Finset.univ.filter (fun ωB => HasChronoPath (boxGraph (2 * L + 1)) K₀ D ωB u),
            clockWeight p K₀ ωB := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro ωB _; split_ifs <;> ring
      rw [hfilt]
      exact chrono_path_factorial_bound (boxGraph (2 * L + 1)) hp0.le hp1 K₀ D u
    calc
      (∑ ω₀ : Fin K₀ → Site n → Bool, clockWeight p K₀ ω₀ *
          (if ∃ u : Fin (2 * L + 1) × Fin (2 * L + 1), inInner u ∧
              HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u
           then 1 else 0))
          ≤ ∑ ω₀ : Fin K₀ → Site n → Bool, clockWeight p K₀ ω₀ *
              (∑ u : Fin (2 * L + 1) × Fin (2 * L + 1),
                if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u then 1 else 0) := by
            apply Finset.sum_le_sum; intro ω₀ _
            exact mul_le_mul_of_nonneg_left (hB_le ω₀) (clockWeight_nonneg hp0.le hp1 K₀ ω₀)
      _ = ∑ u : Fin (2 * L + 1) × Fin (2 * L + 1), ∑ ω₀ : Fin K₀ → Site n → Bool,
            clockWeight p K₀ ω₀ *
              (if HasChronoPath (boxGraph (2 * L + 1)) K₀ D (fun t w => ω₀ t.rev (φB w)) u then 1 else 0) := by
            simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _u : Fin (2 * L + 1) × Fin (2 * L + 1), (4 * (K₀ : ℝ) * p) ^ D / (Nat.factorial D : ℝ) :=
            Finset.sum_le_sum (fun u _ => hsingle_u u)
      _ = (2 * (L : ℝ) + 1) ^ 2 * ((4 * (K₀ : ℝ) * p) ^ D / (Nat.factorial D : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hc : (Fintype.card (Fin (2 * L + 1) × Fin (2 * L + 1)) : ℝ) = (2 * (L : ℝ) + 1) ^ 2 := by
              simp [sq]
            rw [hc]
      _ ≤ (2 * (L : ℝ) + 1) ^ 2 * ((4 * (H.T₀ + 1)) ^ D / (Nat.factorial D : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (by positivity) (by linarith) D
      _ ≤ (2 * (L : ℝ) + 1) ^ 2 * (Real.exp (2 * (4 * (H.T₀ + 1))) * (1 / 2 : ℝ) ^ D) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_div_factorial_le_exp_half (4 * (H.T₀ + 1)) (by have := H.hT₀; positivity) D
      _ = Real.exp (8 * (H.T₀ + 1)) * ((2 * (L : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ (L / 2)) := by
            dsimp only [D]; ring
      _ ≤ Real.exp (8 * (H.T₀ + 1)) * (2048 * Real.exp (-(Real.log 2 / 4) * (L : ℝ))) :=
            mul_le_mul_of_nonneg_left (poly_mul_half_le_exp L) (Real.exp_pos _).le
      _ ≤ C_B * Real.exp (-c * (L : ℝ)) := by
            dsimp only [C_B]
            rw [show Real.exp (8 * (H.T₀ + 1)) * (2048 * Real.exp (-(Real.log 2 / 4) * (L : ℝ))) =
                2048 * Real.exp (8 * (H.T₀ + 1)) * Real.exp (-(Real.log 2 / 4) * (L : ℝ)) by ring]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hc_le : c ≤ Real.log 2 / 4 := min_le_right _ _
            nlinarith
  calc
    (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω *
          (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0))
        ≤ (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω * (if evA s ω then 1 else 0)) +
          (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω * (if evB ω then 1 else 0)) := hsplit_AB
    _ ≤ C_A * Real.exp (-c * (L : ℝ)) + C_B * Real.exp (-c * (L : ℝ)) :=
          add_le_add hPrA hPrB
    _ = (C_A + C_B) * Real.exp (-c * (L : ℝ)) := by ring
    _ ≤ C * Real.exp (-c * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end MO270761


/-!
# Late Flips Force an Unanchored Monochromatic Path (`LateFlips.lean`)

Formalizes Section 2 of `@bug2k4`'s `Proof.md`:
Under the deterministic clock conditions (`NoCollision`, every site rings before `K_T`,
every site rings in every `K_Δ` grid interval of `[K_T, K_H]` and in `[K_H, K₀)`):
1. If no site flips in `[K_H, K₀)`, the state at `K₀` is completely frozen.
2. If some site flips in `[K_H, K₀)`, there exist a root site `x : Box (2*r)` and color
   `col : Bool` such that the `col`-component of `x` at tick `K_T` restricted to `U(x, L)`
   reaches Chebyshev distance `L` from `x` and contains no site of any initial `2×2` `col`-anchor.
-/

namespace MO270761

open scoped Classical

/-- A list of sites in `Box m` forms a 4-connected path in `boxGraph m`. -/
def BoxPath {m : ℕ} (P : List (Box m)) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < P.length) →
    ∃ d : Fin 4, (boxGraph m).nbr (P[i]'(by omega)) d = some (P[i + 1]'hi)

lemma boxPath_singleton {m : ℕ} (u : Box m) : BoxPath [u] :=
  fun _ hi => by simp at hi

lemma boxPath_cons {m : ℕ} {u v : Box m} {rest : List (Box m)} {d : Fin 4}
    (hd : (boxGraph m).nbr u d = some v) (hrest : BoxPath (v :: rest)) :
    BoxPath (u :: v :: rest) := by
  intro i hi
  cases i with
  | zero => exact ⟨d, hd⟩
  | succ i => exact hrest i (by simpa using hi)

lemma boxPath_append_singleton {m : ℕ} {Q : List (Box m)} (hQne : Q ≠ [])
    {v : Box m} {d : Fin 4} (hQ : BoxPath Q)
    (hd : (boxGraph m).nbr (Q.getLast hQne) d = some v) :
    BoxPath (Q ++ [v]) := by
  intro i hi
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
  have hi_lt : i + 1 < Q.length + 1 := by simpa using hi
  by_cases hi' : i + 1 < Q.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi']
    exact hQ i hi'
  · have hieq : i = Q.length - 1 := by omega
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    have h1 : Q[i]'(by omega) = Q.getLast hQne := by rw [List.getLast_eq_getElem hQne]; congr 1
    have h2 : ([v])[i + 1 - Q.length]'(by simp only [List.length_singleton]; omega) = v := by
      simp [show i + 1 - Q.length = 0 by omega]
    rw [h1, h2]
    exact ⟨d, hd⟩

lemma maj5_eq_of_two_eq (c a0 a1 a2 a3 : Bool) (d1 d2 : Fin 4) (hne : d1 ≠ d2)
    (h1 : ![a0, a1, a2, a3] d1 = c) (h2 : ![a0, a1, a2, a3] d2 = c) :
    maj5 c a0 a1 a2 a3 = c := by
  revert c a0 a1 a2 a3 d1 d2 hne h1 h2; decide

lemma maj5_mono_col (c a0 a1 a2 a3 b0 b1 b2 b3 : Bool)
    (h0 : a0 = c → b0 = c) (h1 : a1 = c → b1 = c)
    (h2 : a2 = c → b2 = c) (h3 : a3 = c → b3 = c)
    (ha : maj5 c a0 a1 a2 a3 = c) : maj5 c b0 b1 b2 b3 = c := by
  revert c a0 a1 a2 a3 b0 b1 b2 b3 h0 h1 h2 h3 ha; decide

/-! ## 1. Basic box geometry & `2×2` anchors -/

/-- Chebyshev (`L∞`) distance on `Box m = Fin m × Fin m`. -/
def boxDist {m : ℕ} (u v : Box m) : ℕ :=
  max ((u.1.val : ℤ) - (v.1.val : ℤ)).natAbs ((u.2.val : ℤ) - (v.2.val : ℤ)).natAbs

lemma boxDist_self {m : ℕ} (u : Box m) : boxDist u u = 0 := by
  simp [boxDist]

lemma boxDist_symm {m : ℕ} (u v : Box m) : boxDist u v = boxDist v u := by
  unfold boxDist
  have h1 : ((u.1.val : ℤ) - (v.1.val : ℤ)).natAbs = ((v.1.val : ℤ) - (u.1.val : ℤ)).natAbs := by omega
  have h2 : ((u.2.val : ℤ) - (v.2.val : ℤ)).natAbs = ((v.2.val : ℤ) - (u.2.val : ℤ)).natAbs := by omega
  rw [h1, h2]

lemma boxDist_nbr {m : ℕ} {u v : Box m} {d : Fin 4}
    (h : (boxGraph m).nbr u d = some v) : boxDist u v = 1 := by
  fin_cases d <;> unfold boxGraph at h <;> dsimp only at h <;> split_ifs at h <;> cases h <;>
    (unfold boxDist; dsimp only; omega)

lemma boxDist_triangle {m : ℕ} (u v w : Box m) :
    boxDist u w ≤ boxDist u v + boxDist v w := by
  unfold boxDist; omega

/-- A `2×2` block `(bx, by) : Fin r × Fin r` in `Box (2*r)` is a `col`-anchor in `s`
if all 4 of its sites have initial color `col`. -/
def isAnchor {r : ℕ} (s : Box (2 * r) → Bool) (col : Bool) (u : Box (2 * r)) : Prop :=
  let bx := u.1.val / 2
  let by_ := u.2.val / 2
  ∀ dx dy : Fin 2,
    s (⟨2 * bx + dx.val, by have := u.1.isLt; omega⟩,
       ⟨2 * by_ + dy.val, by have := u.2.isLt; omega⟩) = col

/-- Every site in an initial `2×2` `col`-anchor remains `col` forever! -/
lemma isAnchor_permanent {r K : ℕ} (ext : Bool) (s : Box (2 * r) → Bool)
    (ω : Fin K → Box (2 * r) → Bool) {col : Bool} {u : Box (2 * r)}
    (ha : isAnchor s col u) (t : ℕ) (ht : t ≤ K) :
    boxTraj ext s ω t u = col := by
  let x0 : ℤ := (2 * (u.1.val / 2) : ℕ)
  let y0 : ℤ := (2 * (u.2.val / 2) : ℕ)
  have hsq : ∀ (dx dy : ℕ), dx < 2 → dy < 2 →
      readBox ext (boxTraj ext s ω 0) (x0 + (dx : ℤ)) (y0 + (dy : ℤ)) = col := by
    intro dx dy hdx hdy
    rw [boxTraj_zero]
    let v : Box (2 * r) :=
      (⟨2 * (u.1.val / 2) + dx, by have := u.1.isLt; omega⟩,
       ⟨2 * (u.2.val / 2) + dy, by have := u.2.isLt; omega⟩)
    have hv := readBox_in ext s v
    have h1 : (v.1.val : ℤ) = x0 + (dx : ℤ) := Nat.cast_add _ _
    have h2 : (v.2.val : ℤ) = y0 + (dy : ℤ) := Nat.cast_add _ _
    rw [← h1, ← h2, hv]
    exact ha ⟨dx, hdx⟩ ⟨dy, hdy⟩
  have hperm := unit_square_permanent ext s ω x0 y0 1 1 (Or.inl rfl) (Or.inl rfl) col (t₀ := 0)
    (by simpa using hsq 0 0 (by omega) (by omega))
    (by simpa using hsq 1 0 (by omega) (by omega))
    (by simpa using hsq 0 1 (by omega) (by omega))
    (by simpa using hsq 1 1 (by omega) (by omega))
    t (Nat.zero_le t) ht
  have hux : (u.1.val : ℤ) = x0 ∨ (u.1.val : ℤ) = x0 + 1 := by dsimp [x0]; omega
  have huy : (u.2.val : ℤ) = y0 ∨ (u.2.val : ℤ) = y0 + 1 := by dsimp [y0]; omega
  have hin := readBox_in ext (boxTraj ext s ω t) u
  rw [← hin]
  rcases hux with h1 | h1 <;> rcases huy with h2 | h2
  · rw [h1, h2]; exact hperm.1
  · rw [h1, h2]; exact hperm.2.2.1
  · rw [h1, h2]; exact hperm.2.1
  · rw [h1, h2]; exact hperm.2.2.2

/-- Cardinality of the closed Chebyshev ball `U(x, L)` in `Box m` is at most `(2*L + 1)^2`. -/
lemma card_ball_le {m : ℕ} (x : Box m) (L : ℕ) :
    (Finset.univ.filter (fun u : Box m => boxDist u x ≤ L)).card ≤ (2 * L + 1) ^ 2 := by
  let fx : Box m → Fin (2 * L + 1) × Fin (2 * L + 1) := fun u =>
    if h : boxDist u x ≤ L then
      (⟨((u.1.val : ℤ) - (x.1.val : ℤ) + (L : ℤ)).toNat, by unfold boxDist at h; omega⟩,
       ⟨((u.2.val : ℤ) - (x.2.val : ℤ) + (L : ℤ)).toNat, by unfold boxDist at h; omega⟩)
    else (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hinj : Set.InjOn fx (Finset.univ.filter (fun u : Box m => boxDist u x ≤ L)) := by
    intro a ha b hb hab
    have ha' : boxDist a x ≤ L := (Finset.mem_filter.mp ha).2
    have hb' : boxDist b x ≤ L := (Finset.mem_filter.mp hb).2
    simp only [fx, ha', hb', ↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at hab
    unfold boxDist at ha' hb'
    ext <;> omega
  have hle := Finset.card_le_card_of_injOn fx (fun _ _ => Finset.mem_univ _) hinj
  simpa [sq] using hle

/-! ## 2. No late flips implies frozen state -/

/-- If every site rings at least once in `[K_H, K₀)` and no site flips in `[K_H, K₀)`,
then `boxTraj ext s ω K₀` is completely frozen on `Box m`! -/
lemma frozen_of_no_late_flips {m K₀ K_H : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K₀ → Box m → Bool) (hH : K_H ≤ K₀)
    (hring : ∀ u : Box m, ∃ t : ℕ, K_H ≤ t ∧ ∃ ht : t < K₀, ω ⟨t, ht⟩ u = true)
    (hnoflip : ∀ t : ℕ, K_H ≤ t → t < K₀ → ∀ u : Box m,
      boxTraj ext s ω (t + 1) u = boxTraj ext s ω t u) :
    ∀ u : Box m, voteG (boxGraph m) ext (boxTraj ext s ω K₀) u = boxTraj ext s ω K₀ u := by
  have hconst : ∀ t : ℕ, K_H ≤ t → t ≤ K₀ → boxTraj ext s ω t = boxTraj ext s ω K_H := by
    intro t ht1 ht2
    induction t with
    | zero =>
      have : K_H = 0 := by omega
      subst this
      rfl
    | succ t ih =>
      by_cases heq : K_H = t + 1
      · rw [heq]
      · funext u
        rw [hnoflip t (by omega) (by omega) u, ih (by omega) (by omega)]
  intro u
  obtain ⟨t, ht1, ht2, hrt⟩ := hring u
  have hstep := hnoflip t ht1 ht2 u
  rw [boxTraj_succ ext s ω ht2] at hstep
  unfold stepClocks at hstep
  simp only [hrt, ↓reduceIte] at hstep
  rw [hconst K₀ hH le_rfl, ← hconst t ht1 (by omega)]
  exact hstep

/-! ## 3. Unified Cycle / Two-Attachment Protection Lemma -/

/-- A vertex `v` belongs to `FlipSet` for color `col` if it has color `col` at tick `K_T`
and flips to `!col` by tick `K₀`. -/
def inFlipSet {m K₀ : ℕ} (ext : Bool) (s : Box m → Bool) (ω : Fin K₀ → Box m → Bool)
    (K_T : ℕ) (col : Bool) (v : Box m) : Prop :=
  boxTraj ext s ω K_T v = col ∧ boxTraj ext s ω K₀ v = !col

/-- Under `NoCollision` and `allRangBy K_T`, every site that is `col` at `K_T` and NOT in
`FlipSet` stays `col` throughout `[K_T, K₀]`. -/
lemma stay_color_of_not_inFlipSet {m K₀ : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K₀ → Box m → Bool) (hnc : NoCollision ω)
    {K_T : ℕ} (hKT : K_T ≤ K₀)
    (hallT : ∀ u : Box m, ∃ (t₀ : ℕ) (_ht₀ : t₀ < K_T), ω ⟨t₀, by omega⟩ u = true)
    {col : Bool} {v : Box m}
    (hT : boxTraj ext s ω K_T v = col) (hnot : ¬ inFlipSet ext s ω K_T col v) :
    ∀ t : ℕ, K_T ≤ t → t ≤ K₀ → boxTraj ext s ω t v = col := by
  intro t ht1 ht2
  by_contra hne
  -- Find first tick `t₁ ∈ [K_T, t)` where `v` flips away from `col`
  have hex : ∃ t₁, K_T ≤ t₁ ∧ t₁ < t ∧
      boxTraj ext s ω t₁ v = col ∧ boxTraj ext s ω (t₁ + 1) v ≠ col := by
    induction t with
    | zero =>
      have : K_T = 0 := by omega
      subst this
      exact absurd hT hne
    | succ t ih =>
      by_cases hbase : K_T = t + 1
      · subst hbase; exact absurd hT hne
      · by_cases hp : boxTraj ext s ω t v = col
        · exact ⟨t, by omega, Nat.lt_succ_self _, hp, hne⟩
        · obtain ⟨t₁, h1, h2, h3, h4⟩ := ih (by omega) (by omega) hp
          exact ⟨t₁, h1, by omega, h3, h4⟩
  obtain ⟨t₁, ht₁1, ht₁2, hcur, hnxt⟩ := hex
  obtain ⟨t₀, ht₀, hrt₀⟩ := hallT v
  have hflip : boxTraj ext s ω (t₁ + 1) v ≠ boxTraj ext s ω t₁ v := by rwa [hcur]
  have hperm := flip_after_first_ring_permanent ext s ω hnc (by omega : t₁ < K₀) hflip
    ⟨t₀, by omega, hrt₀⟩ K₀ (by omega) le_rfl
  have hK0 : boxTraj ext s ω K₀ v = !col := by
    rw [hperm]; cases h1 : boxTraj ext s ω (t₁ + 1) v <;> cases col <;> simp_all
  exact hnot ⟨hT, hK0⟩

/-- **Unified Protection Lemma**: Let `p : List (Box m)` be a nonempty list of vertices in `FlipSet`
such that EVERY vertex `p[i]` has two distinct directions `d₁ ≠ d₂ : Fin 4` whose neighbor in
`boxGraph m` is either another vertex in `p` OR a permanently `col`-valued neighbor (`readNbr = col`
for all `t ∈ [K_T, K₀]`). Then `p` MUST BE EMPTY — contradiction! -/
lemma no_protected_flipset_subset {m K₀ : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K₀ → Box m → Bool) {K_T : ℕ} (hKT : K_T ≤ K₀) {col : Bool}
    (S : Finset (Box m)) (hS_ne : S.Nonempty)
    (hS_flip : ∀ u ∈ S, inFlipSet ext s ω K_T col u)
    (hS_prot : ∀ u ∈ S, ∃ d₁ d₂ : Fin 4, d₁ ≠ d₂ ∧
      (∀ t, K_T ≤ t → t ≤ K₀ → (∀ w ∈ S, boxTraj ext s ω t w = col) →
        readNbr (boxGraph m) ext (boxTraj ext s ω t) u d₁ = col ∧
        readNbr (boxGraph m) ext (boxTraj ext s ω t) u d₂ = col)) :
    False := by
  -- Prove by induction on `t ∈ [K_T, K₀]` that ALL `w ∈ S` stay at color `col`!
  have hall : ∀ t : ℕ, K_T ≤ t → t ≤ K₀ → ∀ w ∈ S, boxTraj ext s ω t w = col := by
    intro t ht1 ht2
    induction t with
    | zero =>
      intro w hw
      have : K_T = 0 := by omega
      subst this; exact (hS_flip w hw).1
    | succ t ih =>
      by_cases hbase : K_T = t + 1
      · subst hbase; intro w hw; exact (hS_flip w hw).1
      · intro w hw
        have hprev := ih (by omega) (by omega)
        rw [boxTraj_succ ext s ω (by omega : t < K₀)]
        unfold stepClocks
        split_ifs
        · obtain ⟨d₁, d₂, hne, hread⟩ := hS_prot w hw
          obtain ⟨hr1, hr2⟩ := hread t (by omega) (by omega) hprev
          unfold voteG
          rw [hprev w hw]
          have hvec : ∀ d : Fin 4,
              ![readNbr (boxGraph m) ext (boxTraj ext s ω t) w 0,
                readNbr (boxGraph m) ext (boxTraj ext s ω t) w 1,
                readNbr (boxGraph m) ext (boxTraj ext s ω t) w 2,
                readNbr (boxGraph m) ext (boxTraj ext s ω t) w 3] d =
              readNbr (boxGraph m) ext (boxTraj ext s ω t) w d := by
            intro d; fin_cases d <;> rfl
          exact maj5_eq_of_two_eq col _ _ _ _ d₁ d₂ hne
            (by rw [hvec]; exact hr1) (by rw [hvec]; exact hr2)
        · exact hprev w hw
  obtain ⟨u, hu⟩ := hS_ne
  have h1 := hall K₀ hKT le_rfl u hu
  have h2 := (hS_flip u hu).2
  rw [h1] at h2
  cases col <;> simp at h2

/-- Helper: opposite direction in `boxGraph`. -/
lemma boxGraph_nbr_symm {m : ℕ} {u v : Box m} {d : Fin 4}
    (h : (boxGraph m).nbr u d = some v) :
    (boxGraph m).nbr v (oppDir d) = some u := by
  fin_cases d <;> unfold boxGraph at h ⊢ <;> unfold oppDir <;> dsimp only at h ⊢ <;>
    split_ifs at h with hc <;> cases h <;> dsimp only
  · rw [dif_pos (by omega)]; congr 1
  · rw [dif_pos (by omega)]; congr 1; exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  · rw [dif_pos (by omega)]; congr 1
  · rw [dif_pos (by omega)]; congr 1; exact Prod.ext rfl (Fin.ext (by dsimp only; omega))

lemma boxPath_reverse {m : ℕ} {P : List (Box m)} (hP : BoxPath P) : BoxPath P.reverse := by
  intro i hi
  simp only [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  obtain ⟨d, hd⟩ := hP (P.length - 1 - (i + 1)) (by omega)
  refine ⟨oppDir d, ?_⟩
  have hsym := boxGraph_nbr_symm hd
  convert hsym using 2 <;> congr 1 <;> omega

/-- An **attachment** of `FlipSet(col)` is a pair `(u, d)` where `u ∈ FlipSet(col)`,
`readNbr (boxTraj K_T) u d = col`, and `nbr u d` is NOT in `FlipSet(col)`. -/
def isAttachment {m K₀ : ℕ} (ext : Bool) (s : Box m → Bool) (ω : Fin K₀ → Box m → Bool)
    (K_T : ℕ) (col : Bool) (u : Box m) (d : Fin 4) : Prop :=
  inFlipSet ext s ω K_T col u ∧
  readNbr (boxGraph m) ext (boxTraj ext s ω K_T) u d = col ∧
  (∀ w : Box m, (boxGraph m).nbr u d = some w → ¬ inFlipSet ext s ω K_T col w)

/-- Two attachments in the same connected component of `FlipSet(col)` must be IDENTICAL! -/
lemma unique_attachment_in_flipComp {m K₀ : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K₀ → Box m → Bool) (hnc : NoCollision ω)
    {K_T : ℕ} (hKT : K_T ≤ K₀)
    (hallT : ∀ u : Box m, ∃ (t₀ : ℕ) (_ht₀ : t₀ < K_T), ω ⟨t₀, by omega⟩ u = true)
    {col : Bool}
    {u₁ u₂ : Box m} {d₁ d₂ : Fin 4}
    (ha1 : isAttachment ext s ω K_T col u₁ d₁)
    (ha2 : isAttachment ext s ω K_T col u₂ d₂)
    (hconn : ∃ (L : List (Box m)) (hne : L ≠ []),
      L.head hne = u₁ ∧ L.getLast hne = u₂ ∧
      (∀ w ∈ L, inFlipSet ext s ω K_T col w) ∧
      BoxPath L) :
    u₁ = u₂ ∧ d₁ = d₂ := by
  by_contra hne_att
  -- Take a shortest (hence Nodup!) path `P` in `FlipSet(col)` from `u₁` to `u₂`!
  have hex_len : ∃ len : ℕ, ∃ (P : List (Box m)) (hne : P ≠ []),
      P.length = len ∧ P.head hne = u₁ ∧ P.getLast hne = u₂ ∧
      (∀ w ∈ P, inFlipSet ext s ω K_T col w) ∧
      BoxPath P := by
    obtain ⟨L, hne, h1, h2, h3, h4⟩ := hconn
    exact ⟨L.length, L, hne, rfl, h1, h2, h3, h4⟩
  let minLen := Nat.find hex_len
  obtain ⟨P, hPne, hPlen, hPhead, hPlast, hPflip, hPchain⟩ := Nat.find_spec hex_len
  have hPnodup : P.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    by_contra hne_ij
    wlog hlt : i.val < j.val generalizing i j
    · exact this hij.symm (Ne.symm hne_ij) (by omega)
    -- Shortcut `P.take (i + 1) ++ P.drop (j + 1)` is strictly shorter!
    let Q := P.take (i.val + 1) ++ P.drop (j.val + 1)
    have hQne : Q ≠ [] := by
      intro h; have : (P.take (i.val + 1)).length = 0 := by
        have := congrArg List.length h; simp [Q] at this
      simp at this
    have hQlen : Q.length < minLen := by
      simp [Q]; omega
    have hQhead : Q.head hQne = u₁ := by
      have htne : P.take (i.val + 1) ≠ [] := by intro h; have := congrArg List.length h; simp at this
      rw [show Q.head hQne = (P.take (i.val + 1)).head htne from List.head_append_of_ne_nil htne]
      rw [List.head_eq_getElem_zero htne, List.getElem_take, ← List.head_eq_getElem_zero hPne, hPhead]
    have hQlast : Q.getLast hQne = u₂ := by
      by_cases hdrop : P.drop (j.val + 1) = []
      · have hjlast : j.val = P.length - 1 := by
          have := congrArg List.length hdrop; simp at this; omega
        simp only [Q, hdrop, List.append_nil]
        rw [List.getLast_eq_getElem]
        have heq : (P.take (i.val + 1))[(P.take (i.val + 1)).length - 1]'(by simp) = P[i.val]'i.isLt := by
          rw [List.getElem_take]; congr 1; simp
        dsimp only at hij
        rw [heq, hij, ← hPlast, List.getLast_eq_getElem hPne]; congr 1
      · rw [List.getLast_append_of_ne_nil _ hdrop, List.getLast_drop hdrop, hPlast]
    have hQflip : ∀ w ∈ Q, inFlipSet ext s ω K_T col w := by
      intro w hw
      rcases List.mem_append.mp hw with h1 | h2
      · exact hPflip w (List.mem_of_mem_take h1)
      · exact hPflip w (List.mem_of_mem_drop h2)
    have hQchain : BoxPath Q := by
      intro k hk
      by_cases hk1 : k + 1 < i.val + 1
      · have h1 : Q[k]'(by omega) = P[k]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        have h2 : Q[k + 1]'hk = P[k + 1]'(by omega) := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_take]
        rw [h1, h2]; exact hPchain k (by omega)
      · by_cases hk2 : k = i.val
        · have h1 : Q[k]'(by omega) = P[j.val]'j.isLt := by
            rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            simpa [hk2] using hij
          have h2 : Q[k + 1]'hk = P[j.val + 1]'(by simp [Q] at hk; omega) := by
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp [hk2]
          rw [h1, h2]; exact hPchain j.val (by simp [Q] at hk; omega)
        · have h1 : Q[k]'(by omega) = P[j.val + 1 + (k - (i.val + 1))]'(by simp [Q] at hk; omega) := by
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp
          have h2 : Q[k + 1]'hk = P[j.val + 1 + (k - (i.val + 1)) + 1]'(by simp [Q] at hk; omega) := by
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            congr 1; simp; omega
          rw [h1, h2]; exact hPchain (j.val + 1 + (k - (i.val + 1))) (by simp [Q] at hk; omega)
    exact Nat.find_min hex_len hQlen ⟨Q, hQne, rfl, hQhead, hQlast, hQflip, hQchain⟩
  -- Helper: any attachment `(u, d)` stays `col` for ALL `t ∈ [K_T, K₀]`!
  have hatt_stay : ∀ (u : Box m) (d : Fin 4), isAttachment ext s ω K_T col u d →
      ∀ t, K_T ≤ t → t ≤ K₀ → readNbr (boxGraph m) ext (boxTraj ext s ω t) u d = col := by
    intro u d ⟨_, hreadT, hnotF⟩ t ht1 ht2
    unfold readNbr at hreadT ⊢
    cases hnbr : (boxGraph m).nbr u d with
    | none => simpa [hnbr] using hreadT
    | some w =>
      simp only [hnbr] at hreadT ⊢
      exact stay_color_of_not_inFlipSet ext s ω hnc hKT hallT hreadT (hnotF w hnbr) t ht1 ht2
  -- Apply `no_protected_flipset_subset` to `S = P.toFinset`!
  apply no_protected_flipset_subset ext s ω hKT P.toFinset
    ⟨u₁, List.mem_toFinset.mpr (hPhead ▸ List.head_mem hPne)⟩
    (fun w hw => hPflip w (List.mem_toFinset.mp hw))
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
  have hlen_pos : 0 < P.length := List.length_pos_of_ne_nil hPne
  by_cases hsingle : P.length = 1
  · -- `u₁ = u₂ = P[0]` and `d₁ ≠ d₂`!
    have hk0 : k = 0 := by omega
    subst hk0
    have hu1 : P[0]'hk = u₁ := by rw [← List.head_eq_getElem_zero hPne, hPhead]
    have hu2 : P[0]'hk = u₂ := by
      rw [← hPlast, List.getLast_eq_getElem hPne]; congr 1; omega
    have hd_ne : d₁ ≠ d₂ := by
      intro heq; exact hne_att ⟨hu1.symm.trans hu2, heq⟩
    refine ⟨d₁, d₂, hd_ne, fun t ht1 ht2 _ => ⟨?_, ?_⟩⟩
    · rw [hu1]; exact hatt_stay u₁ d₁ ha1 t ht1 ht2
    · rw [hu2]; exact hatt_stay u₂ d₂ ha2 t ht1 ht2
  · -- `P.length ≥ 2`: endpoints have attachment + path step; interior vertices have 2 path steps!
    have hch := hPchain
    by_cases hk0 : k = 0
    · subst hk0
      have hu1 : P[0]'hk = u₁ := by rw [← List.head_eq_getElem_zero hPne, hPhead]
      obtain ⟨dn, hdn⟩ := hch 0 (by omega)
      have hne_d : d₁ ≠ dn := by
        intro heq; subst heq
        rw [hu1] at hdn
        exact ha1.2.2 (P[1]'(by omega)) hdn (hPflip _ (List.getElem_mem _))
      refine ⟨d₁, dn, hne_d, fun t ht1 ht2 hallS => ⟨?_, ?_⟩⟩
      · rw [hu1]; exact hatt_stay u₁ d₁ ha1 t ht1 ht2
      · unfold readNbr; rw [hdn]; exact hallS _ (List.mem_toFinset.mpr (List.getElem_mem _))
    · by_cases hklast : k = P.length - 1
      · have hu2 : P[k]'hk = u₂ := by
          rw [← hPlast, List.getLast_eq_getElem]; congr 1
        obtain ⟨dp, hdp⟩ := hch (k - 1) (by omega)
        have hdp' : (boxGraph m).nbr (P[k]'hk) (oppDir dp) = some (P[k - 1]'(by omega)) := by
          have := boxGraph_nbr_symm hdp
          convert this using 2; congr 1; omega
        have hne_d : d₂ ≠ oppDir dp := by
          intro heq; subst heq
          rw [hu2] at hdp'
          exact ha2.2.2 (P[k - 1]'(by omega)) hdp' (hPflip _ (List.getElem_mem _))
        refine ⟨d₂, oppDir dp, hne_d, fun t ht1 ht2 hallS => ⟨?_, ?_⟩⟩
        · rw [hu2]; exact hatt_stay u₂ d₂ ha2 t ht1 ht2
        · unfold readNbr; rw [hdp']; exact hallS _ (List.mem_toFinset.mpr (List.getElem_mem _))
      · -- Interior vertex `0 < k < P.length - 1`: two distinct neighbors `P[k-1] ≠ P[k+1]`!
        obtain ⟨dp, hdp⟩ := hch (k - 1) (by omega)
        have hdp' : (boxGraph m).nbr (P[k]'hk) (oppDir dp) = some (P[k - 1]'(by omega)) := by
          have := boxGraph_nbr_symm hdp
          convert this using 2; congr 1; omega
        obtain ⟨dn, hdn⟩ := hch k (by omega)
        have hne_d : oppDir dp ≠ dn := by
          intro heq
          rw [heq] at hdp'
          have hveq : P[k - 1]'(by omega) = P[k + 1]'(by omega) := Option.some.inj (hdp'.symm.trans hdn)
          have hinj := List.nodup_iff_injective_getElem.mp hPnodup
          have hfin : (⟨k - 1, by omega⟩ : Fin P.length) = ⟨k + 1, by omega⟩ := hinj hveq
          have : k - 1 = k + 1 := congrArg Fin.val hfin
          omega
        refine ⟨oppDir dp, dn, hne_d, fun t ht1 ht2 hallS => ⟨?_, ?_⟩⟩
        · unfold readNbr; rw [hdp']; exact hallS _ (List.mem_toFinset.mpr (List.getElem_mem _))
        · unfold readNbr; rw [hdn]; exact hallS _ (List.mem_toFinset.mpr (List.getElem_mem _))

/-! ## 4. Backward flip chain from a late flip at `t ≥ K_H` -/

/-- If a site flips at `t_flip ∈ [K_H, K₀)`, and every site rings in every `K_Δ` grid block
covering `[K_T, K_H]`, then there is a simple path in `FlipSet(col)` of length at least
`(K_H - K_T) / (2 * K_Δ) + 1`! -/
lemma late_flip_chain {m K₀ K_T K_H K_Δ : ℕ} (ext : Bool) (s : Box m → Bool)
    (ω : Fin K₀ → Box m → Bool) (hnc : NoCollision ω)
    (hT_le : K_T ≤ K_H) (hH_le : K_H ≤ K₀) (hΔ_pos : 0 < K_Δ)
    (hallT : ∀ u : Box m, ∃ (t₀ : ℕ) (_ht₀ : t₀ < K_T), ω ⟨t₀, by omega⟩ u = true)
    (hgrid : ∀ u : Box m, ∀ t1 t2 : ℕ, K_T ≤ t1 → t1 + 2 * K_Δ ≤ t2 → (ht2 : t2 ≤ K_H) →
      ∃ t : ℕ, t1 ≤ t ∧ ∃ ht : t < t2, ω ⟨t, by omega⟩ u = true)
    {v₀ : Box m} {t₀ : ℕ} (ht₀1 : K_H ≤ t₀) (ht₀2 : t₀ < K₀)
    (hflip₀ : boxTraj ext s ω (t₀ + 1) v₀ ≠ boxTraj ext s ω t₀ v₀) :
    let col := boxTraj ext s ω t₀ v₀
    ∃ (L : List (Box m)),
      L.Nodup ∧
      (∀ w ∈ L, inFlipSet ext s ω K_T col w) ∧
      BoxPath L ∧
      K_H - K_T < L.length * (2 * K_Δ) := by
  intro col
  have hbool_not : ∀ a b : Bool, a ≠ b → a = !b := by decide
  have hbool_ne_not : ∀ b : Bool, (!b) ≠ b := by decide
  -- Helper: any site `u` flipping `col → !col` at `t ∈ [K_T, K₀)` belongs to `FlipSet(col)`.
  have hmem_flip : ∀ (u : Box m) (t : ℕ), K_T ≤ t → t < K₀ →
      boxTraj ext s ω t u = col → boxTraj ext s ω (t + 1) u = !col →
      inFlipSet ext s ω K_T col u := by
    intro u t ht1 ht2 h1 h2
    obtain ⟨t_r, ht_r, hrt⟩ := hallT u
    have hfl : boxTraj ext s ω (t + 1) u ≠ boxTraj ext s ω t u := by
      rw [h1, h2]; exact hbool_ne_not col
    have hK0 : boxTraj ext s ω K₀ u = !col := by
      rw [flip_after_first_ring_permanent ext s ω hnc ht2 hfl ⟨t_r, by omega, hrt⟩ K₀ (by omega) le_rfl, h2]
    have hKT_eq : boxTraj ext s ω K_T u = col := by
      by_contra hne
      have hT_neg : boxTraj ext s ω K_T u = !col := hbool_not _ _ hne
      have hex_gen : ∀ t' : ℕ, K_T ≤ t' → boxTraj ext s ω t' u = col →
          ∃ s₁, K_T ≤ s₁ ∧ s₁ < t' ∧
            boxTraj ext s ω s₁ u = !col ∧ boxTraj ext s ω (s₁ + 1) u = col := by
        intro t'
        induction t' with
        | zero =>
          intro hkt' hcol'
          have hkt0 : K_T = 0 := by omega
          rw [hkt0] at hT_neg
          exact absurd (hT_neg.symm.trans hcol') (hbool_ne_not col)
        | succ t' ih =>
          intro hkt' hcol'
          by_cases hbase : K_T = t' + 1
          · rw [← hbase] at hcol'
            exact absurd (hT_neg.symm.trans hcol') (hbool_ne_not col)
          · by_cases hp : boxTraj ext s ω t' u = !col
            · exact ⟨t', by omega, Nat.lt_succ_self _, hp, hcol'⟩
            · have hp' : boxTraj ext s ω t' u = col := by
                have := hbool_not _ _ hp; simpa using this
              obtain ⟨s₁, a1, a2, a3, a4⟩ := ih (by omega) hp'
              exact ⟨s₁, a1, by omega, a3, a4⟩
      obtain ⟨s₁, hs1, hs2, hfl1, hfl2⟩ := hex_gen t ht1 h1
      have hfl' : boxTraj ext s ω (s₁ + 1) u ≠ boxTraj ext s ω s₁ u := by
        rw [hfl1, hfl2]; exact (hbool_ne_not col).symm
      have hperm := flip_after_first_ring_permanent ext s ω hnc (by omega : s₁ < K₀) hfl'
        ⟨t_r, by omega, hrt⟩ (t + 1) (by omega) (by omega)
      rw [h2, hfl2] at hperm
      exact hbool_ne_not col hperm
    exact ⟨hKT_eq, hK0⟩
  -- Strong induction on `t` to build a Nodup chain from `(u, t)` down to `K_T`!
  have hchain : ∀ (t : ℕ), K_T ≤ t → t < K₀ → ∀ (u : Box m),
      boxTraj ext s ω t u = col → boxTraj ext s ω (t + 1) u = !col →
      ∃ (L : List (Box m)) (hne : L ≠ []),
        L.Nodup ∧
        L.head hne = u ∧
        (∀ w ∈ L, inFlipSet ext s ω K_T col w) ∧
        (∀ w ∈ L, ∃ tw ≤ t, K_T ≤ tw ∧ tw < K₀ ∧
          boxTraj ext s ω tw w = col ∧ boxTraj ext s ω (tw + 1) w = !col) ∧
        BoxPath L ∧
        min t K_H - K_T < L.length * (2 * K_Δ) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht1 ht2 u hu1 hu2
      have hfl_u : boxTraj ext s ω (t + 1) u ≠ boxTraj ext s ω t u := by
        rw [hu1, hu2]; exact hbool_ne_not col
      have hinfo := flip_implies_ring ext s ω ht2 hfl_u
      have hvu : voteG (boxGraph m) ext (boxTraj ext s ω t) u = !col := by
        rw [hinfo.2.1, hu1]
      -- Find earliest `ts ∈ [K_T, t]` such that for all `s' ∈ [ts, t]`, `boxTraj s' u = col` and `voteG (boxTraj s') u = !col`
      have hex_ts : ∃ ts, K_T ≤ ts ∧ ts ≤ t ∧
          (∀ s', ts ≤ s' → s' ≤ t → boxTraj ext s ω s' u = col ∧ voteG (boxGraph m) ext (boxTraj ext s ω s') u = !col) :=
        ⟨t, ht1, le_rfl, fun s' h1 h2 => by
          have : s' = t := by omega
          subst this
          exact ⟨hu1, hvu⟩⟩
      let ts := Nat.find hex_ts
      obtain ⟨hts1, hts2, hts_prop⟩ := Nat.find_spec hex_ts
      -- `u` cannot ring at any `s' ∈ [ts, t)` (otherwise `u` would flip to `!col` at `s'+1 ≤ t`, contradicting `hts_prop`!)
      have hno_ring : ∀ s' : ℕ, ts ≤ s' → (hs2 : s' < t) → ω ⟨s', by omega⟩ u = false := by
        intro s' hs1 hs2
        by_contra hne
        have hrt : ω ⟨s', by omega⟩ u = true := Bool.eq_true_of_not_eq_false hne
        have hstep : boxTraj ext s ω (s' + 1) u = !col := by
          rw [boxTraj_succ ext s ω (by omega : s' < K₀)]
          unfold stepClocks
          simp only [hrt, ↓reduceIte]
          exact (hts_prop s' hs1 (by omega)).2
        have hcol := (hts_prop (s' + 1) (by omega) (by omega)).1
        rw [hstep] at hcol
        exact hbool_ne_not col hcol
      -- Hence `min t K_H - ts < 2 * K_Δ`!
      have hgap : min t K_H - ts < 2 * K_Δ := by
        by_contra hge
        push Not at hge
        have hm1 : min t K_H ≤ t := min_le_left t K_H
        have hm2 : min t K_H ≤ K_H := min_le_right t K_H
        by_cases htsH : ts ≤ min t K_H
        · obtain ⟨r_t, hr1, hr2, hrt⟩ := hgrid u ts (min t K_H) hts1 (by omega) hm2
          have hrf := hno_ring r_t hr1 (lt_of_lt_of_le hr2 hm1)
          rw [hrt] at hrf; cases hrf
        · omega
      by_cases hts_base : ts = K_T
      · -- Base case: unstable all the way back to `K_T`, so `[u]` suffices!
        refine ⟨[u], List.cons_ne_nil _ _, List.nodup_singleton u, rfl,
          fun w hw => by rw [List.mem_singleton.mp hw]; exact hmem_flip u t ht1 ht2 hu1 hu2,
          fun w hw => by rw [List.mem_singleton.mp hw]; exact ⟨t, le_rfl, ht1, ht2, hu1, hu2⟩,
          boxPath_singleton u, ?_⟩
        simp only [List.length_singleton, one_mul]; omega
      · -- Inductive step: `K_T < ts`, so at tick `ts - 1` `u` was NOT yet unstable (since `u` stayed `col`!)
        have hts_pos : K_T < ts := by omega
        have hu_prev : boxTraj ext s ω (ts - 1) u = col := by
          by_contra hne
          have hfl_p : boxTraj ext s ω ts u ≠ boxTraj ext s ω (ts - 1) u := by
            rw [(hts_prop ts le_rfl hts2).1]; exact Ne.symm hne
          obtain ⟨t_r, ht_r, hrt⟩ := hallT u
          have hperm := flip_after_first_ring_permanent ext s ω hnc (by omega : ts - 1 < K₀)
            (by simpa [show ts - 1 + 1 = ts by omega] using hfl_p) ⟨t_r, by omega, hrt⟩
            (t + 1) (by omega) (by omega)
          rw [show ts - 1 + 1 = ts by omega, (hts_prop ts le_rfl hts2).1, hu2] at hperm
          exact hbool_ne_not col hperm
        have hvote_prev : voteG (boxGraph m) ext (boxTraj ext s ω (ts - 1)) u = col := by
          by_contra hne
          have hvp : voteG (boxGraph m) ext (boxTraj ext s ω (ts - 1)) u = !col := hbool_not _ _ hne
          have hmin := Nat.find_min hex_ts (show ts - 1 < ts by omega)
          apply hmin
          refine ⟨by omega, by omega, fun s' h1 h2 => ?_⟩
          by_cases heq : s' = ts - 1
          · subst heq; exact ⟨hu_prev, hvp⟩
          · exact hts_prop s' (by omega) h2
        -- Since `voteG` changed from `col` at `ts - 1` to `!col` at `ts`, some axial neighbor `w`
        -- of `u` MUST have changed from `col` to `!col` at tick `ts - 1`!
        have hex_nbr : ∃ d : Fin 4, ∃ w : Box m,
            (boxGraph m).nbr u d = some w ∧
            boxTraj ext s ω (ts - 1) w = col ∧ boxTraj ext s ω ts w = !col := by
          by_contra hall
          push Not at hall
          have hvote_ts := (hts_prop ts le_rfl hts2).2
          have hdir : ∀ d : Fin 4,
              readNbr (boxGraph m) ext (boxTraj ext s ω (ts - 1)) u d = col →
              readNbr (boxGraph m) ext (boxTraj ext s ω ts) u d = col := by
            intro d hd
            unfold readNbr at hd ⊢
            cases hnb : (boxGraph m).nbr u d with
            | none => simpa [hnb] using hd
            | some w =>
              simp only [hnb] at hd ⊢
              have hne := hall d w hnb hd
              have := hbool_not _ _ hne
              simpa using this
          unfold voteG at hvote_prev hvote_ts
          rw [hu_prev] at hvote_prev
          rw [(hts_prop ts le_rfl hts2).1] at hvote_ts
          have hmono := maj5_mono_col col _ _ _ _ _ _ _ _ (hdir 0) (hdir 1) (hdir 2) (hdir 3) hvote_prev
          rw [hvote_ts] at hmono
          exact hbool_ne_not col hmono
        obtain ⟨d, w, hnb, hw1, hw2⟩ := hex_nbr
        obtain ⟨rest, hrest_ne, hrest_nodup, hrest_hd, hrest_fl, hrest_tw, hrest_ch, hrest_len⟩ :=
          ih (ts - 1) (by omega) (by omega) (by omega) w hw1 (by simpa [show ts - 1 + 1 = ts by omega] using hw2)
        have hu_not_rest : u ∉ rest := by
          intro hmem
          obtain ⟨tw, htw_le, htw1, htw2, htw_c1, htw_c2⟩ := hrest_tw u hmem
          obtain ⟨t_r, ht_r, hrt⟩ := hallT u
          have hfl' : boxTraj ext s ω (tw + 1) u ≠ boxTraj ext s ω tw u := by
            rw [htw_c1, htw_c2]; exact hbool_ne_not col
          have hperm := flip_after_first_ring_permanent ext s ω hnc htw2 hfl'
            ⟨t_r, by omega, hrt⟩ t (by omega) (by omega)
          rw [hu1, htw_c2] at hperm
          exact hbool_ne_not col hperm.symm
        refine ⟨u :: rest, List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu_not_rest, hrest_nodup⟩, rfl, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hmem_flip x t ht1 ht2 hu1 hu2
          · exact hrest_fl x hx'
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨t, le_rfl, ht1, ht2, hu1, hu2⟩
          · obtain ⟨tw, htw1, htw2, htw3, htw4, htw5⟩ := hrest_tw x hx'
            exact ⟨tw, by omega, htw2, htw3, htw4, htw5⟩
        · cases rest with
          | nil => contradiction
          | cons r rs =>
            simp only [List.head_cons] at hrest_hd
            subst hrest_hd
            exact boxPath_cons hnb hrest_ch
        · rw [List.length_cons, Nat.succ_mul]
          -- `min t K_H - K_T ≤ (min t K_H - ts) + (min (ts - 1) K_H - K_T) + 1`
          have hsplit : min t K_H - K_T ≤ (min t K_H - ts) + (min (ts - 1) K_H - K_T) + 1 := by omega
          omega
  -- Apply `hchain` at `(v₀, t₀)`!
  have hu2 : boxTraj ext s ω (t₀ + 1) v₀ = !col := hbool_not _ _ hflip₀
  obtain ⟨L, hLne, hLnodup, _, hLfl, _, hLch, hLlen⟩ := hchain t₀ (by omega) ht₀2 v₀ rfl hu2
  rw [Nat.min_eq_right ht₀1] at hLlen
  exact ⟨L, hLnodup, hLfl, hLch, hLlen⟩

/-- **Main Theorem of `LateFlips.lean`**:
If some site flips at `t₀ ∈ [K_H, K₀)` and `(2*L + 1)^2 < (K_H - K_T) / (2 * K_Δ)`,
then there exist a root `x : Box (2*r)` and color `col : Bool` such that inside `U(x, L)`,
the `col`-component of `x` at tick `K_T` reaches distance `L` from `x` and contains no
initial `2×2` `col`-anchor! -/
theorem late_flip_forces_unanchored_path {r K₀ K_T K_H K_Δ L : ℕ}
    (ext : Bool) (s : Box (2 * r) → Bool) (ω : Fin K₀ → Box (2 * r) → Bool)
    (hnc : NoCollision ω) (hT_le : K_T ≤ K_H) (hH_le : K_H ≤ K₀) (hΔ_pos : 0 < K_Δ)
    (hL_pos : 0 < L)
    (hbig : (2 * L + 1) ^ 2 * (2 * K_Δ) ≤ K_H - K_T)
    (hallT : ∀ u : Box (2 * r), ∃ (t₀ : ℕ) (_ht₀ : t₀ < K_T), ω ⟨t₀, by omega⟩ u = true)
    (hgrid : ∀ u : Box (2 * r), ∀ t1 t2 : ℕ, K_T ≤ t1 → t1 + 2 * K_Δ ≤ t2 → (ht2 : t2 ≤ K_H) →
      ∃ t : ℕ, t1 ≤ t ∧ ∃ ht : t < t2, ω ⟨t, by omega⟩ u = true)
    {v₀ : Box (2 * r)} {t₀ : ℕ} (ht₀1 : K_H ≤ t₀) (ht₀2 : t₀ < K₀)
    (hflip₀ : boxTraj ext s ω (t₀ + 1) v₀ ≠ boxTraj ext s ω t₀ v₀) :
    ∃ (x : Box (2 * r)) (col : Bool),
      -- (1) There is a `col`-path at `K_T` inside `U(x, L)` from `x` to distance `L`
      (∃ (P : List (Box (2 * r))) (hne : P ≠ []),
        P.head hne = x ∧ boxDist (P.getLast hne) x = L ∧
        (∀ w ∈ P, boxDist w x ≤ L ∧ boxTraj ext s ω K_T w = col) ∧
        BoxPath P) ∧
      -- (2) Every `col`-path at `K_T` inside `U(x, L)` starting at `x` avoids all initial `2×2` `col`-anchors
      (∀ (P : List (Box (2 * r))) (hne : P ≠ []),
        P.head hne = x →
        (∀ w ∈ P, boxDist w x ≤ L ∧ boxTraj ext s ω K_T w = col) →
        BoxPath P →
        ∀ w ∈ P, ¬ isAnchor s col w) := by
  let col := boxTraj ext s ω t₀ v₀
  obtain ⟨chain, hnodup, hflip, hch, hlen⟩ :=
    late_flip_chain ext s ω hnc hT_le hH_le hΔ_pos hallT hgrid ht₀1 ht₀2 hflip₀
  have hchain_big : (2 * L + 1) ^ 2 < chain.length := by nlinarith
  -- Find a vertex `x ∈ chain` outside `U(u_att, L)` for any attachment `u_att` of `chain`'s FlipSet component!
  have hex_x : ∃ x ∈ chain, ∀ (u : Box (2 * r)) (d : Fin 4),
      isAttachment ext s ω K_T col u d →
      (∃ (Q : List (Box (2 * r))) (hne : Q ≠ []),
        Q.head hne = x ∧ Q.getLast hne = u ∧
        (∀ w ∈ Q, inFlipSet ext s ω K_T col w) ∧
        BoxPath Q) →
      L < boxDist u x := by
    by_cases hatt : ∃ (u : Box (2 * r)) (d : Fin 4) (y : Box (2 * r)),
        y ∈ chain ∧ isAttachment ext s ω K_T col u d ∧
        (∃ (Q : List (Box (2 * r))) (hne : Q ≠ []),
          Q.head hne = y ∧ Q.getLast hne = u ∧
          (∀ w ∈ Q, inFlipSet ext s ω K_T col w) ∧
          BoxPath Q)
    · obtain ⟨u0, d0, y0, hy0, ha0, hconn0⟩ := hatt
      -- Since `chain.toFinset.card = chain.length > (2*L + 1)^2 ≥ |U(u0, L)|`, pick `x ∈ chain \ U(u0, L)`!
      have hcard_chain : (Finset.univ.filter (fun w : Box (2 * r) => boxDist w u0 ≤ L)).card <
          chain.toFinset.card := by
        rw [List.toFinset_card_of_nodup hnodup]
        exact lt_of_le_of_lt (card_ball_le u0 L) hchain_big
      have hex_not : ∃ x ∈ chain.toFinset, x ∉ Finset.univ.filter (fun w => boxDist w u0 ≤ L) := by
        by_contra hall
        push Not at hall
        exact not_le_of_gt hcard_chain (Finset.card_le_card hall)
      obtain ⟨x, hx_fin, hx_out⟩ := hex_not
      have hx : x ∈ chain := List.mem_toFinset.mp hx_fin
      have hdist_x : L < boxDist u0 x := by
        rw [boxDist_symm]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx_out; exact hx_out
      refine ⟨x, hx, fun u d ha hconn_xu => ?_⟩
      -- Helper: path concatenation on `FlipSet` chains
      have hcat : ∀ {A B : List (Box (2 * r))} (hA : A ≠ []) (hB : B ≠ []),
          A.getLast hA = B.head hB →
          BoxPath A → BoxPath B →
          (∀ w ∈ A, inFlipSet ext s ω K_T col w) →
          (∀ w ∈ B, inFlipSet ext s ω K_T col w) →
          ∃ (C : List (Box (2 * r))) (hC : C ≠ []),
            C.head hC = A.head hA ∧ C.getLast hC = B.getLast hB ∧
            (∀ w ∈ C, inFlipSet ext s ω K_T col w) ∧
            BoxPath C := by
        intro A B hA hB hjoin hcA hcB hfA hfB
        cases B with
        | nil => contradiction
        | cons b bs =>
          simp only [List.head_cons] at hjoin
          cases bs with
          | nil =>
            refine ⟨A, hA, rfl, by simpa using hjoin, hfA, hcA⟩
          | cons b2 bs2 =>
            refine ⟨A ++ (b2 :: bs2), List.append_ne_nil_of_left_ne_nil hA _,
              List.head_append_of_ne_nil hA, by simp, ?_, ?_⟩
            · intro w hw
              rcases List.mem_append.mp hw with h1 | h2
              · exact hfA w h1
              · exact hfB w (List.mem_cons_of_mem b h2)
            · intro i hi
              have hi_lt : i + 1 < A.length + (b2 :: bs2).length := by simpa using hi
              by_cases hi1 : i + 1 < A.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
                exact hcA i hi1
              · by_cases hi2 : i + 1 = A.length
                · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
                  have h1 : A[i]'(by omega) = b := by
                    rw [show A[i]'(by omega) = A.getLast hA by rw [List.getLast_eq_getElem hA]; congr 1; omega]
                    exact hjoin
                  have h2 : (b2 :: bs2)[i + 1 - A.length]'(by omega) = b2 := by
                    simp [show i + 1 - A.length = 0 by omega]
                  rw [h1, h2]
                  exact hcB 0 (by simp)
                · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                  have hige : A.length ≤ i := by omega
                  have hlen_b : (b2 :: bs2).length = bs2.length + 1 := rfl
                  have hi_lt' : i + 1 < A.length + (bs2.length + 1) := by omega
                  have hst := hcB (i - A.length + 1) (by simp only [List.length_cons]; omega)
                  have heq1 : (b2 :: bs2)[i - A.length]'(by omega) =
                      (b :: b2 :: bs2)[i - A.length + 1]'(by simp only [List.length_cons]; omega) := rfl
                  have heq2 : (b2 :: bs2)[i + 1 - A.length]'(by omega) =
                      (b :: b2 :: bs2)[i - A.length + 1 + 1]'(by simp only [List.length_cons]; omega) := by
                    have : i + 1 - A.length = i - A.length + 1 := by omega
                    simp [this]
                  rw [heq1, heq2]; exact hst
      -- Connect `y0` to `x` along `chain` (forward or reversed subsegment)
      have hconn_y0x : ∃ (M : List (Box (2 * r))) (hM : M ≠ []),
          M.head hM = y0 ∧ M.getLast hM = x ∧
          (∀ w ∈ M, inFlipSet ext s ω K_T col w) ∧
          BoxPath M := by
        obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hy0
        obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx
        have hsub : ∀ i j : ℕ, (hi : i < chain.length) → (hj : j < chain.length) → i ≤ j →
            ∃ (M : List (Box (2 * r))) (hM : M ≠ []),
              M.head hM = chain[i]'hi ∧ M.getLast hM = chain[j]'hj ∧
              (∀ w ∈ M, inFlipSet ext s ω K_T col w) ∧
              BoxPath M := by
          intro i j hi hj hij
          let M := (chain.drop i).take (j - i + 1)
          have hMlen : M.length = j - i + 1 := by simp [M]; omega
          have hMne : M ≠ [] := by intro h; rw [h] at hMlen; simp at hMlen
          have hMel : ∀ k : ℕ, (hk : k < M.length) → M[k]'hk = chain[i + k]'(by omega) := by
            intro k hk; simp [M]
          refine ⟨M, hMne, ?_, ?_, ?_, ?_⟩
          · rw [List.head_eq_getElem_zero, hMel 0 (by omega)]; simp
          · rw [List.getLast_eq_getElem, hMel (M.length - 1) (by omega)]; congr 1; omega
          · intro w hw
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
            rw [hMel k hk]; exact hflip _ (List.getElem_mem _)
          · intro k hk
            rw [hMel k (by omega), hMel (k + 1) hk]
            simpa [Nat.add_assoc] using hch (i + k) (by omega)
        rcases le_total iy ix with hle | hle
        · exact hsub iy ix hiy hix hle
        · obtain ⟨M, hMne, hMhd, hMlast, hMfl, hMch⟩ := hsub ix iy hix hiy hle
          refine ⟨M.reverse, List.reverse_ne_nil_iff.mpr hMne,
            by rw [List.head_reverse, hMlast], by rw [List.getLast_reverse, hMhd],
            fun w hw => hMfl w (List.mem_reverse.mp hw), boxPath_reverse hMch⟩
      -- Chain `u0 <- y0 -> x -> u`
      obtain ⟨Q0, hQ0ne, hQ0hd, hQ0last, hQ0fl, hQ0ch⟩ := hconn0
      obtain ⟨M, hMne, hMhd, hMlast, hMfl, hMch⟩ := hconn_y0x
      obtain ⟨Q1, hQ1ne, hQ1hd, hQ1last, hQ1fl, hQ1ch⟩ := hconn_xu
      obtain ⟨C1, hC1ne, hC1hd, hC1last, hC1fl, hC1ch⟩ :=
        hcat (List.reverse_ne_nil_iff.mpr hQ0ne) hMne
          (by rw [List.getLast_reverse, hQ0hd, hMhd])
          (boxPath_reverse hQ0ch) hMch (fun w hw => hQ0fl w (List.mem_reverse.mp hw)) hMfl
      obtain ⟨C2, hC2ne, hC2hd, hC2last, hC2fl, hC2ch⟩ :=
        hcat hC1ne hQ1ne (by rw [hC1last, hMlast, hQ1hd]) hC1ch hQ1ch hC1fl hQ1fl
      have huniq := unique_attachment_in_flipComp ext s ω hnc (by omega : K_T ≤ K₀) hallT ha0 ha
        ⟨C2, hC2ne, by rw [hC2hd, hC1hd, List.head_reverse, hQ0last], by rw [hC2last, hQ1last], hC2fl, hC2ch⟩
      rw [← huniq.1]
      exact hdist_x
    · have hne : chain ≠ [] := by intro h; rw [h] at hchain_big; simp at hchain_big
      refine ⟨chain.head hne, List.head_mem hne, fun u d ha hconn => ?_⟩
      exact absurd ⟨u, d, chain.head hne, List.head_mem hne, ha, hconn⟩ hatt
  obtain ⟨x, hx_mem, hx_far⟩ := hex_x
  refine ⟨x, col, ?_, ?_⟩
  · -- (1) Since `chain` is Nodup with length > `(2*L + 1)^2 ≥ |U(x, L)|`, some vertex `z ∈ chain` has `boxDist z x > L`.
    -- Follow `chain` from `x` to `z` and stop at the first vertex reaching distance `L`!
    have hcard_x : (Finset.univ.filter (fun w : Box (2 * r) => boxDist w x ≤ L)).card <
        chain.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnodup]
      exact lt_of_le_of_lt (card_ball_le x L) hchain_big
    have hex_z : ∃ z ∈ chain.toFinset, z ∉ Finset.univ.filter (fun w => boxDist w x ≤ L) := by
      by_contra hall; push Not at hall
      exact not_le_of_gt hcard_x (Finset.card_le_card hall)
    obtain ⟨z, hz_fin, hz_out⟩ := hex_z
    have hz : z ∈ chain := List.mem_toFinset.mp hz_fin
    have hdist_z : L < boxDist z x := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz_out; exact hz_out
    -- Extract a path `M` along `chain` from `x` to `z`
    obtain ⟨ix, hix, rfl⟩ := List.getElem_of_mem hx_mem
    obtain ⟨iz, hiz, rfl⟩ := List.getElem_of_mem hz
    have hsubM : ∃ (M : List (Box (2 * r))) (hM : M ≠ []),
        M.head hM = chain[ix]'hix ∧ M.getLast hM = chain[iz]'hiz ∧
        (∀ w ∈ M, inFlipSet ext s ω K_T col w) ∧
        BoxPath M := by
      have hseg : ∀ i j : ℕ, (hi : i < chain.length) → (hj : j < chain.length) → i ≤ j →
          ∃ (M : List (Box (2 * r))) (hM : M ≠ []),
            M.head hM = chain[i]'hi ∧ M.getLast hM = chain[j]'hj ∧
            (∀ w ∈ M, inFlipSet ext s ω K_T col w) ∧
            BoxPath M := by
        intro i j hi hj hij
        let M := (chain.drop i).take (j - i + 1)
        have hMlen : M.length = j - i + 1 := by simp [M]; omega
        have hMne : M ≠ [] := by intro h; rw [h] at hMlen; simp at hMlen
        have hMel : ∀ k : ℕ, (hk : k < M.length) → M[k]'hk = chain[i + k]'(by omega) := by
          intro k hk; simp [M]
        refine ⟨M, hMne, ?_, ?_, ?_, ?_⟩
        · rw [List.head_eq_getElem_zero, hMel 0 (by omega)]; simp
        · rw [List.getLast_eq_getElem, hMel (M.length - 1) (by omega)]; congr 1; omega
        · intro w hw
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
          rw [hMel k hk]; exact hflip _ (List.getElem_mem _)
        · intro k hk
          rw [hMel k (by omega), hMel (k + 1) hk]
          simpa [Nat.add_assoc] using hch (i + k) (by omega)
      rcases le_total ix iz with hle | hle
      · exact hseg ix iz hix hiz hle
      · obtain ⟨M, hMne, hMhd, hMlast, hMfl, hMch⟩ := hseg iz ix hiz hix hle
        refine ⟨M.reverse, List.reverse_ne_nil_iff.mpr hMne,
          by rw [List.head_reverse, hMlast], by rw [List.getLast_reverse, hMhd],
          fun w hw => hMfl w (List.mem_reverse.mp hw), boxPath_reverse hMch⟩
    obtain ⟨M, hMne, hMhd, hMlast, hMfl, hMch⟩ := hsubM
    -- Take the FIRST index `k` in `M` with `boxDist (M[k]) x ≥ L`!
    have hex_k : ∃ k : ℕ, ∃ hk : k < M.length, L ≤ boxDist (M[k]'hk) (chain[ix]'hix) := by
      refine ⟨M.length - 1, by have := List.length_pos_of_ne_nil hMne; omega, ?_⟩
      rw [← List.getLast_eq_getElem hMne, hMlast]; omega
    let k0 := Nat.find hex_k
    obtain ⟨hk0_lt, hk0_ge⟩ := Nat.find_spec hex_k
    have hk0_lt' : k0 < M.length := hk0_lt
    have hk0_ge' : L ≤ boxDist (M[k0]'hk0_lt') (chain[ix]'hix) := hk0_ge
    have hk0_pos : 0 < k0 := by
      by_contra h0
      have hk0z : k0 = 0 := by omega
      have h0eq : M[k0]'hk0_lt' = chain[ix]'hix := by
        simp only [hk0z]; rw [← List.head_eq_getElem_zero hMne, hMhd]
      rw [h0eq, boxDist_self] at hk0_ge'; omega
    have hk0_eq : boxDist (M[k0]'hk0_lt') (chain[ix]'hix) = L := by
      have hprev_lt : boxDist (M[k0 - 1]'(by omega)) (chain[ix]'hix) < L := by
        by_contra hge; push Not at hge
        exact Nat.find_min hex_k (show k0 - 1 < k0 by omega) ⟨by omega, hge⟩
      obtain ⟨d, hd⟩ := hMch (k0 - 1) (by omega)
      have hstep1 : boxDist (M[k0]'hk0_lt') (M[k0 - 1]'(by omega)) = 1 := by
        rw [boxDist_symm]; convert boxDist_nbr hd using 2; congr 1; omega
      have htri := boxDist_triangle (M[k0]'hk0_lt') (M[k0 - 1]'(by omega)) (chain[ix]'hix)
      omega
    let P := M.take (k0 + 1)
    have hPlen : P.length = k0 + 1 := by simp [P]; omega
    have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen
    refine ⟨P, hPne, ?_, ?_, ?_, ?_⟩
    · rw [List.head_eq_getElem_zero hPne, List.getElem_take, ← List.head_eq_getElem_zero hMne, hMhd]
    · rw [List.getLast_eq_getElem hPne]
      have hel : P[P.length - 1]'(by omega) = M[k0]'hk0_lt' := by
        rw [List.getElem_take]; congr 1; omega
      rw [hel, hk0_eq]
    · intro w hw
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
      rw [List.getElem_take]
      refine ⟨?_, (hMfl _ (List.getElem_mem _)).1⟩
      by_cases hjeq : j = k0
      · subst hjeq; exact hk0_eq.le
      · by_contra hgt; push Not at hgt
        exact Nat.find_min hex_k (show j < k0 by omega) ⟨by omega, hgt.le⟩
    · intro j hj
      rw [List.getElem_take, List.getElem_take]
      exact hMch j (by omega)
  · -- (2) Any `col`-path `P` inside `U(x, L)` starting at `x` stays inside `FlipSet(col)`, hence avoids all anchors!
    intro P hPne hPhead hPball hPch w hw
    have hP_flip : ∀ i : ℕ, (hi : i < P.length) →
        inFlipSet ext s ω K_T col (P[i]'hi) ∧
        (∃ (Q : List (Box (2 * r))) (hne : Q ≠ []),
          Q.head hne = x ∧ Q.getLast hne = P[i]'hi ∧
          (∀ z ∈ Q, inFlipSet ext s ω K_T col z) ∧
          BoxPath Q) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h0 : P[0]'hi = x := by rw [← List.head_eq_getElem_zero hPne, hPhead]
        rw [h0]
        exact ⟨hflip x hx_mem, [x], List.cons_ne_nil _ _, rfl, rfl,
          fun z hz => by rw [List.mem_singleton.mp hz]; exact hflip x hx_mem, boxPath_singleton x⟩
      | succ i ih =>
        intro hi
        obtain ⟨hfl_i, Q, hQne, hQhd, hQlast, hQfl, hQch⟩ := ih (by omega)
        obtain ⟨d, hd⟩ := hPch i hi
        have hfl_next : inFlipSet ext s ω K_T col (P[i + 1]'hi) := by
          by_contra hnot
          have hatt : isAttachment ext s ω K_T col (P[i]'(by omega)) d := by
            refine ⟨hfl_i, ?_, ?_⟩
            · unfold readNbr; rw [hd]; exact (hPball _ (List.getElem_mem _)).2
            · intro z hz; rw [← Option.some.inj (hd.symm.trans hz)]; exact hnot
          have hfar := hx_far (P[i]'(by omega)) d hatt ⟨Q, hQne, hQhd, hQlast, hQfl, hQch⟩
          have hle := (hPball (P[i]'(by omega)) (List.getElem_mem (by omega))).1
          omega
        refine ⟨hfl_next, Q ++ [P[i + 1]'hi], by simp, ?_, by simp, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hQne, hQhd]
        · intro z hz
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact hQfl z hz1
          · rw [List.mem_singleton.mp hz2]; exact hfl_next
        · exact boxPath_append_singleton hQne hQch (by rwa [hQlast])
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hfl_w := (hP_flip i hi).1
    intro hanc
    have hperm := isAnchor_permanent ext s ω hanc K₀ le_rfl
    rw [hfl_w.2] at hperm
    cases col <;> simp at hperm

end MO270761


/-!
# Proof of Finite-Test Hypothesis (H) (`ProofH.lean`)

Formalizes Sections 3–5 of `@bug2k4`'s `Proof.md` using `BlockQueries.lean` (`BlockSearch.Search.stage_bound`),
`LateFlips.lean`, and `TilePercolation.lean`, proving `theorem exists_H : HypH`!
-/

namespace MO270761

/-! ## 1. Generic history-driven adaptive search builder (`mkSearch`) -/

section MkSearch

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- Run a deterministic history-driven selector `choose : List (ι × BlockSearch.Letter) → Option ι`
for `t` steps on input `x : BlockSearch.Input ι`, returning the history list of queried
`(address, letter)` pairs (without duplicates). -/
def runHist (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x : BlockSearch.Input ι) : ℕ → List (ι × BlockSearch.Letter)
  | 0 => []
  | t + 1 =>
    let h := runHist choose x t
    match choose h with
    | none => h
    | some i => if i ∈ h.map Prod.fst then h else h ++ [(i, x i)]

/-- Address queried at step `t` by `runHist`. -/
def runAsk (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x : BlockSearch.Input ι) (t : ℕ) : Option ι :=
  let h := runHist choose x t
  match choose h with
  | none => none
  | some i => if i ∈ h.map Prod.fst then none else some i

lemma mem_runHist_iff (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x : BlockSearch.Input ι) (i : ι) :
    ∀ t : ℕ, i ∈ (runHist choose x t).map Prod.fst ↔ ∃ s < t, runAsk choose x s = some i := by
  intro t
  induction t with
  | zero => simp [runHist]
  | succ t ih =>
    simp only [runHist]
    cases hc : choose (runHist choose x t) with
    | none =>
      rw [ih]
      constructor
      · rintro ⟨s, hs, h⟩; exact ⟨s, by omega, h⟩
      · rintro ⟨s, hs, h⟩
        by_cases hst : s < t
        · exact ⟨s, hst, h⟩
        · have : s = t := by omega
          subst this; simp [runAsk, hc] at h
    | some j =>
      by_cases hmem : j ∈ (runHist choose x t).map Prod.fst
      · simp only [hmem, ↓reduceIte]
        rw [ih]
        constructor
        · rintro ⟨s, hs, h⟩; exact ⟨s, by omega, h⟩
        · rintro ⟨s, hs, h⟩
          by_cases hst : s < t
          · exact ⟨s, hst, h⟩
          · have : s = t := by omega
            subst this; simp [runAsk, hc, hmem] at h
      · simp only [hmem, ↓reduceIte, List.map_append, List.map_singleton, List.mem_append,
          List.mem_singleton]
        rw [ih]
        constructor
        · rintro (⟨s, hs, h⟩ | rfl)
          · exact ⟨s, by omega, h⟩
          · exact ⟨t, Nat.lt_succ_self t, by simp [runAsk, hc, hmem]⟩
        · rintro ⟨s, hs, h⟩
          by_cases hst : s < t
          · exact Or.inl ⟨s, hst, h⟩
          · have : s = t := by omega
            subst this
            simp [runAsk, hc, hmem] at h
            exact Or.inr h.symm

lemma runHist_causal (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x y : BlockSearch.Input ι) :
    ∀ t : ℕ, (∀ s < t, ∀ i, runAsk choose x s = some i → y i = x i) →
      runHist choose y t = runHist choose x t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro hxy
    have hprev : runHist choose y t = runHist choose x t :=
      ih (fun s hs i hi => hxy s (by omega) i hi)
    simp only [runHist, hprev]
    cases hc : choose (runHist choose x t) with
    | none => rfl
    | some j =>
      by_cases hmem : j ∈ (runHist choose x t).map Prod.fst
      · simp [hmem]
      · simp only [hmem, ↓reduceIte]
        have hxj : y j = x j := hxy t (Nat.lt_succ_self t) j (by simp [runAsk, hc, hmem])
        rw [hxj]

lemma runHist_nodup (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x : BlockSearch.Input ι) :
    ∀ t : ℕ, ((runHist choose x t).map Prod.fst).Nodup := by
  intro t
  induction t with
  | zero => simp [runHist]
  | succ t ih =>
    simp only [runHist]
    cases hc : choose (runHist choose x t) with
    | none => exact ih
    | some j =>
      by_cases hmem : j ∈ (runHist choose x t).map Prod.fst
      · simp [hmem, ih]
      · simp only [hmem, ↓reduceIte, List.map_append, List.map_singleton]
        rw [List.nodup_append]
        refine ⟨ih, List.nodup_singleton j, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton.mp hb]
        intro heq; subst heq; exact hmem ha

lemma runHist_sound (choose : List (ι × BlockSearch.Letter) → Option ι)
    (x : BlockSearch.Input ι) :
    ∀ t : ℕ, ∀ p ∈ runHist choose x t, p.2 = x p.1 := by
  intro t
  induction t with
  | zero => simp [runHist]
  | succ t ih =>
    simp only [runHist]
    cases choose (runHist choose x t) with
    | none => exact ih
    | some j =>
      by_cases hmem : j ∈ (runHist choose x t).map Prod.fst
      · simp only [hmem, ↓reduceIte]; exact ih
      · simp only [hmem, ↓reduceIte, List.mem_append, List.mem_singleton]
        rintro p (hp | rfl)
        · exact ih p hp
        · rfl

/-- Build a verified `BlockSearch.Search ι M` from any deterministic selector `choose`. -/
def mkSearch (M : ℕ) (choose : List (ι × BlockSearch.Letter) → Option ι) :
    BlockSearch.Search ι M where
  ask t x := runAsk choose x t.val
  fresh {s t x i} hst hs ht := by
    have hmem : i ∈ (runHist choose x t.val).map Prod.fst :=
      (mem_runHist_iff choose x i t.val).mpr ⟨s.val, hst, hs⟩
    unfold runAsk at ht
    cases hc : choose (runHist choose x t.val) with
    | none => simp [hc] at ht
    | some j =>
      simp only [hc] at ht
      by_cases hj : j ∈ (runHist choose x t.val).map Prod.fst
      · simp [hj] at ht
      · simp only [hj, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        exact hj hmem
  causal t x y hxy := by
    have hhist : runHist choose y t.val = runHist choose x t.val :=
      runHist_causal choose x y t.val (fun s hs i hi => hxy ⟨s, by omega⟩ hs i hi)
    simp [runAsk, hhist]

end MkSearch

/-! ## 2. Bijection between `Box (2*r) → Bool` and `2×2`-block words `Fin r × Fin r → Fin 16` -/

abbrev BlockIdx (r : ℕ) := Fin r × Fin r

/-- Block containing site `u : Box (2*r)`. -/
def blockOf {r : ℕ} (u : Box (2 * r)) : BlockIdx r :=
  (⟨u.1.val / 2, by have := u.1.isLt; omega⟩, ⟨u.2.val / 2, by have := u.2.isLt; omega⟩)

/-- Corner offset `0..3` of site `u` inside its `2×2` block. -/
def cornerOf {r : ℕ} (u : Box (2 * r)) : Fin 4 :=
  ⟨2 * (u.1.val % 2) + (u.2.val % 2), by omega⟩

/-- Encode 4 bits of a `2×2` block (relative to favored color `col`) as a `Fin 16` letter,
where letter `0` means all 4 bits equal `col`! -/
def bitsToLetter (col : Bool) (b0 b1 b2 b3 : Bool) : BlockSearch.Letter :=
  let bit (b : Bool) : ℕ := if b = col then 0 else 1
  ⟨bit b0 + 2 * bit b1 + 4 * bit b2 + 8 * bit b3, by
    have : bit b0 ≤ 1 := by dsimp [bit]; split_ifs <;> omega
    have : bit b1 ≤ 1 := by dsimp [bit]; split_ifs <;> omega
    have : bit b2 ≤ 1 := by dsimp [bit]; split_ifs <;> omega
    have : bit b3 ≤ 1 := by dsimp [bit]; split_ifs <;> omega
    omega⟩

/-- Decode corner `c : Fin 4` of a `Fin 16` letter relative to favored color `col`. -/
def letterToBit (col : Bool) (a : BlockSearch.Letter) (c : Fin 4) : Bool :=
  if (a.val / (2 ^ c.val)) % 2 = 0 then col else !col

lemma letterToBit_zero (col : Bool) (c : Fin 4) : letterToBit col 0 c = col := by
  simp [letterToBit]

lemma letterToBit_bitsToLetter (col b0 b1 b2 b3 : Bool) :
    letterToBit col (bitsToLetter col b0 b1 b2 b3) 0 = b0 ∧
    letterToBit col (bitsToLetter col b0 b1 b2 b3) 1 = b1 ∧
    letterToBit col (bitsToLetter col b0 b1 b2 b3) 2 = b2 ∧
    letterToBit col (bitsToLetter col b0 b1 b2 b3) 3 = b3 := by
  revert col b0 b1 b2 b3; decide

/-- Bijection between `Box (2*r) → Bool` and `BlockSearch.Input (BlockIdx r)`,
sending all-`col` `2×2` blocks to letter `0`! -/
def stateToBlocks (r : ℕ) (col : Bool) : (Box (2 * r) → Bool) ≃ BlockSearch.Input (BlockIdx r) where
  toFun s b :=
    bitsToLetter col
      (s (⟨2 * b.1.val, by have := b.1.isLt; omega⟩, ⟨2 * b.2.val, by have := b.2.isLt; omega⟩))
      (s (⟨2 * b.1.val, by have := b.1.isLt; omega⟩, ⟨2 * b.2.val + 1, by have := b.2.isLt; omega⟩))
      (s (⟨2 * b.1.val + 1, by have := b.1.isLt; omega⟩, ⟨2 * b.2.val, by have := b.2.isLt; omega⟩))
      (s (⟨2 * b.1.val + 1, by have := b.1.isLt; omega⟩, ⟨2 * b.2.val + 1, by have := b.2.isLt; omega⟩))
  invFun x u := letterToBit col (x (blockOf u)) (cornerOf u)
  left_inv s := by
    funext u
    dsimp only [blockOf, cornerOf]
    have h0 : u.1.val % 2 = 0 ∨ u.1.val % 2 = 1 := by omega
    have h1 : u.2.val % 2 = 0 ∨ u.2.val % 2 = 1 := by omega
    rcases h0 with hx | hx <;> rcases h1 with hy | hy
    · have hc : (⟨2 * (u.1.val % 2) + u.2.val % 2, by omega⟩ : Fin 4) = 0 := by ext; simp [hx, hy]
      rw [hc, (letterToBit_bitsToLetter col _ _ _ _).1]
      congr 1; ext <;> dsimp only <;> omega
    · have hc : (⟨2 * (u.1.val % 2) + u.2.val % 2, by omega⟩ : Fin 4) = 1 := by ext; simp [hx, hy]
      rw [hc, (letterToBit_bitsToLetter col _ _ _ _).2.1]
      congr 1; ext <;> dsimp only <;> omega
    · have hc : (⟨2 * (u.1.val % 2) + u.2.val % 2, by omega⟩ : Fin 4) = 2 := by ext; simp [hx, hy]
      rw [hc, (letterToBit_bitsToLetter col _ _ _ _).2.2.1]
      congr 1; ext <;> dsimp only <;> omega
    · have hc : (⟨2 * (u.1.val % 2) + u.2.val % 2, by omega⟩ : Fin 4) = 3 := by ext; simp [hx, hy]
      rw [hc, (letterToBit_bitsToLetter col _ _ _ _).2.2.2]
      congr 1; ext <;> dsimp only <;> omega
  right_inv x := by
    funext b
    ext
    dsimp only [bitsToLetter, letterToBit, blockOf, cornerOf]
    have ha := (x b).isLt
    have h0 : 2 * b.1.val / 2 = b.1.val := by omega
    have h1 : (2 * b.1.val + 1) / 2 = b.1.val := by omega
    have h2 : 2 * b.2.val / 2 = b.2.val := by omega
    have h3 : (2 * b.2.val + 1) / 2 = b.2.val := by omega
    have m0 : 2 * b.1.val % 2 = 0 := by omega
    have m1 : (2 * b.1.val + 1) % 2 = 1 := by omega
    have m2 : 2 * b.2.val % 2 = 0 := by omega
    have m3 : (2 * b.2.val + 1) % 2 = 1 := by omega
    simp only [h0, h1, h2, h3, m0, m1, m2, m3]
    cases col <;> (generalize hv : (x b).val = n at ha ⊢; interval_cases n <;> decide)

lemma stateToBlocks_symm_apply (r : ℕ) (col : Bool) (x : BlockSearch.Input (BlockIdx r))
    (u : Box (2 * r)) :
    (stateToBlocks r col).symm x u = letterToBit col (x (blockOf u)) (cornerOf u) := rfl

lemma isAnchor_iff_block_zero {r : ℕ} (col : Bool) (x : BlockSearch.Input (BlockIdx r))
    (u : Box (2 * r)) :
    isAnchor ((stateToBlocks r col).symm x) col u ↔ x (blockOf u) = 0 := by
  constructor
  · intro ha
    have heq : (stateToBlocks r col) ((stateToBlocks r col).symm x) (blockOf u) = x (blockOf u) := by
      simp
    rw [← heq]
    have h00 := ha ⟨0, by omega⟩ ⟨0, by omega⟩
    have h01 := ha ⟨0, by omega⟩ ⟨1, by omega⟩
    have h10 := ha ⟨1, by omega⟩ ⟨0, by omega⟩
    have h11 := ha ⟨1, by omega⟩ ⟨1, by omega⟩
    simp only [Nat.add_zero] at h00 h01 h10
    change bitsToLetter col
      ((stateToBlocks r col).symm x (⟨2 * (u.1.val / 2), _⟩, ⟨2 * (u.2.val / 2), _⟩))
      ((stateToBlocks r col).symm x (⟨2 * (u.1.val / 2), _⟩, ⟨2 * (u.2.val / 2) + 1, _⟩))
      ((stateToBlocks r col).symm x (⟨2 * (u.1.val / 2) + 1, _⟩, ⟨2 * (u.2.val / 2), _⟩))
      ((stateToBlocks r col).symm x (⟨2 * (u.1.val / 2) + 1, _⟩, ⟨2 * (u.2.val / 2) + 1, _⟩)) = 0
    rw [h00, h01, h10, h11]
    ext; simp [bitsToLetter]
  · intro hz dx dy
    rw [stateToBlocks_symm_apply]
    have hbl : blockOf (⟨2 * (u.1.val / 2) + dx.val, by have := u.1.isLt; omega⟩,
                        ⟨2 * (u.2.val / 2) + dy.val, by have := u.2.isLt; omega⟩) = blockOf u := by
      unfold blockOf; ext <;> dsimp only <;> omega
    rw [hbl, hz, letterToBit_zero]

/-- Monotonicity of the `col`-indicator of `boxTraj` when updating any block to `0` (all-`col`)! -/
lemma boxTraj_col_mono {r K : ℕ} (ext : Bool) (col : Bool)
    (ω : Fin K → Box (2 * r) → Bool) (t : ℕ) (x : BlockSearch.Input (BlockIdx r))
    (b : BlockIdx r) (u : Box (2 * r))
    (h : boxTraj ext ((stateToBlocks r col).symm x) ω t u = col) :
    boxTraj ext ((stateToBlocks r col).symm (Function.update x b 0)) ω t u = col := by
  cases col
  · have hle : ∀ w, (stateToBlocks r false).symm (Function.update x b 0) w ≤
        (stateToBlocks r false).symm x w := by
      intro w
      rw [stateToBlocks_symm_apply, stateToBlocks_symm_apply]
      by_cases hb : blockOf w = b
      · rw [hb, Function.update_self, letterToBit_zero]; exact Bool.false_le _
      · rw [Function.update_of_ne hb]
    have hm := execList_mono (boxGraph (2 * r)) (e₁ := ext) (e₂ := ext) le_rfl hle ((List.ofFn ω).take t) u
    change boxTraj ext ((stateToBlocks r false).symm (Function.update x b 0)) ω t u ≤
      boxTraj ext ((stateToBlocks r false).symm x) ω t u at hm
    rw [h] at hm
    exact Bool.eq_false_of_le_false hm
  · have hle : ∀ w, (stateToBlocks r true).symm x w ≤
        (stateToBlocks r true).symm (Function.update x b 0) w := by
      intro w
      rw [stateToBlocks_symm_apply, stateToBlocks_symm_apply]
      by_cases hb : blockOf w = b
      · rw [hb, Function.update_self, letterToBit_zero]; exact Bool.le_true _
      · rw [Function.update_of_ne hb]
    have hm := execList_mono (boxGraph (2 * r)) (e₁ := ext) (e₂ := ext) le_rfl hle ((List.ofFn ω).take t) u
    change boxTraj ext ((stateToBlocks r true).symm x) ω t u ≤
      boxTraj ext ((stateToBlocks r true).symm (Function.update x b 0)) ω t u at hm
    rw [h] at hm
    exact Bool.eq_true_of_true_le hm

/-! ## 3. Forward-order chronological paths (works cleanly at boundary sites of `Box m`!) -/

/-- Follow directions `ds` in forward list order starting at `v₀` in `G`. -/
def walkFwd {V : Type} (G : GridGraph V) : V → List (Fin 4) → Option V
  | v₀, [] => some v₀
  | v₀, d :: ds => (G.nbr v₀ d).bind (fun u => walkFwd G u ds)

/-- Forward chronological path of length `D` starting at `v₀` in `K`-tick clocks `ω`. -/
def HasChronoFwd {V : Type} (G : GridGraph V) (K D : ℕ) (ω : Fin K → V → Bool) (v₀ : V) : Prop :=
  ∃ (S : Finset (Fin K)) (hS : S.card = D) (dirs : Fin D → Fin 4),
    ∀ i : Fin D, ∃ u : V,
      walkFwd G v₀ ((List.ofFn dirs).take i.val) = some u ∧
      ω (S.orderEmbOfFin hS i) u = true

open scoped Classical in
lemma prob_chrono_fwd_le {V : Type} [Fintype V] [DecidableEq V]
    (G : GridGraph V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (K D : ℕ) (v₀ : V) :
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => HasChronoFwd G K D ω v₀),
      clockWeight p K ω ≤ (4 * (K : ℝ) * p) ^ D / (Nat.factorial D : ℝ) := by
  let E := Finset.univ.filter (fun ω : Fin K → V → Bool => HasChronoFwd G K D ω v₀)
  let sets := (Finset.univ : Finset (Fin K)).powersetCard D
  let idx := sets ×ˢ (Finset.univ : Finset (Fin D → Fin 4))
  let cell (sd : Finset (Fin K) × (Fin D → Fin 4)) : Finset (Fin K → V → Bool) :=
    if hS : sd.1.card = D then
      Finset.univ.filter (fun ω =>
        ∀ i : Fin D, ∃ u : V,
          walkFwd G v₀ ((List.ofFn sd.2).take i.val) = some u ∧
          ω (sd.1.orderEmbOfFin hS i) u = true)
    else ∅
  have hsub : E ⊆ idx.biUnion cell := by
    intro ω hω
    obtain ⟨S, hS, dirs, h⟩ := (Finset.mem_filter.mp hω).2
    refine Finset.mem_biUnion.mpr ⟨(S, dirs), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, Finset.mem_univ _⟩
    · simp only [cell, hS, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact h
  have hcell_le : ∀ sd ∈ idx, ∑ ω ∈ cell sd, clockWeight p K ω ≤ p ^ D := by
    intro ⟨S, dirs⟩ hsd
    have hS : S.card = D := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hsd).1).2
    simp only [cell, hS, ↓reduceDIte]
    by_cases hall : ∀ i : Fin D, ∃ u : V, walkFwd G v₀ ((List.ofFn dirs).take i.val) = some u
    · choose uf huf using hall
      have hidx_of : ∀ t ∈ S, ∃ i : Fin D, S.orderEmbOfFin hS i = t := fun t ht => by
        have ht' : t ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact ht
        exact ht'
      let uMap : Fin K → V := fun t =>
        if ht : t ∈ S then uf (Classical.choose (hidx_of t ht)) else v₀
      have hsub_c : Finset.univ.filter (fun ω : Fin K → V → Bool =>
            ∀ i : Fin D, ∃ u : V, walkFwd G v₀ ((List.ofFn dirs).take i.val) = some u ∧
              ω (S.orderEmbOfFin hS i) u = true) ⊆
          Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (uMap t) = true) := by
        intro ω hω
        have h1 := (Finset.mem_filter.mp hω).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩
        simp only [uMap, ht, ↓reduceDIte]
        set i := Classical.choose (hidx_of t ht)
        have hi : S.orderEmbOfFin hS i = t := Classical.choose_spec (hidx_of t ht)
        obtain ⟨u, hu1, hu2⟩ := h1 i
        have hueq : uf i = u := Option.some.inj ((huf i).symm.trans hu1)
        rw [hueq, ← hi]; exact hu2
      calc
        _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → V → Bool => ∀ t ∈ S, ω t (uMap t) = true),
              clockWeight p K ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_c (fun _ _ _ => clockWeight_nonneg hp0 hp1 K _)
        _ = p ^ S.card := sum_clockWeight_distinct_ticks p K S uMap
        _ = p ^ D := by rw [hS]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hemp : Finset.univ.filter (fun ω : Fin K → V → Bool =>
            ∀ j : Fin D, ∃ u : V, walkFwd G v₀ ((List.ofFn dirs).take j.val) = some u ∧
              ω (S.orderEmbOfFin hS j) u = true) = ∅ := by
        ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; obtain ⟨u, hu, _⟩ := h i; exact hi u hu
      rw [hemp, Finset.sum_empty]; positivity
  have h1 : ∑ ω ∈ E, clockWeight p K ω ≤ (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D := by
    calc
      ∑ ω ∈ E, clockWeight p K ω
          ≤ ∑ ω ∈ idx.biUnion cell, clockWeight p K ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => clockWeight_nonneg hp0 hp1 K _)
      _ ≤ ∑ sd ∈ idx, ∑ ω ∈ cell sd, clockWeight p K ω :=
            sum_biUnion_le idx cell _ (clockWeight_nonneg hp0 hp1 K)
      _ ≤ ∑ _sd ∈ idx, p ^ D := Finset.sum_le_sum hcell_le
      _ = (idx.card : ℝ) * p ^ D := by simp
      _ = (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D := by
            have hcard : idx.card = Nat.choose K D * 4 ^ D := by
              simp [idx, sets, Finset.card_product, Finset.card_powersetCard, Fintype.card_fin]
            rw [hcard]; push_cast; ring
  refine h1.trans ?_
  have hch : (Nat.choose K D : ℝ) * (Nat.factorial D : ℝ) ≤ (K : ℝ) ^ D := by
    have hnat : Nat.choose K D * Nat.factorial D ≤ K ^ D := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow K D
    exact_mod_cast hnat
  have hfac : (0 : ℝ) < (Nat.factorial D : ℝ) := by exact_mod_cast Nat.factorial_pos D
  rw [le_div_iff₀ hfac]
  calc
    (4 : ℝ) ^ D * (Nat.choose K D : ℝ) * p ^ D * (Nat.factorial D : ℝ)
        = (4 : ℝ) ^ D * p ^ D * ((Nat.choose K D : ℝ) * (Nat.factorial D : ℝ)) := by ring
    _ ≤ (4 : ℝ) ^ D * p ^ D * (K : ℝ) ^ D := mul_le_mul_of_nonneg_left hch (by positivity)
    _ = (4 * (K : ℝ) * p) ^ D := by ring

/-- Shared helper: inserting a strictly smaller element `t₀ < S'` into a `d`-element `Finset (Fin K)`
produces a `(d + 1)`-element set whose `orderEmbOfFin` maps `0 ↦ t₀` and `i.succ ↦ S'.orderEmbOfFin i`. -/
lemma orderEmbOfFin_insert_lt {K d : ℕ} {S' : Finset (Fin K)} (hS' : S'.card = d)
    {t₀ : Fin K} (hlt : ∀ x ∈ S', t₀ < x) :
    ∃ (hS : (insert t₀ S').card = d + 1),
      (insert t₀ S').orderEmbOfFin hS 0 = t₀ ∧
      ∀ i : Fin d, (insert t₀ S').orderEmbOfFin hS i.succ = S'.orderEmbOfFin hS' i := by
  have ht_notmem : t₀ ∉ S' := fun h => lt_irrefl _ (hlt t₀ h)
  have hS : (insert t₀ S').card = d + 1 := by rw [Finset.card_insert_of_notMem ht_notmem, hS']
  let S := insert t₀ S'
  have hemb0 : S.orderEmbOfFin hS 0 = t₀ := by
    have hmem : S.orderEmbOfFin hS 0 ∈ S := Finset.orderEmbOfFin_mem S hS 0
    rcases Finset.mem_insert.mp hmem with h0 | h0
    · exact h0
    · exfalso
      have hlt0 := hlt _ h0
      have hle : S.orderEmbOfFin hS 0 ≤ t₀ := by
        have ht_in : t₀ ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self t₀ S'
        obtain ⟨j, hj⟩ := ht_in
        rw [← hj]
        exact (S.orderEmbOfFin hS).monotone (Fin.zero_le j)
      exact not_lt_of_ge hle hlt0
  have hemb_succ : ∀ i : Fin d, S.orderEmbOfFin hS i.succ = S'.orderEmbOfFin hS' i := by
    let f : Fin d → Fin K := fun i => S.orderEmbOfFin hS i.succ
    let g : Fin d → Fin K := fun i => S'.orderEmbOfFin hS' i
    have hf_mono : StrictMono f := fun a b hab =>
      (S.orderEmbOfFin hS).strictMono (Fin.succ_lt_succ_iff.mpr hab)
    have hg_mono : StrictMono g := (S'.orderEmbOfFin hS').strictMono
    have hrange : ∀ x, (∃ i, f i = x) ↔ (∃ i, g i = x) := by
      intro x
      constructor
      · rintro ⟨i, rfl⟩
        have hm : f i ∈ S := Finset.orderEmbOfFin_mem S hS i.succ
        have hm' : f i ∈ S' := by
          rcases Finset.mem_insert.mp hm with heq | hm'
          · exfalso
            have := (S.orderEmbOfFin hS).strictMono (Fin.succ_pos i)
            dsimp only [f] at heq
            rw [hemb0, heq] at this; exact lt_irrefl _ this
          · exact hm'
        have : f i ∈ Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hm'
        exact this
      · rintro ⟨i, rfl⟩
        have hm : g i ∈ S := Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem S' hS' i)
        have : g i ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hm
        obtain ⟨j, hj⟩ := this
        cases j using Fin.cases with
        | zero => rw [hemb0] at hj; exact absurd (hj ▸ Finset.orderEmbOfFin_mem S' hS' i) ht_notmem
        | succ k => exact ⟨k, hj⟩
    have hfg : ∀ n : ℕ, (hn : n < d) → f ⟨n, hn⟩ = g ⟨n, hn⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn
        rcases lt_trichotomy (f ⟨n, hn⟩) (g ⟨n, hn⟩) with hlt1 | heq | hgt
        · exfalso
          obtain ⟨j, hj⟩ := (hrange (f ⟨n, hn⟩)).mp ⟨⟨n, hn⟩, rfl⟩
          have hjlt : j.val < n := by
            by_contra hge
            have hle : (⟨n, hn⟩ : Fin d) ≤ j := Nat.le_of_not_lt hge
            have := hg_mono.monotone hle
            rw [hj] at this; exact not_lt_of_ge this hlt1
          have hprev := ih j.val hjlt j.isLt
          have hlt2 : f j < f ⟨n, hn⟩ := hf_mono hjlt
          rw [hprev, hj] at hlt2; exact lt_irrefl _ hlt2
        · exact heq
        · exfalso
          obtain ⟨j, hj⟩ := (hrange (g ⟨n, hn⟩)).mpr ⟨⟨n, hn⟩, rfl⟩
          have hjlt : j.val < n := by
            by_contra hge
            have hle : (⟨n, hn⟩ : Fin d) ≤ j := Nat.le_of_not_lt hge
            have := hf_mono.monotone hle
            rw [hj] at this; exact not_lt_of_ge this hgt
          have hprev := ih j.val hjlt j.isLt
          have hlt2 : g j < g ⟨n, hn⟩ := hg_mono hjlt
          rw [← hprev, hj] at hlt2; exact lt_irrefl _ hlt2
    intro i; exact hfg i.val i.isLt
  exact ⟨hS, hemb0, hemb_succ⟩

/-- Disagreement between two initial states `s₁, s₂` agreeing on `U(u, d)` at tick `t ≤ K_T`
forces a forward chronological path of length `d` from `u` in time-reversed clocks `ω|_{0..K_T}`! -/
lemma disagree_init_implies_chrono_fwd {m K₀ K_T : ℕ} (ext : Bool) (hKT : K_T ≤ K₀)
    (ω : Fin K₀ → Box m → Bool) :
    ∀ (d : ℕ) (t : ℕ), t ≤ K_T → ∀ (s₁ s₂ : Box m → Bool) (u : Box m),
      (∀ w : Box m, boxDist w u ≤ d → s₁ w = s₂ w) →
      boxTraj ext s₁ ω t u ≠ boxTraj ext s₂ ω t u →
      ∃ (S : Finset (Fin K_T)) (hS : S.card = d) (dirs : Fin d → Fin 4),
        (∀ i : Fin d, (S.orderEmbOfFin hS i).val ≥ K_T - t) ∧
        ∀ i : Fin d, ∃ w : Box m,
          walkFwd (boxGraph m) u ((List.ofFn dirs).take i.val) = some w ∧
          ω ⟨(S.orderEmbOfFin hS i).rev.val, by omega⟩ w = true := by
  intro d
  induction d with
  | zero =>
    intro t _ s₁ s₂ u _ _
    exact ⟨∅, rfl, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro t htK s₁ s₂ u hag hneq
    have hex_first : ∃ t₁ < t,
        boxTraj ext s₁ ω t₁ u = boxTraj ext s₂ ω t₁ u ∧
        boxTraj ext s₁ ω (t₁ + 1) u ≠ boxTraj ext s₂ ω (t₁ + 1) u := by
      have h0 : boxTraj ext s₁ ω 0 u = boxTraj ext s₂ ω 0 u := hag u (by simp [boxDist_self])
      induction t with
      | zero => exact absurd h0 hneq
      | succ t' iht =>
        by_cases heq : boxTraj ext s₁ ω t' u = boxTraj ext s₂ ω t' u
        · exact ⟨t', Nat.lt_succ_self _, heq, hneq⟩
        · obtain ⟨t₁, ht₁, h1, h2⟩ := iht (by omega) heq
          exact ⟨t₁, by omega, h1, h2⟩
    obtain ⟨t₁, ht₁_lt, hagree_t₁, hdis_t₁⟩ := hex_first
    have ht₁K : t₁ < K_T := by omega
    have hring : ω ⟨t₁, by omega⟩ u = true := by
      rw [boxTraj_succ ext s₁ ω (by omega), boxTraj_succ ext s₂ ω (by omega)] at hdis_t₁
      unfold stepClocks at hdis_t₁
      by_contra hno
      have hf : ω ⟨t₁, by omega⟩ u = false := Bool.eq_false_iff.mpr hno
      simp [hf, hagree_t₁] at hdis_t₁
    have hex_nbr : ∃ d₀ : Fin 4, ∃ u' : Box m,
        (boxGraph m).nbr u d₀ = some u' ∧
        boxTraj ext s₁ ω t₁ u' ≠ boxTraj ext s₂ ω t₁ u' := by
      by_contra hall
      push Not at hall
      rw [boxTraj_succ ext s₁ ω (by omega), boxTraj_succ ext s₂ ω (by omega)] at hdis_t₁
      unfold stepClocks at hdis_t₁
      simp only [hring, ↓reduceIte] at hdis_t₁
      apply hdis_t₁
      unfold voteG
      rw [hagree_t₁]
      have hr : ∀ d : Fin 4,
          readNbr (boxGraph m) ext (boxTraj ext s₁ ω t₁) u d =
          readNbr (boxGraph m) ext (boxTraj ext s₂ ω t₁) u d := by
        intro d
        unfold readNbr
        cases hnb : (boxGraph m).nbr u d with
        | none => rfl
        | some u' => exact hall d u' hnb
      rw [hr 0, hr 1, hr 2, hr 3]
    obtain ⟨d₀, u', hu', hdis_u'⟩ := hex_nbr
    have hag' : ∀ w : Box m, boxDist w u' ≤ d → s₁ w = s₂ w := by
      intro w hw
      have hstep : boxDist u' u = 1 := by rw [boxDist_symm]; exact boxDist_nbr hu'
      have htri := boxDist_triangle w u' u
      exact hag w (by omega)
    obtain ⟨S', hS', dirs', hS'_ge, hwalk'⟩ := ih t₁ (by omega) s₁ s₂ u' hag' hdis_u'
    let t_rev : Fin K_T := (⟨t₁, ht₁K⟩ : Fin K_T).rev
    have ht_lt_S' : ∀ x ∈ S', t_rev < x := by
      intro x hx
      have hx' : x ∈ Set.range (S'.orderEmbOfFin hS') := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hx'
      have hge := hS'_ge j
      show t_rev.val < (S'.orderEmbOfFin hS' j).val
      simp only [t_rev, Fin.val_rev]; omega
    obtain ⟨hS, hemb0, hemb_succ⟩ := orderEmbOfFin_insert_lt hS' ht_lt_S'
    let dirs : Fin (d + 1) → Fin 4 := Fin.cons d₀ dirs'
    refine ⟨insert t_rev S', hS, dirs, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [hemb0]; simp only [t_rev, Fin.val_rev]; omega
      | succ i => rw [hemb_succ i]; have := hS'_ge i; omega
    · intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨u, rfl, ?_⟩
        have hidx : (⟨((insert t_rev S').orderEmbOfFin hS 0).rev.val, by omega⟩ : Fin K₀) =
            ⟨t₁, by omega⟩ := by
          ext; dsimp only; rw [hemb0]; simp [t_rev, Fin.rev_rev]
        rw [hidx]; exact hring
      | succ i =>
        obtain ⟨w', hw'_walk, hw'_ring⟩ := hwalk' i
        have hidx : (⟨((insert t_rev S').orderEmbOfFin hS i.succ).rev.val, by omega⟩ : Fin K₀) =
            ⟨(S'.orderEmbOfFin hS' i).rev.val, by omega⟩ := by
          ext; dsimp only; rw [hemb_succ i]
        have htake : (List.ofFn dirs).take (i.val + 1) = d₀ :: (List.ofFn dirs').take i.val := by
          simp [dirs, List.ofFn_succ]
        rw [Fin.val_succ, htake, walkFwd, hu', Option.bind_some, hidx]
        exact ⟨w', hw'_walk, hw'_ring⟩

/-- Boundary-disagreement specialization: if `boxTraj false s ω K_H u ≠ boxTraj true s ω K_H u`
for a central site `u` (`inCenter r u`), then there is a forward chronological path of length `r / 2`
from `u` in time-reversed clocks `ω|_{0..K_H}`! -/
lemma center_ext_disagree_implies_chrono_fwd {r K₀ K_H : ℕ} (hKH : K_H ≤ K₀)
    (s : Box (2 * r) → Bool) (ω : Fin K₀ → Box (2 * r) → Bool) :
    ∀ (d : ℕ) (t : ℕ), t ≤ K_H → ∀ (u : Box (2 * r)),
      d ≤ u.1.val → u.1.val + d < 2 * r → d ≤ u.2.val → u.2.val + d < 2 * r →
      boxTraj false s ω t u ≠ boxTraj true s ω t u →
      ∃ (S : Finset (Fin K_H)) (hS : S.card = d) (dirs : Fin d → Fin 4),
        (∀ i : Fin d, (S.orderEmbOfFin hS i).val ≥ K_H - t) ∧
        ∀ i : Fin d, ∃ w : Box (2 * r),
          walkFwd (boxGraph (2 * r)) u ((List.ofFn dirs).take i.val) = some w ∧
          ω ⟨(S.orderEmbOfFin hS i).rev.val, by omega⟩ w = true := by
  intro d
  induction d with
  | zero =>
    intro t _ u _ _ _ _ _
    exact ⟨∅, rfl, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    intro t htK u hx1 hx2 hy1 hy2 hneq
    have hex_first : ∃ t₁ < t,
        boxTraj false s ω t₁ u = boxTraj true s ω t₁ u ∧
        boxTraj false s ω (t₁ + 1) u ≠ boxTraj true s ω (t₁ + 1) u := by
      have h0 : boxTraj false s ω 0 u = boxTraj true s ω 0 u := rfl
      induction t with
      | zero => exact absurd h0 hneq
      | succ t' iht =>
        by_cases heq : boxTraj false s ω t' u = boxTraj true s ω t' u
        · exact ⟨t', Nat.lt_succ_self _, heq, hneq⟩
        · obtain ⟨t₁, ht₁, h1, h2⟩ := iht (by omega) heq
          exact ⟨t₁, by omega, h1, h2⟩
    obtain ⟨t₁, ht₁_lt, hagree_t₁, hdis_t₁⟩ := hex_first
    have ht₁K : t₁ < K_H := by omega
    have hring : ω ⟨t₁, by omega⟩ u = true := by
      rw [boxTraj_succ false s ω (by omega), boxTraj_succ true s ω (by omega)] at hdis_t₁
      unfold stepClocks at hdis_t₁
      by_contra hno
      have hf : ω ⟨t₁, by omega⟩ u = false := Bool.eq_false_iff.mpr hno
      simp [hf, hagree_t₁] at hdis_t₁
    have hex_nbr : ∃ d₀ : Fin 4, ∃ u' : Box (2 * r),
        (boxGraph (2 * r)).nbr u d₀ = some u' ∧
        boxTraj false s ω t₁ u' ≠ boxTraj true s ω t₁ u' := by
      by_contra hall
      push Not at hall
      rw [boxTraj_succ false s ω (by omega), boxTraj_succ true s ω (by omega)] at hdis_t₁
      unfold stepClocks at hdis_t₁
      simp only [hring, ↓reduceIte] at hdis_t₁
      apply hdis_t₁
      unfold voteG
      rw [hagree_t₁]
      have hr : ∀ d' : Fin 4,
          readNbr (boxGraph (2 * r)) false (boxTraj false s ω t₁) u d' =
          readNbr (boxGraph (2 * r)) true (boxTraj true s ω t₁) u d' := by
        intro d'
        have hnb_some : ∃ u', (boxGraph (2 * r)).nbr u d' = some u' := by
          fin_cases d' <;> unfold boxGraph <;> dsimp only <;> rw [dif_pos (by omega)] <;> exact ⟨_, rfl⟩
        obtain ⟨u', hu'⟩ := hnb_some
        unfold readNbr; rw [hu']; exact hall d' u' hu'
      rw [hr 0, hr 1, hr 2, hr 3]
    obtain ⟨d₀, u', hu', hdis_u'⟩ := hex_nbr
    have hstep1 : boxDist u u' = 1 := boxDist_nbr hu'
    have hu'x1 : d ≤ u'.1.val := by unfold boxDist at hstep1; omega
    have hu'x2 : u'.1.val + d < 2 * r := by unfold boxDist at hstep1; omega
    have hu'y1 : d ≤ u'.2.val := by unfold boxDist at hstep1; omega
    have hu'y2 : u'.2.val + d < 2 * r := by unfold boxDist at hstep1; omega
    obtain ⟨S', hS', dirs', hS'_ge, hwalk'⟩ := ih t₁ (by omega) u' hu'x1 hu'x2 hu'y1 hu'y2 hdis_u'
    let t_rev : Fin K_H := (⟨t₁, ht₁K⟩ : Fin K_H).rev
    have ht_lt_S' : ∀ x ∈ S', t_rev < x := by
      intro x hx
      have hx' : x ∈ Set.range (S'.orderEmbOfFin hS') := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨j, rfl⟩ := hx'
      have hge := hS'_ge j
      show t_rev.val < (S'.orderEmbOfFin hS' j).val
      simp only [t_rev, Fin.val_rev]; omega
    obtain ⟨hS, hemb0, hemb_succ⟩ := orderEmbOfFin_insert_lt hS' ht_lt_S'
    let dirs : Fin (d + 1) → Fin 4 := Fin.cons d₀ dirs'
    refine ⟨insert t_rev S', hS, dirs, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [hemb0]; simp only [t_rev, Fin.val_rev]; omega
      | succ i => rw [hemb_succ i]; have := hS'_ge i; omega
    · intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨u, rfl, ?_⟩
        have hidx : (⟨((insert t_rev S').orderEmbOfFin hS 0).rev.val, by omega⟩ : Fin K₀) =
            ⟨t₁, by omega⟩ := by
          ext; dsimp only; rw [hemb0]; simp [t_rev, Fin.rev_rev]
        rw [hidx]; exact hring
      | succ i =>
        obtain ⟨w', hw'_walk, hw'_ring⟩ := hwalk' i
        have hidx : (⟨((insert t_rev S').orderEmbOfFin hS i.succ).rev.val, by omega⟩ : Fin K₀) =
            ⟨(S'.orderEmbOfFin hS' i).rev.val, by omega⟩ := by
          ext; dsimp only; rw [hemb_succ i]
        have htake : (List.ofFn dirs).take (i.val + 1) = d₀ :: (List.ofFn dirs').take i.val := by
          simp [dirs, List.ofFn_succ]
        rw [Fin.val_succ, htake, walkFwd, hu', Option.bind_some, hidx]
        exact ⟨w', hw'_walk, hw'_ring⟩

/-! ## 4. Single-stage adaptive BFS bound using `BlockSearch.Search.stage_bound` -/

/-- Blocks touching the closed Chebyshev ball `U(u, D)` in `Box (2*r)`. -/
def blocksTouching {r : ℕ} (u : Box (2 * r)) (D : ℕ) : Finset (BlockIdx r) :=
  (Finset.univ.filter (fun w : Box (2 * r) => boxDist w u ≤ D)).image blockOf

lemma blockOf_mem_blocksTouching {r : ℕ} (u : Box (2 * r)) (D : ℕ) :
    blockOf u ∈ blocksTouching u D :=
  Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [boxDist_self]⟩, rfl⟩

lemma card_blocksTouching_le {r : ℕ} (u : Box (2 * r)) (D : ℕ) :
    (blocksTouching u D).card ≤ (2 * D + 1) ^ 2 :=
  (Finset.card_image_le).trans (card_ball_le u D)

/-- Number of sites `u ∈ U(x, d_hi)` with `d_lo < boxDist u x ≤ d_mid` is at most
`4 * (d_mid - d_lo) * (2 * d_hi + 1)`! -/
lemma card_annulus_le {m : ℕ} (x : Box m) (d_lo d_mid d_hi : ℕ) :
    (Finset.univ.filter (fun u : Box m =>
      boxDist u x ≤ d_hi ∧ d_lo < boxDist u x ∧ boxDist u x ≤ d_mid)).card ≤
    4 * (d_mid - d_lo) * (2 * d_hi + 1) := by
  -- Every such `u` has either `d_lo < |u.1 - x.1| ≤ d_mid` (and `|u.2 - x.2| ≤ d_hi`)
  -- or `d_lo < |u.2 - x.2| ≤ d_mid` (and `|u.1 - x.1| ≤ d_hi`).
  let A1 := Finset.univ.filter (fun u : Box m =>
    d_lo < ((u.1.val : ℤ) - (x.1.val : ℤ)).natAbs ∧
    ((u.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_mid ∧
    ((u.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_hi)
  let A2 := Finset.univ.filter (fun u : Box m =>
    d_lo < ((u.2.val : ℤ) - (x.2.val : ℤ)).natAbs ∧
    ((u.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_mid ∧
    ((u.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_hi)
  have hsub : Finset.univ.filter (fun u : Box m =>
      boxDist u x ≤ d_hi ∧ d_lo < boxDist u x ∧ boxDist u x ≤ d_mid) ⊆ A1 ∪ A2 := by
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).2
    unfold boxDist at hu'
    simp only [Finset.mem_union, A1, A2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases le_total ((u.1.val : ℤ) - (x.1.val : ℤ)).natAbs ((u.2.val : ℤ) - (x.2.val : ℤ)).natAbs with h | h
    · right; rw [max_eq_right h] at hu'; omega
    · left; rw [max_eq_left h] at hu'; omega
  have hcardA1 : A1.card ≤ 2 * (d_mid - d_lo) * (2 * d_hi + 1) := by
    by_cases hlt : d_lo < d_mid
    · let f : Box m → Bool × Fin (d_mid - d_lo) × Fin (2 * d_hi + 1) := fun u =>
        if h : u ∈ A1 then
          have h' := (Finset.mem_filter.mp h).2
          (decide ((x.1.val : ℤ) ≤ (u.1.val : ℤ)),
           ⟨((u.1.val : ℤ) - (x.1.val : ℤ)).natAbs - d_lo - 1, by omega⟩,
           ⟨((u.2.val : ℤ) - (x.2.val : ℤ) + (d_hi : ℤ)).toNat, by omega⟩)
        else (false, ⟨0, by omega⟩, ⟨0, by omega⟩)
      have hinj : Set.InjOn f A1 := by
        intro a ha b hb hab
        have haM : a ∈ A1 := Finset.mem_coe.mp ha
        have hbM : b ∈ A1 := Finset.mem_coe.mp hb
        dsimp only [f] at hab
        rw [dif_pos haM, dif_pos hbM] at hab
        simp only [Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at hab
        rcases hab with ⟨hsign, h1, h2⟩
        have ha' : d_lo < ((a.1.val : ℤ) - (x.1.val : ℤ)).natAbs ∧
            ((a.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_mid ∧
            ((a.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_hi := (Finset.mem_filter.mp haM).2
        have hb' : d_lo < ((b.1.val : ℤ) - (x.1.val : ℤ)).natAbs ∧
            ((b.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_mid ∧
            ((b.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_hi := (Finset.mem_filter.mp hbM).2
        rcases ha' with ⟨ha1, ha2, ha3⟩; rcases hb' with ⟨hb1, hb2, hb3⟩
        ext
        · by_cases hax : (x.1.val : ℤ) ≤ (a.1.val : ℤ)
          · have hbx : (x.1.val : ℤ) ≤ (b.1.val : ℤ) := hsign.mp hax
            omega
          · have hbx : ¬ (x.1.val : ℤ) ≤ (b.1.val : ℤ) := fun h => hax (hsign.mpr h)
            omega
        · omega
      have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_assoc] using hle
    · have hemp : A1 = ∅ := by
        ext u; simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp]; simp
  have hcardA2 : A2.card ≤ 2 * (d_mid - d_lo) * (2 * d_hi + 1) := by
    by_cases hlt : d_lo < d_mid
    · let f : Box m → Bool × Fin (d_mid - d_lo) × Fin (2 * d_hi + 1) := fun u =>
        if h : u ∈ A2 then
          have h' := (Finset.mem_filter.mp h).2
          (decide ((x.2.val : ℤ) ≤ (u.2.val : ℤ)),
           ⟨((u.2.val : ℤ) - (x.2.val : ℤ)).natAbs - d_lo - 1, by omega⟩,
           ⟨((u.1.val : ℤ) - (x.1.val : ℤ) + (d_hi : ℤ)).toNat, by omega⟩)
        else (false, ⟨0, by omega⟩, ⟨0, by omega⟩)
      have hinj : Set.InjOn f A2 := by
        intro a ha b hb hab
        have haM : a ∈ A2 := Finset.mem_coe.mp ha
        have hbM : b ∈ A2 := Finset.mem_coe.mp hb
        dsimp only [f] at hab
        rw [dif_pos haM, dif_pos hbM] at hab
        simp only [Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at hab
        rcases hab with ⟨hsign, h1, h2⟩
        have ha' : d_lo < ((a.2.val : ℤ) - (x.2.val : ℤ)).natAbs ∧
            ((a.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_mid ∧
            ((a.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_hi := (Finset.mem_filter.mp haM).2
        have hb' : d_lo < ((b.2.val : ℤ) - (x.2.val : ℤ)).natAbs ∧
            ((b.2.val : ℤ) - (x.2.val : ℤ)).natAbs ≤ d_mid ∧
            ((b.1.val : ℤ) - (x.1.val : ℤ)).natAbs ≤ d_hi := (Finset.mem_filter.mp hbM).2
        rcases ha' with ⟨ha1, ha2, ha3⟩; rcases hb' with ⟨hb1, hb2, hb3⟩
        ext
        · omega
        · by_cases hay : (x.2.val : ℤ) ≤ (a.2.val : ℤ)
          · have hby : (x.2.val : ℤ) ≤ (b.2.val : ℤ) := hsign.mp hay
            omega
          · have hby : ¬ (x.2.val : ℤ) ≤ (b.2.val : ℤ) := fun h => hay (hsign.mpr h)
            omega
      have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      simpa [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_assoc] using hle
    · have hemp : A2 = ∅ := by
        ext u; simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp]; simp
  calc
    (Finset.univ.filter (fun u : Box m =>
        boxDist u x ≤ d_hi ∧ d_lo < boxDist u x ∧ boxDist u x ≤ d_mid)).card
        ≤ (A1 ∪ A2).card := Finset.card_le_card hsub
    _ ≤ A1.card + A2.card := Finset.card_union_le A1 A2
    _ ≤ 2 * (d_mid - d_lo) * (2 * d_hi + 1) + 2 * (d_mid - d_lo) * (2 * d_hi + 1) :=
          Nat.add_le_add hcardA1 hcardA2
    _ = 4 * (d_mid - d_lo) * (2 * d_hi + 1) := by ring

/-- Every block `b : BlockIdx r` contains at most 4 sites of `Box (2*r)`. -/
lemma card_blockOf_preimage_le {r : ℕ} (S : Finset (Box (2 * r))) :
    S.card ≤ 4 * (S.image blockOf).card := by
  have hfib : ∀ b ∈ S.image blockOf, (S.filter (fun u => blockOf u = b)).card ≤ 4 := by
    intro b _
    have hsub : S.filter (fun u => blockOf u = b) ⊆
        Finset.univ.filter (fun u : Box (2 * r) => blockOf u = b) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    refine (Finset.card_le_card hsub).trans ?_
    have hinj : Set.InjOn cornerOf (↑(Finset.univ.filter (fun u : Box (2 * r) => blockOf u = b)) : Set (Box (2 * r))) := by
      intro u hu v hv huv
      have hu' : blockOf u = b := (Finset.mem_filter.mp hu).2
      have hv' : blockOf v = b := (Finset.mem_filter.mp hv).2
      have hbx : u.1.val / 2 = v.1.val / 2 := congrArg (fun p : BlockIdx r => p.1.val) (hu'.trans hv'.symm)
      have hby : u.2.val / 2 = v.2.val / 2 := congrArg (fun p : BlockIdx r => p.2.val) (hu'.trans hv'.symm)
      have hc : 2 * (u.1.val % 2) + u.2.val % 2 = 2 * (v.1.val % 2) + v.2.val % 2 :=
        congrArg Fin.val huv
      ext <;> omega
    have hle := Finset.card_le_card_of_injOn cornerOf (fun _ _ => Finset.mem_univ _) hinj
    simpa [Fintype.card_fin] using hle
  rw [Finset.card_eq_sum_card_fiberwise (f := blockOf) (t := S.image blockOf)
      (fun u hu => Finset.mem_image_of_mem blockOf hu)]
  calc
    ∑ b ∈ S.image blockOf, (S.filter (fun u => blockOf u = b)).card
        ≤ ∑ _b ∈ S.image blockOf, 4 := Finset.sum_le_sum hfib
    _ = 4 * (S.image blockOf).card := by simp [mul_comm]

/-- Snapshot-color predicate at tick `K_T` for a block word `X : BlockSearch.Input (BlockIdx r)`. -/
def snapColor {r K₀ : ℕ} (ext col : Bool) (ω : Fin K₀ → Box (2 * r) → Bool) (K_T : ℕ)
    (X : BlockSearch.Input (BlockIdx r)) (u : Box (2 * r)) : Bool :=
  decide (boxTraj ext ((stateToBlocks r col).symm X) ω K_T u = col)

/-- Reachability inside `U(x, d)` via `snapColor`-true paths in `boxGraph (2*r)`. -/
def snapReach {r K₀ : ℕ} (ext col : Bool) (ω : Fin K₀ → Box (2 * r) → Bool) (K_T : ℕ)
    (x : Box (2 * r)) (d : ℕ) (X : BlockSearch.Input (BlockIdx r)) (u : Box (2 * r)) : Prop :=
  ∃ (P : List (Box (2 * r))) (hne : P ≠ []),
    P.head hne = x ∧ P.getLast hne = u ∧
    (∀ w ∈ P, boxDist w x ≤ d ∧ snapColor ext col ω K_T X w = true) ∧
    BoxPath P

/-- Stage-`i` anchor-hit event `f_i`: some vertex in `C_i(X)` belongs to an all-`col` block (`letter 0`). -/
def stageHit {r K₀ : ℕ} (ext col : Bool) (ω : Fin K₀ → Box (2 * r) → Bool) (K_T : ℕ)
    (x : Box (2 * r)) (d : ℕ) (X : BlockSearch.Input (BlockIdx r)) : Prop :=
  ∃ u : Box (2 * r), snapReach ext col ω K_T x d X u ∧ X (blockOf u) = 0

/-- Stage-`i` bad event `E_i`: `C_i(X)` reaches distance `d` from `x` AND `stageHit` is false! -/
def stageBad {r K₀ : ℕ} (ext col : Bool) (ω : Fin K₀ → Box (2 * r) → Bool) (K_T : ℕ)
    (x : Box (2 * r)) (d : ℕ) (X : BlockSearch.Input (BlockIdx r)) : Prop :=
  (∃ u : Box (2 * r), snapReach ext col ω K_T x d X u ∧ boxDist u x = d) ∧
  ¬ stageHit ext col ω K_T x d X

/-- Combine a fixed `Past` assignment and a variable `Fresh` assignment into a full `BlockIdx r` word. -/
def combineBlocks {r : ℕ} (Past : Finset (BlockIdx r))
    (xp : {b // b ∈ Past} → BlockSearch.Letter)
    (xf : {b // b ∉ Past} → BlockSearch.Letter) : BlockSearch.Input (BlockIdx r) :=
  fun b => if h : b ∈ Past then xp ⟨b, h⟩ else xf ⟨b, h⟩

open scoped Classical in
/-- **Single-stage conditional adaptive BFS bound** (Section 4 of `Proof.md`):
Fix `ω` with no length-`D` backward chronological path up to `K_T`, fix `d_lo < d_hi` with
`d_lo + D + 2 + k ≤ d_hi` (`k ≥ 4`), let `Past := blocksTouching x (d_lo + D)`, and fix ANY
realization `xp` on `Past`. Then the number `A.card` of fresh assignments `xf` on `Pastᶜ`
satisfying `stageBad ... d_hi (combineBlocks Past xp xf)` obeys
`(2 * (k / 4) * A.card)^2 ≤ 15 * M * (Fintype.card (Input Fresh))^2`,
where `M = (4 * (D + 3) * (2 * d_hi + 1) + 4 * k) * (2 * D + 1)^2 + 1`! -/
lemma single_stage_bound {r K₀ K_T D : ℕ} (ext col : Bool) (hKT : K_T ≤ K₀)
    (ω : Fin K₀ → Box (2 * r) → Bool)
    (hnoD : ∀ u : Box (2 * r), ¬ HasChronoFwd (boxGraph (2 * r)) K_T D
      (fun t w => ω ⟨t.rev.val, by omega⟩ w) u)
    (x : Box (2 * r)) {d_lo d_hi k : ℕ}
    (hk_gap : d_lo + D + 2 + k ≤ d_hi)
    (xp : {b // b ∈ blocksTouching x (d_lo + D)} → BlockSearch.Letter) :
    let Past := blocksTouching x (d_lo + D)
    let Fresh := {b : BlockIdx r // b ∉ Past}
    let M : ℕ := (4 * (D + 3) * (2 * d_hi + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1
    let A := (Finset.univ : Finset (BlockSearch.Input Fresh)).filter
      (fun xf => stageBad ext col ω K_T x d_hi (combineBlocks Past xp xf))
    (2 * (k / 4 : ℕ) * (A.card : ℝ)) ^ 2 ≤
      15 * (M : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 := by
  intro Past Fresh M A
  -- Local dependence: if `X₁, X₂` agree on `blocksTouching u D`, then `snapColor X₁ u = snapColor X₂ u`!
  have hsnap_local : ∀ (X₁ X₂ : BlockSearch.Input (BlockIdx r)) (u : Box (2 * r)),
      (∀ b ∈ blocksTouching u D, X₁ b = X₂ b) →
      snapColor ext col ω K_T X₁ u = snapColor ext col ω K_T X₂ u := by
    intro X₁ X₂ u hag
    have hbox : boxTraj ext ((stateToBlocks r col).symm X₁) ω K_T u =
        boxTraj ext ((stateToBlocks r col).symm X₂) ω K_T u := by
      by_contra hne
      have hbit : ∀ w : Box (2 * r), boxDist w u ≤ D →
          (stateToBlocks r col).symm X₁ w = (stateToBlocks r col).symm X₂ w := by
        intro w hw
        rw [stateToBlocks_symm_apply, stateToBlocks_symm_apply]
        have hbm : blockOf w ∈ blocksTouching u D :=
          Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
        rw [hag (blockOf w) hbm]
      obtain ⟨S, hS, dirs, _, hwalk⟩ :=
        disagree_init_implies_chrono_fwd ext hKT ω D K_T le_rfl _ _ u hbit hne
      exact hnoD u ⟨S, hS, dirs, hwalk⟩
    simp [snapColor, hbox]
  -- Build the history-driven adaptive search on `Fresh`!
  let fillHist (hist : List (Fresh × BlockSearch.Letter)) : BlockSearch.Input (BlockIdx r) :=
    combineBlocks Past xp (fun bf =>
      match hist.find? (fun p => decide (p.1 = bf)) with
      | some p => p.2
      | none => 0)
  let isEval (hist : List (Fresh × BlockSearch.Letter)) (u : Box (2 * r)) : Bool :=
    decide (∀ b ∈ blocksTouching u D, ∀ hb : b ∉ Past, (⟨b, hb⟩ : Fresh) ∈ hist.map Prod.fst)
  let evalSnap (hist : List (Fresh × BlockSearch.Letter)) (u : Box (2 * r)) : Bool :=
    snapColor ext col ω K_T (fillHist hist) u
  -- `Confirmed hist` = sites in `U(x, d_hi)` reachable from `x` via `isEval ∧ evalSnap` vertices!
  let confirmed (hist : List (Fresh × BlockSearch.Letter)) : Finset (Box (2 * r)) :=
    Finset.univ.filter (fun u : Box (2 * r) =>
      ∃ (P : List (Box (2 * r))) (hne : P ≠ []),
        P.head hne = x ∧ P.getLast hne = u ∧
        (∀ w ∈ P, boxDist w x ≤ d_hi ∧ isEval hist w = true ∧ evalSnap hist w = true) ∧
        BoxPath P)
  let extDisc (hist : List (Fresh × BlockSearch.Letter)) : Finset (Box (2 * r)) :=
    (confirmed hist).filter (fun u => d_lo + D + 2 < boxDist u x)
  -- Frontier: sites `u ∈ U(x, d_hi)` that are `x` or adjacent to `confirmed hist`, not yet evaluated!
  let frontier (hist : List (Fresh × BlockSearch.Letter)) : Finset (Box (2 * r)) :=
    Finset.univ.filter (fun u : Box (2 * r) =>
      boxDist u x ≤ d_hi ∧ isEval hist u = false ∧
      (u = x ∨ ∃ w ∈ confirmed hist, ∃ dir : Fin 4, (boxGraph (2 * r)).nbr w dir = some u))
  -- Deterministic selector `choose hist`: stop if `|extDisc| ≥ k` or `frontier = ∅`;
  -- otherwise pick an arbitrary `(u ∈ frontier, b ∈ blocksTouching u D \ Past \ hist)`.
  let choose (hist : List (Fresh × BlockSearch.Letter)) : Option Fresh :=
    if hstop : k ≤ (extDisc hist).card then none
    else
      if hf : (frontier hist).Nonempty then
        let u := (Finset.univ.toList.filter (· ∈ frontier hist)).head (by
          obtain ⟨u0, hu0⟩ := hf
          intro he
          have : u0 ∈ Finset.univ.toList.filter (· ∈ frontier hist) :=
            List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), by simpa using hu0⟩
          rw [he] at this; simp at this)
        let rem := Finset.univ.toList.filter (fun bf : Fresh =>
          bf.1 ∈ blocksTouching u D ∧ bf ∉ hist.map Prod.fst)
        rem.head?
      else none
  let q : BlockSearch.Search Fresh M := mkSearch M choose
  -- Define Boolean event `f : Input Fresh → Bool` = `stageHit`
  let f : BlockSearch.Input Fresh → Bool :=
    fun xf => decide (stageHit ext col ω K_T x d_hi (combineBlocks Past xp xf))
  -- (1) `f` is increasing (`BlockSearch.Search.increase f`)!
  have hf_inc : BlockSearch.Search.increase f := by
    intro xf bf hfx
    simp only [f, decide_eq_true_eq] at hfx ⊢
    obtain ⟨u, ⟨P, hPne, hPhd, hPlast, hPcond, hPch⟩, hanc⟩ := hfx
    have hupd_eq : combineBlocks Past xp (Function.update xf bf 0) =
        Function.update (combineBlocks Past xp xf) bf.1 0 := by
      funext b
      unfold combineBlocks
      by_cases hbP : b ∈ Past
      · have hne : b ≠ bf.1 := fun heq => bf.2 (heq ▸ hbP)
        simp [hbP, Function.update_of_ne hne]
      · by_cases hbe : b = bf.1
        · subst hbe; simp [hbP]
        · have hne' : (⟨b, hbP⟩ : Fresh) ≠ bf := fun heq => hbe (congrArg Subtype.val heq)
          simp [hbP, Function.update_of_ne hbe, Function.update_of_ne hne']
    rw [hupd_eq]
    refine ⟨u, ⟨P, hPne, hPhd, hPlast, fun w hw => ⟨(hPcond w hw).1, ?_⟩, hPch⟩, ?_⟩
    · have hw_col : boxTraj ext ((stateToBlocks r col).symm (combineBlocks Past xp xf)) ω K_T w = col := by
        simpa [snapColor] using (hPcond w hw).2
      simpa [snapColor] using boxTraj_col_mono ext col ω K_T (combineBlocks Past xp xf) bf.1 w hw_col
    · by_cases hbe : blockOf u = bf.1
      · rw [hbe, Function.update_self]
      · rw [Function.update_of_ne hbe]; exact hanc
  -- (2) Key property of `runHist`: for any `xf`, `fillHist (runHist choose xf t)` agrees with
  -- `combineBlocks Past xp xf` on every block in `Past` and every block in `runHist`!
  have hfill_agree : ∀ (xf : BlockSearch.Input Fresh) (t : ℕ) (u : Box (2 * r)),
      isEval (runHist choose xf t) u = true →
      evalSnap (runHist choose xf t) u = snapColor ext col ω K_T (combineBlocks Past xp xf) u := by
    intro xf t u hev
    apply hsnap_local
    intro b hb
    unfold fillHist combineBlocks
    by_cases hbP : b ∈ Past
    · simp [hbP]
    · simp only [hbP, ↓reduceDIte]
      have hmem : (⟨b, hbP⟩ : Fresh) ∈ (runHist choose xf t).map Prod.fst := by
        simp only [isEval, decide_eq_true_eq] at hev
        exact hev b hb hbP
      obtain ⟨p, hp_mem, hp_fst⟩ := List.mem_map.mp hmem
      cases hfind : (runHist choose xf t).find? (fun p => decide (p.1 = ⟨b, hbP⟩)) with
      | none =>
        exfalso
        have := List.find?_eq_none.mp hfind p hp_mem
        simp [hp_fst] at this
      | some p' =>
        have hp'_mem := List.mem_of_find?_eq_some hfind
        have hp'_eq : p'.1 = ⟨b, hbP⟩ := by
          simpa using List.find?_some hfind
        dsimp only
        rw [runHist_sound choose xf t p' hp'_mem, hp'_eq]
  -- (3) `confirmed` is monotone in `t`, and whenever `choose (runHist t) = none`, EITHER
  -- `k ≤ (extDisc (runHist t)).card` OR `frontier (runHist t) = ∅`!
  have hchoose_none : ∀ (hist : List (Fresh × BlockSearch.Letter)),
      choose hist = none → k ≤ (extDisc hist).card ∨ frontier hist = ∅ := by
    intro hist hc
    unfold choose at hc
    split_ifs at hc with hstop hf
    · exact Or.inl hstop
    · exfalso
      -- `u ∈ frontier hist` has `isEval hist u = false`, so `rem` is nonempty!
      have hfl_ne : Finset.univ.toList.filter (· ∈ frontier hist) ≠ [] := by
        obtain ⟨u₀, hu₀⟩ := hf
        intro hemp
        have hmem : u₀ ∈ Finset.univ.toList.filter (· ∈ frontier hist) :=
          List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), by simpa using hu₀⟩
        rw [hemp] at hmem; simp at hmem
      set u := (Finset.univ.toList.filter (· ∈ frontier hist)).head hfl_ne
      have hu_mem : u ∈ frontier hist := by
        have h1 := List.head_mem hfl_ne
        exact of_decide_eq_true (List.mem_filter.mp h1).2
      have hnot_ev : isEval hist u = false := (Finset.mem_filter.mp hu_mem).2.2.1
      simp only [isEval, decide_eq_false_iff_not] at hnot_ev
      push Not at hnot_ev
      obtain ⟨b, hb_touch, hbP, hb_not⟩ := hnot_ev
      have hrem_mem : (⟨b, hbP⟩ : Fresh) ∈ Finset.univ.toList.filter (fun bf : Fresh =>
          bf.1 ∈ blocksTouching u D ∧ bf ∉ hist.map Prod.fst) :=
        List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), by simp [hb_touch, hb_not]⟩
      dsimp only at hc
      cases hrem : Finset.univ.toList.filter (fun bf : Fresh =>
          bf.1 ∈ blocksTouching u D ∧ bf ∉ hist.map Prod.fst) with
      | nil => rw [hrem] at hrem_mem; simp at hrem_mem
      | cons a as => rw [hrem] at hc; simp at hc
    · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp hf)
  -- (4) Show that for EVERY `xf`, at step `M` the search MUST have stopped (`choose (runHist M) = none`)!
  have hstop_M : ∀ xf : BlockSearch.Input Fresh,
      k ≤ (extDisc (runHist choose xf M)).card ∨ frontier (runHist choose xf M) = ∅ := by
    intro xf
    -- First show `confirmed` is monotone in `t`
    have hconf_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
        confirmed (runHist choose xf t₁) ⊆ confirmed (runHist choose xf t₂) := by
      intro t₁ t₂ hle u hu
      have hhist_sub : ∀ bf, bf ∈ (runHist choose xf t₁).map Prod.fst →
          bf ∈ (runHist choose xf t₂).map Prod.fst := by
        intro bf hbf
        rw [mem_runHist_iff] at hbf ⊢
        obtain ⟨s, hs, h⟩ := hbf
        exact ⟨s, by omega, h⟩
      obtain ⟨P, hPne, hPhd, hPlast, hPcond, hPch⟩ := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hPne, hPhd, hPlast, ?_, hPch⟩
      intro w hw
      have hev1 : isEval (runHist choose xf t₁) w = true := (hPcond w hw).2.1
      have hev2 : isEval (runHist choose xf t₂) w = true := by
        simp only [isEval, decide_eq_true_eq] at hev1 ⊢
        intro b hb hbP; exact hhist_sub _ (hev1 b hb hbP)
      refine ⟨(hPcond w hw).1, hev2, ?_⟩
      rw [hfill_agree xf t₂ w hev2, ← hfill_agree xf t₁ w hev1]
      exact (hPcond w hw).2.2
    -- If `choose (runHist t) = none` for ANY `t ≤ M`, `runHist` stays constant forever and we are done!
    by_cases hex_stop : ∃ t ≤ M, choose (runHist choose xf t) = none
    · obtain ⟨t0, ht0_le, ht0_none⟩ := hex_stop
      have hconst : ∀ s, t0 ≤ s → runHist choose xf s = runHist choose xf t0 := by
        intro s hs
        induction s, hs using Nat.le_induction with
        | base => rfl
        | succ s hs ih => simp [runHist, ih, ht0_none]
      rw [hconst M ht0_le]
      exact hchoose_none _ ht0_none
    · -- Otherwise, for EVERY `t < M`, `choose (runHist t)` returns `some bf` with `bf ∉ runHist t`,
      -- so `(runHist M).length = M` and `|(extDisc (runHist (M - 1)))| < k`!
      -- Yet EVERY queried block in `runHist M` belongs to `blocksTouching u D` for some `u` in
      -- `Annulus(d_lo, d_lo + D + 3) ∪ Nbrs(extDisc (runHist (M - 1)))`, which has `< M` blocks! Contradiction!
      exfalso
      push Not at hex_stop
      have hlen_M : (runHist choose xf M).length = M := by
        have hstep : ∀ t ≤ M, (runHist choose xf t).length = t := by
          intro t
          induction t with
          | zero => intro _; rfl
          | succ t ih =>
            intro ht
            have hne : choose (runHist choose xf t) ≠ none := hex_stop t (by omega)
            cases hc : choose (runHist choose xf t) with
            | none => exact absurd hc hne
            | some bf =>
              -- Show `bf ∉ (runHist t).map Prod.fst` (guaranteed by `rem` filter in `choose`!)
              have hnotmem : bf ∉ (runHist choose xf t).map Prod.fst := by
                unfold choose at hc
                by_cases hstop : k ≤ (extDisc (runHist choose xf t)).card
                · rw [dif_pos hstop] at hc; cases hc
                · rw [dif_neg hstop] at hc
                  by_cases hf : (frontier (runHist choose xf t)).Nonempty
                  · rw [dif_pos hf] at hc
                    have hmem := List.mem_of_head? hc
                    exact (of_decide_eq_true (List.mem_filter.mp hmem).2).2
                  · rw [dif_neg hf] at hc; cases hc
              simp [runHist, hc, hnotmem, ih (by omega)]
        exact hstep M le_rfl
      -- Bound `(runHist M).map Prod.fst |>.toFinset.card < M` via Bucket 2 + Bucket 3!
      let U_ann : Finset (Box (2 * r)) :=
        Finset.univ.filter (fun u => boxDist u x ≤ d_hi ∧ d_lo < boxDist u x ∧ boxDist u x ≤ d_lo + D + 3)
      let E_prev : Finset (Box (2 * r)) := extDisc (runHist choose xf (M - 1))
      have hE_prev_lt : E_prev.card < k := by
        have hne := hex_stop (M - 1) (by omega)
        by_contra hge; push Not at hge
        unfold choose at hne; rw [dif_pos hge] at hne; exact hne rfl
      let U_nbr : Finset (Box (2 * r)) :=
        E_prev.biUnion (fun w => (Finset.univ : Finset (Fin 4)).biUnion (fun dir =>
          match (boxGraph (2 * r)).nbr w dir with | some u => {u} | none => ∅))
      let AllowedBlocks : Finset (BlockIdx r) :=
        (U_ann ∪ U_nbr).biUnion (fun u => blocksTouching u D)
      have hsub_all : ((runHist choose xf M).map Prod.fst).toFinset.image Subtype.val ⊆ AllowedBlocks := by
        intro b hb
        obtain ⟨bf, hbf_mem, rfl⟩ := Finset.mem_image.mp hb
        have hmem_list : bf ∈ (runHist choose xf M).map Prod.fst := List.mem_toFinset.mp hbf_mem
        obtain ⟨s, hs_lt, hs_ask⟩ := (mem_runHist_iff choose xf bf M).mp hmem_list
        -- Extract the frontier vertex `u` at step `s < M` for which `bf` was chosen!
        unfold runAsk at hs_ask
        cases hc : choose (runHist choose xf s) with
        | none => simp [hc] at hs_ask
        | some bf' =>
          simp only [hc] at hs_ask
          by_cases hdup : bf' ∈ (runHist choose xf s).map Prod.fst
          · simp [hdup] at hs_ask
          · simp only [hdup, ↓reduceIte, Option.some.injEq] at hs_ask
            rw [hs_ask] at hc
            unfold choose at hc
            by_cases hstop : k ≤ (extDisc (runHist choose xf s)).card
            · rw [dif_pos hstop] at hc; cases hc
            · rw [dif_neg hstop] at hc
              by_cases hf : (frontier (runHist choose xf s)).Nonempty
              · rw [dif_pos hf] at hc
                have hfl_ne : Finset.univ.toList.filter (· ∈ frontier (runHist choose xf s)) ≠ [] := by
                  obtain ⟨u₀, hu₀⟩ := hf
                  intro hemp
                  have hmem : u₀ ∈ Finset.univ.toList.filter (· ∈ frontier (runHist choose xf s)) :=
                    List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _), by simpa using hu₀⟩
                  rw [hemp] at hmem; simp at hmem
                set u := (Finset.univ.toList.filter (· ∈ frontier (runHist choose xf s))).head hfl_ne
                have hu_fr : u ∈ frontier (runHist choose xf s) := by
                  have h1 := List.head_mem hfl_ne
                  exact of_decide_eq_true (List.mem_filter.mp h1).2
                have hbf_touch : bf.1 ∈ blocksTouching u D := by
                  have h1 := List.mem_of_head? hc
                  exact (of_decide_eq_true (List.mem_filter.mp h1).2).1
                have hu_gt : d_lo < boxDist u x := by
                  by_contra hle; push Not at hle
                  apply bf.2
                  obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp hbf_touch
                  have hw_d : boxDist w u ≤ D := (Finset.mem_filter.mp hw_mem).2
                  have htri := boxDist_triangle w u x
                  exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hw_eq⟩
                have hu_hi : boxDist u x ≤ d_hi := (Finset.mem_filter.mp hu_fr).2.1
                refine Finset.mem_biUnion.mpr ⟨u, ?_, hbf_touch⟩
                by_cases hu_mid : boxDist u x ≤ d_lo + D + 3
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_hi, hu_gt, hu_mid⟩)
                · have hne_x : u ≠ x := by intro heq; rw [heq, boxDist_self] at hu_mid; omega
                  rcases (Finset.mem_filter.mp hu_fr).2.2.2 with hxx | ⟨w, hw_conf, dir, hdir⟩
                  · exact absurd hxx hne_x
                  · have hw_dist : d_lo + D + 2 < boxDist w x := by
                      have h1 := boxDist_nbr hdir
                      have htri := boxDist_triangle u w x
                      rw [boxDist_symm] at h1; omega
                    have hw_prev : w ∈ E_prev :=
                      Finset.mem_filter.mpr ⟨hconf_mono (by omega : s ≤ M - 1) hw_conf, hw_dist⟩
                    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw_prev,
                      Finset.mem_biUnion.mpr ⟨dir, Finset.mem_univ _, ?_⟩⟩)
                    simp [hdir]
              · rw [dif_neg hf] at hc; cases hc
      have hcard_lt : AllowedBlocks.card < M := by
        have hU_ann : U_ann.card ≤ 4 * (D + 3) * (2 * d_hi + 1) := by
          have := card_annulus_le x d_lo (d_lo + D + 3) d_hi
          rwa [show d_lo + D + 3 - d_lo = D + 3 by omega] at this
        have hU_nbr : U_nbr.card ≤ 4 * k := by
          calc
            U_nbr.card ≤ ∑ w ∈ E_prev, ((Finset.univ : Finset (Fin 4)).biUnion (fun dir =>
                match (boxGraph (2 * r)).nbr w dir with | some u => {u} | none => ∅)).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ E_prev, 4 := by
              apply Finset.sum_le_sum; intro w _
              calc _ ≤ ∑ dir : Fin 4, (match (boxGraph (2 * r)).nbr w dir with | some u => ({u} : Finset _) | none => ∅).card :=
                    Finset.card_biUnion_le
                _ ≤ ∑ _dir : Fin 4, 1 := by
                    apply Finset.sum_le_sum; intro dir _
                    cases (boxGraph (2 * r)).nbr w dir <;> simp
                _ = 4 := by simp
            _ = E_prev.card * 4 := by simp
            _ ≤ 4 * k := by omega
        calc
          AllowedBlocks.card ≤ ∑ u ∈ U_ann ∪ U_nbr, (blocksTouching u D).card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ U_ann ∪ U_nbr, (2 * D + 1) ^ 2 := Finset.sum_le_sum (fun u _ => card_blocksTouching_le u D)
          _ = (U_ann ∪ U_nbr).card * (2 * D + 1) ^ 2 := by simp
          _ ≤ (U_ann.card + U_nbr.card) * (2 * D + 1) ^ 2 :=
                Nat.mul_le_mul_right _ (Finset.card_union_le U_ann U_nbr)
          _ ≤ (4 * (D + 3) * (2 * d_hi + 1) + 4 * k) * (2 * D + 1) ^ 2 :=
                Nat.mul_le_mul_right _ (Nat.add_le_add hU_ann hU_nbr)
          _ < M := Nat.lt_succ_self _
      have hcard_eq : (((runHist choose xf M).map Prod.fst).toFinset.image Subtype.val).card = M := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
            List.toFinset_card_of_nodup (runHist_nodup choose xf M), List.length_map, hlen_M]
      have hle := Finset.card_le_card hsub_all
      omega
  -- (5) For every `xf ∈ A`, show `k / 4 ≤ (q.pivots f xf).card`!
  have hmany : ∀ xf ∈ A, k / 4 ≤ (q.pivots f xf).card := by
    intro xf hxf
    have hbad : stageBad ext col ω K_T x d_hi (combineBlocks Past xp xf) :=
      (Finset.mem_filter.mp hxf).2
    -- First show `k ≤ (extDisc (runHist M)).card`!
    have hk_ext : k ≤ (extDisc (runHist choose xf M)).card := by
      rcases hstop_M xf with hk | hfr_empty
      · exact hk
      · -- `frontier = ∅`: every vertex on the reaching path `P` in `hbad.1` must be in `confirmed (runHist M)`!
        obtain ⟨u_end, ⟨P, hPne, hPhd, hPlast, hPcond, hPch⟩, hu_dist⟩ := hbad.1
        have hP_conf : ∀ i : ℕ, (hi : i < P.length) → P[i]'hi ∈ confirmed (runHist choose xf M) := by
          intro i
          induction i with
          | zero =>
            intro hi
            have h0 : P[0]'hi = x := by rw [← List.head_eq_getElem_zero hPne, hPhd]
            have hx_ev : isEval (runHist choose xf M) x = true := by
              by_contra hne
              have hf : isEval (runHist choose xf M) x = false := Bool.eq_false_iff.mpr hne
              have hmem : x ∈ frontier (runHist choose xf M) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [boxDist_self], hf, Or.inl rfl⟩
              rw [hfr_empty] at hmem; exact Finset.notMem_empty _ hmem
            rw [h0]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, [x], List.cons_ne_nil _ _, rfl, rfl, ?_,
              boxPath_singleton x⟩
            intro w hw; rw [List.mem_singleton.mp hw]
            refine ⟨by simp [boxDist_self], hx_ev, ?_⟩
            rw [hfill_agree xf M x hx_ev]
            have := (hPcond (P[0]'hi) (List.getElem_mem hi)).2
            rwa [h0] at this
          | succ i ih =>
            intro hi
            have hprev := ih (by omega)
            obtain ⟨dir, hdir⟩ := hPch i hi
            have hnext_ev : isEval (runHist choose xf M) (P[i + 1]'hi) = true := by
              by_contra hne
              have hf : isEval (runHist choose xf M) (P[i + 1]'hi) = false := Bool.eq_false_iff.mpr hne
              have hmem : P[i + 1]'hi ∈ frontier (runHist choose xf M) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPcond _ (List.getElem_mem hi)).1, hf,
                  Or.inr ⟨P[i]'(by omega), hprev, dir, hdir⟩⟩
              rw [hfr_empty] at hmem; exact Finset.notMem_empty _ hmem
            obtain ⟨Q, hQne, hQhd, hQlast, hQcond, hQch⟩ := (Finset.mem_filter.mp hprev).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q ++ [P[i + 1]'hi], by simp,
              by rw [List.head_append_of_ne_nil hQne, hQhd], by simp, ?_, ?_⟩
            · intro w hw
              rcases List.mem_append.mp hw with h1 | h2
              · exact hQcond w h1
              · rw [List.mem_singleton.mp h2]
                refine ⟨(hPcond _ (List.getElem_mem hi)).1, hnext_ev, ?_⟩
                rw [hfill_agree xf M _ hnext_ev]
                exact (hPcond _ (List.getElem_mem hi)).2
            · exact boxPath_append_singleton hQne hQch (by rwa [hQlast])
        -- Discrete IVT along `P`: for every radius `rad ∈ [d_lo + D + 3, d_lo + D + 2 + k]`,
        -- some vertex `w ∈ P` has `boxDist w x = rad` (hence `w ∈ extDisc`)!
        have hrad_hit : ∀ rad : ℕ, d_lo + D + 3 ≤ rad → rad ≤ d_lo + D + 2 + k →
            ∃ w ∈ extDisc (runHist choose xf M), boxDist w x = rad := by
          intro rad hr1 hr2
          have hex_j : ∃ j : ℕ, ∃ hj : j < P.length, rad ≤ boxDist (P[j]'hj) x := by
            refine ⟨P.length - 1, by have := List.length_pos_of_ne_nil hPne; omega, ?_⟩
            rw [← List.getLast_eq_getElem hPne, hPlast, hu_dist]; omega
          let j0 := Nat.find hex_j
          obtain ⟨hj0, hj0_ge⟩ := Nat.find_spec hex_j
          have hj0' : j0 < P.length := hj0
          have hj0_ge' : rad ≤ boxDist (P[j0]'hj0') x := hj0_ge
          have hj0_pos : 0 < j0 := by
            by_contra h0; have : j0 = 0 := by omega
            have h0eq : P[j0]'hj0' = x := by simp only [this]; rw [← List.head_eq_getElem_zero hPne, hPhd]
            rw [h0eq, boxDist_self] at hj0_ge'; omega
          have hj0_eq : boxDist (P[j0]'hj0') x = rad := by
            have hprev_lt : boxDist (P[j0 - 1]'(by omega)) x < rad := by
              by_contra hge; push Not at hge
              exact Nat.find_min hex_j (show j0 - 1 < j0 by omega) ⟨by omega, hge⟩
            obtain ⟨dir, hdir⟩ := hPch (j0 - 1) (by omega)
            have hstep1 : boxDist (P[j0]'hj0') (P[j0 - 1]'(by omega)) = 1 := by
              rw [boxDist_symm]; convert boxDist_nbr hdir using 2; congr 1; omega
            have htri := boxDist_triangle (P[j0]'hj0') (P[j0 - 1]'(by omega)) x
            omega
          exact ⟨P[j0]'hj0', Finset.mem_filter.mpr ⟨hP_conf j0 hj0', by omega⟩, hj0_eq⟩
        have hcard_rad : (Finset.Icc (d_lo + D + 3) (d_lo + D + 2 + k)).card ≤
            (extDisc (runHist choose xf M)).card := by
          have hsub_img : Finset.Icc (d_lo + D + 3) (d_lo + D + 2 + k) ⊆
              (extDisc (runHist choose xf M)).image (fun w => boxDist w x) := by
            intro rad hrad
            obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrad
            obtain ⟨w, hw, hweq⟩ := hrad_hit rad hr1 hr2
            exact Finset.mem_image.mpr ⟨w, hw, hweq⟩
          exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
        have hIcc : (Finset.Icc (d_lo + D + 3) (d_lo + D + 2 + k)).card = k := by
          rw [Nat.card_Icc]; omega
        omega
    -- Every `u ∈ extDisc (runHist M)` has `blockOf u ∉ Past` AND `blockOf u` queried at some slot `t ∈ q.pivots f xf`!
    let extBlocks : Finset (BlockIdx r) := (extDisc (runHist choose xf M)).image blockOf
    have hcard_bl : k / 4 ≤ extBlocks.card := by
      have h1 := card_blockOf_preimage_le (extDisc (runHist choose xf M))
      change (extDisc (runHist choose xf M)).card ≤ 4 * extBlocks.card at h1
      omega
    have hbl_piv : ∀ (b : BlockIdx r) (hb : b ∈ extBlocks), ∃ t ∈ q.pivots f xf, q.ask t xf = some ⟨b, by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
        have hu_gt : d_lo + D + 2 < boxDist u x := (Finset.mem_filter.mp hu).2
        intro hbP
        obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp hbP
        have hw_d : boxDist w x ≤ d_lo + D := (Finset.mem_filter.mp hw_mem).2
        have huw : boxDist u w ≤ 1 := by
          have hbx : u.1.val / 2 = w.1.val / 2 := congrArg (fun p : BlockIdx r => p.1.val) hw_eq.symm
          have hby : u.2.val / 2 = w.2.val / 2 := congrArg (fun p : BlockIdx r => p.2.val) hw_eq.symm
          unfold boxDist; omega
        have htri := boxDist_triangle u w x
        omega⟩ := by
      intro b hb
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
      have hu_conf : u ∈ confirmed (runHist choose xf M) := (Finset.mem_filter.mp hu).1
      have hu_gt : d_lo + D + 2 < boxDist u x := (Finset.mem_filter.mp hu).2
      have hnotP : blockOf u ∉ Past := by
        intro hbP
        obtain ⟨w, hw_mem, hw_eq⟩ := Finset.mem_image.mp hbP
        have hw_d : boxDist w x ≤ d_lo + D := (Finset.mem_filter.mp hw_mem).2
        have huw : boxDist u w ≤ 1 := by
          have hbx : u.1.val / 2 = w.1.val / 2 := congrArg (fun p : BlockIdx r => p.1.val) hw_eq.symm
          have hby : u.2.val / 2 = w.2.val / 2 := congrArg (fun p : BlockIdx r => p.2.val) hw_eq.symm
          unfold boxDist; omega
        have htri := boxDist_triangle u w x; omega
      obtain ⟨P, hPne, hPhd, hPlast, hPcond, hPch⟩ := (Finset.mem_filter.mp hu_conf).2
      have hu_in_P : u ∈ P := hPlast ▸ List.getLast_mem hPne
      have hu_ev : isEval (runHist choose xf M) u = true := (hPcond u hu_in_P).2.1
      have hmem_hist : (⟨blockOf u, hnotP⟩ : Fresh) ∈ (runHist choose xf M).map Prod.fst := by
        simp only [isEval, decide_eq_true_eq] at hu_ev
        exact hu_ev (blockOf u) (blockOf_mem_blocksTouching u D) hnotP
      obtain ⟨s, hs_lt, hs_ask⟩ := (mem_runHist_iff choose xf ⟨blockOf u, hnotP⟩ M).mp hmem_hist
      refine ⟨⟨s, hs_lt⟩, ?_, hs_ask⟩
      -- Show `⟨s, hs_lt⟩ ∈ q.pivots f xf`, i.e., `f xf = false` and `f (update xf ⟨blockOf u, hnotP⟩ 0) = true`!
      simp only [BlockSearch.Search.pivots, Finset.mem_filter, Finset.mem_univ, true_and,
        BlockSearch.Search.raises, q, mkSearch, hs_ask]
      have hf_false : f xf = false := by
        simp only [f, decide_eq_false_iff_not]; exact hbad.2
      have hf_true : f (Function.update xf ⟨blockOf u, hnotP⟩ 0) = true := by
        simp only [f, decide_eq_true_eq]
        have hupd_eq : combineBlocks Past xp (Function.update xf ⟨blockOf u, hnotP⟩ 0) =
            Function.update (combineBlocks Past xp xf) (blockOf u) 0 := by
          funext b'
          unfold combineBlocks
          by_cases hbP' : b' ∈ Past
          · have hne : b' ≠ blockOf u := fun heq => hnotP (heq ▸ hbP')
            simp [hbP', Function.update_of_ne hne]
          · by_cases hbe : b' = blockOf u
            · subst hbe; simp [hbP']
            · have hne' : (⟨b', hbP'⟩ : Fresh) ≠ ⟨blockOf u, hnotP⟩ :=
                fun heq => hbe (congrArg Subtype.val heq)
              simp [hbP', Function.update_of_ne hbe, Function.update_of_ne hne']
        rw [hupd_eq]
        refine ⟨u, ⟨P, hPne, hPhd, hPlast, fun w hw => ⟨(hPcond w hw).1, ?_⟩, hPch⟩, by simp⟩
        have hw_col : boxTraj ext ((stateToBlocks r col).symm (combineBlocks Past xp xf)) ω K_T w = col := by
          have h1 := (hPcond w hw).2.2
          rw [hfill_agree xf M w (hPcond w hw).2.1] at h1
          simpa [snapColor] using h1
        simpa [snapColor] using boxTraj_col_mono ext col ω K_T (combineBlocks Past xp xf) (blockOf u) w hw_col
      simp [hf_false, hf_true]
    -- Inject `extBlocks` into `q.pivots f xf`!
    have hinj_card : extBlocks.card ≤ (q.pivots f xf).card := by
      choose tf htf_mem htf_ask using fun (b : {b // b ∈ extBlocks}) => hbl_piv b.1 b.2
      let g : {b // b ∈ extBlocks} → Fin M := tf
      have hg_inj : Function.Injective g := by
        intro a b hab
        dsimp only [g] at hab
        have h1 := htf_ask a
        have h2 := htf_ask b
        rw [hab] at h1
        have h3 := Option.some.inj (h1.symm.trans h2)
        exact Subtype.ext (congrArg (Subtype.val : Fresh → BlockIdx r) h3)
      have hsub : Finset.univ.image g ⊆ q.pivots f xf := by
        intro t ht
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
        exact htf_mem a
      calc extBlocks.card = Fintype.card {b // b ∈ extBlocks} := (Fintype.card_coe extBlocks).symm
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ (q.pivots f xf).card := Finset.card_le_card hsub
    exact hcard_bl.trans hinj_card
  exact q.stage_bound hf_inc A (k / 4) hmany

/-! ## 5. Iterating 40 concentric stages & proving `exists_H : HypH` -/

open scoped Classical in
/-- Set of block inputs satisfying `stageBad` on the first `j` concentric shells `i * step_d` (`1 ≤ i ≤ j`). -/
noncomputable def stageBadSet {r K₀ : ℕ} (ext col : Bool)
    (ω : Fin K₀ → Box (2 * r) → Bool) (K_T : ℕ) (x : Box (2 * r)) (step_d j : ℕ) :
    Finset (BlockSearch.Input (BlockIdx r)) :=
  (Finset.univ : Finset (BlockSearch.Input (BlockIdx r))).filter
    (fun X => ∀ i : ℕ, 1 ≤ i → i ≤ j → stageBad ext col ω K_T x (i * step_d) X)

open scoped Classical in
/-- Iterating `single_stage_bound` across `B` concentric shells `d_i = i * step_d` (`1 ≤ i ≤ B`):
if `D + 2 + k ≤ step_d` and `1 ≤ k / 4`, then the fraction of `X : Input (BlockIdx r)` in
`stageBadSet ... B` has `((|Bad| / |Input|)^2) ≤ (15 * M / (2 * (k / 4))^2)^B`! -/
lemma multi_stage_bound {r K₀ K_T D : ℕ} (ext col : Bool) (hKT : K_T ≤ K₀)
    (ω : Fin K₀ → Box (2 * r) → Bool)
    (hnoD : ∀ u : Box (2 * r), ¬ HasChronoFwd (boxGraph (2 * r)) K_T D
      (fun t w => ω ⟨t.rev.val, by omega⟩ w) u)
    (x : Box (2 * r)) (step_d k : ℕ)
    (hgap : D + 2 + k ≤ step_d) (hk4 : 0 < k / 4) (B : ℕ) :
    let M : ℕ := (4 * (D + 3) * (2 * (B * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1
    (((stageBadSet ext col ω K_T x step_d B).card : ℝ) /
      (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) ^ 2 ≤
      ((15 * (M : ℝ)) / ((2 * ((k / 4 : ℕ) : ℝ)) ^ 2)) ^ B := by
  -- Prove a clean induction on `j ≤ B` with a FIXED budget `M_max = M(B)`!
  let M_max : ℕ := (4 * (D + 3) * (2 * (B * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1
  let ρ : ℝ := (15 * (M_max : ℝ)) / ((2 * ((k / 4 : ℕ) : ℝ)) ^ 2)
  have hρ_nonneg : 0 ≤ ρ := by positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hind : ∀ j : ℕ, j ≤ B →
      (((stageBadSet ext col ω K_T x step_d j).card : ℝ) /
        (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) ^ 2 ≤ ρ ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [pow_zero]
      have hle : ((stageBadSet ext col ω K_T x step_d 0).card : ℝ) ≤
          (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ) := by
        exact_mod_cast Finset.card_le_univ _
      have hdiv : ((stageBadSet ext col ω K_T x step_d 0).card : ℝ) /
          (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ) ≤ 1 :=
        (div_le_one hcard_pos).mpr hle
      nlinarith [div_nonneg (Nat.cast_nonneg (stageBadSet ext col ω K_T x step_d 0).card) hcard_pos.le]
    | succ j ih =>
      intro hjB
      let Past := blocksTouching x (j * step_d + D)
      let Fresh := {b : BlockIdx r // b ∉ Past}
      let eSplit : BlockSearch.Input (BlockIdx r) ≃
          BlockSearch.Input {b // b ∈ Past} × BlockSearch.Input Fresh :=
        { toFun := fun X => (fun b => X b.1, fun b => X b.1)
          invFun := fun p => combineBlocks Past p.1 p.2
          left_inv := fun X => by funext b; unfold combineBlocks; by_cases h : b ∈ Past <;> simp [h]
          right_inv := fun ⟨xp, xf⟩ => by ext ⟨b, hb⟩ <;> simp [combineBlocks, hb] }
      have hBad_j_past : ∀ (xp : BlockSearch.Input {b // b ∈ Past})
          (xf₁ xf₂ : BlockSearch.Input Fresh),
          (∀ i, 1 ≤ i → i ≤ j → stageBad ext col ω K_T x (i * step_d) (combineBlocks Past xp xf₁)) →
          (∀ i, 1 ≤ i → i ≤ j → stageBad ext col ω K_T x (i * step_d) (combineBlocks Past xp xf₂)) := by
        intro xp xf₁ xf₂ h1 i hi1 hi2
        have hsnap_eq : ∀ u : Box (2 * r), boxDist u x ≤ i * step_d →
            snapColor ext col ω K_T (combineBlocks Past xp xf₁) u =
            snapColor ext col ω K_T (combineBlocks Past xp xf₂) u := by
          intro u hu
          have hbox : boxTraj ext ((stateToBlocks r col).symm (combineBlocks Past xp xf₁)) ω K_T u =
              boxTraj ext ((stateToBlocks r col).symm (combineBlocks Past xp xf₂)) ω K_T u := by
            by_contra hne
            have hbit : ∀ w : Box (2 * r), boxDist w u ≤ D →
                (stateToBlocks r col).symm (combineBlocks Past xp xf₁) w =
                (stateToBlocks r col).symm (combineBlocks Past xp xf₂) w := by
              intro w hw
              dsimp only [stateToBlocks]
              have htri := boxDist_triangle w u x
              have hbm : blockOf w ∈ Past :=
                Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by have : i * step_d ≤ j * step_d := Nat.mul_le_mul_right step_d hi2; omega⟩, rfl⟩
              simp [combineBlocks, hbm]
            obtain ⟨S, hS, dirs, _, hwalk⟩ :=
              disagree_init_implies_chrono_fwd ext hKT ω D K_T le_rfl _ _ u hbit hne
            exact hnoD u ⟨S, hS, dirs, hwalk⟩
          simp [snapColor, hbox]
        have hblock_eq : ∀ u : Box (2 * r), boxDist u x ≤ i * step_d →
            combineBlocks Past xp xf₁ (blockOf u) = combineBlocks Past xp xf₂ (blockOf u) := by
          intro u hu
          have hbm : blockOf u ∈ Past :=
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by have : i * step_d ≤ j * step_d := Nat.mul_le_mul_right step_d hi2; omega⟩, rfl⟩
          simp [combineBlocks, hbm]
        have hreach_iff : ∀ u,
            snapReach ext col ω K_T x (i * step_d) (combineBlocks Past xp xf₁) u ↔
            snapReach ext col ω K_T x (i * step_d) (combineBlocks Past xp xf₂) u := by
          intro u; unfold snapReach
          constructor
          · rintro ⟨P, hPne, h1', h2', h3', h4'⟩
            exact ⟨P, hPne, h1', h2', fun w hw => ⟨(h3' w hw).1,
              by rw [← hsnap_eq w (h3' w hw).1]; exact (h3' w hw).2⟩, h4'⟩
          · rintro ⟨P, hPne, h1', h2', h3', h4'⟩
            exact ⟨P, hPne, h1', h2', fun w hw => ⟨(h3' w hw).1,
              by rw [hsnap_eq w (h3' w hw).1]; exact (h3' w hw).2⟩, h4'⟩
        obtain ⟨⟨u, hu_r, hu_d⟩, hnohit⟩ := h1 i hi1 hi2
        refine ⟨⟨u, (hreach_iff u).mp hu_r, hu_d⟩, fun ⟨w, hw_r, hw_z⟩ => hnohit ?_⟩
        have hw_dist : boxDist w x ≤ i * step_d := by
          obtain ⟨P, hPne, _, hPlast, hPcond, _⟩ := hw_r
          exact (hPcond w (hPlast ▸ List.getLast_mem hPne)).1
        exact ⟨w, (hreach_iff w).mpr hw_r, by rw [hblock_eq w hw_dist]; exact hw_z⟩
      let PastGood : Finset (BlockSearch.Input {b // b ∈ Past}) :=
        Finset.univ.filter (fun xp =>
          ∀ xf : BlockSearch.Input Fresh,
            ∀ i, 1 ≤ i → i ≤ j → stageBad ext col ω K_T x (i * step_d) (combineBlocks Past xp xf))
      have hBad_j_card : ((stageBadSet ext col ω K_T x step_d j).card : ℝ) =
          (PastGood.card : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ) := by
        have hbij : (stageBadSet ext col ω K_T x step_d j).card =
            (PastGood ×ˢ (Finset.univ : Finset (BlockSearch.Input Fresh))).card := by
          refine Finset.card_bij (fun X _ => eSplit X) ?_ (fun _ _ _ _ h => eSplit.injective h) ?_
          · intro X hX
            have hX' := (Finset.mem_filter.mp hX).2
            refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun xf => ?_⟩,
              Finset.mem_univ _⟩
            have hXeq : combineBlocks Past (eSplit X).1 (eSplit X).2 = X := eSplit.left_inv X
            exact hBad_j_past (eSplit X).1 (eSplit X).2 xf (by rwa [hXeq])
          · rintro ⟨xp, xf⟩ hmem
            have hxp := (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
            exact ⟨combineBlocks Past xp xf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp xf⟩,
              eSplit.right_inv (xp, xf)⟩
        rw [hbij, Finset.card_product, Finset.card_univ]; push_cast; rfl
      let A_of (xp : BlockSearch.Input {b // b ∈ Past}) : Finset (BlockSearch.Input Fresh) :=
        Finset.univ.filter (fun xf => stageBad ext col ω K_T x ((j + 1) * step_d) (combineBlocks Past xp xf))
      have hBad_succ_le : ((stageBadSet ext col ω K_T x step_d (j + 1)).card : ℝ) ≤
          ∑ xp ∈ PastGood, ((A_of xp).card : ℝ) := by
        have hnat : (stageBadSet ext col ω K_T x step_d (j + 1)).card ≤ (PastGood.sigma A_of).card := by
          refine Finset.card_le_card_of_injOn (fun X => ⟨(eSplit X).1, (eSplit X).2⟩) ?_ ?_
          · intro X hX
            have hX' := (Finset.mem_filter.mp hX).2
            have hXeq : combineBlocks Past (eSplit X).1 (eSplit X).2 = X := eSplit.left_inv X
            refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun xf =>
              hBad_j_past (eSplit X).1 (eSplit X).2 xf (by rw [hXeq]; exact fun i h1 h2 => hX' i h1 (by omega))⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hXeq]; exact hX' (j + 1) (by omega) le_rfl⟩⟩
          · intro X₁ _ X₂ _ heq
            have h1 : (eSplit X₁).1 = (eSplit X₂).1 := congrArg Sigma.fst heq
            have h2 : (eSplit X₁).2 = (eSplit X₂).2 := by
              simpa using eq_of_heq (Sigma.mk.inj_iff.mp heq).2
            exact eSplit.injective (Prod.ext h1 h2)
        rw [Finset.card_sigma] at hnat
        exact_mod_cast hnat
      have hA_bound : ∀ xp : BlockSearch.Input {b // b ∈ Past},
          ((A_of xp).card : ℝ) ≤ Real.sqrt ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ) := by
        intro xp
        have hsb := single_stage_bound ext col hKT ω hnoD x
          (d_lo := j * step_d) (d_hi := (j + 1) * step_d) (k := k)
          (by rw [Nat.succ_mul]; omega) xp
        have hM_nat : (4 * (D + 3) * (2 * ((j + 1) * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 ≤
            M_max := by
          dsimp only [M_max]
          have h1 : (j + 1) * step_d ≤ B * step_d := Nat.mul_le_mul_right step_d hjB
          have h2 : 2 * ((j + 1) * step_d) + 1 ≤ 2 * (B * step_d) + 1 := by omega
          have h3 : 4 * (D + 3) * (2 * ((j + 1) * step_d) + 1) + 4 * k ≤
              4 * (D + 3) * (2 * (B * step_d) + 1) + 4 * k :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h3) 1
        have hM_le : (((4 * (D + 3) * (2 * ((j + 1) * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 : ℕ) : ℝ) ≤
            (M_max : ℝ) := by exact_mod_cast hM_nat
        have hdenom_pos : (0 : ℝ) < (2 * ((k / 4 : ℕ) : ℝ)) ^ 2 := by
          have : (0 : ℝ) < ((k / 4 : ℕ) : ℝ) := Nat.cast_pos.mpr hk4
          positivity
        have hsq : ((A_of xp).card : ℝ) ^ 2 ≤ ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 := by
          have h1 : (2 * ((k / 4 : ℕ) : ℝ)) ^ 2 * ((A_of xp).card : ℝ) ^ 2 ≤
              15 * (M_max : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 := by
            calc
              (2 * ((k / 4 : ℕ) : ℝ)) ^ 2 * ((A_of xp).card : ℝ) ^ 2
                  = (2 * ((k / 4 : ℕ) : ℝ) * ((A_of xp).card : ℝ)) ^ 2 := by ring
              _ ≤ 15 * (((4 * (D + 3) * (2 * ((j + 1) * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 : ℕ) : ℝ) *
                    (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 := hsb
              _ ≤ 15 * (M_max : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact mul_le_mul_of_nonneg_left hM_le (by norm_num)
          rw [show ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2 =
              (15 * (M_max : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ) ^ 2) /
              (2 * ((k / 4 : ℕ) : ℝ)) ^ 2 by dsimp only [ρ]; ring]
          exact (le_div_iff₀' hdenom_pos).mpr h1
        have hsq2 : ((A_of xp).card : ℝ) ^ 2 ≤
            (Real.sqrt ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hρ_nonneg]; exact hsq
        exact le_of_sq_le_sq hsq2 (by positivity)
      have hstep_le : ((stageBadSet ext col ω K_T x step_d (j + 1)).card : ℝ) ≤
          Real.sqrt ρ * ((stageBadSet ext col ω K_T x step_d j).card : ℝ) := by
        calc
          _ ≤ ∑ xp ∈ PastGood, ((A_of xp).card : ℝ) := hBad_succ_le
          _ ≤ ∑ _xp ∈ PastGood, (Real.sqrt ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ)) :=
                Finset.sum_le_sum (fun xp _ => hA_bound xp)
          _ = (PastGood.card : ℝ) * (Real.sqrt ρ * (Fintype.card (BlockSearch.Input Fresh) : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = Real.sqrt ρ * ((PastGood.card : ℝ) * (Fintype.card (BlockSearch.Input Fresh) : ℝ)) := by ring
          _ = Real.sqrt ρ * ((stageBadSet ext col ω K_T x step_d j).card : ℝ) := by rw [← hBad_j_card]
      have hdiv_le : ((stageBadSet ext col ω K_T x step_d (j + 1)).card : ℝ) /
            (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ) ≤
          Real.sqrt ρ * (((stageBadSet ext col ω K_T x step_d j).card : ℝ) /
            (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hstep_le hcard_pos.le
      have hih := ih (by omega)
      calc
        (((stageBadSet ext col ω K_T x step_d (j + 1)).card : ℝ) /
            (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) ^ 2
            ≤ (Real.sqrt ρ * (((stageBadSet ext col ω K_T x step_d j).card : ℝ) /
                (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hdiv_le 2
        _ = ρ * (((stageBadSet ext col ω K_T x step_d j).card : ℝ) /
              (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hρ_nonneg]
        _ ≤ ρ * ρ ^ j := mul_le_mul_of_nonneg_left hih hρ_nonneg
        _ = ρ ^ (j + 1) := by rw [pow_succ']
  exact hind B le_rfl

/-- Elementary generalized factorial bound: for `M ≥ 0`, `α > 0`, `D : ℕ`,
`M^D / D! ≤ α^(-D) * exp (α * M)`. -/
lemma pow_div_factorial_le_exp_scale {M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (D : ℕ) :
    M ^ D / (Nat.factorial D : ℝ) ≤ (α⁻¹) ^ D * Real.exp (α * M) := by
  have h1 : (α * M) ^ D / (Nat.factorial D : ℝ) ≤ Real.exp (α * M) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ α * M) (D + 1)
    exact (Finset.single_le_sum (f := fun i => (α * M) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self D))).trans hsum
  have hpow : M ^ D = (α⁻¹) ^ D * (α * M) ^ D := by
    rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  rw [hpow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- `(1 - p)^K ≤ exp (-(K * p))` for `0 ≤ p ≤ 1`. -/
lemma one_sub_pow_le_exp' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    (1 - p) ^ K ≤ Real.exp (-((K : ℝ) * p)) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have h2 := pow_le_pow_left₀ (by linarith) h1 K
  rw [← Real.exp_nat_mul] at h2
  simpa [mul_neg] using h2

private def clkC1 {r K₀ : ℕ} (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  ¬ NoCollision ω

private def clkC2 {r K₀ : ℕ} (K_T : ℕ) (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  ∃ u : Box (2 * r), ∀ t : Fin K₀, t.val < K_T → ω t u = false

private def clkC3 {r K₀ : ℕ} (K_T K_H K_Δ : ℕ) (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  (∃ u : Box (2 * r), ∀ t : Fin K₀, K_H ≤ t.val → ω t u = false) ∨
  (∃ u : Box (2 * r), ∃ j : Fin ((K_H - K_T) / K_Δ + 1),
    ∀ t : Fin K₀, K_T + j.val * K_Δ ≤ t.val → t.val < K_T + (j.val + 1) * K_Δ → ω t u = false)

private def clkC4 {r K₀ : ℕ} (K_T D : ℕ) (hKT : K_T ≤ K₀) (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D
    (fun t w => ω ⟨t.rev.val, by omega⟩ w) u

private def clkC5 {r K₀ : ℕ} (K_H : ℕ) (hKH : K_H ≤ K₀) (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  ∃ u : Box (2 * r), inCenter r u ∧ HasChronoFwd (boxGraph (2 * r)) K_H (r / 2)
    (fun t w => ω ⟨t.rev.val, by omega⟩ w) u

private def badClk {r K₀ : ℕ} (K_T K_H K_Δ D : ℕ) (hKT : K_T ≤ K₀) (hKH : K_H ≤ K₀)
    (ω : Fin K₀ → Box (2 * r) → Bool) : Prop :=
  clkC1 ω ∨ clkC2 K_T ω ∨ clkC3 K_T K_H K_Δ ω ∨ clkC4 K_T D hKT ω ∨ clkC5 K_H hKH ω

open scoped Classical in
private lemma exists_H_det_good {q m r L step_d D K₀ K_T K_H : ℕ} {H_real p : ℝ}
    (hm_eq : m = 40 * q) (hr_eq : r = 2 * m ^ 12) (hL_eq : L = m ^ 5)
    (hstep_eq : step_d = L / 40) (hHr_eq : H_real = (r : ℝ) / 100)
    (hm_ge : 4000 ≤ m) (hr_even : Even r) (hp0 : 0 < p)
    (hKTp_le : (K_T : ℝ) * p ≤ (m : ℝ)) (hKHp_ge : H_real - 1 ≤ (K_H : ℝ) * p)
    (hKT_le_KH : K_T ≤ K_H) (hKH_le_K₀ : K_H ≤ K₀) (hKΔ_pos : 0 < K_T)
    (s : Box (2 * r) → Bool) (ω : Fin K₀ → Box (2 * r) → Bool)
    (hgood_clk : ¬ badClk K_T K_H K_T D (hKT_le_KH.trans hKH_le_K₀) hKH_le_K₀ ω)
    (hnot_good : ¬ isGoodBox r K₀ s ω) :
    ∃ (ext col : Bool) (x : Box (2 * r)),
      ∀ i : ℕ, 1 ≤ i → i ≤ 40 →
        stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s) := by
    let K_Δ : ℕ := K_T
    let nGrid : ℕ := (K_H - K_T) / K_Δ + 1
    have hnc : NoCollision ω := by
      by_contra h; exact hgood_clk (Or.inl h)
    have hallT : ∀ u : Box (2 * r), ∃ (t₀ : ℕ) (_ht₀ : t₀ < K_T), ω ⟨t₀, by omega⟩ u = true := by
      intro u
      by_contra h; push Not at h
      exact hgood_clk (Or.inr (Or.inl ⟨u, fun t ht => Bool.eq_false_iff.mpr (h t.val ht)⟩))
    have hallH : ∀ u : Box (2 * r), ∃ t : ℕ, K_H ≤ t ∧ ∃ ht : t < K₀, ω ⟨t, ht⟩ u = true := by
      intro u
      by_contra h; push Not at h
      exact hgood_clk (Or.inr (Or.inr (Or.inl (Or.inl ⟨u, fun t ht => Bool.eq_false_iff.mpr (h t.val ht t.isLt)⟩))))
    have hgrid : ∀ u : Box (2 * r), ∀ t1 t2 : ℕ, K_T ≤ t1 → t1 + 2 * K_Δ ≤ t2 → (ht2 : t2 ≤ K_H) →
        ∃ t : ℕ, t1 ≤ t ∧ ∃ ht : t < t2, ω ⟨t, by omega⟩ u = true := by
      intro u t1 t2 h1 h2 h3
      -- Pick grid index `j = (t1 - K_T) / K_Δ + 1`: then `[K_T + j * K_Δ, K_T + (j+1) * K_Δ) ⊆ [t1, t2)`!
      let j := (t1 - K_T) / K_Δ + 1
      have hj_lt : j < nGrid := by
        dsimp only [j, nGrid, K_Δ]
        have hlt1 : (t1 - K_T) + K_T < K_H - K_T + K_T := by omega
        have hdiv : (t1 - K_T) / K_T < (K_H - K_T) / K_T := by
          have : t1 - K_T + K_T ≤ K_H - K_T := by omega
          have hq := Nat.div_le_div_right (c := K_T) this
          rw [Nat.add_div_right _ hKΔ_pos] at hq; omega
        omega
      have hlo : t1 ≤ K_T + j * K_Δ := by
        dsimp only [j, K_Δ]
        have hdm := Nat.div_add_mod (t1 - K_T) K_T
        rw [Nat.mul_comm] at hdm
        have hmod := Nat.mod_lt (t1 - K_T) hKΔ_pos
        rw [Nat.add_mul, one_mul]; omega
      have hhi : K_T + (j + 1) * K_Δ ≤ t2 := by
        dsimp only [j, K_Δ]
        have hdm := Nat.div_add_mod (t1 - K_T) K_T
        rw [Nat.mul_comm] at hdm
        rw [Nat.add_mul, Nat.add_mul, one_mul]; omega
      by_contra hno; push Not at hno
      apply hgood_clk; right; right; left; right
      refine ⟨u, ⟨j, hj_lt⟩, fun t ht1 ht2 => ?_⟩
      dsimp only [K_Δ] at ht1 ht2 hlo hhi
      exact Bool.eq_false_iff.mpr (hno t.val (by omega) (by omega))
    -- Center agrees at `K_H` because `¬ clkC5 ω`!
    have hcenter_KH : ∀ u : Box (2 * r), inCenter r u →
        boxTraj false s ω K_H u = boxTraj true s ω K_H u := by
      intro u hu
      by_contra hne
      have hx1 : r / 2 ≤ u.1.val := hu.1
      have hx2 : u.1.val + r / 2 < 2 * r := by obtain ⟨k', hk'⟩ := hr_even; have := hu.2.1; omega
      have hy1 : r / 2 ≤ u.2.val := hu.2.2.1
      have hy2 : u.2.val + r / 2 < 2 * r := by obtain ⟨k', hk'⟩ := hr_even; have := hu.2.2.2; omega
      obtain ⟨S, hS, dirs, _, hwalk⟩ :=
        center_ext_disagree_implies_chrono_fwd hKH_le_K₀ s ω (r / 2) K_H le_rfl u hx1 hx2 hy1 hy2 hne
      exact hgood_clk (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, S, hS, dirs, hwalk⟩))))
    -- Therefore some `ext ∈ Bool` MUST have a late flip at some `t₀ ∈ [K_H, K₀)`!
    have hex_late : ∃ (ext : Bool) (t₀ : ℕ) (v₀ : Box (2 * r)),
        K_H ≤ t₀ ∧ t₀ < K₀ ∧ boxTraj ext s ω (t₀ + 1) v₀ ≠ boxTraj ext s ω t₀ v₀ := by
      by_contra hno
      push Not at hno
      apply hnot_good
      have hf0 := frozen_of_no_late_flips false s ω hKH_le_K₀ hallH (fun t ht1 ht2 u => hno false t u ht1 ht2)
      have hf1 := frozen_of_no_late_flips true s ω hKH_le_K₀ hallH (fun t ht1 ht2 u => hno true t u ht1 ht2)
      have hconst : ∀ ext, boxTraj ext s ω K₀ = boxTraj ext s ω K_H := by
        intro ext
        have hstep : ∀ t, K_H ≤ t → t ≤ K₀ → boxTraj ext s ω t = boxTraj ext s ω K_H := by
          intro t ht1 ht2
          induction t, ht1 using Nat.le_induction with
          | base => rfl
          | succ t ht ih => funext u; rw [hno ext t u ht (by omega), ih (by omega)]
        exact hstep K₀ hKH_le_K₀ le_rfl
      have htr : ∀ ext, execFin (boxGraph (2 * r)) ext s ω = boxTraj ext s ω K₀ := fun ext => by
        unfold boxTraj execFin; rw [List.take_of_length_le (by simp)]
      refine ⟨by rw [htr false]; exact hf0, by rw [htr true]; exact hf1, fun u hu => ?_⟩
      rw [htr false, htr true, hconst false, hconst true]
      exact hcenter_KH u hu
    obtain ⟨ext, t₀, v₀, ht₀1, ht₀2, hflip₀⟩ := hex_late
    -- Verify `(2 * L + 1)^2 * (2 * K_Δ) ≤ K_H - K_T`!
    have hbig : (2 * L + 1) ^ 2 * (2 * K_Δ) ≤ K_H - K_T := by
      have hL_le : (2 * (L : ℝ) + 1) ^ 2 * (2 * (K_Δ : ℝ) * p) ≤ ((K_H : ℝ) - (K_T : ℝ)) * p := by
        have h1 : (2 * (L : ℝ) + 1) ^ 2 ≤ 5 * ((m : ℝ) ^ 10) := by
          rw [hL_eq]; push_cast
          have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
          have h5 : (4000 : ℝ) ≤ (m : ℝ) ^ 5 := le_trans hm1 (le_self_pow₀ (by linarith) (by norm_num))
          nlinarith
        have h2 : 2 * (K_Δ : ℝ) * p ≤ 2 * (m : ℝ) := by linarith [hKTp_le]
        have h3 : (2 * (L : ℝ) + 1) ^ 2 * (2 * (K_Δ : ℝ) * p) ≤ 10 * (m : ℝ) ^ 11 := by nlinarith
        have h4 : 10 * (m : ℝ) ^ 11 ≤ H_real - 1 - (m : ℝ) := by
          rw [hHr_eq, hr_eq]; push_cast
          have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
          have h11 : (m : ℝ) ≤ (m : ℝ) ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
          have h12 : (m : ℝ) ^ 12 = (m : ℝ) * (m : ℝ) ^ 11 := by ring
          nlinarith
        linarith [hKHp_ge, hKTp_le]
      have hreal : (((2 * L + 1) ^ 2 * (2 * K_Δ) : ℕ) : ℝ) ≤ ((K_H - K_T : ℕ) : ℝ) := by
        rw [Nat.cast_sub hKT_le_KH]
        have hmul : (((2 * L + 1) ^ 2 * (2 * K_Δ) : ℕ) : ℝ) * p ≤ ((K_H : ℝ) - (K_T : ℝ)) * p := by
          have hcast : (((2 * L + 1) ^ 2 * (2 * K_Δ) : ℕ) : ℝ) * p =
              (2 * (L : ℝ) + 1) ^ 2 * (2 * (K_Δ : ℝ) * p) := by push_cast; ring
          rw [hcast]; exact hL_le
        exact le_of_mul_le_mul_right hmul hp0
      exact_mod_cast hreal
    obtain ⟨x, col, ⟨P_full, hPne, hPhd, hPlast_d, hPcond, hPch⟩, hno_anc⟩ :=
      late_flip_forces_unanchored_path ext s ω hnc hKT_le_KH hKH_le_K₀ hKΔ_pos
        (by rw [hL_eq]; positivity) hbig hallT hgrid ht₀1 ht₀2 hflip₀
    refine ⟨ext, col, x, fun i hi1 hi40 => ?_⟩
    have h40_eq : 40 * step_d = L := by
      rw [hstep_eq, hL_eq, hm_eq]
      have : 40 ∣ (40 * q) ^ 5 := dvd_pow (dvd_mul_right 40 q) (by norm_num)
      exact Nat.mul_div_cancel' this
    have hi_le_L : i * step_d ≤ L := by
      rw [← h40_eq]; exact Nat.mul_le_mul_right step_d hi40
    -- Take prefix of `P_full` hitting distance `i * step_d`, and show no anchor in `U(x, i * step_d)`!
    constructor
    · have hex_j : ∃ j : ℕ, ∃ hj : j < P_full.length, i * step_d ≤ boxDist (P_full[j]'hj) x := by
        refine ⟨P_full.length - 1, by have := List.length_pos_of_ne_nil hPne; omega, ?_⟩
        rw [← List.getLast_eq_getElem hPne, hPlast_d]; exact hi_le_L
      let j0 := Nat.find hex_j
      obtain ⟨hj0, hj0_ge⟩ := Nat.find_spec hex_j
      have hstep_pos : 0 < i * step_d := by
        have hsd : 0 < step_d := by
          rw [hstep_eq, hL_eq, hm_eq]; have : 40 ≤ (40 * q) ^ 5 := by
            have : 40 ≤ 40 * q := by omega
            exact le_trans this (le_self_pow₀ (by omega) (by norm_num))
          exact Nat.div_pos this (by norm_num)
        exact Nat.mul_pos (by omega) hsd
      have hj0_pos : 0 < j0 := by
        by_contra h0; have : j0 = 0 := by omega
        have h0eq : P_full[j0]'hj0 = x := by simp only [this]; rw [← List.head_eq_getElem_zero hPne, hPhd]
        rw [h0eq, boxDist_self] at hj0_ge; omega
      have hj0_eq : boxDist (P_full[j0]'hj0) x = i * step_d := by
        have hj0_ge' : i * step_d ≤ boxDist (P_full[j0]'hj0) x := hj0_ge
        have hprev_lt : boxDist (P_full[j0 - 1]'(by omega)) x < i * step_d := by
          by_contra hge; push Not at hge
          exact Nat.find_min hex_j (show j0 - 1 < j0 by omega) ⟨by omega, hge⟩
        obtain ⟨dir, hdir⟩ := hPch (j0 - 1) (by omega)
        have hstep1 : boxDist (P_full[j0]'hj0) (P_full[j0 - 1]'(by omega)) = 1 := by
          rw [boxDist_symm]; convert boxDist_nbr hdir using 2; congr 1; omega
        have htri := boxDist_triangle (P_full[j0]'hj0) (P_full[j0 - 1]'(by omega)) x
        omega
      let Q := P_full.take (j0 + 1)
      have hQlen : Q.length = j0 + 1 := by simp [Q]; omega
      have hQne : Q ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen
      refine ⟨P_full[j0]'hj0, ⟨Q, hQne, ?_, ?_, ?_, ?_⟩, hj0_eq⟩
      · rw [List.head_eq_getElem_zero hQne, List.getElem_take, ← List.head_eq_getElem_zero hPne, hPhd]
      · rw [List.getLast_eq_getElem hQne]
        have : Q[Q.length - 1]'(by omega) = P_full[j0]'hj0 := by rw [List.getElem_take]; congr 1; omega
        exact this
      · intro w hw
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        rw [List.getElem_take]
        refine ⟨?_, ?_⟩
        · by_cases hjeq : j = j0
          · subst hjeq; exact hj0_eq.le
          · by_contra hgt; push Not at hgt
            exact Nat.find_min hex_j (show j < j0 by omega) ⟨by omega, hgt.le⟩
        · simp only [snapColor, decide_eq_true_eq, Equiv.symm_apply_apply]
          exact (hPcond _ (List.getElem_mem _)).2
      · intro j hj
        rw [List.getElem_take, List.getElem_take]
        exact hPch j (by omega)
    · rintro ⟨u, ⟨Q, hQne, hQhd, hQlast, hQcond, hQch⟩, hanc_z⟩
      have hu_in : u ∈ Q := hQlast ▸ List.getLast_mem hQne
      have hQcond' : ∀ w ∈ Q, boxDist w x ≤ L ∧ boxTraj ext s ω K_T w = col := by
        intro w hw
        refine ⟨(hQcond w hw).1.trans hi_le_L, ?_⟩
        simpa [snapColor, Equiv.symm_apply_apply] using (hQcond w hw).2
      have hanc_s : isAnchor s col u := by
        have h1 := (isAnchor_iff_block_zero col (stateToBlocks r col s) u).mpr hanc_z
        rwa [Equiv.symm_apply_apply] at h1
      exact hno_anc Q hQne hQhd hQcond' hQch u hu_in hanc_s

open scoped Classical in
private lemma exists_H_inner {q m r L step_d k D K₀ K_T K_H : ℕ}
    (hm_eq : m = 40 * q) (hr_eq : r = 2 * m ^ 12) (hL_eq : L = m ^ 5)
    (hstep_eq : step_d = L / 40) (hk_eq : k = step_d / 4) (hD_eq : D = 40 * m)
    (hm_ge : 4000 ≤ m) (hKT_le_KH : K_T ≤ K_H) (hKH_le_K₀ : K_H ≤ K₀)
    (hq_poly : (16 * (2 * (m : ℝ) ^ 12) ^ 2) ^ 2 * (10 ^ 14 / (m : ℝ) ^ 2) ^ 40 < (1 / 100 : ℝ) ^ 2)
    (ω : Fin K₀ → Box (2 * r) → Bool)
    (hgood_clk : ¬ badClk K_T K_H K_T D (hKT_le_KH.trans hKH_le_K₀) hKH_le_K₀ ω)
    (hdet_good : ∀ (s : Box (2 * r) → Bool) (ω : Fin K₀ → Box (2 * r) → Bool),
      ¬ badClk K_T K_H K_T D (hKT_le_KH.trans hKH_le_K₀) hKH_le_K₀ ω → ¬ isGoodBox r K₀ s ω →
      ∃ (ext col : Bool) (x : Box (2 * r)),
        ∀ i : ℕ, 1 ≤ i → i ≤ 40 →
          stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)) :
    (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
      (∑ s : Box (2 * r) → Bool, if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0) ≤ 1 / 100 := by
    have hnoD : ∀ u : Box (2 * r), ¬ HasChronoFwd (boxGraph (2 * r)) K_T D
        (fun t w => ω ⟨t.rev.val, by omega⟩ w) u :=
      fun u hu => hgood_clk (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu⟩))))
    -- Union bound over `(ext, col, x) : Bool × Bool × Box (2*r)`!
    have hunion : (∑ s : Box (2 * r) → Bool, if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0) ≤
        ∑ ext : Bool, ∑ col : Bool, ∑ x : Box (2 * r),
          ∑ s : Box (2 * r) → Bool,
            if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
            then (1 : ℝ) else 0 := by
      have hswap : ∀ s : Box (2 * r) → Bool,
          (if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0) ≤
          ∑ ext : Bool, ∑ col : Bool, ∑ x : Box (2 * r),
            if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
            then (1 : ℝ) else 0 := by
        intro s
        by_cases hng : ¬ isGoodBox r K₀ s ω
        · rw [if_pos hng]
          obtain ⟨ext, col, x, hst⟩ := hdet_good s ω hgood_clk hng
          let ind (e c : Bool) (y : Box (2 * r)) : ℝ :=
            if ∀ i, 1 ≤ i → i ≤ 40 → stageBad e c ω K_T y (i * step_d) (stateToBlocks r c s) then 1 else 0
          have hind_nn : ∀ e c y, 0 ≤ ind e c y := fun e c y => by dsimp only [ind]; split_ifs <;> norm_num
          have h1 : (1 : ℝ) ≤ ∑ x' : Box (2 * r), ind ext col x' := by
            calc (1 : ℝ) = ind ext col x := by dsimp only [ind]; rw [if_pos hst]
              _ ≤ _ := Finset.single_le_sum (f := fun x' => ind ext col x') (fun y _ => hind_nn ext col y) (Finset.mem_univ x)
          have h2 : (1 : ℝ) ≤ ∑ col' : Bool, ∑ x' : Box (2 * r), ind ext col' x' :=
            h1.trans (Finset.single_le_sum (f := fun col' => ∑ x' : Box (2 * r), ind ext col' x')
              (fun c _ => Finset.sum_nonneg (fun y _ => hind_nn ext c y)) (Finset.mem_univ col))
          exact h2.trans (Finset.single_le_sum
            (f := fun ext' => ∑ col' : Bool, ∑ x' : Box (2 * r), ind ext' col' x')
            (fun e _ => Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun y _ => hind_nn e c y)))
            (Finset.mem_univ ext))
        · rw [if_neg hng]
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
      calc
        _ ≤ ∑ s : Box (2 * r) → Bool, ∑ ext : Bool, ∑ col : Bool, ∑ x : Box (2 * r),
              if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
              then (1 : ℝ) else 0 := Finset.sum_le_sum (fun s _ => hswap s)
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro ext _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro col _
          exact Finset.sum_comm
    -- For each `(ext, col, x)`, `multi_stage_bound` bounds the fraction by `sqrt ((10^14 / m^2)^40)`!
    have hgap : D + 2 + k ≤ step_d := by
      have hm1 : 4000 ≤ m := hm_ge
      have h40 : 40 * step_d = m ^ 5 := by
        rw [hstep_eq, hL_eq, hm_eq]; exact Nat.mul_div_cancel' (dvd_pow (dvd_mul_right 40 q) (by norm_num))
      have hk_le : 4 * k ≤ step_d := by rw [hk_eq]; exact Nat.mul_div_le step_d 4
      have hm5 : 4000 * m ≤ m ^ 5 := by
        have h4 : 4000 ≤ m ^ 4 := le_trans hm1 (le_self_pow₀ (by omega) (by norm_num))
        calc 4000 * m ≤ m ^ 4 * m := Nat.mul_le_mul_right m h4
          _ = m ^ 5 := by ring
      rw [hD_eq]; omega
    have hk4 : 0 < k / 4 := by
      have h40 : 40 * step_d = m ^ 5 := by
        rw [hstep_eq, hL_eq, hm_eq]; exact Nat.mul_div_cancel' (dvd_pow (dvd_mul_right 40 q) (by norm_num))
      have h160 : 640 ≤ m ^ 5 := by
        have : 4000 ≤ m ^ 5 := le_trans hm_ge (le_self_pow₀ (by omega) (by norm_num)); omega
      rw [hk_eq]; omega
    let perBound : ℝ := Real.sqrt (((10 ^ 14 : ℝ) / ((m : ℝ) ^ 2)) ^ 40)
    have hsingle : ∀ (ext col : Bool) (x : Box (2 * r)),
        (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
          (∑ s : Box (2 * r) → Bool,
            if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
            then (1 : ℝ) else 0) ≤ perBound := by
      intro ext col x
      have hcard_eq : Fintype.card (Box (2 * r) → Bool) = Fintype.card (BlockSearch.Input (BlockIdx r)) :=
        Fintype.card_congr (stateToBlocks r col)
      have hsum_eq : (∑ s : Box (2 * r) → Bool,
            if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
            then (1 : ℝ) else 0) =
          ((stageBadSet ext col ω K_T x step_d 40).card : ℝ) := by
        rw [← Equiv.sum_comp (stateToBlocks r col).symm]
        simp_rw [Equiv.apply_symm_apply]
        unfold stageBadSet
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro X _; split_ifs <;> simp
      rw [hcard_eq, hsum_eq, ← div_eq_inv_mul]
      have hms := multi_stage_bound ext col (hKT_le_KH.trans hKH_le_K₀) ω hnoD x step_d k hgap hk4 40
      -- Show `15 * M / (2 * (k / 4))^2 ≤ 10^14 / m^2`!
      have hratio_le :
          (15 * (((4 * (D + 3) * (2 * (40 * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 : ℕ) : ℝ)) /
            ((2 * ((k / 4 : ℕ) : ℝ)) ^ 2) ≤ (10 ^ 14 : ℝ) / ((m : ℝ) ^ 2) := by
        have h40 : 40 * step_d = m ^ 5 := by
          rw [hstep_eq, hL_eq, hm_eq]; exact Nat.mul_div_cancel' (dvd_pow (dvd_mul_right 40 q) (by norm_num))
        have h640 : 640 * (k / 4) = m ^ 5 := by
          rw [hk_eq, hstep_eq, hL_eq, hm_eq]
          have hd : 640 ∣ (40 * q) ^ 5 := by
            have h1 : (40 * q) ^ 5 = 40 ^ 5 * q ^ 5 := mul_pow 40 q 5
            rw [h1]; exact dvd_mul_of_dvd_left (by norm_num) _
          have hdiv : (40 * q) ^ 5 / 40 / 4 / 4 = (40 * q) ^ 5 / 640 := by
            rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
          rw [hdiv]; exact Nat.mul_div_cancel' hd
        have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        have hM_le : (((4 * (D + 3) * (2 * (40 * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 : ℕ) : ℝ) ≤
            (10 ^ 7 : ℝ) * (m : ℝ) ^ 8 := by
          have hk_le : 4 * k ≤ m ^ 5 := by
            have := Nat.mul_div_le step_d 4; rw [hk_eq]; omega
          have hnat : (4 * (D + 3) * (2 * (40 * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 ≤
              10 ^ 7 * m ^ 8 := by
            rw [h40, hD_eq]
            have hm5 : 1 ≤ m ^ 5 := Nat.one_le_pow 5 m (by omega)
            have h1 : 4 * (40 * m + 3) ≤ 161 * m := by omega
            have h2 : 2 * m ^ 5 + 1 ≤ 3 * m ^ 5 := by omega
            have h3 : 4 * (40 * m + 3) * (2 * m ^ 5 + 1) + 4 * k ≤ 484 * m ^ 6 := by
              have hmul := Nat.mul_le_mul h1 h2
              have : m ^ 5 ≤ m ^ 6 := by
                rw [show m ^ 6 = m * m ^ 5 by ring]; exact Nat.le_mul_of_pos_left _ (by omega)
              have : 161 * m * (3 * m ^ 5) = 483 * m ^ 6 := by ring
              omega
            have h4 : (2 * (40 * m) + 1) ^ 2 ≤ 6561 * m ^ 2 := by
              have h81 : 2 * (40 * m) + 1 ≤ 81 * m := by omega
              calc (2 * (40 * m) + 1) ^ 2 ≤ (81 * m) ^ 2 := Nat.pow_le_pow_left h81 2
                _ = 6561 * m ^ 2 := by ring
            have h5 : (4 * (40 * m + 3) * (2 * m ^ 5 + 1) + 4 * k) * (2 * (40 * m) + 1) ^ 2 ≤
                (484 * m ^ 6) * (6561 * m ^ 2) := Nat.mul_le_mul h3 h4
            have h6 : (484 * m ^ 6) * (6561 * m ^ 2) = 3175524 * m ^ 8 := by ring
            have h7 : 1 ≤ m ^ 8 := Nat.one_le_pow 8 m (by omega)
            omega
          exact_mod_cast hnat
        have hk4_r : ((k / 4 : ℕ) : ℝ) = (m : ℝ) ^ 5 / 640 := by
          have : (640 : ℝ) * ((k / 4 : ℕ) : ℝ) = (m : ℝ) ^ 5 := by exact_mod_cast h640
          linarith
        rw [hk4_r]
        have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hstep : 15 * (((4 * (D + 3) * (2 * (40 * step_d) + 1) + 4 * k) * (2 * D + 1) ^ 2 + 1 : ℕ) : ℝ) *
            (m : ℝ) ^ 2 ≤ 15 * ((10 ^ 7 : ℝ) * (m : ℝ) ^ 8) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) (by positivity)
        have hring : (10 ^ 14 : ℝ) * (2 * ((m : ℝ) ^ 5 / 640)) ^ 2 =
            (10 ^ 14 / 102400 : ℝ) * (m : ℝ) ^ 10 := by ring
        rw [hring]
        have hring2 : 15 * ((10 ^ 7 : ℝ) * (m : ℝ) ^ 8) * (m : ℝ) ^ 2 = (15 * 10 ^ 7 : ℝ) * (m : ℝ) ^ 10 := by ring
        rw [hring2] at hstep
        have hnum : (15 * 10 ^ 7 : ℝ) ≤ (10 ^ 14 / 102400 : ℝ) := by norm_num
        exact hstep.trans (mul_le_mul_of_nonneg_right hnum (pow_nonneg hmpos.le 10))
      have hsq : ((stageBadSet ext col ω K_T x step_d 40).card : ℝ) /
          (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ) ≤ perBound := by
        have hle2 : (((stageBadSet ext col ω K_T x step_d 40).card : ℝ) /
            (Fintype.card (BlockSearch.Input (BlockIdx r)) : ℝ)) ^ 2 ≤ perBound ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          exact hms.trans (pow_le_pow_left₀ (by positivity) hratio_le 40)
        exact le_of_sq_le_sq hle2 (Real.sqrt_nonneg _)
      exact hsq
    calc
      (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
          (∑ s : Box (2 * r) → Bool, if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0)
          ≤ (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
              (∑ ext : Bool, ∑ col : Bool, ∑ x : Box (2 * r),
                ∑ s : Box (2 * r) → Bool,
                  if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
                  then (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left hunion (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ∑ ext : Bool, ∑ col : Bool, ∑ x : Box (2 * r),
            (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
              (∑ s : Box (2 * r) → Bool,
                if ∀ i, 1 ≤ i → i ≤ 40 → stageBad ext col ω K_T x (i * step_d) (stateToBlocks r col s)
                then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]
      _ ≤ ∑ _ext : Bool, ∑ _col : Bool, ∑ _x : Box (2 * r), perBound :=
            Finset.sum_le_sum (fun ext _ => Finset.sum_le_sum (fun col _ =>
              Finset.sum_le_sum (fun x _ => hsingle ext col x)))
      _ = (4 * (2 * (r : ℝ)) ^ 2) * perBound := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_prod,
              Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
      _ ≤ 1 / 100 := by
            have hsq : ((4 * (2 * (r : ℝ)) ^ 2) * perBound) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              have heq : (4 * (2 * (r : ℝ)) ^ 2) ^ 2 = (16 * (2 * (m : ℝ) ^ 12) ^ 2) ^ 2 := by
                rw [hr_eq]; push_cast; ring
              rw [heq]; exact hq_poly.le
            exact le_of_sq_le_sq hsq (by norm_num)

open scoped Classical in
private lemma exists_H_C123 {m r K₀ K_T K_H : ℕ} {H_real T₀ p₀ p : ℝ}
    (hr_eq : r = 2 * m ^ 12) (hHr_eq : H_real = (r : ℝ) / 100)
    (hp0_eq : p₀ = min (1 / 1000) (1 / (1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1))))
    (hm_ge : 4000 ≤ m) (hT₀ : 0 < T₀) (hp0 : 0 < p) (hp_le : p ≤ p₀) (hp1 : p ≤ 1)
    (hK₀p_le : (K₀ : ℝ) * p ≤ T₀ + 1) (hKTp_ge : (m : ℝ) - 1 ≤ (K_T : ℝ) * p)
    (hKHp_le : (K_H : ℝ) * p ≤ H_real)
    (hKT_le_KH : K_T ≤ K_H) (hKH_le_K₀ : K_H ≤ K₀) (hKΔ_pos : 0 < K_T)
    (hK₀_minus_KH : K_T ≤ K₀ - K_H)
    (hq_exp : (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) < 1 / 1000) :
    (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC1 ω then 1 else 0)) ≤ 1 / 100 ∧
    (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC2 K_T ω then 1 else 0)) ≤ 1 / 100 ∧
    (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC3 K_T K_H K_T ω then 1 else 0)) ≤ 1 / 100 := by
  let K_Δ : ℕ := K_T
  have hKT_eq_KΔ : K_T = K_Δ := rfl
  let nGrid : ℕ := (K_H - K_T) / K_Δ + 1
  -- C1: `NoCollision` failure ≤ `K₀ * (4r^2)^2 * p^2 ≤ 1 / 1000` by choice of `p₀`!
  have hC1 : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC1 ω then 1 else 0)) ≤ 1 / 100 := by
    have hrewC1 : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC1 ω then 1 else 0)) =
        ∑ ω ∈ Finset.univ.filter (fun ω : Fin K₀ → Box (2 * r) → Bool => ¬ NoCollision ω),
          clockWeight p K₀ ω := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ω _
      by_cases h : NoCollision ω <;> simp [clkC1, h]
    rw [hrewC1]
    refine (prob_not_noCollision_le (V := Box (2 * r)) hp0.le hp1 K₀).trans ?_
    have hcard : (Fintype.card (Box (2 * r)) : ℝ) ^ 2 = 16 * (r : ℝ) ^ 4 := by
      simp [Fintype.card_prod, Fintype.card_fin]; ring
    rw [hcard]
    have hp_c1 : p ≤ 1 / (1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1)) :=
      hp_le.trans (by rw [hp0_eq]; exact min_le_right _ _)
    have hden : 0 < 1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1) := by positivity
    have hmul : (T₀ + 1) * (16 * (r : ℝ) ^ 4) * p ≤ 1 / 1000 := by
      have h1 := mul_le_mul_of_nonneg_left hp_c1 (by positivity : 0 ≤ (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1))
      have h2 : (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1) * (1 / (1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1))) = 1 / 1000 := by
        field_simp
      have h3 : (T₀ + 1) * (16 * (r : ℝ) ^ 4) * p ≤ (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1) * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hp0.le
      linarith
    calc
      (K₀ : ℝ) * (16 * (r : ℝ) ^ 4) * p ^ 2
          = ((K₀ : ℝ) * p) * (16 * (r : ℝ) ^ 4) * p := by ring
      _ ≤ (T₀ + 1) * (16 * (r : ℝ) ^ 4) * p := by
            apply mul_le_mul_of_nonneg_right _ hp0.le
            exact mul_le_mul_of_nonneg_right hK₀p_le (by positivity)
      _ ≤ 1 / 1000 := hmul
      _ ≤ 1 / 100 := by norm_num
  -- Helper for `exp (-m + 1) ≤ exp (-m / 2)` (since `m ≥ 4000`)!
  have hexp_m : Real.exp (-((m : ℝ) - 1)) ≤ Real.exp (-(m : ℝ) / 2) := by
    apply Real.exp_le_exp.mpr
    have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  -- C2: missing a ring in `[0, K_T)` ≤ `4 r^2 * (1 - p)^K_T ≤ 1 / 100`!
  have hC2 : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC2 K_T ω then 1 else 0)) ≤ 1 / 100 := by
    let S_T : Finset (Fin K₀) := Finset.univ.filter (fun t : Fin K₀ => t.val < K_T)
    have hST_card : S_T.card = K_T := by
      have hbij : S_T.card = (Finset.univ : Finset (Fin K_T)).card := by
        refine Finset.card_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => by ext; exact congrArg (Fin.val : Fin K_T → ℕ) h) ?_
        intro i _
        exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩
      simpa using hbij
    have hle : ∀ ω, (if clkC2 K_T ω then (1 : ℝ) else 0) ≤
        ∑ u : Box (2 * r), if ∀ t ∈ S_T, ω t u = false then (1 : ℝ) else 0 := by
      intro ω
      by_cases h : clkC2 K_T ω
      · rw [if_pos h]
        obtain ⟨u, hu⟩ := h
        have hu' : ∀ t ∈ S_T, ω t u = false := fun t ht => hu t (Finset.mem_filter.mp ht).2
        calc (1 : ℝ) = (if ∀ t ∈ S_T, ω t u = false then 1 else 0) := by rw [if_pos hu']
          _ ≤ _ := Finset.single_le_sum (f := fun u' : Box (2 * r) => if ∀ t ∈ S_T, ω t u' = false then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u)
      · rw [if_neg h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    calc
      _ ≤ ∑ ω, clockWeight p K₀ ω * (∑ u : Box (2 * r), if ∀ t ∈ S_T, ω t u = false then (1 : ℝ) else 0) :=
            Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hle ω) (clockWeight_nonneg hp0.le hp1 K₀ ω))
      _ = ∑ u : Box (2 * r), ∑ ω ∈ Finset.univ.filter (fun ω : Fin K₀ → Box (2 * r) → Bool => ∀ t ∈ S_T, ω t u = false),
            clockWeight p K₀ ω := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
      _ = ∑ _u : Box (2 * r), (1 - p) ^ S_T.card := by
            apply Finset.sum_congr rfl; intro u _; exact sum_clockWeight_no_ring_site p K₀ S_T u
      _ = (4 * (r : ℝ) ^ 2) * (1 - p) ^ K_T := by
            rw [hST_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (Fintype.card (Box (2 * r)) : ℝ) = 4 * (r : ℝ) ^ 2 := by
              simp [Fintype.card_prod, Fintype.card_fin]; ring
            rw [this]
      _ ≤ (4 * (r : ℝ) ^ 2) * Real.exp (-((K_T : ℝ) * p)) :=
            mul_le_mul_of_nonneg_left (one_sub_pow_le_exp' hp0.le hp1 K_T) (by positivity)
      _ ≤ (4 * (r : ℝ) ^ 2) * Real.exp (-(m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact (Real.exp_le_exp.mpr (by linarith [hKTp_ge])).trans hexp_m
      _ ≤ (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            rw [hr_eq]; push_cast
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            have hpow : (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 36 := pow_le_pow_right₀ hm1 (by norm_num)
            have hring : 4 * (2 * (m : ℝ) ^ 12) ^ 2 = 16 * (m : ℝ) ^ 24 := by ring
            rw [hring]; exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 1 / 100 := hq_exp.le.trans (by norm_num)
  -- C3: missing a ring in `[K_H, K₀)` or any `K_Δ` grid block of `[K_T, K_H]` ≤ `4 r^2 * (nGrid + 1) * exp(-m/2) ≤ 1/100`!
  have hC3 : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC3 K_T K_H K_Δ ω then 1 else 0)) ≤ 1 / 100 := by
    let S_end : Finset (Fin K₀) := Finset.univ.filter (fun t : Fin K₀ => K_H ≤ t.val)
    have hSend_card : K_T ≤ S_end.card := by
      have hinj : (Finset.univ : Finset (Fin K_T)).card ≤ S_end.card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin K_T => (⟨K_H + i.val, by omega⟩ : Fin K₀))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
          (fun a _ b _ h => by ext; have := congrArg (Fin.val : Fin K₀ → ℕ) h; dsimp at this; omega)
      simpa using hinj
    let S_grid (j : Fin nGrid) : Finset (Fin K₀) :=
      Finset.univ.filter (fun t : Fin K₀ => K_T + j.val * K_Δ ≤ t.val ∧ t.val < K_T + (j.val + 1) * K_Δ)
    have hSgrid_card : ∀ j : Fin nGrid, K_T ≤ (S_grid j).card := by
      intro j
      -- Note: `K_T + (j + 1) * K_Δ ≤ K_H + K_Δ ≤ K₀`!
      have hj_ub : K_T + (j.val + 1) * K_Δ ≤ K₀ := by
        have h1 : j.val ≤ (K_H - K_T) / K_Δ := by have := j.isLt; dsimp [nGrid] at this; omega
        have h2 : j.val * K_Δ ≤ K_H - K_T := (Nat.mul_le_mul_right K_Δ h1).trans (Nat.div_mul_le_self _ _)
        rw [Nat.add_mul, one_mul]; omega
      have hinj : (Finset.univ : Finset (Fin K_T)).card ≤ (S_grid j).card := by
        refine Finset.card_le_card_of_injOn
          (fun i : Fin K_T => (⟨K_T + j.val * K_Δ + i.val, by rw [Nat.add_mul, one_mul] at hj_ub; omega⟩ : Fin K₀))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only; constructor
            · omega
            · have hmul : (j.val + 1) * K_Δ = j.val * K_Δ + K_Δ := by rw [Nat.add_mul, one_mul]
              omega⟩)
          (fun a _ b _ h => by ext; have := congrArg (Fin.val : Fin K₀ → ℕ) h; dsimp at this; omega)
      simpa using hinj
    have hle : ∀ ω, (if clkC3 K_T K_H K_Δ ω then (1 : ℝ) else 0) ≤
        (∑ u : Box (2 * r), if ∀ t ∈ S_end, ω t u = false then (1 : ℝ) else 0) +
        (∑ u : Box (2 * r), ∑ j : Fin nGrid, if ∀ t ∈ S_grid j, ω t u = false then (1 : ℝ) else 0) := by
      intro ω
      by_cases h : clkC3 K_T K_H K_Δ ω
      · rw [if_pos h]
        rcases h with ⟨u, hu⟩ | ⟨u, j, huj⟩
        · have hu' : ∀ t ∈ S_end, ω t u = false := fun t ht => hu t (Finset.mem_filter.mp ht).2
          have h1 : (1 : ℝ) ≤ ∑ u' : Box (2 * r), if ∀ t ∈ S_end, ω t u' = false then (1 : ℝ) else 0 :=
            (by rw [if_pos hu'] : (1 : ℝ) = _).trans_le
              (Finset.single_le_sum (f := fun u' : Box (2 * r) => if ∀ t ∈ S_end, ω t u' = false then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u))
          have h2 : 0 ≤ ∑ u' : Box (2 * r), ∑ j' : Fin nGrid,
              if ∀ t ∈ S_grid j', ω t u' = false then (1 : ℝ) else 0 :=
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
          linarith
        · have huj' : ∀ t ∈ S_grid j, ω t u = false := fun t ht =>
            huj t (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2
          have h1 : (1 : ℝ) ≤ ∑ j' : Fin nGrid, if ∀ t ∈ S_grid j', ω t u = false then (1 : ℝ) else 0 :=
            (by rw [if_pos huj'] : (1 : ℝ) = _).trans_le
              (Finset.single_le_sum (f := fun j' : Fin nGrid => if ∀ t ∈ S_grid j', ω t u = false then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j))
          have h2 := h1.trans (Finset.single_le_sum
            (f := fun u' : Box (2 * r) => ∑ j' : Fin nGrid, if ∀ t ∈ S_grid j', ω t u' = false then (1 : ℝ) else 0)
            (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_univ u))
          have h3 : 0 ≤ ∑ u' : Box (2 * r), if ∀ t ∈ S_end, ω t u' = false then (1 : ℝ) else 0 :=
            Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
          linarith
      · rw [if_neg h]
        have h1 : 0 ≤ ∑ u : Box (2 * r), if ∀ t ∈ S_end, ω t u = false then (1 : ℝ) else 0 :=
          Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
        have h2 : 0 ≤ ∑ u : Box (2 * r), ∑ j : Fin nGrid,
            if ∀ t ∈ S_grid j, ω t u = false then (1 : ℝ) else 0 :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
        linarith
    have hpow_le : ∀ (S : Finset (Fin K₀)), K_T ≤ S.card →
        (1 - p) ^ S.card ≤ Real.exp (-(m : ℝ) / 2) := by
      intro S hS
      have h1 : (1 - p) ^ S.card ≤ (1 - p) ^ K_T :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hS
      exact h1.trans ((one_sub_pow_le_exp' hp0.le hp1 K_T).trans
        ((Real.exp_le_exp.mpr (by linarith [hKTp_ge])).trans hexp_m))
    have hnGrid_le : (nGrid : ℝ) + 1 ≤ (r : ℝ) := by
      -- `K_H / K_Δ ≤ H_real / (m - 1) = (r / 100) / (m - 1) ≤ r / 2`!
      have h1 : (nGrid : ℝ) ≤ (K_H : ℝ) / (K_Δ : ℝ) + 1 := by
        dsimp [nGrid]
        have hdiv : (((K_H - K_T) / K_Δ : ℕ) : ℝ) ≤ (K_H : ℝ) / (K_Δ : ℝ) := by
          have hnat : ((K_H - K_T) / K_Δ : ℕ) * K_Δ ≤ K_H :=
            (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
          have hpos : (0 : ℝ) < (K_Δ : ℝ) := Nat.cast_pos.mpr hKΔ_pos
          exact (le_div_iff₀ hpos).mpr (by exact_mod_cast hnat)
        push_cast; linarith
      have h2 : (K_H : ℝ) / (K_Δ : ℝ) ≤ H_real / ((m : ℝ) - 1) := by
        have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hKΔ_pos) (by linarith)]
        have hmul : (K_H : ℝ) * ((m : ℝ) - 1) * p ≤ H_real * (K_Δ : ℝ) * p := by
          have : ((K_H : ℝ) * p) * ((m : ℝ) - 1) ≤ H_real * ((K_T : ℝ) * p) := by
            have := mul_le_mul hKHp_le hKTp_ge (by linarith) (by rw [hHr_eq]; positivity)
            linarith
          rw [← hKT_eq_KΔ]; linarith
        exact le_of_mul_le_mul_right hmul hp0
      have h3 : H_real / ((m : ℝ) - 1) + 2 ≤ (r : ℝ) := by
        rw [hHr_eq]
        have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        have hdiv : (r : ℝ) / 100 / ((m : ℝ) - 1) ≤ (r : ℝ) / 100 := by
          exact div_le_self (by positivity) (by linarith)
        have hr_big : (10 : ℝ) ≤ (r : ℝ) := by
          rw [hr_eq]; push_cast
          have : (4000 : ℝ) ≤ (m : ℝ) ^ 12 := le_trans hm1 (le_self_pow₀ (by linarith) (by norm_num))
          linarith
        linarith
      linarith
    calc
      _ ≤ (∑ ω, clockWeight p K₀ ω * (∑ u : Box (2 * r), if ∀ t ∈ S_end, ω t u = false then (1 : ℝ) else 0)) +
          (∑ ω, clockWeight p K₀ ω * (∑ u : Box (2 * r), ∑ j : Fin nGrid,
            if ∀ t ∈ S_grid j, ω t u = false then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_le_sum; intro ω _
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hle ω) (clockWeight_nonneg hp0.le hp1 K₀ ω)
      _ = (∑ u : Box (2 * r), (1 - p) ^ S_end.card) +
          (∑ u : Box (2 * r), ∑ j : Fin nGrid, (1 - p) ^ (S_grid j).card) := by
            congr 1
            · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro u _
              have hrew : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
                    clockWeight p K₀ ω * (if ∀ t ∈ S_end, ω t u = false then (1 : ℝ) else 0)) =
                  ∑ ω ∈ Finset.univ.filter (fun ω : Fin K₀ → Box (2 * r) → Bool => ∀ t ∈ S_end, ω t u = false),
                    clockWeight p K₀ ω := by
                rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
              rw [hrew]; exact sum_clockWeight_no_ring_site p K₀ S_end u
            · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro u _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              have hrew : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
                    clockWeight p K₀ ω * (if ∀ t ∈ S_grid j, ω t u = false then (1 : ℝ) else 0)) =
                  ∑ ω ∈ Finset.univ.filter (fun ω : Fin K₀ → Box (2 * r) → Bool => ∀ t ∈ S_grid j, ω t u = false),
                    clockWeight p K₀ ω := by
                rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
              rw [hrew]; exact sum_clockWeight_no_ring_site p K₀ (S_grid j) u
      _ ≤ (∑ _u : Box (2 * r), Real.exp (-(m : ℝ) / 2)) +
          (∑ _u : Box (2 * r), ∑ _j : Fin nGrid, Real.exp (-(m : ℝ) / 2)) :=
            add_le_add (Finset.sum_le_sum fun _ _ => hpow_le S_end hSend_card)
              (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun j _ => hpow_le (S_grid j) (hSgrid_card j))
      _ = (4 * (r : ℝ) ^ 2 * ((nGrid : ℝ) + 1)) * Real.exp (-(m : ℝ) / 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
      _ ≤ (4 * (r : ℝ) ^ 3) * Real.exp (-(m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            have : 4 * (r : ℝ) ^ 2 * ((nGrid : ℝ) + 1) ≤ 4 * (r : ℝ) ^ 2 * (r : ℝ) :=
              mul_le_mul_of_nonneg_left hnGrid_le (by positivity)
            linarith
      _ = 2 * ((16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2)) := by
            rw [hr_eq]; push_cast; ring
      _ ≤ 1 / 100 := by
            have h1 : (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) < 1 / 1000 := hq_exp
            linarith
  exact ⟨hC1, hC2, hC3⟩

open scoped Classical in
private lemma exists_H_C45 {m r D K₀ K_T K_H : ℕ} {H_real p : ℝ}
    (hr_eq : r = 2 * m ^ 12) (hD_eq : D = 40 * m) (hHr_eq : H_real = (r : ℝ) / 100)
    (hm_ge : 4000 ≤ m) (hr_even : Even r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hKTp_le : (K_T : ℝ) * p ≤ (m : ℝ)) (hKHp_le : (K_H : ℝ) * p ≤ H_real)
    (hKT_le_KH : K_T ≤ K_H) (hKH_le_K₀ : K_H ≤ K₀)
    (hq_exp : (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) < 1 / 1000) :
    (∑ ω : Fin K₀ → Box (2 * r) → Bool,
      clockWeight p K₀ ω * (if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0)) ≤ 1 / 100 ∧
    (∑ ω : Fin K₀ → Box (2 * r) → Bool,
      clockWeight p K₀ ω * (if clkC5 K_H hKH_le_K₀ ω then 1 else 0)) ≤ 1 / 100 := by
  -- C4: length-`D = 40*m` backward chrono path up to `K_T` (`4 * K_T * p ≤ 4 * m`)!
  have hC4 : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
      clockWeight p K₀ ω * (if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0)) ≤ 1 / 100 := by
    have hpref : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
        clockWeight p K₀ ω * (if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0)) =
        ∑ ω₀ : Fin K_T → Box (2 * r) → Bool, clockWeight p K_T ω₀ *
          (if ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u
           then (1 : ℝ) else 0) := by
      let g4 : (Fin K_T → Box (2 * r) → Bool) → ℝ := fun ω₀ =>
        if ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u then 1 else 0
      calc
        _ = ∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * g4 (fun t => ω ⟨t.val, by omega⟩) := by
              apply Finset.sum_congr rfl; intro ω _
              congr 1
              by_cases h : clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω
              · have h' : ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D
                    (fun t w => ω ⟨t.rev.val, by omega⟩ w) u := h
                rw [if_pos h]; dsimp only [g4]; rw [if_pos h']
              · have h' : ¬ ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D
                    (fun t w => ω ⟨t.rev.val, by omega⟩ w) u := h
                rw [if_neg h]; dsimp only [g4]; rw [if_neg h']
        _ = ∑ ω₀ : Fin K_T → Box (2 * r) → Bool, clockWeight p K_T ω₀ * g4 ω₀ :=
              sum_clockWeight_prefix p (hKT_le_KH.trans hKH_le_K₀) g4
    rw [hpref]
    have hle : ∀ ω₀ : Fin K_T → Box (2 * r) → Bool,
        (if ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) ≤
        ∑ u : Box (2 * r), if HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0 := by
      intro ω₀
      by_cases h : ∃ u : Box (2 * r), HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u
      · rw [if_pos h]; obtain ⟨u, hu⟩ := h
        exact (by rw [if_pos hu] : (1 : ℝ) = _).trans_le
          (Finset.single_le_sum
            (f := fun u' : Box (2 * r) => if HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u' then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u))
      · rw [if_neg h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have h10 : (10⁻¹ : ℝ) ^ D * Real.exp (10 * (4 * (m : ℝ))) ≤ Real.exp (-(m : ℝ) / 2) := by
      have hlog10 : (2 : ℝ) ≤ Real.log 10 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [he, hsq, Real.exp_pos 1]
      have hpow : (10⁻¹ : ℝ) ^ D = Real.exp (-(D : ℝ) * Real.log 10) := by
        rw [show -(D : ℝ) * Real.log 10 = (D : ℝ) * (-Real.log 10) by ring,
            Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
      rw [hpow, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hD_eq]; push_cast; nlinarith only [hlog10, Nat.cast_nonneg (α := ℝ) m]
    calc
      _ ≤ ∑ u : Box (2 * r), ∑ ω₀ : Fin K_T → Box (2 * r) → Bool, clockWeight p K_T ω₀ *
            (if HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) := by
            calc _ ≤ ∑ ω₀, clockWeight p K_T ω₀ * (∑ u : Box (2 * r),
                      if HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) :=
                    Finset.sum_le_sum (fun ω₀ _ => mul_le_mul_of_nonneg_left (hle ω₀) (clockWeight_nonneg hp0.le hp1 K_T ω₀))
              _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _u : Box (2 * r), (4 * (K_T : ℝ) * p) ^ D / (Nat.factorial D : ℝ) := by
            apply Finset.sum_le_sum; intro u _
            let revE : (Fin K_T → Box (2 * r) → Bool) ≃ (Fin K_T → Box (2 * r) → Bool) :=
              Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
            rw [← Equiv.sum_comp revE]
            have hrew : (∑ ω₀ : Fin K_T → Box (2 * r) → Bool, clockWeight p K_T (revE ω₀) *
                  (if HasChronoFwd (boxGraph (2 * r)) K_T D (fun t w => revE ω₀ t.rev w) u then (1 : ℝ) else 0)) =
                ∑ ω₀ ∈ Finset.univ.filter (fun ω₀ : Fin K_T → Box (2 * r) → Bool =>
                    HasChronoFwd (boxGraph (2 * r)) K_T D ω₀ u),
                  clockWeight p K_T ω₀ := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl; intro ω₀ _
              have hcw_eq : clockWeight p K_T (revE ω₀) = clockWeight p K_T ω₀ := by
                change clockWeight p K_T (fun t => ω₀ t.rev) = clockWeight p K_T ω₀
                exact clockWeight_rev p K_T ω₀
              have hfn_eq : (fun t w => revE ω₀ t.rev w) = ω₀ := by funext t w; simp [revE, Fin.revPerm]
              rw [hcw_eq, hfn_eq]; split_ifs <;> ring
            rw [hrew]
            exact prob_chrono_fwd_le (boxGraph (2 * r)) hp0.le hp1 K_T D u
      _ ≤ ∑ _u : Box (2 * r), (4 * (m : ℝ)) ^ D / (Nat.factorial D : ℝ) := by
            apply Finset.sum_le_sum; intro _ _
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (by positivity) (by linarith [hKTp_le]) D
      _ ≤ ∑ _u : Box (2 * r), Real.exp (-(m : ℝ) / 2) :=
            Finset.sum_le_sum (fun _ _ => (pow_div_factorial_le_exp_scale (by positivity) (by norm_num : (0 : ℝ) < 10) D).trans h10)
      _ = (4 * (r : ℝ) ^ 2) * Real.exp (-(m : ℝ) / 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (Fintype.card (Box (2 * r)) : ℝ) = 4 * (r : ℝ) ^ 2 := by
              simp [Fintype.card_prod, Fintype.card_fin]; ring
            rw [this]
      _ ≤ (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            rw [hr_eq]; push_cast
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            have hpow : (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 36 := pow_le_pow_right₀ hm1 (by norm_num)
            have hring : 4 * (2 * (m : ℝ) ^ 12) ^ 2 = 16 * (m : ℝ) ^ 24 := by ring
            rw [hring]; exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 1 / 100 := hq_exp.le.trans (by norm_num)
  -- C5: length-`r/2` backward chrono path up to `K_H` (`4 * K_H * p ≤ r / 25`)!
  have hC5 : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
      clockWeight p K₀ ω * (if clkC5 K_H hKH_le_K₀ ω then 1 else 0)) ≤ 1 / 100 := by
    have hpref : (∑ ω : Fin K₀ → Box (2 * r) → Bool,
        clockWeight p K₀ ω * (if clkC5 K_H hKH_le_K₀ ω then 1 else 0)) =
        ∑ ω₀ : Fin K_H → Box (2 * r) → Bool, clockWeight p K_H ω₀ *
          (if ∃ u : Box (2 * r), inCenter r u ∧ HasChronoFwd (boxGraph (2 * r)) K_H (r / 2)
              (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) := by
      let g5 : (Fin K_H → Box (2 * r) → Bool) → ℝ := fun ω₀ =>
        if ∃ u : Box (2 * r), inCenter r u ∧ HasChronoFwd (boxGraph (2 * r)) K_H (r / 2)
            (fun t w => ω₀ t.rev w) u then 1 else 0
      calc
        _ = ∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * g5 (fun t => ω ⟨t.val, by omega⟩) := by
              apply Finset.sum_congr rfl; intro ω _
              congr 1
              by_cases h : clkC5 K_H hKH_le_K₀ ω
              · have h' : ∃ u : Box (2 * r), inCenter r u ∧
                    HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω ⟨t.rev.val, by omega⟩ w) u := h
                rw [if_pos h]; dsimp only [g5]; rw [if_pos h']
              · have h' : ¬ ∃ u : Box (2 * r), inCenter r u ∧
                    HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω ⟨t.rev.val, by omega⟩ w) u := h
                rw [if_neg h]; dsimp only [g5]; rw [if_neg h']
        _ = ∑ ω₀ : Fin K_H → Box (2 * r) → Bool, clockWeight p K_H ω₀ * g5 ω₀ :=
              sum_clockWeight_prefix p hKH_le_K₀ g5
    rw [hpref]
    have hle : ∀ ω₀ : Fin K_H → Box (2 * r) → Bool,
        (if ∃ u : Box (2 * r), inCenter r u ∧ HasChronoFwd (boxGraph (2 * r)) K_H (r / 2)
            (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) ≤
        ∑ u : Box (2 * r), if HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0 := by
      intro ω₀
      by_cases h : ∃ u : Box (2 * r), inCenter r u ∧ HasChronoFwd (boxGraph (2 * r)) K_H (r / 2)
          (fun t w => ω₀ t.rev w) u
      · rw [if_pos h]; obtain ⟨u, _, hu⟩ := h
        exact (by rw [if_pos hu] : (1 : ℝ) = _).trans_le
          (Finset.single_le_sum
            (f := fun u' : Box (2 * r) => if HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω₀ t.rev w) u' then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ u))
      · rw [if_neg h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    have h10 : (10⁻¹ : ℝ) ^ (r / 2) * Real.exp (10 * ((r : ℝ) / 25)) ≤ Real.exp (-(m : ℝ) / 2) := by
      have hlog10 : (2 : ℝ) ≤ Real.log 10 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [he, hsq, Real.exp_pos 1]
      have hpow : (10⁻¹ : ℝ) ^ (r / 2) = Real.exp (-((r / 2 : ℕ) : ℝ) * Real.log 10) := by
        rw [show -((r / 2 : ℕ) : ℝ) * Real.log 10 = ((r / 2 : ℕ) : ℝ) * (-Real.log 10) by ring,
            Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
      rw [hpow, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hr2 : ((r / 2 : ℕ) : ℝ) = (r : ℝ) / 2 := by
        obtain ⟨k', hk'⟩ := hr_even; have : r / 2 = k' := by omega
        rw [this, hk']; push_cast; ring
      have hmr : (m : ℝ) ≤ (r : ℝ) := by
        rw [hr_eq]; push_cast
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have := le_self_pow₀ hm1 (by norm_num : 12 ≠ 0); linarith only [hm1, this]
      rw [hr2]; nlinarith only [hlog10, hmr, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m]
    calc
      _ ≤ ∑ u : Box (2 * r), ∑ ω₀ : Fin K_H → Box (2 * r) → Bool, clockWeight p K_H ω₀ *
            (if HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) := by
            calc _ ≤ ∑ ω₀, clockWeight p K_H ω₀ * (∑ u : Box (2 * r),
                      if HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => ω₀ t.rev w) u then (1 : ℝ) else 0) :=
                    Finset.sum_le_sum (fun ω₀ _ => mul_le_mul_of_nonneg_left (hle ω₀) (clockWeight_nonneg hp0.le hp1 K_H ω₀))
              _ = _ := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ _u : Box (2 * r), (4 * (K_H : ℝ) * p) ^ (r / 2) / (Nat.factorial (r / 2) : ℝ) := by
            apply Finset.sum_le_sum; intro u _
            let revE : (Fin K_H → Box (2 * r) → Bool) ≃ (Fin K_H → Box (2 * r) → Bool) :=
              Equiv.arrowCongr Fin.revPerm (Equiv.refl _)
            rw [← Equiv.sum_comp revE]
            have hrew : (∑ ω₀ : Fin K_H → Box (2 * r) → Bool, clockWeight p K_H (revE ω₀) *
                  (if HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) (fun t w => revE ω₀ t.rev w) u then (1 : ℝ) else 0)) =
                ∑ ω₀ ∈ Finset.univ.filter (fun ω₀ : Fin K_H → Box (2 * r) → Bool =>
                    HasChronoFwd (boxGraph (2 * r)) K_H (r / 2) ω₀ u),
                  clockWeight p K_H ω₀ := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl; intro ω₀ _
              have hcw_eq : clockWeight p K_H (revE ω₀) = clockWeight p K_H ω₀ := by
                change clockWeight p K_H (fun t => ω₀ t.rev) = clockWeight p K_H ω₀
                exact clockWeight_rev p K_H ω₀
              have hfn_eq : (fun t w => revE ω₀ t.rev w) = ω₀ := by funext t w; simp [revE, Fin.revPerm]
              rw [hcw_eq, hfn_eq]; split_ifs <;> ring
            rw [hrew]
            exact prob_chrono_fwd_le (boxGraph (2 * r)) hp0.le hp1 K_H (r / 2) u
      _ ≤ ∑ _u : Box (2 * r), ((r : ℝ) / 25) ^ (r / 2) / (Nat.factorial (r / 2) : ℝ) := by
            apply Finset.sum_le_sum; intro _ _
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            exact pow_le_pow_left₀ (by positivity) (by rw [hHr_eq] at hKHp_le; linarith) (r / 2)
      _ ≤ ∑ _u : Box (2 * r), Real.exp (-(m : ℝ) / 2) :=
            Finset.sum_le_sum (fun _ _ => (pow_div_factorial_le_exp_scale (by positivity) (by norm_num : (0 : ℝ) < 10) (r / 2)).trans h10)
      _ = (4 * (r : ℝ) ^ 2) * Real.exp (-(m : ℝ) / 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : (Fintype.card (Box (2 * r)) : ℝ) = 4 * (r : ℝ) ^ 2 := by
              simp [Fintype.card_prod, Fintype.card_fin]; ring
            rw [this]
      _ ≤ (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            rw [hr_eq]; push_cast
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            have hpow : (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 36 := pow_le_pow_right₀ hm1 (by norm_num)
            have hring : 4 * (2 * (m : ℝ) ^ 12) ^ 2 = 16 * (m : ℝ) ^ 24 := by ring
            rw [hring]; exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ ≤ 1 / 100 := hq_exp.le.trans (by norm_num)
  exact ⟨hC4, hC5⟩

open scoped Classical in
/-- Core assembly of `HypH` from `exists_H_det_good`, `exists_H_inner`, `exists_H_C123`, `exists_H_C45`. -/
private noncomputable def exists_H_core (q m r L step_d k D : ℕ) (T_real H_real T₀ p₀ : ℝ)
    (hq_ge : 100 ≤ q) (hm_eq : m = 40 * q) (hr_eq : r = 2 * m ^ 12) (hL_eq : L = m ^ 5)
    (hstep_eq : step_d = L / 40) (hk_eq : k = step_d / 4) (hD_eq : D = 40 * m)
    (hTr_eq : T_real = (m : ℝ)) (hHr_eq : H_real = (r : ℝ) / 100)
    (hT0_eq : T₀ = H_real + 2 * (m : ℝ))
    (hp0_eq : p₀ = min (1 / 1000) (1 / (1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1))))
    (hq_poly : (16 * (2 * (m : ℝ) ^ 12) ^ 2) ^ 2 * (10 ^ 14 / (m : ℝ) ^ 2) ^ 40 < (1 / 100 : ℝ) ^ 2)
    (hq_exp : (16 * (m : ℝ) ^ 36) * Real.exp (-(m : ℝ) / 2) < 1 / 1000) : HypH := by
  have hm_ge : 4000 ≤ m := by omega
  have hr_even : Even r := ⟨m ^ 12, by rw [hr_eq]; ring⟩
  have hr_ge : 2 ≤ r := by
    have : 1 ≤ m ^ 12 := Nat.one_le_pow 12 m (by omega)
    omega
  have hT₀ : 0 < T₀ := by rw [hT0_eq, hHr_eq]; positivity
  have hp₀ : 0 < p₀ := by rw [hp0_eq]; positivity
  have hp₀_le : p₀ ≤ 1 := by rw [hp0_eq]; exact (min_le_left _ _).trans (by norm_num)
  refine ⟨r, hr_even, hr_ge, T₀, hT₀, p₀, hp₀, hp₀_le, 1 / 10, by norm_num, by norm_num, ?_⟩
  intro p hp0 hp_le
  have hp1 : p ≤ 1 := hp_le.trans hp₀_le
  generalize hK₀_eq : Nat.ceil (T₀ / p) = K₀
  generalize hKT_eq : Nat.floor (T_real / p) = K_T
  generalize hKH_eq : Nat.floor (H_real / p) = K_H
  have hK₀p_le : (K₀ : ℝ) * p ≤ T₀ + 1 := by
    have hlt : (K₀ : ℝ) < T₀ / p + 1 := by rw [← hK₀_eq]; exact Nat.ceil_lt_add_one (by positivity)
    have hmul := mul_lt_mul_of_pos_right hlt hp0
    rw [add_mul, div_mul_cancel₀ _ hp0.ne', one_mul] at hmul; linarith
  have hKTp_le : (K_T : ℝ) * p ≤ (m : ℝ) := by
    have := Nat.floor_le (show 0 ≤ T_real / p by rw [hTr_eq]; positivity)
    rw [hKT_eq, hTr_eq] at this
    exact (le_div_iff₀ hp0).mp this
  have hKTp_ge : (m : ℝ) - 1 ≤ (K_T : ℝ) * p := by
    have hlt := Nat.lt_floor_add_one ((m : ℝ) / p)
    rw [← hTr_eq, hKT_eq] at hlt
    have hmul := mul_lt_mul_of_pos_right hlt hp0
    rw [add_mul, div_mul_cancel₀ _ hp0.ne', one_mul] at hmul; linarith
  have hKHp_le : (K_H : ℝ) * p ≤ H_real := by
    have := Nat.floor_le (show 0 ≤ H_real / p by rw [hHr_eq]; positivity)
    rw [hKH_eq] at this
    exact (le_div_iff₀ hp0).mp this
  have hKHp_ge : H_real - 1 ≤ (K_H : ℝ) * p := by
    have hlt := Nat.lt_floor_add_one (H_real / p)
    rw [hKH_eq] at hlt
    have hmul := mul_lt_mul_of_pos_right hlt hp0
    rw [add_mul, div_mul_cancel₀ _ hp0.ne', one_mul] at hmul; linarith
  have hKT_le_KH : K_T ≤ K_H := by
    rw [← hKT_eq, ← hKH_eq]
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hp0.le
    rw [hTr_eq, hHr_eq, hr_eq]; push_cast
    have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 12 := by
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
      exact pow_le_pow_right₀ hm_ge1 (by norm_num)
    nlinarith
  have hKH_le_K₀ : K_H ≤ K₀ := by
    have h1 : (K_H : ℝ) ≤ T₀ / p := by
      rw [← hKH_eq]
      exact (Nat.floor_le (by rw [hHr_eq]; positivity)).trans
        (div_le_div_of_nonneg_right (by rw [hT0_eq]; linarith) hp0.le)
    have h2 : (K_H : ℝ) ≤ (K₀ : ℝ) := h1.trans (by rw [← hK₀_eq]; exact Nat.le_ceil (T₀ / p))
    exact_mod_cast h2
  have hKΔ_pos : 0 < K_T := by
    rw [← hKT_eq, hTr_eq]
    have h1 : (1 : ℝ) ≤ (m : ℝ) / p := (le_div_iff₀ hp0).mpr (by
      have hm1 : (4000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith)
    exact Nat.floor_pos.mpr h1
  have hK₀_minus_KH : K_T ≤ K₀ - K_H := by
    have hK₀_ge : T₀ ≤ (K₀ : ℝ) * p := (div_le_iff₀ hp0).mp (by rw [← hK₀_eq]; exact Nat.le_ceil _)
    have hsum : ((K_H + K_T : ℕ) : ℝ) * p ≤ (K₀ : ℝ) * p := by
      push_cast; rw [hT0_eq] at hK₀_ge; linarith
    have hnat : K_H + K_T ≤ K₀ := by
      exact_mod_cast le_of_mul_le_mul_right hsum hp0
    omega
  let BC := badClk (r := r) (K₀ := K₀) K_T K_H K_T D (hKT_le_KH.trans hKH_le_K₀) hKH_le_K₀
  have hdet_good := fun s ω h1 h2 =>
    exists_H_det_good (D := D) hm_eq hr_eq hL_eq hstep_eq hHr_eq hm_ge hr_even hp0
      hKTp_le hKHp_ge hKT_le_KH hKH_le_K₀ hKΔ_pos s ω h1 h2
  have hsplit : badBoxProb r p K₀ ≤
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if BC ω then 1 else 0)) +
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω *
        (if ¬ BC ω then
          (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
            ∑ s : Box (2 * r) → Bool, if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0
         else 0)) := by
    unfold badBoxProb prodWeight
    rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ω _
    have hcw := clockWeight_nonneg hp0.le hp1 K₀ ω
    by_cases hbc : BC ω
    · simp only [hbc, ↓reduceIte, not_true_eq_false, mul_one, mul_zero, add_zero]
      calc
        ∑ s : Box (2 * r) → Bool,
            (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ * clockWeight p K₀ ω *
              (if isGoodBox r K₀ s ω then 0 else 1)
            ≤ ∑ _s : Box (2 * r) → Bool,
                (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ * clockWeight p K₀ ω := by
              apply Finset.sum_le_sum; intro s _
              by_cases hg : isGoodBox r K₀ s ω
              · simp only [hg, ↓reduceIte, mul_zero]
                exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hcw
              · simp only [hg, ↓reduceIte, mul_one]; exact le_rfl
        _ = clockWeight p K₀ ω := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
              have hne : (Fintype.card (Box (2 * r) → Bool) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              rw [mul_inv_cancel₀ hne, one_mul]
    · simp only [hbc, ↓reduceIte, not_false_eq_true, mul_zero, zero_add]
      rw [← mul_assoc, mul_comm (clockWeight p K₀ ω), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro s _
      by_cases hg : isGoodBox r K₀ s ω <;>
        simp only [hg, ↓reduceIte, not_true_eq_false, not_false_eq_true, mul_zero, mul_one, le_rfl]
  have hclk_split : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if BC ω then 1 else 0)) ≤
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC1 ω then 1 else 0)) +
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC2 K_T ω then 1 else 0)) +
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC3 K_T K_H K_T ω then 1 else 0)) +
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0)) +
      (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (if clkC5 K_H hKH_le_K₀ ω then 1 else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro ω _
    have hcw := clockWeight_nonneg hp0.le hp1 K₀ ω
    have hn1 : (0 : ℝ) ≤ if clkC1 ω then 1 else 0 := by split_ifs <;> norm_num
    have hn2 : (0 : ℝ) ≤ if clkC2 K_T ω then 1 else 0 := by split_ifs <;> norm_num
    have hn3 : (0 : ℝ) ≤ if clkC3 K_T K_H K_T ω then 1 else 0 := by split_ifs <;> norm_num
    have hn4 : (0 : ℝ) ≤ if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0 := by split_ifs <;> norm_num
    have hn5 : (0 : ℝ) ≤ if clkC5 K_H hKH_le_K₀ ω then 1 else 0 := by split_ifs <;> norm_num
    have hind : (if BC ω then (1 : ℝ) else 0) ≤
        (if clkC1 ω then 1 else 0) + (if clkC2 K_T ω then 1 else 0) +
        (if clkC3 K_T K_H K_T ω then 1 else 0) +
        (if clkC4 K_T D (hKT_le_KH.trans hKH_le_K₀) ω then 1 else 0) +
        (if clkC5 K_H hKH_le_K₀ ω then 1 else 0) := by
      by_cases h : BC ω
      · rw [if_pos h]
        rcases h with h1 | h2 | h3 | h4 | h5
        · rw [if_pos h1]; linarith only [hn2, hn3, hn4, hn5]
        · rw [if_pos h2]; linarith only [hn1, hn3, hn4, hn5]
        · rw [if_pos h3]; linarith only [hn1, hn2, hn4, hn5]
        · rw [if_pos h4]; linarith only [hn1, hn2, hn3, hn5]
        · rw [if_pos h5]; linarith only [hn1, hn2, hn3, hn4]
      · rw [if_neg h]; linarith only [hn1, hn2, hn3, hn4, hn5]
    have hmul := mul_le_mul_of_nonneg_left hind hcw
    linarith only [hmul]
  obtain ⟨hC1, hC2, hC3⟩ := exists_H_C123 hr_eq hHr_eq hp0_eq hm_ge hT₀ hp0 hp_le hp1
    hK₀p_le hKTp_ge hKHp_le hKT_le_KH hKH_le_K₀ hKΔ_pos hK₀_minus_KH hq_exp
  obtain ⟨hC4, hC5⟩ := exists_H_C45 hr_eq hD_eq hHr_eq hm_ge hr_even hp0 hp1
    hKTp_le hKHp_le hKT_le_KH hKH_le_K₀ hq_exp
  have hterm2 : (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω *
      (if ¬ BC ω then
        (Fintype.card (Box (2 * r) → Bool) : ℝ)⁻¹ *
          ∑ s : Box (2 * r) → Bool, if ¬ isGoodBox r K₀ s ω then (1 : ℝ) else 0
       else 0)) ≤ 1 / 100 := by
    calc
      _ ≤ ∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω * (1 / 100 : ℝ) := by
            apply Finset.sum_le_sum; intro ω _
            have hcw := clockWeight_nonneg hp0.le hp1 K₀ ω
            by_cases hbc : BC ω
            · simp only [hbc, not_true_eq_false, ↓reduceIte, mul_zero]; positivity
            · simp only [hbc, not_false_eq_true, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left
                (exists_H_inner hm_eq hr_eq hL_eq hstep_eq hk_eq hD_eq hm_ge hKT_le_KH hKH_le_K₀ hq_poly ω hbc hdet_good) hcw
      _ = (∑ ω : Fin K₀ → Box (2 * r) → Bool, clockWeight p K₀ ω) * (1 / 100 : ℝ) :=
            (Finset.sum_mul _ _ _).symm
      _ = 1 / 100 := by rw [sum_clockWeight_eq_one, one_mul]
  linarith only [hsplit, hclk_split, hC1, hC2, hC3, hC4, hC5, hterm2]

open scoped Classical in
/-- **Main Theorem of `ProofH.lean`**: Finite-test hypothesis (H) holds unconditionally! -/
noncomputable def exists_H : HypH := by
  have h_lim_poly : Filter.Tendsto (fun q : ℕ =>
      (16 * (2 * ((40 * q : ℕ) : ℝ) ^ 12) ^ 2) ^ 2 *
        (10 ^ 14 / ((40 * q : ℕ) : ℝ) ^ 2) ^ 40) Filter.atTop (nhds 0) := by
    have hrew : ∀ q : ℕ, q ≥ 1 →
        (16 * (2 * ((40 * q : ℕ) : ℝ) ^ 12) ^ 2) ^ 2 *
          (10 ^ 14 / ((40 * q : ℕ) : ℝ) ^ 2) ^ 40 =
        ((16 * 4 : ℝ) ^ 2 * (10 ^ 14 : ℝ) ^ 40 / (40 : ℝ) ^ 32) / ((q : ℝ) ^ 32) := by
      intro q hq
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hq0]
      ring
    refine Filter.Tendsto.congr' (by filter_upwards [Filter.eventually_ge_atTop 1] with q hq; exact (hrew q hq).symm) ?_
    have hpow : Filter.Tendsto (fun q : ℕ => (q : ℝ) ^ 32) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun q => by
        have hnat : q ≤ q ^ 32 := Nat.le_self_pow (by norm_num : 32 ≠ 0) q
        exact_mod_cast hnat) tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds (x := ((16 * 4 : ℝ) ^ 2 * (10 ^ 14 : ℝ) ^ 40 / (40 : ℝ) ^ 32))).div_atTop hpow
  have h_lim_exp : Filter.Tendsto (fun q : ℕ =>
      (16 * ((40 * q : ℕ) : ℝ) ^ 36) * Real.exp (-((40 * q : ℕ) : ℝ) / 2)) Filter.atTop (nhds 0) := by
    have hrew : ∀ q : ℕ,
        (16 * ((40 * q : ℕ) : ℝ) ^ 36) * Real.exp (-((40 * q : ℕ) : ℝ) / 2) =
        (16 * (40 : ℝ) ^ 36) * (((q : ℝ) ^ 36) * (Real.exp (-20)) ^ q) := by
      intro q
      rw [← Real.exp_nat_mul]
      push_cast
      have h1 : (q : ℝ) * (-20 : ℝ) = -(40 * (q : ℝ)) / 2 := by ring
      rw [h1]; ring
    simp_rw [hrew]
    have hbase : Filter.Tendsto (fun q : ℕ => (q : ℝ) ^ 36 * (Real.exp (-20)) ^ q) Filter.atTop (nhds 0) := by
      have hlt : Real.exp (-20) < 1 := by
        rw [Real.exp_lt_one_iff]; norm_num
      have hpos : 0 ≤ Real.exp (-20) := (Real.exp_pos _).le
      simpa using tendsto_pow_const_mul_const_pow_of_lt_one 36 hpos hlt
    have hmul : Filter.Tendsto (fun q : ℕ => (16 * (40 : ℝ) ^ 36) * ((q : ℝ) ^ 36 * (Real.exp (-20)) ^ q))
        Filter.atTop (nhds ((16 * (40 : ℝ) ^ 36) * 0)) :=
      (tendsto_const_nhds (x := (16 * (40 : ℝ) ^ 36))).mul hbase
    rwa [mul_zero] at hmul
  have hev1 := h_lim_poly.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 100 : ℝ) ^ 2 by norm_num))
  have hev2 := h_lim_exp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1000 by norm_num))
  have hex_q : ∃ q : ℕ, 100 ≤ q ∧
      (16 * (2 * ((40 * q : ℕ) : ℝ) ^ 12) ^ 2) ^ 2 * (10 ^ 14 / ((40 * q : ℕ) : ℝ) ^ 2) ^ 40 < (1 / 100 : ℝ) ^ 2 ∧
      (16 * ((40 * q : ℕ) : ℝ) ^ 36) * Real.exp (-((40 * q : ℕ) : ℝ) / 2) < 1 / 1000 :=
    ((Filter.eventually_ge_atTop 100).and (hev1.and hev2)).exists
  let q : ℕ := Classical.choose hex_q
  have hq_spec := Classical.choose_spec hex_q
  let m : ℕ := 40 * q
  let r : ℕ := 2 * m ^ 12
  let L : ℕ := m ^ 5
  let step_d : ℕ := L / 40
  let k : ℕ := step_d / 4
  let D : ℕ := 40 * m
  let T_real : ℝ := (m : ℝ)
  let H_real : ℝ := (r : ℝ) / 100
  let T₀ : ℝ := H_real + 2 * (m : ℝ)
  let p₀ : ℝ := min (1 / 1000) (1 / (1000 * (T₀ + 1) * (16 * (r : ℝ) ^ 4 + 1)))
  exact exists_H_core q m r L step_d k D T_real H_real T₀ p₀
    hq_spec.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hq_spec.2.1 hq_spec.2.2

end MO270761


/-!
# Master Exponential Locality Theorem (`Locality.lean`)

Combines `ProofH.exists_H` (Sections 1–5 of `@bug2k4`'s `Proof.md`) with
`TilePercolation.localApproxSpec_of_H` (`TorusLimits.md`) to deliver
`theorem localApproxSpec : LocalApproxSpec`!
-/

namespace MO270761

/-- Unconditional Master Exponential Locality Theorem for `mo-270761`! -/
noncomputable def localApproxSpec : LocalApproxSpec :=
  localApproxSpec_of_H exists_H

end MO270761


namespace MO270761

open OMA.S_mo_270761

lemma execList_eq_foldl {V : Type} (G : GridGraph V) (ext : Bool)
    (s : V → Bool) (rs : List (V → Bool)) :
    execList G ext s rs = rs.foldl (stepClocks G ext) s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih _

lemma execFin_torus_eq_foldl (n K : ℕ) (s : State n) (ω : Fin K → Site n → Bool) :
    execFin (torusGraph n) false s ω =
      (List.ofFn ω).foldl (fun st r w => if r w then vote st w else st w) s := by
  rw [execFin, execList_eq_foldl]
  have hstep : stepClocks (torusGraph n) false =
      fun st r w => if r w then vote st w else st w := by
    funext st r w
    simp only [stepClocks, voteG_torusGraph]
  rw [hstep]

lemma localFinal_eq_foldl (n L K : ℕ) (v : Site n) (s : State n)
    (ω : Fin K → Site n → Bool) :
    localFinal n L K v s ω =
      let m := n + 3
      let emb (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Site n :=
        (⟨(v.1.1 + u.1.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩,
         ⟨(v.2.1 + u.2.1 + m - L % m) % m, Nat.mod_lt _ (by omega)⟩)
      let bv (st : Fin (2 * L + 1) × Fin (2 * L + 1) → Bool)
          (u : Fin (2 * L + 1) × Fin (2 * L + 1)) : Bool :=
        decide (3 ≤ (st u).toNat +
          (if h : u.1.1 + 1 < 2 * L + 1 then st (⟨u.1.1 + 1, h⟩, u.2) else false).toNat +
          (if h : 0 < u.1.1 then st (⟨u.1.1 - 1, by omega⟩, u.2) else false).toNat +
          (if h : u.2.1 + 1 < 2 * L + 1 then st (u.1, ⟨u.2.1 + 1, h⟩) else false).toNat +
          (if h : 0 < u.2.1 then st (u.1, ⟨u.2.1 - 1, by omega⟩) else false).toNat)
      (List.ofFn (fun t u => ω t (emb u))).foldl
        (fun st r u => if r u then bv st u else st u)
        (fun u => s (emb u)) (⟨L, by omega⟩, ⟨L, by omega⟩) := by
  dsimp only [localFinal, execFin, embedBox, boxCenter]
  rw [execList_eq_foldl]
  have hstep : stepClocks (boxGraph (2 * L + 1)) false =
      fun st r u => if r u then
        decide (3 ≤ (st u).toNat +
          (if h : u.1.1 + 1 < 2 * L + 1 then st (⟨u.1.1 + 1, h⟩, u.2) else false).toNat +
          (if h : 0 < u.1.1 then st (⟨u.1.1 - 1, by omega⟩, u.2) else false).toNat +
          (if h : u.2.1 + 1 < 2 * L + 1 then st (u.1, ⟨u.2.1 + 1, h⟩) else false).toNat +
          (if h : 0 < u.2.1 then st (u.1, ⟨u.2.1 - 1, by omega⟩) else false).toNat)
      else st u := by
    funext st r u
    simp only [stepClocks, voteG, maj5, readNbr, boxGraph]
    split_ifs <;> rfl
  rw [hstep]

end MO270761

theorem OMA.solution : OMA.R_mo_270761_R2_H2_R1.H1 := by
  refine ⟨MO270761.localApproxSpec.C, MO270761.localApproxSpec.c,
    MO270761.localApproxSpec.p₀, MO270761.localApproxSpec.T₀,
    MO270761.localApproxSpec.hC, MO270761.localApproxSpec.hc,
    MO270761.localApproxSpec.hp₀, MO270761.localApproxSpec.hp₀_le,
    MO270761.localApproxSpec.hT₀, ?_⟩
  intro n L hL v p hp0 hp1 K hK
  have h := MO270761.localApproxSpec.approx n L hL v hp0 hp1 K hK
  simpa only [MO270761.torusWeight, MO270761.clockWeight, MO270761.bernWeight,
    MO270761.execFin_torus_eq_foldl, MO270761.localFinal_eq_foldl] using h
