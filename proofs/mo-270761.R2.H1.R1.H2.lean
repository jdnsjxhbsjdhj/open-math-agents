import OMAReductions.R_mo_270761_R2_H1_R1

-- Proof of mo-270761.R2.H1.R1.H2 (Four-Block Characteristic-Function Comparison from Locality)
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
# Module 4A: Unconditional Exact Means, Symmetries, Hoeffding Tail, and 6×6 Frozen-Ring Variance Lower Bound

Provides unconditional exact identities and bounds for `mo-270761` (`R2.H1` & `R2.H2`):
1. `torusExp` and `clockExp` expectations + `bridge_tv` limit transfer.
2. Exact bit-flip and translation invariance (`E[I] = E[F] = N / 2`, `E[D] = 0`).
3. Hoeffding / Chernoff exponential tail for initial count `I = ones s`.
4. Unconditional `6 × 6` frozen-ring pairing lower bounds:
   `Var(F) ≥ 2^(-42) * (n + 3)^2` and `Var(D) ≥ 2^(-45) * (n + 3)^2` for all `n ≥ 3`.
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators
open OMA.S_mo_270761

/-! ## 1. Torus expectation, clock expectation, and `bridge_tv` transfer -/

/-- Exact expectation of `g s t` under uniform `s : State n` and `t ~ run ((n+3)^2) s`. -/
noncomputable def torusExp (n : ℕ) (g : State n → State n → ℝ) : ℝ :=
  (Fintype.card (State n) : ℝ)⁻¹ *
    ∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t

/-- Finite Bernoulli-clock expectation of `g s (execFin (torusGraph n) false s ω)`. -/
noncomputable def clockExp (n : ℕ) (p : ℝ) (K : ℕ) (g : State n → State n → ℝ) : ℝ :=
  (Fintype.card (State n) : ℝ)⁻¹ *
    ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      clockWeight p K ω * g s (execFin (torusGraph n) false s ω)

lemma clockExp_eq_execProb (n : ℕ) (p : ℝ) (K : ℕ) (g : State n → State n → ℝ) :
    clockExp n p K g =
      (Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, ∑ t : State n, execProb n p K s t * g s t := by
  unfold clockExp execProb
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  have h1 : ∀ t : State n,
      clockWeight p K ω * (if execFin (torusGraph n) false s ω = t then (1 : ℝ) else 0) * g s t =
      if execFin (torusGraph n) false s ω = t then clockWeight p K ω * g s t else 0 := by
    intro t; split_ifs <;> ring
  simp_rw [h1]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma abs_clockExp_sub_torusExp_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L_blk K : ℕ) (hK : (n + 3) ^ 2 * L_blk ≤ K)
    (g : State n → State n → ℝ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ s t, |g s t| ≤ B) :
    |clockExp n p K g - torusExp n g| ≤
      B * (2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
           2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk) := by
  rw [clockExp_eq_execProb, torusExp, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Finset.sum_sub_distrib]
  have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := State n)
  have hrow : ∀ s : State n,
      |∑ t : State n, execProb n p K s t * g s t -
       ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t| ≤
      B * (2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
           2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk) := by
    intro s
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ t : State n, (execProb n p K s t * g s t - (run ((n + 3) ^ 2) s t).toReal * g s t)|
          ≤ ∑ t : State n, |execProb n p K s t * g s t - (run ((n + 3) ^ 2) s t).toReal * g s t| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : State n, |execProb n p K s t - (run ((n + 3) ^ 2) s t).toReal| * |g s t| := by
            apply Finset.sum_congr rfl; intro t _
            rw [← sub_mul, abs_mul]
      _ ≤ ∑ t : State n, |execProb n p K s t - (run ((n + 3) ^ 2) s t).toReal| * B := by
            apply Finset.sum_le_sum; intro t _
            exact mul_le_mul_of_nonneg_left (hg s t) (abs_nonneg _)
      _ = B * tvDist n (execProb n p K s) (fun t => (run ((n + 3) ^ 2) s t).toReal) := by
            rw [← Finset.sum_mul, mul_comm]; rfl
      _ ≤ B * (2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
               2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk) := by
            apply mul_le_mul_of_nonneg_left _ hB
            exact bridge_tv n hp0 hp1 L_blk ((n + 3) ^ 2) s (totalEnergy_torus_le n false s) K hK
  calc
    (Fintype.card (State n) : ℝ)⁻¹ *
        |∑ s : State n, (∑ t : State n, execProb n p K s t * g s t -
          ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t)|
        ≤ (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ s : State n, |∑ t : State n, execProb n p K s t * g s t -
            ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t| := by
          apply mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
            (inv_nonneg.mpr hcard_pos.le)
    _ ≤ (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ _s : State n, B * (2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
            2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk) := by
          apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hrow s))
            (inv_nonneg.mpr hcard_pos.le)
    _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

lemma one_sub_pow_le_exp {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) :
    (1 - p) ^ L ≤ Real.exp (-(L : ℝ) * p) := by
  calc
    (1 - p) ^ L ≤ (Real.exp (-p)) ^ L := by
      apply pow_le_pow_left₀ (by linarith)
      linarith [Real.add_one_le_exp (-p)]
    _ = Real.exp ((L : ℝ) * (-p)) := (Real.exp_nat_mul (-p) L).symm
    _ = Real.exp (-(L : ℝ) * p) := by ring_nf

/-- For any torus size `n`, thresholds `p₀ > 0, T₀ > 0`, and tolerance `δ > 0`,
there exist `(p, L_blk, K)` with `0 < p ≤ min p₀ 1`, `T₀ ≤ K * p`, `(n+3)^2 * L_blk ≤ K`,
bridge TV error `≤ δ`, and `(1 - p)^K ≤ δ`. -/
lemma exists_bridge_params (n : ℕ) {p₀ T₀ δ : ℝ}
    (hp₀ : 0 < p₀) (hT₀ : 0 < T₀) (hδ : 0 < δ) :
    ∃ (p : ℝ) (L_blk K : ℕ),
      0 < p ∧ p ≤ p₀ ∧ p ≤ 1 ∧ T₀ ≤ (K : ℝ) * p ∧ (n + 3) ^ 2 * L_blk ≤ K ∧
      2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
        2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ δ ∧
      (1 - p) ^ K ≤ δ := by
  let N : ℕ := (n + 3) ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let T_blk : ℝ := max 1 (max (Real.log (4 * (N : ℝ) / δ)) (Real.log (1 / δ)))
  have hTblk_pos : 0 < T_blk := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let T_tot : ℝ := max T₀ ((N : ℝ) * T_blk)
  have hTtot_pos : 0 < T_tot := lt_of_lt_of_le hT₀ (le_max_left _ _)
  let p' : ℝ := min (min p₀ 1) (δ / (4 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2))
  have hp'_pos : 0 < p' := by apply lt_min (lt_min hp₀ zero_lt_one); positivity
  have hp'_le_p0 : p' ≤ p₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hp'_le_1 : p' ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hp'_small : p' ≤ δ / (4 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2) := min_le_right _ _
  let L' : ℕ := Nat.ceil (T_blk / p')
  let K' : ℕ := max (N * L') (Nat.ceil (T_tot / p'))
  have hL'_ge : T_blk ≤ (L' : ℝ) * p' := (div_le_iff₀ hp'_pos).mp (Nat.le_ceil _)
  have hL'_le : (L' : ℝ) * p' ≤ T_blk + p' := by
    have hlt : (L' : ℝ) < T_blk / p' + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm := mul_le_mul_of_nonneg_right hlt.le hp'_pos.le
    rw [add_mul, div_mul_cancel₀ _ hp'_pos.ne', one_mul] at hm
    exact hm
  have hK'_ge_NL : N * L' ≤ K' := le_max_left _ _
  have hK'_ge_T : T_tot ≤ (K' : ℝ) * p' := by
    have h1 : (Nat.ceil (T_tot / p') : ℝ) ≤ (K' : ℝ) := by exact_mod_cast le_max_right (N * L') _
    exact (div_le_iff₀ hp'_pos).mp (le_trans (Nat.le_ceil _) h1)
  have hK'_le : (K' : ℝ) * p' ≤ T_tot + (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := Nat.one_le_pow 2 (n + 3) (by omega)
      exact_mod_cast this
    have h1 : ((N * L' : ℕ) : ℝ) * p' ≤ T_tot + (N : ℝ) := by
      rw [Nat.cast_mul, mul_assoc]
      have hNT : (N : ℝ) * T_blk ≤ T_tot := le_max_right _ _
      nlinarith [hL'_le, hp'_le_1]
    have h2 : (Nat.ceil (T_tot / p') : ℝ) * p' ≤ T_tot + (N : ℝ) := by
      have hlt : (Nat.ceil (T_tot / p') : ℝ) < T_tot / p' + 1 := Nat.ceil_lt_add_one (by positivity)
      have hm := mul_le_mul_of_nonneg_right hlt.le hp'_pos.le
      rw [add_mul, div_mul_cancel₀ _ hp'_pos.ne', one_mul] at hm
      linarith [hp'_le_1, hN1]
    have hKmax : (K' : ℝ) = max ((N * L' : ℕ) : ℝ) (Nat.ceil (T_tot / p') : ℝ) := by
      simp [K', Nat.cast_max]
    rw [hKmax, max_mul_of_nonneg _ _ hp'_pos.le]
    exact max_le h1 h2
  have hterm1 : 2 * (K' : ℝ) * (N : ℝ) ^ 2 * p' ^ 2 ≤ δ / 2 := by
    have h1 : 2 * (K' : ℝ) * (N : ℝ) ^ 2 * p' ^ 2 = 2 * ((K' : ℝ) * p') * (N : ℝ) ^ 2 * p' := by ring
    rw [h1]
    calc
      2 * ((K' : ℝ) * p') * (N : ℝ) ^ 2 * p'
          ≤ 2 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2 * (δ / (4 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2)) := by
            have hnn1 : 0 ≤ 2 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2 := by positivity
            have hnn2 : 0 ≤ (K' : ℝ) * p' := by positivity
            gcongr
      _ = δ / 2 := by
            have hden : 4 * (T_tot + (N : ℝ)) * (N : ℝ) ^ 2 ≠ 0 := by positivity
            field_simp [hden]
            ring
  have hterm2 : 2 * (N : ℝ) * (1 - p') ^ L' ≤ δ / 2 := by
    have hexp : (1 - p') ^ L' ≤ Real.exp (-T_blk) := by
      refine (one_sub_pow_le_exp hp'_pos.le hp'_le_1 L').trans ?_
      exact Real.exp_le_exp.mpr (by linarith)
    have hlog : Real.log (4 * (N : ℝ) / δ) ≤ T_blk :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hexp2 : Real.exp (-T_blk) ≤ δ / (4 * (N : ℝ)) := by
      rw [Real.exp_neg]
      have hpos : 0 < 4 * (N : ℝ) / δ := by positivity
      have hle : 4 * (N : ℝ) / δ ≤ Real.exp T_blk := by
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr hlog
      have hinv := inv_anti₀ hpos hle
      simpa [inv_div] using hinv
    calc
      2 * (N : ℝ) * (1 - p') ^ L'
          ≤ 2 * (N : ℝ) * (δ / (4 * (N : ℝ))) := by
            exact mul_le_mul_of_nonneg_left (hexp.trans hexp2) (by positivity)
      _ = δ / 2 := by field_simp [hN_pos.ne']; ring
  have hterm3 : (1 - p') ^ K' ≤ δ := by
    have hKL : L' ≤ K' := le_trans (Nat.le_mul_of_pos_left L' (by dsimp [N]; positivity)) hK'_ge_NL
    have hexp : (1 - p') ^ K' ≤ Real.exp (-T_blk) := by
      refine (pow_le_pow_of_le_one (by linarith) (by linarith) hKL).trans ?_
      exact (one_sub_pow_le_exp hp'_pos.le hp'_le_1 L').trans (Real.exp_le_exp.mpr (by linarith))
    have hlog : Real.log (1 / δ) ≤ T_blk := le_trans (le_max_right _ _) (le_max_right _ _)
    have hle : 1 / δ ≤ Real.exp T_blk := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 1 / δ)]
      exact Real.exp_le_exp.mpr hlog
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 / δ) hle
    rw [Real.exp_neg] at hexp
    simpa [one_div, inv_inv] using hexp.trans hinv
  exact ⟨p', L', K', hp'_pos, hp'_le_p0, hp'_le_1, le_trans (le_max_left _ _) hK'_ge_T,
    hK'_ge_NL, by linarith, hterm3⟩

/-- Limit transfer helper: if `clockExp n p K g ≤ M + δ` holds for arbitrarily small `p` and large `K`,
then `torusExp n g ≤ M`. -/
lemma torusExp_le_of_clockExp (n : ℕ) (g : State n → State n → ℝ) (M : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ (p : ℝ) (L_blk K : ℕ),
      0 ≤ p ∧ p ≤ 1 ∧ (n + 3) ^ 2 * L_blk ≤ K ∧
      2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
        2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ δ ∧
      clockExp n p K g ≤ M + δ) :
    torusExp n g ≤ M := by
  -- Bound `|g s t| ≤ B` on the finite type `State n × State n`
  let B : ℝ := (∑ s : State n, ∑ t : State n, |g s t|) + 1
  have hB : 0 < B := by
    have : 0 ≤ ∑ s : State n, ∑ t : State n, |g s t| :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    linarith
  have hg : ∀ s t, |g s t| ≤ B := fun s t => by
    have h1 : |g s t| ≤ ∑ t' : State n, |g s t'| :=
      Finset.single_le_sum (f := fun t' => |g s t'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
    have h2 : ∑ t' : State n, |g s t'| ≤ ∑ s' : State n, ∑ t' : State n, |g s' t'| :=
      Finset.single_le_sum (f := fun s' => ∑ t' : State n, |g s' t'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ s)
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε / (B + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨p, L_blk, K, hp0, hp1, hK, htv, hclk⟩ := h δ hδ
  have hdiff := abs_clockExp_sub_torusExp_le n hp0 hp1 L_blk K hK g hB.le hg
  have h1 : torusExp n g - clockExp n p K g ≤ B * δ := by
    have := (abs_le.mp hdiff).1
    have hmul := mul_le_mul_of_nonneg_left htv hB.le
    linarith
  have h2 : B * δ + δ = ε := by
    dsimp [δ]; field_simp [(by linarith : B + 1 ≠ 0)]
  linarith

/-! ## 2. Exact Bit-Flip and Translation Symmetries, and Exact Means -/

lemma voteG_torus_ext_indep (n : ℕ) (e₁ e₂ : Bool) (s : State n) (v : Site n) :
    voteG (torusGraph n) e₁ s v = voteG (torusGraph n) e₂ s v := by
  rw [voteG_torusGraph, voteG_torusGraph]

lemma stepClocks_torus_ext_indep (n : ℕ) (e₁ e₂ : Bool) (s r : State n) :
    stepClocks (torusGraph n) e₁ s r = stepClocks (torusGraph n) e₂ s r := by
  ext v; unfold stepClocks; rw [voteG_torus_ext_indep n e₁ e₂ s v]

lemma execList_torus_ext_indep (n : ℕ) (e₁ e₂ : Bool) (s : State n) (rs : List (State n)) :
    execList (torusGraph n) e₁ s rs = execList (torusGraph n) e₂ s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [execList, stepClocks_torus_ext_indep n e₁ e₂ s r]
    exact ih _

lemma execFin_torus_not (n : ℕ) (s : State n) {K : ℕ} (ω : Fin K → Site n → Bool) :
    execFin (torusGraph n) false (fun v => !s v) ω =
      fun v => !execFin (torusGraph n) false s ω v := by
  ext v
  unfold execFin
  rw [execList_torus_ext_indep n false (!false) (fun v => !s v)]
  exact execList_not (torusGraph n) false s (List.ofFn ω) v

lemma clockExp_flip (n : ℕ) (p : ℝ) (K : ℕ) (g : State n → State n → ℝ) :
    clockExp n p K (fun s t => g (fun v => !s v) (fun v => !t v)) = clockExp n p K g := by
  unfold clockExp
  congr 1
  let e : State n ≃ State n :=
    { toFun := fun s v => !s v
      invFun := fun s v => !s v
      left_inv := fun s => by ext v; simp
      right_inv := fun s => by ext v; simp }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro ω _
  dsimp [e]
  rw [execFin_torus_not]
  have hnn : (fun v => !(!s v)) = s := by ext v; simp
  have hnn2 : (fun v => !(!execFin (torusGraph n) false s ω v)) = execFin (torusGraph n) false s ω := by
    ext v; simp
  rw [hnn, hnn2]

lemma torusExp_flip (n : ℕ) (g : State n → State n → ℝ) :
    torusExp n (fun s t => g (fun v => !s v) (fun v => !t v)) = torusExp n g := by
  have hle : ∀ h : State n → State n → ℝ,
      torusExp n (fun s t => h (fun v => !s v) (fun v => !t v)) ≤ torusExp n h := by
    intro h
    apply torusExp_le_of_clockExp n _ (torusExp n h)
    intro δ hδ
    let B : ℝ := (∑ s : State n, ∑ t : State n, |h s t|) + 1
    have hB : 0 < B := by
      have : 0 ≤ ∑ s : State n, ∑ t : State n, |h s t| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      linarith
    have hh : ∀ s t, |h s t| ≤ B := fun s t => by
      have h1 : |h s t| ≤ ∑ t' : State n, |h s t'| :=
        Finset.single_le_sum (f := fun t' => |h s t'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
      have h2 : ∑ t' : State n, |h s t'| ≤ ∑ s' : State n, ∑ t' : State n, |h s' t'| :=
        Finset.single_le_sum (f := fun s' => ∑ t' : State n, |h s' t'|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ s)
      linarith
    let δ' : ℝ := min δ (δ / B)
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    obtain ⟨p, L_blk, K, hp0, _, hp1, _, hK, htv, _⟩ :=
      exists_bridge_params n zero_lt_one zero_lt_one hδ'
    refine ⟨p, L_blk, K, hp0.le, hp1, hK, htv.trans (min_le_left _ _), ?_⟩
    rw [clockExp_flip]
    have hdiff := abs_clockExp_sub_torusExp_le n hp0.le hp1 L_blk K hK h hB.le hh
    have h2 : clockExp n p K h - torusExp n h ≤ B * δ' :=
      (abs_le.mp hdiff).2.trans (mul_le_mul_of_nonneg_left htv hB.le)
    have h3 : B * δ' ≤ δ := by
      calc B * δ' ≤ B * (δ / B) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
        _ = δ := mul_div_cancel₀ δ hB.ne'
    linarith
  apply le_antisymm (hle g)
  have h2 := hle (fun s t => g (fun v => !s v) (fun v => !t v))
  have hsimp : (fun s t : State n => g (fun v => !(!s v)) (fun v => !(!t v))) = g := by
    ext s t; simp
  rw [hsimp] at h2
  exact h2

/-- Shift a torus configuration by `a : Site n`. -/
def shiftState {n : ℕ} (a : Site n) (s : State n) : State n :=
  fun v => s (v.1 + a.1, v.2 + a.2)

lemma stepClocks_torus_shift (n : ℕ) (a : Site n) (s r : State n) :
    stepClocks (torusGraph n) false (shiftState a s) (shiftState a r) =
      shiftState a (stepClocks (torusGraph n) false s r) := by
  ext ⟨i, j⟩
  dsimp only [stepClocks, shiftState]
  rw [voteG_torusGraph, voteG_torusGraph]
  unfold vote
  simp only [shiftState, add_assoc, add_comm, add_left_comm, sub_eq_add_neg]

lemma execList_torus_shift (n : ℕ) (a : Site n) (s : State n) (rs : List (State n)) :
    execList (torusGraph n) false (shiftState a s) (rs.map (shiftState a)) =
      shiftState a (execList (torusGraph n) false s rs) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, execList, stepClocks_torus_shift]
    exact ih _

lemma bernWeight_shift (n : ℕ) (a : Site n) (p : ℝ) (r : State n) :
    bernWeight p (shiftState a r) = bernWeight p r := by
  unfold bernWeight shiftState
  let e : Site n ≃ Site n :=
    { toFun := fun v => (v.1 + a.1, v.2 + a.2)
      invFun := fun v => (v.1 - a.1, v.2 - a.2)
      left_inv := fun ⟨i, j⟩ => by simp
      right_inv := fun ⟨i, j⟩ => by simp }
  exact Equiv.prod_comp e (fun v => if r v then p else 1 - p)

lemma clockExp_shift (n : ℕ) (a : Site n) (p : ℝ) (K : ℕ) (g : State n → State n → ℝ) :
    clockExp n p K (fun s t => g (shiftState a s) (shiftState a t)) = clockExp n p K g := by
  unfold clockExp
  congr 1
  let eS : State n ≃ State n :=
    { toFun := shiftState a
      invFun := shiftState (-a.1, -a.2)
      left_inv := fun s => by ext ⟨i, j⟩; simp [shiftState]
      right_inv := fun s => by ext ⟨i, j⟩; simp [shiftState] }
  let eW : (Fin K → Site n → Bool) ≃ (Fin K → Site n → Bool) :=
    { toFun := fun ω k => shiftState a (ω k)
      invFun := fun ω k => shiftState (-a.1, -a.2) (ω k)
      left_inv := fun ω => by ext k ⟨i, j⟩; simp [shiftState]
      right_inv := fun ω => by ext k ⟨i, j⟩; simp [shiftState] }
  rw [← Equiv.sum_comp eS.symm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Equiv.sum_comp eW.symm]
  apply Finset.sum_congr rfl
  intro ω _
  have hcw : clockWeight p K (eW.symm ω) = clockWeight p K ω := by
    unfold clockWeight
    apply Finset.prod_congr rfl
    intro k _
    exact bernWeight_shift n (-a.1, -a.2) p (ω k)
  have hex : execFin (torusGraph n) false (eS.symm s) (eW.symm ω) =
      eS.symm (execFin (torusGraph n) false s ω) := by
    unfold execFin
    have hlist : List.ofFn (eW.symm ω) = (List.ofFn ω).map (shiftState (-a.1, -a.2)) := by
      simp [eW, List.map_ofFn, Function.comp_def]
    rw [hlist]
    exact execList_torus_shift n (-a.1, -a.2) s (List.ofFn ω)
  dsimp only
  rw [hcw, hex]
  have hs1 : shiftState a (eS.symm s) = s := eS.apply_symm_apply s
  have hs2 : shiftState a (eS.symm (execFin (torusGraph n) false s ω)) =
      execFin (torusGraph n) false s ω := eS.apply_symm_apply _
  rw [hs1, hs2]

lemma torusExp_shift (n : ℕ) (a : Site n) (g : State n → State n → ℝ) :
    torusExp n (fun s t => g (shiftState a s) (shiftState a t)) = torusExp n g := by
  have hle : ∀ (a : Site n) (h : State n → State n → ℝ),
      torusExp n (fun s t => h (shiftState a s) (shiftState a t)) ≤ torusExp n h := by
    intro a h
    apply torusExp_le_of_clockExp n _ (torusExp n h)
    intro δ hδ
    let B : ℝ := (∑ s : State n, ∑ t : State n, |h s t|) + 1
    have hB : 0 < B := by
      have : 0 ≤ ∑ s : State n, ∑ t : State n, |h s t| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      linarith
    have hh : ∀ s t, |h s t| ≤ B := fun s t => by
      have h1 : |h s t| ≤ ∑ t' : State n, |h s t'| :=
        Finset.single_le_sum (f := fun t' => |h s t'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
      have h2 : ∑ t' : State n, |h s t'| ≤ ∑ s' : State n, ∑ t' : State n, |h s' t'| :=
        Finset.single_le_sum (f := fun s' => ∑ t' : State n, |h s' t'|)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ s)
      linarith
    let δ' : ℝ := min δ (δ / B)
    have hδ' : 0 < δ' := lt_min hδ (by positivity)
    obtain ⟨p, L_blk, K, hp0, _, hp1, _, hK, htv, _⟩ :=
      exists_bridge_params n zero_lt_one zero_lt_one hδ'
    refine ⟨p, L_blk, K, hp0.le, hp1, hK, htv.trans (min_le_left _ _), ?_⟩
    rw [clockExp_shift]
    have hdiff := abs_clockExp_sub_torusExp_le n hp0.le hp1 L_blk K hK h hB.le hh
    have h2 : clockExp n p K h - torusExp n h ≤ B * δ' :=
      (abs_le.mp hdiff).2.trans (mul_le_mul_of_nonneg_left htv hB.le)
    have h3 : B * δ' ≤ δ := by
      calc B * δ' ≤ B * (δ / B) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB.le
        _ = δ := mul_div_cancel₀ δ hB.ne'
    linarith
  apply le_antisymm (hle a g)
  have h2 := hle (-a.1, -a.2) (fun s t => g (shiftState a s) (shiftState a t))
  have hsimp : (fun s t : State n =>
      g (shiftState a (shiftState (-a.1, -a.2) s)) (shiftState a (shiftState (-a.1, -a.2) t))) = g := by
    ext s t
    have hst : ∀ u : State n, shiftState a (shiftState (-a.1, -a.2) u) = u := fun u => by
      ext ⟨i, j⟩; simp [shiftState]
    rw [hst s, hst t]
  rw [hsimp] at h2
  exact h2

lemma torusExp_const (n : ℕ) (c : ℝ) : torusExp n (fun _ _ => c) = c := by
  unfold torusExp
  have hrun_sum : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := by
    intro s
    have hts := (run ((n + 3) ^ 2) s).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
  have hinner : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * c = c := fun s => by
    rw [← Finset.sum_mul, hrun_sum s, one_mul]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (State n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := State n)
  exact inv_mul_cancel_left₀ hcard c

lemma torusExp_add (n : ℕ) (g₁ g₂ : State n → State n → ℝ) :
    torusExp n (fun s t => g₁ s t + g₂ s t) = torusExp n g₁ + torusExp n g₂ := by
  unfold torusExp
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]

lemma torusExp_sub (n : ℕ) (g₁ g₂ : State n → State n → ℝ) :
    torusExp n (fun s t => g₁ s t - g₂ s t) = torusExp n g₁ - torusExp n g₂ := by
  unfold torusExp
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]

lemma torusExp_neg (n : ℕ) (g : State n → State n → ℝ) :
    torusExp n (fun s t => -g s t) = -torusExp n g := by
  unfold torusExp
  simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg]

lemma torusExp_antisym_eq_zero (n : ℕ) (g : State n → State n → ℝ)
    (hg : ∀ s t, g (fun v => !s v) (fun v => !t v) = -g s t) :
    torusExp n g = 0 := by
  have h := torusExp_flip n g
  simp_rw [hg] at h
  rw [torusExp_neg] at h
  linarith

lemma ones_not (n : ℕ) (s : State n) :
    ones (fun v => !s v) + ones s = (n + 3) ^ 2 := by
  unfold ones
  have h1 : Finset.univ.filter (fun v : Site n => (fun v => !s v) v = true) =
      Finset.univ.filter (fun v : Site n => ¬ (s v = true)) := by
    ext v; dsimp; cases s v <;> simp
  rw [h1, add_comm]
  have hdisj : Disjoint (Finset.univ.filter (fun v : Site n => s v = true))
      (Finset.univ.filter (fun v : Site n => ¬ (s v = true))) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion : Finset.univ.filter (fun v : Site n => s v = true) ∪
      Finset.univ.filter (fun v : Site n => ¬ (s v = true)) = Finset.univ := by
    ext v; simp
  rw [hunion]
  simp [Site, Fintype.card_prod, Fintype.card_fin, sq]

lemma torusExp_ones_final (n : ℕ) :
    torusExp n (fun _ t => (ones t : ℝ)) = ((n + 3) ^ 2 : ℝ) / 2 := by
  have h := torusExp_antisym_eq_zero n (fun _ t => (ones t : ℝ) - ((n + 3) ^ 2 : ℝ) / 2) (by
    intro _ t
    have hnot : (ones (fun v => !t v) : ℝ) + (ones t : ℝ) = ((n + 3) ^ 2 : ℝ) := by
      exact_mod_cast ones_not n t
    linarith)
  rw [torusExp_sub, torusExp_const] at h
  linarith

lemma torusExp_ones_init (n : ℕ) :
    torusExp n (fun s _ => (ones s : ℝ)) = ((n + 3) ^ 2 : ℝ) / 2 := by
  have h := torusExp_antisym_eq_zero n (fun s _ => (ones s : ℝ) - ((n + 3) ^ 2 : ℝ) / 2) (by
    intro s _
    have hnot : (ones (fun v => !s v) : ℝ) + (ones s : ℝ) = ((n + 3) ^ 2 : ℝ) := by
      exact_mod_cast ones_not n s
    linarith)
  rw [torusExp_sub, torusExp_const] at h
  linarith

lemma torusExp_diff_eq_zero (n : ℕ) :
    torusExp n (fun s t => (ones t : ℝ) - (ones s : ℝ)) = 0 := by
  rw [torusExp_sub, torusExp_ones_final, torusExp_ones_init, sub_self]

lemma integral_countLaw_id (n : ℕ) :
    ∫ y : ℝ, y ∂countLaw n = ((n + 3) ^ 2 : ℝ) / 2 := by
  rw [integral_countLaw]
  exact torusExp_ones_final n

/-! ## 3. Hoeffding / Chernoff exponential tail for initial count `I = ones s` -/

lemma sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.cosh x := by
  let g : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · exact ((differentiable_id.mul Real.differentiable_cosh).sub Real.differentiable_sinh).differentiableOn
    · intro u hu
      have hd : HasDerivAt g (u * Real.sinh u) u := by
        have h1 : HasDerivAt (fun u => u * Real.cosh u) (1 * Real.cosh u + u * Real.sinh u) u :=
          (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
        have h2 : HasDerivAt Real.sinh (Real.cosh u) u := Real.hasDerivAt_sinh u
        have heq : 1 * Real.cosh u + u * Real.sinh u - Real.cosh u = u * Real.sinh u := by ring
        rw [← heq]
        exact h1.sub h2
      rw [hd.deriv]
      have hu0 : 0 ≤ u := by
        rw [interior_Ici] at hu; exact hu.le
      exact mul_nonneg hu0 (Real.sinh_nonneg_iff.mpr hu0)
  have h0 : g 0 ≤ g x := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

lemma cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) := by
    intro y hy
    let h : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
    have hh_anti : AntitoneOn h (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact ((Real.continuous_exp.comp (continuous_neg.comp
          ((continuous_pow 2).div_const 2))).mul Real.continuous_cosh).continuousOn
      · exact ((Real.differentiable_exp.comp (differentiable_neg.comp
          ((differentiable_pow 2).div_const 2))).mul Real.differentiable_cosh).differentiableOn
      · intro u hu
        have hu0 : 0 ≤ u := by rw [interior_Ici] at hu; exact hu.le
        have hd1 : HasDerivAt (fun u => -(u ^ 2 / 2)) (-u) u := by
          have hraw := ((hasDerivAt_pow 2 u).div_const 2).neg
          have heq : -((2 : ℕ) * u ^ (2 - 1) / 2) = -u := by norm_num
          rw [← heq]
          exact hraw
        have hd : HasDerivAt h (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
          have hraw := (hd1.exp).mul (Real.hasDerivAt_cosh u)
          have heq : Real.exp (-(u ^ 2 / 2)) * (-u) * Real.cosh u +
              Real.exp (-(u ^ 2 / 2)) * Real.sinh u =
              Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u) := by ring
          rw [← heq]
          exact hraw
        rw [hd.deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [sinh_le_mul_cosh hu0])
    have h0 : h y ≤ h 0 := hh_anti (Set.mem_Ici.mpr le_rfl) hy hy
    simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, Real.cosh_zero, mul_one] at h0
    have hmul := mul_le_mul_of_nonneg_left h0 (Real.exp_pos (y ^ 2 / 2)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact hmul
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · simpa [Real.cosh_neg, neg_sq] using hnonneg (-x) (neg_nonneg.mpr hx)

lemma mgf_ones (n : ℕ) (lam : ℝ) :
    (Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n, Real.exp (lam * (2 * (ones s : ℝ) - ((n + 3) ^ 2 : ℝ))) =
    (Real.cosh lam) ^ ((n + 3) ^ 2) := by
  have hN : Fintype.card (Site n) = (n + 3) ^ 2 := by
    simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
  have hcard : (Fintype.card (State n) : ℝ) = (2 : ℝ) ^ ((n + 3) ^ 2) := by
    rw [Fintype.card_fun, Fintype.card_bool, hN]; norm_cast
  have hexp_s : ∀ s : State n,
      Real.exp (lam * (2 * (ones s : ℝ) - ((n + 3) ^ 2 : ℝ))) =
      ∏ v : Site n, Real.exp (if s v = true then lam else -lam) := by
    intro s
    rw [← Real.exp_sum]
    congr 1
    have hsum : ∑ v : Site n, (if s v = true then lam else -lam) =
        lam * (2 * (ones s : ℝ) - (Fintype.card (Site n) : ℝ)) := by
      have hite : ∀ v : Site n, (if s v = true then lam else -lam) =
          lam * (2 * (if s v = true then (1 : ℝ) else 0) - 1) := by
        intro v; split_ifs <;> ring
      simp_rw [hite, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [ones, Finset.sum_boole]
    rw [hsum, hN]
    norm_cast
  simp_rw [hexp_s]
  rw [← Fintype.prod_sum (fun (_ : Site n) (b : Bool) => Real.exp (if b = true then lam else -lam))]
  have hpair : ∑ b : Bool, Real.exp (if b = true then lam else -lam) = 2 * Real.cosh lam := by
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp; ring
  simp_rw [hpair, Finset.prod_const, Finset.card_univ, hN, mul_pow, hcard]
  have h2 : (2 : ℝ) ^ ((n + 3) ^ 2) ≠ 0 := by positivity
  exact inv_mul_cancel_left₀ h2 _

/-- Two-sided Hoeffding inequality for `I = ones s` under uniform `s : State n`. -/
theorem hoeffding_ones (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n, (if t ≤ |(ones s : ℝ) - ((n + 3) ^ 2 : ℝ) / 2| then (1 : ℝ) else 0) ≤
    2 * Real.exp (-2 * t ^ 2 / ((n + 3) ^ 2 : ℝ)) := by
  let N : ℝ := ((n + 3) ^ 2 : ℝ)
  have hN : 0 < N := by positivity
  let lam : ℝ := 2 * t / N
  have hlam : 0 ≤ lam := by positivity
  have hcard_nn : 0 ≤ (Fintype.card (State n) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hupper : ∀ s : State n,
      (if t ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) ≤
      Real.exp (-(2 * lam * t)) *
        (Real.exp (lam * (2 * (ones s : ℝ) - N)) + Real.exp ((-lam) * (2 * (ones s : ℝ) - N))) := by
    intro s
    split_ifs with h
    · rw [le_abs] at h
      rcases h with h1 | h2
      · have hge : 1 ≤ Real.exp (-(2 * lam * t)) * Real.exp (lam * (2 * (ones s : ℝ) - N)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have hpos : 0 ≤ Real.exp (-(2 * lam * t)) * Real.exp ((-lam) * (2 * (ones s : ℝ) - N)) := by
          positivity
        linarith
      · have hge : 1 ≤ Real.exp (-(2 * lam * t)) * Real.exp ((-lam) * (2 * (ones s : ℝ) - N)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        have hpos : 0 ≤ Real.exp (-(2 * lam * t)) * Real.exp (lam * (2 * (ones s : ℝ) - N)) := by
          positivity
        linarith
    · positivity
  calc
    (Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, (if t ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)
        ≤ (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ s : State n, Real.exp (-(2 * lam * t)) *
            (Real.exp (lam * (2 * (ones s : ℝ) - N)) + Real.exp ((-lam) * (2 * (ones s : ℝ) - N))) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hupper s)) hcard_nn
    _ = Real.exp (-(2 * lam * t)) *
          ((Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n, Real.exp (lam * (2 * (ones s : ℝ) - N)) +
           (Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n, Real.exp ((-lam) * (2 * (ones s : ℝ) - N))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ = Real.exp (-(2 * lam * t)) * ((Real.cosh lam) ^ ((n + 3) ^ 2) + (Real.cosh (-lam)) ^ ((n + 3) ^ 2)) := by
          rw [mgf_ones n lam, mgf_ones n (-lam)]
    _ = 2 * (Real.exp (-(2 * lam * t)) * (Real.cosh lam) ^ ((n + 3) ^ 2)) := by
          rw [Real.cosh_neg]; ring
    _ ≤ 2 * (Real.exp (-(2 * lam * t)) * (Real.exp (lam ^ 2 / 2)) ^ ((n + 3) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          exact pow_le_pow_left₀ (Real.cosh_pos lam).le (cosh_le_exp_half_sq lam) _
    _ = 2 * Real.exp (-2 * t ^ 2 / N) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          have hNcast : (((n + 3) ^ 2 : ℕ) : ℝ) = N := by simp [N]
          rw [hNcast]
          dsimp [lam]
          field_simp [hN.ne']
          ring

/-- Specialization of `hoeffding_ones` at `t = m * √m` (`m = n + 3`): tail `≤ 2 * exp (-2 * m)`. -/
theorem hoeffding_ones_sqrt (n : ℕ) :
    (Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n,
        (if ((n + 3 : ℝ) * Real.sqrt (n + 3 : ℝ)) ≤ |(ones s : ℝ) - ((n + 3) ^ 2 : ℝ) / 2|
         then (1 : ℝ) else 0) ≤
    2 * Real.exp (-2 * (n + 3 : ℝ)) := by
  have hm : (0 : ℝ) ≤ (n + 3 : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
  have h := hoeffding_ones n (t := (n + 3 : ℝ) * Real.sqrt (n + 3 : ℝ)) (by positivity)
  refine h.trans_eq ?_
  congr 2
  rw [mul_pow, Real.sq_sqrt hm]
  field_simp [hm_pos.ne']

/-- Specialization of `hoeffding_ones` at `t = N / 4` (for `I ≤ N / 4` in `H2`): tail `≤ 2 * exp (-N / 8)`. -/
theorem hoeffding_ones_quarter (n : ℕ) :
    (Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n, (if (ones s : ℝ) ≤ ((n + 3) ^ 2 : ℝ) / 4 then (1 : ℝ) else 0) ≤
    2 * Real.exp (-((n + 3) ^ 2 : ℝ) / 8) := by
  let N : ℝ := ((n + 3) ^ 2 : ℝ)
  have hN : 0 < N := by positivity
  have hsub : ∀ s : State n,
      (if (ones s : ℝ) ≤ N / 4 then (1 : ℝ) else 0) ≤
      (if N / 4 ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) := by
    intro s
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      rw [le_abs]; right; linarith
    · exact zero_le_one
    · exact le_rfl
  calc
    (Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, (if (ones s : ℝ) ≤ N / 4 then (1 : ℝ) else 0)
        ≤ (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ s : State n, (if N / 4 ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hsub s))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ 2 * Real.exp (-2 * (N / 4) ^ 2 / N) := hoeffding_ones n (by positivity)
    _ = 2 * Real.exp (-N / 8) := by congr 2; field_simp [hN.ne']; ring

/-! ## 4. Unconditional 6×6 Frozen-Ring Pairing Variance Lower Bound -/

/-- Rademacher / Walsh variance identity: summing `(c + ∑_{b ∈ A} Δ b * 1_{ε b})^2` over all
`ε : A → Bool` gives at least `2^|A| * (1/4) * ∑_{b ∈ A} (Δ b)^2`. -/
lemma rademacher_sq_sum_ge {α : Type*} [DecidableEq α] (A : Finset α) (c : ℝ) (Δ : α → ℝ) :
    (2 : ℝ) ^ A.card * ((1 / 4 : ℝ) * ∑ b ∈ A, (Δ b) ^ 2) ≤
      ∑ ε : {b // b ∈ A} → Bool,
        (c + ∑ b : {b // b ∈ A}, if ε b then Δ b.1 else 0) ^ 2 := by
  -- Rewrite `if ε b then Δ b else 0 = Δ b / 2 + (if ε b then 1/2 else -1/2) * Δ b`
  let c' : ℝ := c + (1 / 2 : ℝ) * ∑ b ∈ A, Δ b
  let sign (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)
  have hrew : ∀ ε : {b // b ∈ A} → Bool,
      c + (∑ b : {b // b ∈ A}, if ε b then Δ b.1 else 0) =
      c' + ∑ b : {b // b ∈ A}, sign (ε b) * Δ b.1 := by
    intro ε
    have h1 : ∀ b : {b // b ∈ A},
        (if ε b then Δ b.1 else 0) = (1 / 2 : ℝ) * Δ b.1 + sign (ε b) * Δ b.1 := by
      intro b; cases ε b <;> dsimp [sign] <;> ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsumA : ∑ b : {b // b ∈ A}, Δ b.1 = ∑ b ∈ A, Δ b := Finset.sum_coe_sort A Δ
    rw [hsumA]
    dsimp [c']
    ring
  simp_rw [hrew]
  -- Expand `(c' + S ε)^2 = c'^2 + 2*c'*S ε + (S ε)^2`
  have hsum_sign_zero : ∀ b : {b // b ∈ A},
      ∑ ε : {b // b ∈ A} → Bool, sign (ε b) = 0 := by
    intro b
    let flip : ({b // b ∈ A} → Bool) ≃ ({b // b ∈ A} → Bool) :=
      { toFun := fun ε x => if x = b then !ε x else ε x
        invFun := fun ε x => if x = b then !ε x else ε x
        left_inv := fun ε => by ext x; dsimp; by_cases hx : x = b <;> simp [hx]
        right_inv := fun ε => by ext x; dsimp; by_cases hx : x = b <;> simp [hx] }
    have h := Equiv.sum_comp flip (fun ε => sign (ε b))
    have hneg : ∀ ε : {b // b ∈ A} → Bool, sign (flip ε b) = -sign (ε b) := by
      intro ε; dsimp [flip]; rw [if_pos rfl]; cases ε b <;> simp [sign]
    simp_rw [hneg, Finset.sum_neg_distrib] at h
    linarith
  have hsum_cross_zero : ∀ b₁ b₂ : {b // b ∈ A}, b₁ ≠ b₂ →
      ∑ ε : {b // b ∈ A} → Bool, sign (ε b₁) * sign (ε b₂) = 0 := by
    intro b₁ b₂ hne
    let flip : ({b // b ∈ A} → Bool) ≃ ({b // b ∈ A} → Bool) :=
      { toFun := fun ε x => if x = b₁ then !ε x else ε x
        invFun := fun ε x => if x = b₁ then !ε x else ε x
        left_inv := fun ε => by ext x; dsimp; by_cases hx : x = b₁ <;> simp [hx]
        right_inv := fun ε => by ext x; dsimp; by_cases hx : x = b₁ <;> simp [hx] }
    have h := Equiv.sum_comp flip (fun ε => sign (ε b₁) * sign (ε b₂))
    have hneg : ∀ ε : {b // b ∈ A} → Bool,
        sign (flip ε b₁) * sign (flip ε b₂) = -(sign (ε b₁) * sign (ε b₂)) := by
      intro ε
      dsimp [flip]
      rw [if_pos rfl, if_neg hne.symm]
      cases ε b₁ <;> cases ε b₂ <;> simp [sign]
    simp_rw [hneg, Finset.sum_neg_distrib] at h
    linarith
  have hcardE : (Fintype.card ({b // b ∈ A} → Bool) : ℝ) = (2 : ℝ) ^ A.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]; norm_cast
  have hlin : ∑ ε : {b // b ∈ A} → Bool, (∑ b : {b // b ∈ A}, sign (ε b) * Δ b.1) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro b _
    rw [← Finset.sum_mul, hsum_sign_zero b, zero_mul]
  have hsq : ∑ ε : {b // b ∈ A} → Bool, (∑ b : {b // b ∈ A}, sign (ε b) * Δ b.1) ^ 2 =
      (2 : ℝ) ^ A.card * ((1 / 4 : ℝ) * ∑ b ∈ A, (Δ b) ^ 2) := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ b₁ : {b // b ∈ A},
        ∑ ε : {b // b ∈ A} → Bool, ∑ b₂ : {b // b ∈ A},
          (sign (ε b₁) * Δ b₁.1) * (sign (ε b₂) * Δ b₂.1) =
        (2 : ℝ) ^ A.card * ((1 / 4 : ℝ) * (Δ b₁.1 * Δ b₁.1)) := by
      intro b₁
      rw [Finset.sum_comm, Finset.sum_eq_single b₁]
      · have hsq_s : ∀ ε : {b // b ∈ A} → Bool,
            (sign (ε b₁) * Δ b₁.1) * (sign (ε b₁) * Δ b₁.1) = (1 / 4 : ℝ) * (Δ b₁.1 * Δ b₁.1) := by
          intro ε; cases ε b₁ <;> simp [sign] <;> ring
        simp_rw [hsq_s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardE]
      · intro b₂ _ hb₂
        have hpull : ∀ ε : {b // b ∈ A} → Bool,
            (sign (ε b₁) * Δ b₁.1) * (sign (ε b₂) * Δ b₂.1) =
            (sign (ε b₁) * sign (ε b₂)) * (Δ b₁.1 * Δ b₂.1) := fun _ => by ring
        simp_rw [hpull, ← Finset.sum_mul, hsum_cross_zero b₁ b₂ hb₂.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    simp_rw [hinner]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp_rw [← sq]
    rw [Finset.sum_coe_sort A (fun b => (Δ b) ^ 2)]
  have hexp : ∑ ε : {b // b ∈ A} → Bool, (c' + ∑ b : {b // b ∈ A}, sign (ε b) * Δ b.1) ^ 2 =
      (2 : ℝ) ^ A.card * c' ^ 2 +
        (2 : ℝ) ^ A.card * ((1 / 4 : ℝ) * ∑ b ∈ A, (Δ b) ^ 2) := by
    have h1 : ∀ ε : {b // b ∈ A} → Bool,
        (c' + ∑ b : {b // b ∈ A}, sign (ε b) * Δ b.1) ^ 2 =
        c' ^ 2 + 2 * c' * (∑ b : {b // b ∈ A}, sign (ε b) * Δ b.1) +
        (∑ b : {b // b ∈ A}, sign (ε b) * Δ b.1) ^ 2 := fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hlin, mul_zero, add_zero, hsq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardE]
  rw [hexp]
  have hnn : 0 ≤ (2 : ℝ) ^ A.card * c' ^ 2 := by positivity
  linarith

/-- Embed `6 × 6` block `b : Fin ((n+3)/6) × Fin ((n+3)/6)` and local offset `u : Fin 6 × Fin 6`
into `Site n`. -/
def sqSite (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (u : Fin 6 × Fin 6) : Site n :=
  (⟨6 * b.1.val + u.1.val, by omega⟩, ⟨6 * b.2.val + u.2.val, by omega⟩)

lemma sqSite_injective (n : ℕ) :
    Function.Injective (fun p : (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) × (Fin 6 × Fin 6) =>
      sqSite n p.1 p.2) := by
  rintro ⟨⟨b1, b2⟩, ⟨u1, u2⟩⟩ ⟨⟨c1, c2⟩, ⟨v1, v2⟩⟩ h
  simp only [sqSite, Prod.mk.injEq, Fin.ext_iff] at h
  have hb1 : b1.val = c1.val := by omega
  have hu1 : u1.val = v1.val := by omega
  have hb2 : b2.val = c2.val := by omega
  have hu2 : u2.val = v2.val := by omega
  exact Prod.ext (Prod.ext (Fin.ext hb1) (Fin.ext hb2)) (Prod.ext (Fin.ext hu1) (Fin.ext hu2))

/-- Boundary ring of a `6 × 6` block (20 sites). -/
def isRing6 (u : Fin 6 × Fin 6) : Bool :=
  decide (u.1.val = 0 ∨ u.1.val = 5 ∨ u.2.val = 0 ∨ u.2.val = 5)

/-- Pattern 0: all 36 sites `false` (permanently frozen). -/
def pat0 : Fin 6 × Fin 6 → Bool := fun _ => false

/-- Pattern F: center `2 × 2` square `{2,3} × {2,3}` is `true`, rest `false` (permanently frozen). -/
def patF : Fin 6 × Fin 6 → Bool := fun u =>
  decide ((u.1.val = 2 ∨ u.1.val = 3) ∧ (u.2.val = 2 ∨ u.2.val = 3))

/-- Pattern D: single `true` at `(2, 2)`, rest `false` (flips to `pat0` on first ring of `(2,2)`). -/
def patD : Fin 6 × Fin 6 → Bool := fun u =>
  decide (u.1.val = 2 ∧ u.2.val = 2)

lemma patF_ne_pat0 : patF ≠ pat0 := by
  intro h
  have := congrFun h (⟨2, by omega⟩, ⟨2, by omega⟩)
  simp [patF, pat0] at this

lemma patD_ne_pat0 : patD ≠ pat0 := by
  intro h
  have := congrFun h (⟨2, by omega⟩, ⟨2, by omega⟩)
  simp [patD, pat0] at this

lemma fin_add_one_val {m : ℕ} [NeZero m] (a : Fin m) (h : a.val + 1 < m) :
    (a + (1 : Fin m)) = ⟨a.val + 1, h⟩ := by
  ext
  change (a.val + 1 % m) % m = a.val + 1
  have hm : 1 < m := by omega
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt h]

lemma fin_sub_one_val {m : ℕ} [NeZero m] (a : Fin m) (h : 0 < a.val) :
    (a - (1 : Fin m)) = ⟨a.val - 1, by omega⟩ := by
  have ha := a.isLt
  have hadd : (⟨a.val - 1, by omega⟩ : Fin m) + 1 = a := by
    rw [fin_add_one_val ⟨a.val - 1, by omega⟩ (by dsimp; omega)]
    ext; dsimp; omega
  exact (eq_sub_of_add_eq hadd).symm

/-- Torus neighbor of an interior/non-edge site inside block `b` stays inside block `b` with no wraparound. -/
lemma sqSite_nbr_right (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (u : Fin 6 × Fin 6)
    (hu : u.1.val + 1 < 6) :
    ((sqSite n b u).1 + 1, (sqSite n b u).2) = sqSite n b (⟨u.1.val + 1, hu⟩, u.2) := by
  simp only [sqSite, Prod.mk.injEq, and_true]
  rw [fin_add_one_val _ (by dsimp; omega)]
  ext; dsimp; omega

lemma sqSite_nbr_left (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (u : Fin 6 × Fin 6)
    (hu : 0 < u.1.val) :
    ((sqSite n b u).1 - 1, (sqSite n b u).2) = sqSite n b (⟨u.1.val - 1, by omega⟩, u.2) := by
  simp only [sqSite, Prod.mk.injEq, and_true]
  rw [fin_sub_one_val _ (by dsimp; omega)]
  ext; dsimp; omega

lemma sqSite_nbr_up (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (u : Fin 6 × Fin 6)
    (hu : u.2.val + 1 < 6) :
    ((sqSite n b u).1, (sqSite n b u).2 + 1) = sqSite n b (u.1, ⟨u.2.val + 1, hu⟩) := by
  simp only [sqSite, Prod.mk.injEq, true_and]
  rw [fin_add_one_val _ (by dsimp; omega)]
  ext; dsimp; omega

lemma sqSite_nbr_down (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (u : Fin 6 × Fin 6)
    (hu : 0 < u.2.val) :
    ((sqSite n b u).1, (sqSite n b u).2 - 1) = sqSite n b (u.1, ⟨u.2.val - 1, by omega⟩) := by
  simp only [sqSite, Prod.mk.injEq, true_and]
  rw [fin_sub_one_val _ (by dsimp; omega)]
  ext; dsimp; omega

/-- Helper: if `s` is `false` on a site and on at least 2 of its 4 torus neighbors, its vote is `false`. -/
lemma maj5_false_of_two_false {a b c d : Bool}
    (h : (a = false ∧ b = false) ∨ (a = false ∧ c = false) ∨ (a = false ∧ d = false) ∨
         (b = false ∧ c = false) ∨ (b = false ∧ d = false) ∨ (c = false ∧ d = false)) :
    maj5 false a b c d = false := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma maj5_true_of_two_true {a b c d : Bool}
    (h : (a = true ∧ b = true) ∨ (a = true ∧ c = true) ∨ (a = true ∧ d = true) ∨
         (b = true ∧ c = true) ∨ (b = true ∧ d = true) ∨ (c = true ∧ d = true)) :
    maj5 true a b c d = true := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Any ring site of a `6 × 6` block whose 20-site ring is all `false` votes `false`! -/
lemma vote_ring6_false (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (s : State n)
    (hring : ∀ u : Fin 6 × Fin 6, isRing6 u = true → s (sqSite n b u) = false)
    (u : Fin 6 × Fin 6) (hu : isRing6 u = true) :
    voteG (torusGraph n) false s (sqSite n b u) = false := by
  unfold voteG readNbr torusGraph
  dsimp only
  rw [hring u hu]
  apply maj5_false_of_two_false
  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  simp only [isRing6, decide_eq_true_eq] at hu
  interval_cases i <;> interval_cases j <;> simp at hu
  all_goals
    first
    | (right; right; right; right; right; constructor
       · rw [sqSite_nbr_up n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_down n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))
    | (left; constructor
       · rw [sqSite_nbr_right n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_left n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))
    | (right; left; constructor
       · rw [sqSite_nbr_right n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_up n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))
    | (right; right; left; constructor
       · rw [sqSite_nbr_right n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_down n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))
    | (right; right; right; left; constructor
       · rw [sqSite_nbr_left n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_up n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))
    | (right; right; right; right; left; constructor
       · rw [sqSite_nbr_left n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6])
       · rw [sqSite_nbr_down n b _ (by dsimp; omega)]; exact hring _ (by simp [isRing6]))

/-- Both `pat0` and `patF` are 100% permanently frozen on every site of block `b`! -/
lemma vote_pat0_eq (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (s : State n)
    (hs : ∀ u : Fin 6 × Fin 6, s (sqSite n b u) = pat0 u) (u : Fin 6 × Fin 6) :
    voteG (torusGraph n) false s (sqSite n b u) = pat0 u := by
  by_cases hr : isRing6 u = true
  · exact vote_ring6_false n b s (fun w _ => hs w) u hr
  · have h1 : 0 < u.1.val ∧ u.1.val + 1 < 6 ∧ 0 < u.2.val ∧ u.2.val + 1 < 6 := by
      simp only [isRing6, decide_eq_true_eq] at hr; omega
    unfold voteG readNbr torusGraph
    dsimp only
    rw [hs u, sqSite_nbr_right n b u h1.2.1, sqSite_nbr_left n b u h1.1,
        sqSite_nbr_up n b u h1.2.2.2, sqSite_nbr_down n b u h1.2.2.1,
        hs, hs, hs, hs]
    rfl

lemma vote_patF_eq (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (s : State n)
    (hs : ∀ u : Fin 6 × Fin 6, s (sqSite n b u) = patF u) (u : Fin 6 × Fin 6) :
    voteG (torusGraph n) false s (sqSite n b u) = patF u := by
  by_cases hr : isRing6 u = true
  · have hpf : patF u = false := by
      rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      simp only [isRing6, patF, decide_eq_true_eq, decide_eq_false_iff_not] at hr ⊢; omega
    rw [hpf]
    exact vote_ring6_false n b s (fun w hw => by
      rw [hs w]; rcases w with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      simp only [isRing6, patF, decide_eq_true_eq, decide_eq_false_iff_not] at hw ⊢; omega) u hr
  · have h1 : 0 < u.1.val ∧ u.1.val + 1 < 6 ∧ 0 < u.2.val ∧ u.2.val + 1 < 6 := by
      simp only [isRing6, decide_eq_true_eq] at hr; omega
    unfold voteG readNbr torusGraph
    dsimp only
    rw [hs u, sqSite_nbr_right n b u h1.2.1, sqSite_nbr_left n b u h1.1,
        sqSite_nbr_up n b u h1.2.2.2, sqSite_nbr_down n b u h1.2.2.1,
        hs, hs, hs, hs]
    rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    dsimp only at h1
    interval_cases i <;> interval_cases j <;> rfl

/-- For `patD` (single `true` at `(2, 2)`): every site ≠ `(2, 2)` votes `false`, and `(2, 2)` votes `false`! -/
lemma vote_patD_eq_false (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) (s : State n)
    (hs : ∀ u : Fin 6 × Fin 6, s (sqSite n b u) = patD u) (u : Fin 6 × Fin 6) :
    voteG (torusGraph n) false s (sqSite n b u) = false := by
  by_cases hr : isRing6 u = true
  · exact vote_ring6_false n b s (fun w hw => by
      rw [hs w]; rcases w with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      simp only [isRing6, patD, decide_eq_true_eq, decide_eq_false_iff_not] at hw ⊢; omega) u hr
  · have h1 : 0 < u.1.val ∧ u.1.val + 1 < 6 ∧ 0 < u.2.val ∧ u.2.val + 1 < 6 := by
      simp only [isRing6, decide_eq_true_eq] at hr; omega
    unfold voteG readNbr torusGraph
    dsimp only
    rw [hs u, sqSite_nbr_right n b u h1.2.1, sqSite_nbr_left n b u h1.1,
        sqSite_nbr_up n b u h1.2.2.2, sqSite_nbr_down n b u h1.2.2.1,
        hs, hs, hs, hs]
    rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    dsimp only at h1
    interval_cases i <;> interval_cases j <;> rfl

/-- A site outside block `b` never reads any interior site of block `b`! -/
lemma nbr_of_not_in_block (n : ℕ) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6))
    (v : Site n) (hv : ∀ u : Fin 6 × Fin 6, sqSite n b u ≠ v)
    (d : Fin 4) (u : Fin 6 × Fin 6)
    (h : (torusGraph n).nbr v d = some (sqSite n b u)) :
    isRing6 u = true := by
  -- By symmetry, `v` is a neighbor of `sqSite n b u`. If `u` were not on the ring,
  -- all 4 neighbors of `sqSite n b u` lie inside block `b`, contradicting `hv`!
  by_contra hnot
  have h1 : 0 < u.1.val ∧ u.1.val + 1 < 6 ∧ 0 < u.2.val ∧ u.2.val + 1 < 6 := by
    simp only [isRing6, decide_eq_true_eq] at hnot; omega
  have hback : (torusGraph n).nbr (sqSite n b u) (oppDir d) = some v := by
    have := ((torusGraph n).symm v (sqSite n b u) d).mp h
    simpa [oppDir] using this
  fin_cases d <;> dsimp [oppDir, torusGraph] at hback <;> cases hback
  · exact hv _ (sqSite_nbr_left n b u h1.1).symm
  · exact hv _ (sqSite_nbr_right n b u h1.2.1).symm
  · exact hv _ (sqSite_nbr_down n b u h1.2.2.1).symm
  · exact hv _ (sqSite_nbr_up n b u h1.2.2.2).symm

/-- Predicate: state `s` matches `pat0` or `pat` on every block in `A`. -/
def MatchesOn {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s : State n)
    (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) : Prop :=
  (∀ u, s (sqSite n b u) = pat0 u) ∨ (∀ u, s (sqSite n b u) = pat u)

instance {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s : State n)
    (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) : Decidable (MatchesOn pat s b) := by
  unfold MatchesOn; infer_instance

/-- Active blocks of `s` for pattern `pat`: those matching `pat0` or `pat`. -/
def activeBlocks {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s : State n) :
    Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) :=
  Finset.univ.filter (fun b => MatchesOn pat s b)

/-- Replace every active block of `s` with `pat0` (canonical fiber representative). -/
def canonState {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s : State n) : State n :=
  fun v =>
    if ∃ b ∈ activeBlocks pat s, ∃ u : Fin 6 × Fin 6, sqSite n b u = v then false
    else s v

/-- Given a base state `s₀`, an active set `A`, and choices `ε : {b // b ∈ A} → Bool`,
patch each block `b ∈ A` to `if ε b then pat else pat0`. -/
noncomputable def patchState {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s₀ : State n)
    (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (ε : {b // b ∈ A} → Bool) : State n :=
  fun v =>
    if h : ∃ p : {b // b ∈ A} × (Fin 6 × Fin 6), sqSite n p.1.1 p.2 = v then
      let p := Classical.choose h
      if ε p.1 then pat p.2 else pat0 p.2
    else s₀ v

lemma sqSite_eq_iff (n : ℕ) {b₁ b₂ : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)} {u₁ u₂ : Fin 6 × Fin 6}
    (h : sqSite n b₁ u₁ = sqSite n b₂ u₂) : b₁ = b₂ ∧ u₁ = u₂ := by
  have hinj := sqSite_injective n (a₁ := (b₁, u₁)) (a₂ := (b₂, u₂)) h
  exact Prod.mk.inj hinj

lemma patchState_in_block {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s₀ : State n)
    (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (ε : {b // b ∈ A} → Bool) (b : {b // b ∈ A}) (u : Fin 6 × Fin 6) :
    patchState pat s₀ A ε (sqSite n b.1 u) = if ε b then pat u else pat0 u := by
  unfold patchState
  have hex : ∃ p : {b // b ∈ A} × (Fin 6 × Fin 6), sqSite n p.1.1 p.2 = sqSite n b.1 u :=
    ⟨(b, u), rfl⟩
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have ⟨hb1, hu⟩ := sqSite_eq_iff n hspec
  have hp : Classical.choose hex = (b, u) := Prod.ext (Subtype.ext hb1) hu
  dsimp only
  rw [hp]

lemma patchState_out_block {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (s₀ : State n)
    (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (ε : {b // b ∈ A} → Bool) (v : Site n)
    (hv : ∀ b ∈ A, ∀ u : Fin 6 × Fin 6, sqSite n b u ≠ v) :
    patchState pat s₀ A ε v = s₀ v := by
  unfold patchState
  rw [dif_neg]
  rintro ⟨⟨⟨b, hb⟩, u⟩, hbu⟩
  exact hv b hb u hbu

/-- Decoupling for `patF`: on any `s = patchState patF s₀ A ε` (with `s₀` having `pat0` on `A`),
`execList` equals `s` on every block `b ∈ A`, and outside `A` equals `execList` from `s₀`! -/
lemma execList_patchF (n : ℕ) (s₀ : State n)
    (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (hs₀ : ∀ b ∈ A, ∀ u, s₀ (sqSite n b u) = pat0 u)
    (ε : {b // b ∈ A} → Bool) (rs : List (State n)) :
    (∀ b : {b // b ∈ A}, ∀ u,
      execList (torusGraph n) false (patchState patF s₀ A ε) rs (sqSite n b.1 u) =
        if ε b then patF u else pat0 u) ∧
    (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) →
      execList (torusGraph n) false (patchState patF s₀ A ε) rs v =
        execList (torusGraph n) false s₀ rs v) := by
  -- Prove a stronger step-preserving invariant for any two states `s₁, s₂`
  suffices hgen : ∀ (s₁ s₂ : State n) (rs : List (State n)),
      (∀ b : {b // b ∈ A}, ∀ u, s₁ (sqSite n b.1 u) = if ε b then patF u else pat0 u) →
      (∀ b ∈ A, ∀ u, s₂ (sqSite n b u) = pat0 u) →
      (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) → s₁ v = s₂ v) →
      (∀ b : {b // b ∈ A}, ∀ u,
        execList (torusGraph n) false s₁ rs (sqSite n b.1 u) = if ε b then patF u else pat0 u) ∧
      (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) →
        execList (torusGraph n) false s₁ rs v = execList (torusGraph n) false s₂ rs v) by
    exact hgen (patchState patF s₀ A ε) s₀ rs
      (fun b u => patchState_in_block patF s₀ A ε b u) hs₀
      (fun v hv => patchState_out_block patF s₀ A ε v hv)
  intro s₁ s₂ rs
  induction rs generalizing s₁ s₂ with
  | nil =>
    intro h1 _ h3
    exact ⟨h1, h3⟩
  | cons r rs ih =>
    intro h1 h2 h3
    apply ih
    · intro b u
      unfold stepClocks
      by_cases hru : r (sqSite n b.1 u) = true
      · rw [if_pos hru]
        cases hε : ε b with
        | false =>
          have h0 : ∀ w, s₁ (sqSite n b.1 w) = pat0 w := fun w => by rw [h1 b w, hε]; rfl
          simpa [hε] using vote_pat0_eq n b.1 s₁ h0 u
        | true =>
          have hF : ∀ w, s₁ (sqSite n b.1 w) = patF w := fun w => by rw [h1 b w, hε]; rfl
          simpa [hε] using vote_patF_eq n b.1 s₁ hF u
      · rw [if_neg hru]
        exact h1 b u
    · intro b hb u
      unfold stepClocks
      by_cases hru : r (sqSite n b u) = true
      · rw [if_pos hru]
        exact vote_pat0_eq n b s₂ (h2 b hb) u
      · rw [if_neg hru]
        exact h2 b hb u
    · intro v hv
      unfold stepClocks
      by_cases hrv : r v = true
      · rw [if_pos hrv, if_pos hrv]
        unfold voteG
        have hnr : ∀ d : Fin 4,
            readNbr (torusGraph n) false s₁ v d = readNbr (torusGraph n) false s₂ v d := by
          intro d
          unfold readNbr
          cases hgd : (torusGraph n).nbr v d with
          | none => rfl
          | some w =>
            dsimp only
            by_cases hw : ∃ b ∈ A, ∃ u, sqSite n b u = w
            · obtain ⟨b, hb, u, hbu⟩ := hw
              subst hbu
              have hring : isRing6 u = true := nbr_of_not_in_block n b v (hv b hb) d u hgd
              rw [h1 ⟨b, hb⟩ u, h2 b hb u]
              have hpf : patF u = false := by
                rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
                simp only [isRing6, patF, decide_eq_true_eq, decide_eq_false_iff_not] at hring ⊢
                omega
              split_ifs <;> simp [pat0, hpf]
            · push Not at hw
              exact h3 w hw
        rw [h3 v hv, hnr 0, hnr 1, hnr 2, hnr 3]
      · rw [if_neg hrv, if_neg hrv]
        exact h3 v hv

/-- Decoupling for `patD`: on `s = patchState patD s₀ A ε`, each block `b ∈ A` stays `pat0` if
`ε b = false`, flips to `pat0` if `ε b = true` and `(2, 2)` rings in `rs`, and stays `patD` otherwise;
outside `A`, `execList` is identical to `execList` from `s₀`! -/
lemma execList_patchD (n : ℕ) (s₀ : State n)
    (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (hs₀ : ∀ b ∈ A, ∀ u, s₀ (sqSite n b u) = pat0 u)
    (ε : {b // b ∈ A} → Bool) (rs : List (State n)) :
    (∀ b : {b // b ∈ A}, ∀ u,
      execList (torusGraph n) false (patchState patD s₀ A ε) rs (sqSite n b.1 u) =
        if ε b ∧ ∀ r ∈ rs, r (sqSite n b.1 (⟨2, by omega⟩, ⟨2, by omega⟩)) = false
        then patD u else pat0 u) ∧
    (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) →
      execList (torusGraph n) false (patchState patD s₀ A ε) rs v =
        execList (torusGraph n) false s₀ rs v) := by
  let c22 : Fin 6 × Fin 6 := (⟨2, by omega⟩, ⟨2, by omega⟩)
  suffices hgen : ∀ (s₁ s₂ : State n) (e : {b // b ∈ A} → Bool) (rs : List (State n)),
      (∀ b : {b // b ∈ A}, ∀ u, s₁ (sqSite n b.1 u) = if e b then patD u else pat0 u) →
      (∀ b ∈ A, ∀ u, s₂ (sqSite n b u) = pat0 u) →
      (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) → s₁ v = s₂ v) →
      (∀ b : {b // b ∈ A}, ∀ u,
        execList (torusGraph n) false s₁ rs (sqSite n b.1 u) =
          if e b ∧ ∀ r ∈ rs, r (sqSite n b.1 c22) = false then patD u else pat0 u) ∧
      (∀ v, (∀ b ∈ A, ∀ u, sqSite n b u ≠ v) →
        execList (torusGraph n) false s₁ rs v = execList (torusGraph n) false s₂ rs v) by
    exact hgen (patchState patD s₀ A ε) s₀ ε rs
      (fun b u => patchState_in_block patD s₀ A ε b u) hs₀
      (fun v hv => patchState_out_block patD s₀ A ε v hv)
  intro s₁ s₂ e rs
  induction rs generalizing s₁ s₂ e with
  | nil =>
    intro h1 _ h3
    refine ⟨fun b u => ?_, h3⟩
    simp only [execList]
    by_cases he : e b = true <;> simpa [he] using h1 b u
  | cons r rs ih =>
    intro h1 h2 h3
    let e' : {b // b ∈ A} → Bool := fun b => e b && !(r (sqSite n b.1 c22))
    have hstep := ih (stepClocks (torusGraph n) false s₁ r) (stepClocks (torusGraph n) false s₂ r) e'
      (by
        intro b u
        unfold stepClocks
        cases he : e b with
        | false =>
          have h0 : ∀ w, s₁ (sqSite n b.1 w) = pat0 w := fun w => by rw [h1 b w, he]; rfl
          simp only [e', he, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          by_cases hru : r (sqSite n b.1 u) = true
          · rw [if_pos hru]; exact vote_pat0_eq n b.1 s₁ h0 u
          · rw [if_neg hru]; exact h0 u
        | true =>
          have hD : ∀ w, s₁ (sqSite n b.1 w) = patD w := fun w => by rw [h1 b w, he]; rfl
          cases hr22 : r (sqSite n b.1 c22) with
          | true =>
            simp only [e', he, hr22, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            by_cases hru : r (sqSite n b.1 u) = true
            · rw [if_pos hru]; exact vote_patD_eq_false n b.1 s₁ hD u
            · rw [if_neg hru, hD u]
              have hne : u ≠ c22 := fun h => by rw [h, hr22] at hru; exact hru rfl
              simp only [patD, pat0, decide_eq_false_iff_not]
              rintro ⟨h1, h2⟩
              exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
          | false =>
            simp only [e', he, hr22, Bool.not_false, Bool.and_true, ↓reduceIte]
            by_cases hru : r (sqSite n b.1 u) = true
            · rw [if_pos hru, vote_patD_eq_false n b.1 s₁ hD u]
              have hne : u ≠ c22 := fun h => by rw [h, hr22] at hru; cases hru
              symm
              simp only [patD, decide_eq_false_iff_not]
              rintro ⟨h1, h2⟩
              exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
            · rw [if_neg hru]; exact hD u)
      (by
        intro b hb u
        unfold stepClocks
        by_cases hru : r (sqSite n b u) = true
        · rw [if_pos hru]; exact vote_pat0_eq n b s₂ (h2 b hb) u
        · rw [if_neg hru]; exact h2 b hb u)
      (by
        intro v hv
        unfold stepClocks
        by_cases hrv : r v = true
        · rw [if_pos hrv, if_pos hrv]
          unfold voteG
          have hnr : ∀ d : Fin 4,
              readNbr (torusGraph n) false s₁ v d = readNbr (torusGraph n) false s₂ v d := by
            intro d
            unfold readNbr
            cases hgd : (torusGraph n).nbr v d with
            | none => rfl
            | some w =>
              dsimp only
              by_cases hw : ∃ b ∈ A, ∃ u, sqSite n b u = w
              · obtain ⟨b, hb, u, hbu⟩ := hw
                subst hbu
                have hring : isRing6 u = true := nbr_of_not_in_block n b v (hv b hb) d u hgd
                rw [h1 ⟨b, hb⟩ u, h2 b hb u]
                have hpd : patD u = false := by
                  rcases u with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
                  simp only [isRing6, patD, decide_eq_true_eq, decide_eq_false_iff_not] at hring ⊢
                  omega
                split_ifs <;> simp [pat0, hpd]
              · push Not at hw
                exact h3 w hw
          rw [h3 v hv, hnr 0, hnr 1, hnr 2, hnr 3]
        · rw [if_neg hrv, if_neg hrv]; exact h3 v hv)
    refine ⟨fun b u => ?_, hstep.2⟩
    rw [execList, hstep.1 b u]
    congr 1
    simp only [e', Bool.and_eq_true, Bool.not_eq_true', List.mem_cons, forall_eq_or_imp, and_assoc]

/-- Exact sum decomposition of `ones (patchState ...)` over blocks `b ∈ A` and outside `A`. -/
lemma ones_block_decomp (n : ℕ) (A : Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)))
    (s : State n) :
    (ones s : ℝ) =
      (∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
        if s v = true then (1 : ℝ) else 0) +
      ∑ b ∈ A, ∑ u : Fin 6 × Fin 6, if s (sqSite n b u) = true then (1 : ℝ) else 0 := by
  let inA : Finset (Site n) := A.biUnion (fun b => Finset.univ.image (sqSite n b))
  have hones : (ones s : ℝ) = ∑ v : Site n, if s v = true then (1 : ℝ) else 0 := by
    simp [ones, Finset.sum_boole]
  rw [hones]
  have hcompl : Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v) =
      Finset.univ \ inA := by
    ext v
    simp [inA]
  rw [hcompl, ← Finset.sum_sdiff (Finset.subset_univ inA)]
  congr 1
  have hdisj : (A : Set _).PairwiseDisjoint (fun b => Finset.univ.image (sqSite n b)) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨u₂, _, heq⟩ := Finset.mem_image.mp hv2
    exact hne (sqSite_eq_iff n heq.symm).1
  rw [Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_image]
  intro u₁ _ u₂ _ heq
  exact (sqSite_eq_iff n heq).2

lemma sum_pat0_ones : (∑ u : Fin 6 × Fin 6, if pat0 u = true then (1 : ℝ) else 0) = 0 := by
  simp [pat0]

lemma sum_patF_ones : (∑ u : Fin 6 × Fin 6, if patF u = true then (1 : ℝ) else 0) = 4 := by
  have h : (∑ u : Fin 6 × Fin 6, if patF u = true then (1 : ℕ) else 0) = 4 := by decide
  exact_mod_cast h

lemma sum_patD_ones : (∑ u : Fin 6 × Fin 6, if patD u = true then (1 : ℝ) else 0) = 1 := by
  have h : (∑ u : Fin 6 × Fin 6, if patD u = true then (1 : ℕ) else 0) = 1 := by decide
  exact_mod_cast h

/-- Canonical fiber decomposition of `State n` by `(canonState pat s, activeBlocks pat s)`! -/
lemma sum_state_fiber_pairing {n : ℕ} (pat : Fin 6 × Fin 6 → Bool) (hpat : pat ≠ pat0)
    (f : State n → ℝ) (Δ : Fin ((n + 3) / 6) × Fin ((n + 3) / 6) → ℝ)
    (hf : ∀ s : State n,
      let A := activeBlocks pat s
      let s₀ := canonState pat s
      ∃ c : ℝ, ∀ ε : {b // b ∈ A} → Bool,
        f (patchState pat s₀ A ε) = c + ∑ b : {b // b ∈ A}, if ε b then Δ b.1 else 0) :
    (1 / 4 : ℝ) * ∑ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
        (Δ b) ^ 2 * ((Finset.univ.filter (fun s : State n => MatchesOn pat s b)).card : ℝ) ≤
      ∑ s : State n, (f s) ^ 2 := by
  -- Group `s : State n` by `key s := (canonState pat s, activeBlocks pat s)`.
  let key (s : State n) : State n × Finset (Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) :=
    (canonState pat s, activeBlocks pat s)
  -- For any `s`, show `canonState pat (patchState pat (canonState pat s) (activeBlocks pat s) ε) = canonState pat s`
  -- and `activeBlocks pat (patchState pat (canonState pat s) (activeBlocks pat s) ε) = activeBlocks pat s`,
  -- and `ε ↦ patchState pat (canonState pat s) (activeBlocks pat s) ε` is a bijection onto the fiber!
  have hfiber_biject : ∀ (F : State n → ℝ) (s : State n),
      ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = key s), F s' =
      ∑ ε : {b // b ∈ activeBlocks pat s} → Bool,
        F (patchState pat (canonState pat s) (activeBlocks pat s) ε) := by
    intro F s
    let A := activeBlocks pat s
    let s₀ := canonState pat s
    symm
    apply Finset.sum_bij (fun ε _ => patchState pat s₀ A ε)
    · -- maps into fiber
      intro ε _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Prod.mk.injEq]
      have hA_eq : activeBlocks pat (patchState pat s₀ A ε) = A := by
        ext b
        constructor
        · intro hbM
          have hM : MatchesOn pat (patchState pat s₀ A ε) b := (Finset.mem_filter.mp hbM).2
          by_contra hb
          have hout : ∀ u, patchState pat s₀ A ε (sqSite n b u) = s (sqSite n b u) := by
            intro u
            rw [patchState_out_block pat s₀ A ε (sqSite n b u) (fun b' hb' u' heq =>
              hb ((sqSite_eq_iff n heq).1 ▸ hb'))]
            unfold s₀ canonState
            rw [if_neg]
            rintro ⟨b', hb', u', heq⟩
            exact hb ((sqSite_eq_iff n heq).1 ▸ hb')
          have hMs : MatchesOn pat s b := by
            unfold MatchesOn at hM ⊢; simp_rw [← hout]; exact hM
          exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hMs⟩)
        · intro hb
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
          unfold MatchesOn
          cases hε : ε ⟨b, hb⟩ with
          | false => left; intro u; rw [patchState_in_block pat s₀ A ε ⟨b, hb⟩ u, hε]; rfl
          | true => right; intro u; rw [patchState_in_block pat s₀ A ε ⟨b, hb⟩ u, hε]; rfl
      refine ⟨?_, hA_eq⟩
      ext v
      unfold canonState
      rw [hA_eq]
      by_cases hv : ∃ b ∈ A, ∃ u : Fin 6 × Fin 6, sqSite n b u = v
      · rw [if_pos hv, if_pos hv]
      · rw [if_neg hv, if_neg hv]
        have hv' : ∀ b ∈ A, ∀ u : Fin 6 × Fin 6, sqSite n b u ≠ v := by
          intro b hb u hbu; exact hv ⟨b, hb, u, hbu⟩
        rw [patchState_out_block pat s₀ A ε v hv']
        unfold s₀ canonState
        rw [if_neg hv]
    · -- injective
      intro ε₁ _ ε₂ _ heq
      ext ⟨b, hb⟩
      have h1 : ∀ u, (if ε₁ ⟨b, hb⟩ then pat u else pat0 u) =
                     (if ε₂ ⟨b, hb⟩ then pat u else pat0 u) := fun u => by
        rw [← patchState_in_block pat s₀ A ε₁ ⟨b, hb⟩ u,
            ← patchState_in_block pat s₀ A ε₂ ⟨b, hb⟩ u, heq]
      cases hε1 : ε₁ ⟨b, hb⟩ <;> cases hε2 : ε₂ ⟨b, hb⟩
      · rfl
      · exfalso; exact hpat (funext (fun u => by simpa [hε1, hε2] using (h1 u).symm))
      · exfalso; exact hpat (funext (fun u => by simpa [hε1, hε2] using h1 u))
      · rfl
    · -- surjective onto fiber
      intro s' hs'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Prod.mk.injEq] at hs'
      obtain ⟨hs0', hA'⟩ := hs'
      let ε : {b // b ∈ A} → Bool := fun b => decide (∀ u, s' (sqSite n b.1 u) = pat u)
      refine ⟨ε, Finset.mem_univ ε, ?_⟩
      ext v
      by_cases hv : ∃ b ∈ A, ∃ u : Fin 6 × Fin 6, sqSite n b u = v
      · obtain ⟨b, hb, u, rfl⟩ := hv
        rw [patchState_in_block pat s₀ A ε ⟨b, hb⟩ u]
        have hb' : b ∈ activeBlocks pat s' := by rw [hA']; exact hb
        have hM : MatchesOn pat s' b := (Finset.mem_filter.mp hb').2
        dsimp [ε]
        by_cases hp : ∀ w, s' (sqSite n b w) = pat w
        · simp [hp]
        · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
          rcases hM with h0 | hp'
          · exact (h0 u).symm
          · exact absurd hp' hp
      · push Not at hv
        rw [patchState_out_block pat s₀ A ε v hv]
        have hv1 : ¬ ∃ b ∈ A, ∃ u : Fin 6 × Fin 6, sqSite n b u = v := by
          rintro ⟨b, hb, u, hbu⟩; exact hv b hb u hbu
        have hv2 : ¬ ∃ b ∈ activeBlocks pat s', ∃ u : Fin 6 × Fin 6, sqSite n b u = v := by
          rw [hA']; exact hv1
        have heq_v := congrFun hs0' v
        unfold canonState at heq_v
        rw [if_neg hv2, if_neg hv1] at heq_v
        unfold s₀ canonState
        rw [if_neg hv1]
        exact heq_v.symm
    · intro _ _; rfl
  -- Now sum over fibers using `Finset.sum_fiberwise_of_maps_to`!
  rw [← Finset.sum_fiberwise_of_maps_to (g := key)
      (t := (Finset.univ : Finset (State n)).image key)
      (fun s _ => Finset.mem_image_of_mem key (Finset.mem_univ s))]
  have hfiber_lb : ∀ k ∈ (Finset.univ : Finset (State n)).image key,
      ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = k),
        ((1 / 4 : ℝ) * ∑ b ∈ k.2, (Δ b) ^ 2) ≤
      ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = k), (f s') ^ 2 := by
    intro k hk
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
    rw [hfiber_biject (fun s' => (f s') ^ 2) s]
    obtain ⟨c, hc⟩ := hf s
    simp_rw [hc]
    have hcard_fib :
        ((Finset.univ.filter (fun s' : State n => key s' = key s)).card : ℝ) =
        (2 : ℝ) ^ (activeBlocks pat s).card := by
      have hconst := hfiber_biject (fun _ => (1 : ℝ)) s
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe] at hconst
      simpa using hconst
    rw [Finset.sum_const, nsmul_eq_mul, hcard_fib]
    exact rademacher_sq_sum_ge (activeBlocks pat s) c Δ
  refine le_trans ?_ (Finset.sum_le_sum hfiber_lb)
  -- Recombine the LHS sum over fibers back into `∑ s : State n`!
  have hrecomb :
      ∑ k ∈ (Finset.univ : Finset (State n)).image key,
        ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = k),
          ((1 / 4 : ℝ) * ∑ b ∈ k.2, (Δ b) ^ 2) =
      ∑ s : State n, ((1 / 4 : ℝ) * ∑ b ∈ activeBlocks pat s, (Δ b) ^ 2) := by
    have hcongr : ∀ k ∈ (Finset.univ : Finset (State n)).image key,
        ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = k),
          ((1 / 4 : ℝ) * ∑ b ∈ k.2, (Δ b) ^ 2) =
        ∑ s' ∈ Finset.univ.filter (fun s' : State n => key s' = k),
          ((1 / 4 : ℝ) * ∑ b ∈ activeBlocks pat s', (Δ b) ^ 2) := by
      intro k _
      apply Finset.sum_congr rfl
      intro s' hs'
      have hk : key s' = k := (Finset.mem_filter.mp hs').2
      rw [← hk]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_fiberwise_of_maps_to
      (fun s _ => Finset.mem_image_of_mem key (Finset.mem_univ s))]
  rw [hrecomb, ← Finset.mul_sum]
  apply le_of_eq
  congr 1
  simp_rw [activeBlocks, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma card_two_patterns {α : Type*} [Fintype α] [DecidableEq α]
    (B : Finset α) (r0 r1 : {v // v ∈ B} → Bool) (hrne : r1 ≠ r0)
    (P : (α → Bool) → Prop) [DecidablePred P]
    (hiff : ∀ s : α → Bool, P s ↔
      (fun v : {v // v ∈ B} => s v.1) = r0 ∨ (fun v : {v // v ∈ B} => s v.1) = r1) :
    (Fintype.card (α → Bool) : ℝ)⁻¹ * ((Finset.univ.filter P).card : ℝ) =
    (2 : ℝ) / (2 : ℝ) ^ B.card := by
  let e : (α → Bool) ≃ ({v // v ∈ B} → Bool) × ({v // v ∉ B} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ B) (fun _ => Bool)
  have hcard_f : (Finset.univ.filter P).card = 2 * Fintype.card ({v // v ∉ B} → Bool) := by
    have h1 : (Finset.univ.filter P).card =
        (Finset.univ.filter (fun p : ({v // v ∈ B} → Bool) × ({v // v ∉ B} → Bool) =>
          p.1 = r0 ∨ p.1 = r1)).card := by
      refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact (hiff s).mp hs
      · intro s₁ _ s₂ _ h; exact e.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr ?_⟩,
          e.apply_symm_apply p⟩
        have hfst : (fun v : {v // v ∈ B} => e.symm p v.1) = p.1 := by
          ext v; exact congrFun (congrArg Prod.fst (e.apply_symm_apply p)) v
        rw [hfst]
        exact hp
    rw [h1]
    have hprod :
        Finset.univ.filter (fun p : ({v // v ∈ B} → Bool) × ({v // v ∉ B} → Bool) =>
          p.1 = r0 ∨ p.1 = r1) =
        ({r0, r1} : Finset ({v // v ∈ B} → Bool)) ×ˢ (Finset.univ : Finset ({v // v ∉ B} → Bool)) := by
      ext p; simp
    rw [hprod, Finset.card_product, Finset.card_pair hrne.symm, Finset.card_univ]
  have hcard_tot : Fintype.card (α → Bool) =
      2 ^ B.card * Fintype.card ({v // v ∉ B} → Bool) := by
    have h1 := Fintype.card_congr e
    rw [Fintype.card_prod] at h1
    have hBfun : Fintype.card ({v // v ∈ B} → Bool) = 2 ^ B.card := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [hBfun] at h1
    exact h1
  rw [hcard_f, hcard_tot, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hne : (Fintype.card ({v // v ∉ B} → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_inv_rev, div_eq_mul_inv]
  calc
    (Fintype.card ({v // v ∉ B} → Bool) : ℝ)⁻¹ * ((2 : ℝ) ^ B.card)⁻¹ *
        (2 * (Fintype.card ({v // v ∉ B} → Bool) : ℝ))
        = ((Fintype.card ({v // v ∉ B} → Bool) : ℝ)⁻¹ *
            (Fintype.card ({v // v ∉ B} → Bool) : ℝ)) * (2 * ((2 : ℝ) ^ B.card)⁻¹) := by ring
    _ = 2 * ((2 : ℝ) ^ B.card)⁻¹ := by rw [inv_mul_cancel₀ hne, one_mul]

/-- Exact probability that a single `6 × 6` block `b` matches `pat0` or `pat` (`pat ≠ pat0`):
exactly `2 / 2^36 = 2^(-35)`. -/
lemma card_matchesOn (n : ℕ) (pat : Fin 6 × Fin 6 → Bool) (hpat : pat ≠ pat0)
    (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) :
    (Fintype.card (State n) : ℝ)⁻¹ *
      ((Finset.univ.filter (fun s : State n => MatchesOn pat s b)).card : ℝ) =
    (2 : ℝ) / (2 : ℝ) ^ 36 := by
  let B : Finset (Site n) := Finset.univ.image (sqSite n b)
  have hBcard : B.card = 36 := by
    rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => (sqSite_eq_iff n h).2)]
    simp [Fintype.card_prod, Fintype.card_fin]
  let r0 : {v // v ∈ B} → Bool := fun _ => false
  let r1 : {v // v ∈ B} → Bool := fun v =>
    pat (Classical.choose (Finset.mem_image.mp v.2))
  have hr1_eq : ∀ u : Fin 6 × Fin 6, r1 ⟨sqSite n b u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩ = pat u := by
    intro u
    dsimp [r1]
    have hspec := (Classical.choose_spec (Finset.mem_image.mp
      (Finset.mem_image_of_mem (sqSite n b) (Finset.mem_univ u)))).2
    rw [(sqSite_eq_iff n hspec).2]
  have hrne : r1 ≠ r0 := by
    intro h
    apply hpat
    ext u
    have hu := congrFun h ⟨sqSite n b u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
    rw [hr1_eq u] at hu
    exact hu
  have hiff : ∀ s : State n, MatchesOn pat s b ↔
      (fun v : {v // v ∈ B} => s v.1) = r0 ∨ (fun v : {v // v ∈ B} => s v.1) = r1 := by
    intro s
    unfold MatchesOn
    constructor
    · rintro (h0 | hp)
      · left; ext ⟨v, hv⟩
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
        simpa [r0, pat0] using h0 u
      · right; ext ⟨v, hv⟩
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hr1_eq u]
        exact hp u
    · rintro (h0 | hp)
      · left; intro u
        have := congrFun h0 ⟨sqSite n b u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
        simpa [r0, pat0] using this
      · right; intro u
        have := congrFun hp ⟨sqSite n b u, Finset.mem_image_of_mem _ (Finset.mem_univ u)⟩
        rw [hr1_eq u] at this
        exact this
  rw [← hBcard]
  exact card_two_patterns B r0 r1 hrne (fun s => MatchesOn pat s b) hiff
/-- Helper: for `m ≥ 6`, `((m / 6 : ℕ) : ℝ)^2 ≥ m^2 / 144`. -/
lemma div_six_sq_ge {m : ℕ} (hm : 6 ≤ m) :
    ((m : ℝ) ^ 2) / 144 ≤ (((m / 6 : ℕ) : ℝ)) ^ 2 := by
  have hq : m ≤ 12 * (m / 6) := by omega
  have hqr : (m : ℝ) ≤ 12 * ((m / 6 : ℕ) : ℝ) := by exact_mod_cast hq
  nlinarith

/-- **UNCONDITIONAL VARIANCE LOWER BOUND FOR `F`** (all `n ≥ 3`):
`torusExp n (fun _ t => ((ones t : ℝ) - N / 2)^2) ≥ 2^(-41) * (n + 3)^2`! -/
theorem variance_count_lower_bound (n : ℕ) (hn : 3 ≤ n) :
    (1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2) ≤
      torusExp n (fun _ t => ((ones t : ℝ) - ((n + 3) ^ 2 : ℝ) / 2) ^ 2) := by
  let N : ℝ := ((n + 3) ^ 2 : ℝ)
  let g : State n → State n → ℝ := fun _ t => ((ones t : ℝ) - N / 2) ^ 2
  -- First prove for every `p ∈ [0, 1]` and `K : ℕ`: `clockExp n p K g ≥ (1/2^41) * (n+3)^2`!
  have hclk : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ),
      (1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2) ≤ clockExp n p K g := by
    intro p hp0 hp1 K
    unfold clockExp
    rw [Finset.sum_comm]
    -- For each fixed `ω`, bound `∑ s, g s (execFin s ω)` using `sum_state_fiber_pairing`!
    have hω : ∀ ω : Fin K → Site n → Bool,
        (Fintype.card (State n) : ℝ) * ((1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2)) ≤
        ∑ s : State n, ((ones (execFin (torusGraph n) false s ω) : ℝ) - N / 2) ^ 2 := by
      intro ω
      have hpair := sum_state_fiber_pairing (n := n) patF patF_ne_pat0
        (fun s => (ones (execFin (torusGraph n) false s ω) : ℝ) - N / 2)
        (fun _ => (4 : ℝ))
        (by
          intro s
          let A := activeBlocks patF s
          let s₀ := canonState patF s
          have hs₀ : ∀ b ∈ A, ∀ u, s₀ (sqSite n b u) = pat0 u := by
            intro b hb u
            unfold s₀ canonState
            rw [if_pos ⟨b, hb, u, rfl⟩]; rfl
          let c : ℝ :=
            (∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
              if execFin (torusGraph n) false s₀ ω v = true then (1 : ℝ) else 0) - N / 2
          refine ⟨c, fun ε => ?_⟩
          have hdec := execList_patchF n s₀ A hs₀ ε (List.ofFn ω)
          rw [ones_block_decomp n A]
          have hout :
              ∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
                (if execFin (torusGraph n) false (patchState patF s₀ A ε) ω v = true then (1 : ℝ) else 0) =
              ∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
                (if execFin (torusGraph n) false s₀ ω v = true then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro v hv
            rw [execFin, hdec.2 v (Finset.mem_filter.mp hv).2]; rfl
          have hin :
              ∑ b ∈ A, ∑ u : Fin 6 × Fin 6,
                (if execFin (torusGraph n) false (patchState patF s₀ A ε) ω (sqSite n b u) = true
                 then (1 : ℝ) else 0) =
              ∑ b : {b // b ∈ A}, if ε b then (4 : ℝ) else 0 := by
            rw [← Finset.sum_coe_sort A]
            apply Finset.sum_congr rfl
            intro b _
            have hbu : ∀ u, execFin (torusGraph n) false (patchState patF s₀ A ε) ω (sqSite n b.1 u) =
                if ε b then patF u else pat0 u := hdec.1 b
            simp_rw [hbu]
            cases ε b
            · simpa using sum_pat0_ones
            · simpa using sum_patF_ones
          rw [hout, hin]
          dsimp [c]; ring)
      refine le_trans ?_ hpair
      have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := State n)
      rw [← le_inv_mul_iff₀ hcard_pos]
      have hsum_eval :
          (Fintype.card (State n) : ℝ)⁻¹ *
            ((1 / 4 : ℝ) * ∑ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
              (4 : ℝ) ^ 2 * ((Finset.univ.filter (fun s : State n => MatchesOn patF s b)).card : ℝ)) =
          (((n + 3) / 6 : ℕ) : ℝ) ^ 2 * ((8 : ℝ) / (2 : ℝ) ^ 36) := by
        rw [mul_left_comm, Finset.mul_sum]
        have hterm : ∀ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
            (Fintype.card (State n) : ℝ)⁻¹ *
              ((4 : ℝ) ^ 2 * ((Finset.univ.filter (fun s : State n => MatchesOn patF s b)).card : ℝ)) =
            (4 : ℝ) ^ 2 * ((2 : ℝ) / (2 : ℝ) ^ 36) := by
          intro b
          rw [mul_left_comm, card_matchesOn n patF patF_ne_pat0 b]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring
      rw [hsum_eval]
      have hdiv : ((n + 3 : ℝ) ^ 2) / 144 ≤ (((n + 3) / 6 : ℕ) : ℝ) ^ 2 := by
        simpa [Nat.cast_add] using div_six_sq_ge (m := n + 3) (by omega)
      have hconst : (1 / (2 : ℝ) ^ 41) ≤ ((8 : ℝ) / (2 : ℝ) ^ 36) / 144 := by norm_num
      calc
        (1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2)
            ≤ (((8 : ℝ) / (2 : ℝ) ^ 36) / 144) * ((n + 3 : ℝ) ^ 2) := by
              exact mul_le_mul_of_nonneg_right hconst (by positivity)
        _ = (((n + 3 : ℝ) ^ 2) / 144) * ((8 : ℝ) / (2 : ℝ) ^ 36) := by ring
        _ ≤ (((n + 3) / 6 : ℕ) : ℝ) ^ 2 * ((8 : ℝ) / (2 : ℝ) ^ 36) := by
              exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := State n)
    calc
      (1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2)
          = (Fintype.card (State n) : ℝ)⁻¹ *
              ∑ ω : Fin K → Site n → Bool, clockWeight p K ω *
                ((Fintype.card (State n) : ℝ) * ((1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2))) := by
            rw [← Finset.sum_mul, sum_clockWeight_eq_one, one_mul, inv_mul_cancel_left₀ hcard_pos.ne']
      _ ≤ (Fintype.card (State n) : ℝ)⁻¹ *
            ∑ ω : Fin K → Site n → Bool, clockWeight p K ω *
              ∑ s : State n, g s (execFin (torusGraph n) false s ω) := by
            apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
            apply Finset.sum_le_sum; intro ω _
            exact mul_le_mul_of_nonneg_left (hω ω) (clockWeight_nonneg hp0 hp1 K ω)
      _ = (Fintype.card (State n) : ℝ)⁻¹ *
            ∑ ω : Fin K → Site n → Bool, ∑ s : State n,
              clockWeight p K ω * g s (execFin (torusGraph n) false s ω) := by
            congr 1; apply Finset.sum_congr rfl; intro ω _; rw [Finset.mul_sum]
  -- Transfer from `clockExp` to `torusExp` via `torusExp_le_of_clockExp` on `-g`!
  have hneg : torusExp n (fun s t => -g s t) ≤ -((1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2)) := by
    apply torusExp_le_of_clockExp
    intro δ hδ
    obtain ⟨p, L_blk, K, hp0, _, hp1, _, hK, htv, _⟩ :=
      exists_bridge_params n zero_lt_one zero_lt_one hδ
    refine ⟨p, L_blk, K, hp0.le, hp1, hK, htv, ?_⟩
    have hcg : clockExp n p K (fun s t => -g s t) = -clockExp n p K g := by
      unfold clockExp; simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg]
    rw [hcg]
    linarith [hclk p hp0.le hp1 K]
  rw [torusExp_neg] at hneg
  linarith

/-- **UNCONDITIONAL VARIANCE LOWER BOUND FOR `D = F - I`** (all `n ≥ 3`):
`torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ))^2) ≥ 2^(-46) * (n + 3)^2`! -/
theorem variance_diff_lower_bound (n : ℕ) (hn : 3 ≤ n) :
    (1 / (2 : ℝ) ^ 46) * ((n + 3 : ℝ) ^ 2) ≤
      torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) := by
  let g : State n → State n → ℝ := fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2
  let c22 : Fin 6 × Fin 6 := (⟨2, by omega⟩, ⟨2, by omega⟩)
  -- For any `(p, K)` with `(1 - p)^K ≤ 1/2`, `clockExp n p K g ≥ 2^(-46) * (n+3)^2`!
  have hclk : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ),
      (1 - p) ^ K ≤ 1 / 2 →
      (1 / (2 : ℝ) ^ 46) * ((n + 3 : ℝ) ^ 2) ≤ clockExp n p K g := by
    intro p hp0 hp1 K hring_prob
    unfold clockExp
    rw [Finset.sum_comm]
    -- For each fixed `ω`, define `Δ ω b = if ∃ k, ω k (sqSite n b c22) = true then -1 else 0`
    let Δ (ω : Fin K → Site n → Bool) (b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6)) : ℝ :=
      if ∃ k : Fin K, ω k (sqSite n b c22) = true then -1 else 0
    have hω : ∀ ω : Fin K → Site n → Bool,
        (1 / 4 : ℝ) * ∑ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
          (Δ ω b) ^ 2 * ((Finset.univ.filter (fun s : State n => MatchesOn patD s b)).card : ℝ) ≤
        ∑ s : State n, g s (execFin (torusGraph n) false s ω) := by
      intro ω
      exact sum_state_fiber_pairing (n := n) patD patD_ne_pat0
        (fun s => (ones (execFin (torusGraph n) false s ω) : ℝ) - (ones s : ℝ))
        (Δ ω)
        (by
          intro s
          let A := activeBlocks patD s
          let s₀ := canonState patD s
          have hs₀ : ∀ b ∈ A, ∀ u, s₀ (sqSite n b u) = pat0 u := by
            intro b hb u
            unfold s₀ canonState
            rw [if_pos ⟨b, hb, u, rfl⟩]; rfl
          let c : ℝ :=
            (∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
              if execFin (torusGraph n) false s₀ ω v = true then (1 : ℝ) else 0) -
            (∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
              if s₀ v = true then (1 : ℝ) else 0)
          refine ⟨c, fun ε => ?_⟩
          have hdec := execList_patchD n s₀ A hs₀ ε (List.ofFn ω)
          rw [ones_block_decomp n A (execFin (torusGraph n) false (patchState patD s₀ A ε) ω),
              ones_block_decomp n A (patchState patD s₀ A ε)]
          have hout_f :
              ∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
                (if execFin (torusGraph n) false (patchState patD s₀ A ε) ω v = true then (1 : ℝ) else 0) =
              ∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
                (if execFin (torusGraph n) false s₀ ω v = true then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro v hv
            rw [execFin, hdec.2 v (Finset.mem_filter.mp hv).2]; rfl
          have hout_i :
              ∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
                (if patchState patD s₀ A ε v = true then (1 : ℝ) else 0) =
              ∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
                (if s₀ v = true then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro v hv
            rw [patchState_out_block patD s₀ A ε v (Finset.mem_filter.mp hv).2]
          have hin_diff :
              (∑ b ∈ A, ∑ u : Fin 6 × Fin 6,
                if execFin (torusGraph n) false (patchState patD s₀ A ε) ω (sqSite n b u) = true
                then (1 : ℝ) else 0) -
              (∑ b ∈ A, ∑ u : Fin 6 × Fin 6,
                if patchState patD s₀ A ε (sqSite n b u) = true then (1 : ℝ) else 0) =
              ∑ b : {b // b ∈ A}, if ε b then Δ ω b.1 else 0 := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort A]
            apply Finset.sum_congr rfl
            intro b _
            have hbu_f := hdec.1 b
            have hbu_i := patchState_in_block patD s₀ A ε b
            simp_rw [execFin, hbu_f, hbu_i]
            have hall_iff : (∀ r ∈ List.ofFn ω, r (sqSite n b.1 c22) = false) ↔
                ¬ (∃ k : Fin K, ω k (sqSite n b.1 c22) = true) := by
              simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, not_exists]
              constructor <;> intro h k
              · rw [h k]; decide
              · cases hk : ω k (sqSite n b.1 c22)
                · rfl
                · exact absurd hk (h k)
            cases hε : ε b with
            | false =>
              simp only [Bool.false_eq_true, false_and, ↓reduceIte, sub_self]
            | true =>
              simp only [true_and, ↓reduceIte, Δ]
              by_cases hr : ∃ k : Fin K, ω k (sqSite n b.1 c22) = true
              · have hnot : ¬ (∀ r ∈ List.ofFn ω, r (sqSite n b.1 (⟨2, by omega⟩, ⟨2, by omega⟩)) = false) :=
                  fun h => hall_iff.mp h hr
                rw [if_pos hr]
                simp only [hnot, ↓reduceIte, sum_pat0_ones, sum_patD_ones]; ring
              · have hyes : ∀ r ∈ List.ofFn ω, r (sqSite n b.1 (⟨2, by omega⟩, ⟨2, by omega⟩)) = false :=
                  hall_iff.mpr hr
                rw [if_neg hr]
                have hite : ∀ x : Fin 6 × Fin 6,
                    (if ∀ r ∈ List.ofFn ω, r (sqSite n b.1 (⟨2, by omega⟩, ⟨2, by omega⟩)) = false
                     then patD x else pat0 x) = patD x := fun _ => if_pos hyes
                simp_rw [hite, sum_patD_ones]; ring
          rw [hout_f, hout_i]
          have hsub_eq :
              ((∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
                  if execFin (torusGraph n) false s₀ ω v = true then (1 : ℝ) else 0) +
               ∑ b ∈ A, ∑ u : Fin 6 × Fin 6,
                  if execFin (torusGraph n) false (patchState patD s₀ A ε) ω (sqSite n b u) = true
                  then (1 : ℝ) else 0) -
              ((∑ v ∈ Finset.univ.filter (fun v : Site n => ∀ b ∈ A, ∀ u, sqSite n b u ≠ v),
                  if s₀ v = true then (1 : ℝ) else 0) +
               ∑ b ∈ A, ∑ u : Fin 6 × Fin 6,
                  if patchState patD s₀ A ε (sqSite n b u) = true then (1 : ℝ) else 0) =
              c + ((∑ b ∈ A, ∑ u : Fin 6 × Fin 6,
                  if execFin (torusGraph n) false (patchState patD s₀ A ε) ω (sqSite n b u) = true
                  then (1 : ℝ) else 0) -
               ∑ b ∈ A, ∑ u : Fin 6 × Fin 6,
                  if patchState patD s₀ A ε (sqSite n b u) = true then (1 : ℝ) else 0) := by
            dsimp [c]; ring
          rw [hsub_eq, hin_diff])
    -- Average `hω` over `ω` with `clockWeight p K ω`!
    have hring_ev : ∀ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
        ∑ ω : Fin K → Site n → Bool, clockWeight p K ω * (Δ ω b) ^ 2 =
        1 - (1 - p) ^ K := by
      intro b
      have hsq : ∀ ω : Fin K → Site n → Bool,
          (Δ ω b) ^ 2 = 1 - if ∀ k : Fin K, ω k (sqSite n b c22) = false then (1 : ℝ) else 0 := by
        intro ω
        dsimp [Δ]
        by_cases h : ∃ k : Fin K, ω k (sqSite n b c22) = true
        · have hnot : ¬ (∀ k : Fin K, ω k (sqSite n b c22) = false) := by
            obtain ⟨k, hk⟩ := h; intro hall; rw [hall k] at hk; cases hk
          simp [h, hnot]
        · have hyes : ∀ k : Fin K, ω k (sqSite n b c22) = false := by
            intro k; cases hk : ω k (sqSite n b c22)
            · rfl
            · exact absurd ⟨k, hk⟩ h
          simp [hyes]
      simp_rw [hsq, mul_sub, mul_one, Finset.sum_sub_distrib, sum_clockWeight_eq_one]
      congr 1
      have hfilt :
          ∑ ω : Fin K → Site n → Bool,
            clockWeight p K ω * (if ∀ k : Fin K, ω k (sqSite n b c22) = false then (1 : ℝ) else 0) =
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Site n → Bool =>
            ∀ k ∈ (Finset.univ : Finset (Fin K)), ω k (sqSite n b c22) = false),
            clockWeight p K ω := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro ω _; simp
      rw [hfilt, sum_clockWeight_no_ring_site, Finset.card_univ, Fintype.card_fin]
    have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := State n)
    have hstep1 :
        (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ ω : Fin K → Site n → Bool, clockWeight p K ω *
            ((1 / 4 : ℝ) * ∑ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
              (Δ ω b) ^ 2 * ((Finset.univ.filter (fun s : State n => MatchesOn patD s b)).card : ℝ)) ≤
        (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ ω : Fin K → Site n → Bool, ∑ s : State n,
            clockWeight p K ω * g s (execFin (torusGraph n) false s ω) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
      apply Finset.sum_le_sum; intro ω _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hω ω) (clockWeight_nonneg hp0 hp1 K ω)
    refine le_trans ?_ hstep1
    -- Simplify the LHS explicitly!
    have hlhs :
        (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ ω : Fin K → Site n → Bool, clockWeight p K ω *
            ((1 / 4 : ℝ) * ∑ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
              (Δ ω b) ^ 2 * ((Finset.univ.filter (fun s : State n => MatchesOn patD s b)).card : ℝ)) =
        (((n + 3) / 6 : ℕ) : ℝ) ^ 2 * ((1 - (1 - p) ^ K) / (2 : ℝ) ^ 37) := by
      have hpull : ∀ ω : Fin K → Site n → Bool,
          clockWeight p K ω *
            ((1 / 4 : ℝ) * ∑ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
              (Δ ω b) ^ 2 * ((Finset.univ.filter (fun s : State n => MatchesOn patD s b)).card : ℝ)) =
          ∑ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
            (1 / 4 : ℝ) * ((Finset.univ.filter (fun s : State n => MatchesOn patD s b)).card : ℝ) *
              (clockWeight p K ω * (Δ ω b) ^ 2) := by
        intro ω; rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _; ring
      simp_rw [hpull]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ b : Fin ((n + 3) / 6) × Fin ((n + 3) / 6),
          (Fintype.card (State n) : ℝ)⁻¹ *
            ∑ ω : Fin K → Site n → Bool,
              (1 / 4 : ℝ) * ((Finset.univ.filter (fun s : State n => MatchesOn patD s b)).card : ℝ) *
                (clockWeight p K ω * (Δ ω b) ^ 2) =
          (1 - (1 - p) ^ K) / (2 : ℝ) ^ 37 := by
        intro b
        rw [← Finset.mul_sum, hring_ev b]
        have hm := card_matchesOn n patD patD_ne_pat0 b
        calc
          (Fintype.card (State n) : ℝ)⁻¹ *
              ((1 / 4 : ℝ) * ((Finset.univ.filter (fun s : State n => MatchesOn patD s b)).card : ℝ) *
                (1 - (1 - p) ^ K))
              = (1 / 4 : ℝ) * ((Fintype.card (State n) : ℝ)⁻¹ *
                  ((Finset.univ.filter (fun s : State n => MatchesOn patD s b)).card : ℝ)) *
                  (1 - (1 - p) ^ K) := by ring
          _ = (1 / 4 : ℝ) * ((2 : ℝ) / (2 : ℝ) ^ 36) * (1 - (1 - p) ^ K) := by rw [hm]
          _ = (1 - (1 - p) ^ K) / (2 : ℝ) ^ 37 := by ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast; ring
    rw [hlhs]
    have hdiv : ((n + 3 : ℝ) ^ 2) / 144 ≤ (((n + 3) / 6 : ℕ) : ℝ) ^ 2 := by
      simpa [Nat.cast_add] using div_six_sq_ge (m := n + 3) (by omega)
    have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 - p) ^ K := by linarith
    have hconst : (1 / (2 : ℝ) ^ 46) ≤ ((1 / 2 : ℝ) / (2 : ℝ) ^ 37) / 144 := by norm_num
    calc
      (1 / (2 : ℝ) ^ 46) * ((n + 3 : ℝ) ^ 2)
          ≤ (((1 / 2 : ℝ) / (2 : ℝ) ^ 37) / 144) * ((n + 3 : ℝ) ^ 2) := by
            exact mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = (((n + 3 : ℝ) ^ 2) / 144) * ((1 / 2 : ℝ) / (2 : ℝ) ^ 37) := by ring
      _ ≤ (((n + 3) / 6 : ℕ) : ℝ) ^ 2 * ((1 - (1 - p) ^ K) / (2 : ℝ) ^ 37) := by
            gcongr
  -- Transfer from `clockExp` to `torusExp` via `torusExp_le_of_clockExp` on `-g`!
  have hneg : torusExp n (fun s t => -g s t) ≤ -((1 / (2 : ℝ) ^ 46) * ((n + 3 : ℝ) ^ 2)) := by
    apply torusExp_le_of_clockExp
    intro δ hδ
    let δ' : ℝ := min δ (1 / 2)
    have hδ' : 0 < δ' := lt_min hδ (by norm_num)
    obtain ⟨p, L_blk, K, hp0, _, hp1, _, hK, htv, hring⟩ :=
      exists_bridge_params n zero_lt_one zero_lt_one hδ'
    refine ⟨p, L_blk, K, hp0.le, hp1, hK, htv.trans (min_le_left _ _), ?_⟩
    have hcg : clockExp n p K (fun s t => -g s t) = -clockExp n p K g := by
      unfold clockExp; simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg]
    rw [hcg]
    linarith [hclk p hp0.le hp1 K (hring.trans (min_le_right _ _))]
  rw [torusExp_neg] at hneg
  linarith

end MO270761


/-!
# Module 4B: Covariance Decay, Subset Variance, Covariance Limit, and 4-Block Coupling (`H1` for `countLaw` & `D`)

Parametric on `hloc : LocalApproxSpec` (proved in `Locality.lean`), this module establishes:
1. Box geometry (`card_torusDist_le`, `embedBox_injective`, `embedBox_disjoint`).
2. Marginalization (`torusWeight_restrict_inj`) and disjoint-support independence (`torusWeight_indep_disjoint`).
3. Exponential covariance decay (`cov_exp_decay`), subset variance bound `O(|A|)` (`subset_var_bound`),
   and Cauchy convergence `Var(S_n) / (n + 3)^2 → τ^2 > 0` (`var_limit_exists`).
4. 4-block `L^2` coupling (`four_block_charFun_tendsto`) and `H1` for `countLaw` (`H1_countLaw`).
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators Topology
open OMA.S_mo_270761

/-! ## 1. Torus distance & box embedding geometry -/

lemma finDist_le_half {m : ℕ} (a b : Fin m) : finDist a b ≤ m / 2 := by
  unfold finDist
  have ha := a.isLt; have hb := b.isLt
  have h1 : (a.val + m - b.val) % m + (b.val + m - a.val) % m = 0 ∨
      (a.val + m - b.val) % m + (b.val + m - a.val) % m = m := by
    by_cases h : a.val = b.val
    · left; rw [h]; simp
    · right
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have e1 : (a.val + m - b.val) % m = a.val + m - b.val := Nat.mod_eq_of_lt (by omega)
        have e2 : (b.val + m - a.val) % m = b.val - a.val := by
          have : b.val + m - a.val = (b.val - a.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have e1 : (a.val + m - b.val) % m = a.val - b.val := by
          have : a.val + m - b.val = (a.val - b.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have e2 : (b.val + m - a.val) % m = b.val + m - a.val := Nat.mod_eq_of_lt (by omega)
        omega
  omega

lemma torusDist_le_half (n : ℕ) (u v : Site n) : torusDist n u v ≤ (n + 3) / 2 :=
  max_le (finDist_le_half u.1 v.1) (finDist_le_half u.2 v.2)

lemma card_finDist_le {m : ℕ} [NeZero m] (a : Fin m) (d : ℕ) :
    (Finset.univ.filter (fun x : Fin m => finDist a x ≤ d)).card ≤ 2 * d + 2 := by
  have hm : 0 < m := NeZero.pos m
  let f₁ : ℕ → Fin m := fun k => ⟨(a.val + k) % m, Nat.mod_lt _ hm⟩
  let f₂ : ℕ → Fin m := fun k => ⟨(a.val + m - k % m) % m, Nat.mod_lt _ hm⟩
  have hsub : Finset.univ.filter (fun x : Fin m => finDist a x ≤ d) ⊆
      (Finset.range (d + 1)).image f₁ ∪ (Finset.range (d + 1)).image f₂ := by
    intro x hx
    have hd : finDist a x ≤ d := (Finset.mem_filter.mp hx).2
    unfold finDist at hd
    rw [min_le_iff] at hd
    rw [Finset.mem_union]
    rcases hd with h1 | h2
    · right
      refine Finset.mem_image.mpr ⟨(a.val + m - x.val) % m,
        Finset.mem_range.mpr (by omega), ?_⟩
      ext; dsimp [f₂]
      have ha := a.isLt; have hx' := x.isLt
      have hmod : (a.val + m - x.val) % m % m = (a.val + m - x.val) % m := Nat.mod_mod _ _
      rw [hmod]
      by_cases hax : x.val ≤ a.val
      · have e1 : (a.val + m - x.val) % m = a.val - x.val := by
          have : a.val + m - x.val = (a.val - x.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1]
        have : a.val + m - (a.val - x.val) = x.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx']
      · have e1 : (a.val + m - x.val) % m = a.val + m - x.val := Nat.mod_eq_of_lt (by omega)
        rw [e1]
        have : a.val + m - (a.val + m - x.val) = x.val := by omega
        rw [this, Nat.mod_eq_of_lt hx']
    · left
      refine Finset.mem_image.mpr ⟨(x.val + m - a.val) % m,
        Finset.mem_range.mpr (by omega), ?_⟩
      ext; dsimp [f₁]
      have ha := a.isLt; have hx' := x.isLt
      by_cases hax : a.val ≤ x.val
      · have e1 : (x.val + m - a.val) % m = x.val - a.val := by
          have : x.val + m - a.val = (x.val - a.val) + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [e1]
        have : a.val + (x.val - a.val) = x.val := by omega
        rw [this, Nat.mod_eq_of_lt hx']
      · have e1 : (x.val + m - a.val) % m = x.val + m - a.val := Nat.mod_eq_of_lt (by omega)
        rw [e1]
        have : a.val + (x.val + m - a.val) = x.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx']
  calc
    (Finset.univ.filter (fun x : Fin m => finDist a x ≤ d)).card
        ≤ ((Finset.range (d + 1)).image f₁ ∪ (Finset.range (d + 1)).image f₂).card :=
          Finset.card_le_card hsub
    _ ≤ ((Finset.range (d + 1)).image f₁).card + ((Finset.range (d + 1)).image f₂).card :=
          Finset.card_union_le _ _
    _ ≤ (Finset.range (d + 1)).card + (Finset.range (d + 1)).card :=
          add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * d + 2 := by simp; omega

lemma card_torusDist_le (n : ℕ) (u : Site n) (d : ℕ) :
    (Finset.univ.filter (fun v : Site n => torusDist n u v ≤ d)).card ≤ (2 * d + 2) ^ 2 := by
  have hsub : Finset.univ.filter (fun v : Site n => torusDist n u v ≤ d) ⊆
      (Finset.univ.filter (fun x : Fin (n + 3) => finDist u.1 x ≤ d)) ×ˢ
      (Finset.univ.filter (fun y : Fin (n + 3) => finDist u.2 y ≤ d)) := by
    intro ⟨x, y⟩ h
    simp only [torusDist, max_le_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at h ⊢
    exact h
  calc
    (Finset.univ.filter (fun v : Site n => torusDist n u v ≤ d)).card
        ≤ ((Finset.univ.filter (fun x : Fin (n + 3) => finDist u.1 x ≤ d)) ×ˢ
           (Finset.univ.filter (fun y : Fin (n + 3) => finDist u.2 y ≤ d))).card :=
          Finset.card_le_card hsub
    _ = (Finset.univ.filter (fun x : Fin (n + 3) => finDist u.1 x ≤ d)).card *
        (Finset.univ.filter (fun y : Fin (n + 3) => finDist u.2 y ≤ d)).card :=
          Finset.card_product _ _
    _ ≤ (2 * d + 2) * (2 * d + 2) :=
          Nat.mul_le_mul (card_finDist_le u.1 d) (card_finDist_le u.2 d)
    _ = (2 * d + 2) ^ 2 := (sq _).symm

lemma embedBox_injective (n L : ℕ) (hL : 2 * L + 1 ≤ n + 3) (v : Site n) :
    Function.Injective (embedBox n L v) := by
  intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
  simp only [embedBox, Prod.mk.injEq, Fin.ext_iff] at h
  have hLlt : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
  rw [hLlt] at h
  have hcancel : ∀ (c x y : ℕ), c < n + 3 → x < n + 3 → y < n + 3 →
      (c + x + (n + 3) - L) % (n + 3) = (c + y + (n + 3) - L) % (n + 3) → x = y := by
    intro c x y hc hx hy heq
    have h1 : ((c + x + (n + 3) - L) + (n + 3 - c + L)) % (n + 3) =
              ((c + y + (n + 3) - L) + (n + 3 - c + L)) % (n + 3) := by
      rw [Nat.add_mod, heq, ← Nat.add_mod]
    have hl : (c + x + (n + 3) - L) + (n + 3 - c + L) = x + 2 * (n + 3) := by omega
    have hr : (c + y + (n + 3) - L) + (n + 3 - c + L) = y + 2 * (n + 3) := by omega
    rw [hl, hr, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
    exact h1
  have h1 : a₁.val = b₁.val := hcancel v.1.val a₁.val b₁.val v.1.isLt (by omega) (by omega) h.1
  have h2 : a₂.val = b₂.val := hcancel v.2.val a₂.val b₂.val v.2.isLt (by omega) (by omega) h.2
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

lemma finDist_le_of_embed_eq {m L : ℕ} (hL : 2 * L + 1 ≤ m) {u v : Fin m}
    {a b : Fin (2 * L + 1)}
    (h : (u.val + a.val + m - L % m) % m = (v.val + b.val + m - L % m) % m) :
    finDist u v ≤ 2 * L := by
  have hLm : L % m = L := Nat.mod_eq_of_lt (by omega)
  rw [hLm] at h
  have hu := u.isLt; have hv := v.isLt; have ha := a.isLt; have hb := b.isLt
  unfold finDist
  rw [min_le_iff]
  by_cases hab : a.val ≤ b.val
  · left
    -- `u + a ≡ v + b (mod m)` so `(u + m - v) ≡ b - a (mod m)`
    have hcongr : (u.val + m - v.val) % m = b.val - a.val := by
      have h1 : ((u.val + a.val + m - L) + (m - a.val + L)) % m =
                ((v.val + b.val + m - L) + (m - a.val + L)) % m := by
        rw [Nat.add_mod, h, ← Nat.add_mod]
      have hl : (u.val + a.val + m - L) + (m - a.val + L) = u.val + 2 * m := by omega
      have hr : (v.val + b.val + m - L) + (m - a.val + L) = v.val + (b.val - a.val) + 2 * m := by omega
      rw [hl, hr] at h1
      have h2 : u.val % m = (v.val + (b.val - a.val)) % m := by
        simpa [Nat.add_mul_mod_self_right] using h1
      have h3 : (u.val + m - v.val) % m = b.val - a.val := by
        have hv1 : u.val = (v.val + (b.val - a.val)) % m := by
          rw [Nat.mod_eq_of_lt hu] at h2; exact h2
        by_cases hlt : v.val + (b.val - a.val) < m
        · rw [Nat.mod_eq_of_lt hlt] at hv1
          have h4 : u.val + m - v.val = (b.val - a.val) + m := by omega
          rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hsub : (v.val + (b.val - a.val)) % m = v.val + (b.val - a.val) - m := by
            have h4 : v.val + (b.val - a.val) = (v.val + (b.val - a.val) - m) + m := by omega
            conv_lhs => rw [h4]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hv1
          have h4 : u.val + m - v.val = b.val - a.val := by omega
          rw [h4, Nat.mod_eq_of_lt (by omega)]
      exact h3
    omega
  · right
    have hba : b.val ≤ a.val := by omega
    have hcongr : (v.val + m - u.val) % m = a.val - b.val := by
      have h1 : ((v.val + b.val + m - L) + (m - b.val + L)) % m =
                ((u.val + a.val + m - L) + (m - b.val + L)) % m := by
        rw [Nat.add_mod, h.symm, ← Nat.add_mod]
      have hl : (v.val + b.val + m - L) + (m - b.val + L) = v.val + 2 * m := by omega
      have hr : (u.val + a.val + m - L) + (m - b.val + L) = u.val + (a.val - b.val) + 2 * m := by omega
      rw [hl, hr] at h1
      have h2 : v.val % m = (u.val + (a.val - b.val)) % m := by
        simpa [Nat.add_mul_mod_self_right] using h1
      have h3 : (v.val + m - u.val) % m = a.val - b.val := by
        have hv1 : v.val = (u.val + (a.val - b.val)) % m := by
          rw [Nat.mod_eq_of_lt hv] at h2; exact h2
        by_cases hlt : u.val + (a.val - b.val) < m
        · rw [Nat.mod_eq_of_lt hlt] at hv1
          have h4 : v.val + m - u.val = (a.val - b.val) + m := by omega
          rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hsub : (u.val + (a.val - b.val)) % m = u.val + (a.val - b.val) - m := by
            have h4 : u.val + (a.val - b.val) = (u.val + (a.val - b.val) - m) + m := by omega
            conv_lhs => rw [h4]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hv1
          have h4 : v.val + m - u.val = a.val - b.val := by omega
          rw [h4, Nat.mod_eq_of_lt (by omega)]
      exact h3
    omega

lemma embedBox_disjoint (n L : ℕ) (hL : 2 * L + 1 ≤ n + 3) (u v : Site n)
    (hd : 2 * L + 1 ≤ torusDist n u v) :
    Disjoint (Finset.univ.image (embedBox n L u)) (Finset.univ.image (embedBox n L v)) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hwu
  obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hwv
  simp only [embedBox, Prod.mk.injEq, Fin.ext_iff] at hab
  have h1 := finDist_le_of_embed_eq hL hab.1.symm
  have h2 := finDist_le_of_embed_eq hL hab.2.symm
  have htd : torusDist n u v ≤ 2 * L := max_le h1 h2
  omega

/-! ## 2. Product-space marginalization & disjoint-support independence -/

/-- Splitting `clockWeight p K` across a subset `A : Finset V` and its complement. -/
lemma clockWeight_split {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ)
    (A : Finset V) (ω : Fin K → V → Bool) :
    clockWeight p K ω =
      clockWeight p K (fun t (v : {v // v ∈ A}) => ω t v.1) *
      clockWeight p K (fun t (v : {v // v ∉ A}) => ω t v.1) := by
  unfold clockWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  unfold bernWeight
  convert (Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ A)
    (fun v => if ω t v then p else 1 - p)).symm

/-- Bijection splitting `Fin K → V → Bool` into `A` and `Aᶜ`. -/
def clockSplitEquiv {V : Type} [DecidableEq V] (K : ℕ) (A : Finset V) :
    (Fin K → V → Bool) ≃
      (Fin K → {v // v ∈ A} → Bool) × (Fin K → {v // v ∉ A} → Bool) where
  toFun ω := (fun t v => ω t v.1, fun t v => ω t v.1)
  invFun p t v := if hv : v ∈ A then p.1 t ⟨v, hv⟩ else p.2 t ⟨v, hv⟩
  left_inv ω := by ext t v; by_cases hv : v ∈ A <;> simp [hv]
  right_inv p := by
    ext t ⟨v, hv⟩
    · simp [hv]
    · simp [hv]

/-- Marginalization over sites outside an injective embedding `φ : α → Site n`. -/
lemma torusWeight_restrict_inj {α : Type} [Fintype α] [DecidableEq α]
    (n : ℕ) (p : ℝ) (K : ℕ) (φ : α → Site n) (hφ : Function.Injective φ)
    (f : (α → Bool) → (Fin K → α → Bool) → ℝ) :
    ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * f (fun a => s (φ a)) (fun t a => ω t (φ a)) =
    (Fintype.card (α → Bool) : ℝ)⁻¹ *
      ∑ s' : α → Bool, ∑ ω' : Fin K → α → Bool, clockWeight p K ω' * f s' ω' := by
  let A : Finset (Site n) := Finset.univ.image φ
  let eA : α ≃ {v // v ∈ A} :=
    Equiv.ofBijective (fun a => ⟨φ a, Finset.mem_image_of_mem φ (Finset.mem_univ a)⟩)
      ⟨fun a₁ a₂ h => hφ (congrArg Subtype.val h),
       fun ⟨v, hv⟩ => by
         obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
         exact ⟨a, rfl⟩⟩
  let eS : State n ≃ ({v // v ∈ A} → Bool) × ({v // v ∉ A} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ A) (fun _ => Bool)
  let eW := clockSplitEquiv (V := Site n) K A
  have hcardS : (Fintype.card (State n) : ℝ) =
      (Fintype.card ({v // v ∈ A} → Bool) : ℝ) * (Fintype.card ({v // v ∉ A} → Bool) : ℝ) := by
    have h := Fintype.card_congr eS
    rw [Fintype.card_prod] at h
    exact_mod_cast h
  have hcardA : Fintype.card ({v // v ∈ A} → Bool) = Fintype.card (α → Bool) :=
    Fintype.card_congr (Equiv.arrowCongr eA.symm (Equiv.refl Bool))
  unfold torusWeight
  rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
  have hinner : ∀ (s₁ : {v // v ∈ A} → Bool) (s₂ : {v // v ∉ A} → Bool)
      (ω₁ : Fin K → {v // v ∈ A} → Bool) (ω₂ : Fin K → {v // v ∉ A} → Bool),
      ((Fintype.card (State n) : ℝ)⁻¹ * clockWeight p K (eW.symm (ω₁, ω₂))) *
        f (fun a => eS.symm (s₁, s₂) (φ a)) (fun t a => eW.symm (ω₁, ω₂) t (φ a)) =
      ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) *
      (((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
        f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a))) := by
    intro s₁ s₂ ω₁ ω₂
    have hcw : clockWeight p K (eW.symm (ω₁, ω₂)) = clockWeight p K ω₁ * clockWeight p K ω₂ := by
      rw [clockWeight_split p K A]
      congr 1
      · congr 1; ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
      · congr 1; ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
    have hs : (fun a => eS.symm (s₁, s₂) (φ a)) = fun a => s₁ (eA a) := by
      ext a
      have hm : φ a ∈ A := Finset.mem_image_of_mem φ (Finset.mem_univ a)
      simp only [eS, Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos hm]; rfl
    have hω : (fun t a => eW.symm (ω₁, ω₂) t (φ a)) = fun t a => ω₁ t (eA a) := by
      ext t a
      have hm : φ a ∈ A := Finset.mem_image_of_mem φ (Finset.mem_univ a)
      simp only [eW, clockSplitEquiv, Equiv.coe_fn_symm_mk, dif_pos hm]; rfl
    rw [hcw, hs, hω, hcardS, hcardA, mul_inv_rev]
    ring
  simp_rw [hinner]
  -- Sum out `ω₂` (gives 1) and `s₂` (gives 1)!
  have hsum_ω₂ : ∀ (s₁ : {v // v ∈ A} → Bool) (ω₁ : Fin K → {v // v ∈ A} → Bool),
      ∑ ω₂ : Fin K → {v // v ∉ A} → Bool,
        ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) *
        (((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
          f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a))) =
      (Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ *
        (((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
          f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a))) := by
    intro s₁ ω₁
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_clockWeight_eq_one, mul_one]
  simp_rw [hsum_ω₂]
  have hpull_ω₁ : ∀ s₁ : {v // v ∈ A} → Bool,
      ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
        (Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ *
          (((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
            f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a))) =
      (Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ *
        ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
          ((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
            f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a)) :=
    fun s₁ => (Finset.mul_sum _ _ _).symm
  simp_rw [hpull_ω₁]
  have hsum_s₂ : ∀ s₁ : {v // v ∈ A} → Bool,
      ∑ _s₂ : {v // v ∉ A} → Bool,
        (Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ *
          ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
            ((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
              f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a)) =
      ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
        ((Fintype.card (α → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) *
          f (fun a => s₁ (eA a)) (fun t a => ω₁ t (eA a)) := by
    intro s₁
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have hne : (Fintype.card ({v // v ∉ A} → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_inv_cancel₀ hne, one_mul]
  simp_rw [hsum_s₂]
  -- Finally reindex `s₁` and `ω₁` along `eA`!
  let eSA : (α → Bool) ≃ ({v // v ∈ A} → Bool) := Equiv.arrowCongr eA (Equiv.refl Bool)
  let eWA : (Fin K → α → Bool) ≃ (Fin K → {v // v ∈ A} → Bool) :=
    Equiv.arrowCongr (Equiv.refl (Fin K)) eSA
  rw [← Equiv.sum_comp eSA, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s' _
  rw [← Equiv.sum_comp eWA, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω' _
  have hcw : clockWeight p K (eWA ω') = clockWeight p K ω' := by
    unfold clockWeight
    apply Finset.prod_congr rfl
    intro t _
    unfold bernWeight
    exact Equiv.prod_comp eA.symm (fun a => if ω' t a then p else 1 - p)
  have hs' : (fun a => eSA s' (eA a)) = s' := by ext a; simp [eSA]
  have hω' : (fun t a => eWA ω' t (eA a)) = ω' := by ext t a; simp [eWA, eSA]
  rw [hcw, hs', hω', mul_assoc]

/-- Disjoint-support independence on `(State n, Fin K → Site n → Bool)`. -/
lemma torusWeight_indep_disjoint (n : ℕ) (p : ℝ) (K : ℕ)
    (A B : Finset (Site n)) (hAB : Disjoint A B)
    (f₁ f₂ : State n → (Fin K → Site n → Bool) → ℝ)
    (hf₁ : ∀ s₁ s₂ ω₁ ω₂, (∀ v ∈ A, s₁ v = s₂ v) → (∀ t, ∀ v ∈ A, ω₁ t v = ω₂ t v) →
      f₁ s₁ ω₁ = f₁ s₂ ω₂)
    (hf₂ : ∀ s₁ s₂ ω₁ ω₂, (∀ v ∈ B, s₁ v = s₂ v) → (∀ t, ∀ v ∈ B, ω₁ t v = ω₂ t v) →
      f₂ s₁ ω₁ = f₂ s₂ ω₂) :
    (∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * (f₁ s ω * f₂ s ω)) =
    (∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * f₁ s ω) *
    (∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * f₂ s ω) := by
  let eS : State n ≃ ({v // v ∈ A} → Bool) × ({v // v ∉ A} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ A) (fun _ => Bool)
  let eW := clockSplitEquiv (V := Site n) K A
  have hcardS : (Fintype.card (State n) : ℝ) =
      (Fintype.card ({v // v ∈ A} → Bool) : ℝ) * (Fintype.card ({v // v ∉ A} → Bool) : ℝ) := by
    have h := Fintype.card_congr eS; rw [Fintype.card_prod] at h; exact_mod_cast h
  let s0 : {v // v ∈ A} → Bool := fun _ => false
  let s0' : {v // v ∉ A} → Bool := fun _ => false
  let ω0 : Fin K → {v // v ∈ A} → Bool := fun _ _ => false
  let ω0' : Fin K → {v // v ∉ A} → Bool := fun _ _ => false
  let g₁ (s₁ : {v // v ∈ A} → Bool) (ω₁ : Fin K → {v // v ∈ A} → Bool) : ℝ :=
    f₁ (eS.symm (s₁, s0')) (eW.symm (ω₁, ω0'))
  let g₂ (s₂ : {v // v ∉ A} → Bool) (ω₂ : Fin K → {v // v ∉ A} → Bool) : ℝ :=
    f₂ (eS.symm (s0, s₂)) (eW.symm (ω0, ω₂))
  have hg₁ : ∀ s₁ s₂ ω₁ ω₂, f₁ (eS.symm (s₁, s₂)) (eW.symm (ω₁, ω₂)) = g₁ s₁ ω₁ := fun s₁ s₂ ω₁ ω₂ =>
    hf₁ _ _ _ _ (fun v hv => by simp [eS, hv]) (fun t v hv => by simp [eW, clockSplitEquiv, hv])
  have hg₂ : ∀ s₁ s₂ ω₁ ω₂, f₂ (eS.symm (s₁, s₂)) (eW.symm (ω₁, ω₂)) = g₂ s₂ ω₂ := fun s₁ s₂ ω₁ ω₂ => by
    apply hf₂
    · intro v hv
      have hna : v ∉ A := Finset.disjoint_right.mp hAB hv
      simp [eS, hna]
    · intro t v hv
      have hna : v ∉ A := Finset.disjoint_right.mp hAB hv
      simp [eW, clockSplitEquiv, hna]
  have hcw : ∀ ω₁ ω₂, clockWeight p K (eW.symm (ω₁, ω₂)) = clockWeight p K ω₁ * clockWeight p K ω₂ := by
    intro ω₁ ω₂
    rw [clockWeight_split p K A]
    congr 1
    · congr 1; ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
    · congr 1; ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
  let W₁ := ∑ s₁ : {v // v ∈ A} → Bool, ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
      ((Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) * g₁ s₁ ω₁
  let W₂ := ∑ s₂ : {v // v ∉ A} → Bool, ∑ ω₂ : Fin K → {v // v ∉ A} → Bool,
      ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) * g₂ s₂ ω₂
  have hsum1_A : ∑ s₁ : {v // v ∈ A} → Bool, ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
      ((Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) = 1 := by
    have hi : ∑ ω₁ : Fin K → {v // v ∈ A} → Bool,
        ((Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) =
        (Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ := by
      rw [← Finset.mul_sum, sum_clockWeight_eq_one, mul_one]
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card ({v // v ∈ A} → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact mul_inv_cancel₀ hne
  have hsum1_Ac : ∑ s₂ : {v // v ∉ A} → Bool, ∑ ω₂ : Fin K → {v // v ∉ A} → Bool,
      ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) = 1 := by
    have hi : ∑ ω₂ : Fin K → {v // v ∉ A} → Bool,
        ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) =
        (Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ := by
      rw [← Finset.mul_sum, sum_clockWeight_eq_one, mul_one]
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card ({v // v ∉ A} → Bool) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    exact mul_inv_cancel₀ hne
  have hprod_eval : ∀ (h₁ : ({v // v ∈ A} → Bool) → (Fin K → {v // v ∈ A} → Bool) → ℝ)
      (h₂ : ({v // v ∉ A} → Bool) → (Fin K → {v // v ∉ A} → Bool) → ℝ),
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (h₁ (eS s).1 (eW ω).1 * h₂ (eS s).2 (eW ω).2) =
      (∑ s₁, ∑ ω₁, ((Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) * h₁ s₁ ω₁) *
      (∑ s₂, ∑ ω₂, ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) * h₂ s₂ ω₂) := by
    intro h₁ h₂
    unfold torusWeight
    rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type, Equiv.apply_symm_apply,
      hcw, hcardS, mul_inv_rev]
    have hrearr : ∀ s₁ s₂ ω₁ ω₂,
        ((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * (Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ *
          (clockWeight p K ω₁ * clockWeight p K ω₂)) * (h₁ s₁ ω₁ * h₂ s₂ ω₂) =
        (((Fintype.card ({v // v ∈ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₁) * h₁ s₁ ω₁) *
        (((Fintype.card ({v // v ∉ A} → Bool) : ℝ)⁻¹ * clockWeight p K ω₂) * h₂ s₂ ω₂) := fun _ _ _ _ => by ring
    simp_rw [hrearr, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro s₁ _
    rw [← Finset.mul_sum]
  have hL : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * (f₁ s ω * f₂ s ω) = W₁ * W₂ := by
    have hcongr : ∀ s ω, f₁ s ω * f₂ s ω = g₁ (eS s).1 (eW ω).1 * g₂ (eS s).2 (eW ω).2 := by
      intro s ω
      have hs := (eS.symm_apply_apply s).symm
      have hω := (eW.symm_apply_apply ω).symm
      conv_lhs => rw [hs, hω]
      rw [hg₁, hg₂]
    simp_rw [hcongr]
    exact hprod_eval g₁ g₂
  have hR1 : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * f₁ s ω = W₁ := by
    have hcongr : ∀ s ω, f₁ s ω = g₁ (eS s).1 (eW ω).1 * (1 : ℝ) := by
      intro s ω; rw [mul_one]
      have hs := (eS.symm_apply_apply s).symm; have hω := (eW.symm_apply_apply ω).symm
      conv_lhs => rw [hs, hω]
      rw [hg₁]
    simp_rw [hcongr]
    rw [hprod_eval g₁ (fun _ _ => 1)]
    simp only [mul_one]
    rw [hsum1_Ac, mul_one]
  have hR2 : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
      torusWeight n p K s ω * f₂ s ω = W₂ := by
    have hcongr : ∀ s ω, f₂ s ω = (1 : ℝ) * g₂ (eS s).2 (eW ω).2 := by
      intro s ω; rw [one_mul]
      have hs := (eS.symm_apply_apply s).symm; have hω := (eW.symm_apply_apply ω).symm
      conv_lhs => rw [hs, hω]
      rw [hg₂]
    simp_rw [hcongr]
    rw [hprod_eval (fun _ _ => 1) g₂]
    simp only [mul_one]
    rw [hsum1_A, one_mul]
  rw [hL, hR1, hR2]

/-! ## 3. Single-site observables, exponential covariance decay, subset variance, and Cauchy limit -/

/-- Centered single-site observable for `countLaw` (`F - N/2`). -/
noncomputable def obsCount (_a b : Bool) : ℝ := if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- Centered single-site observable for `D = F - I`. -/
def obsDiff (a b : Bool) : ℝ := (if b then (1 : ℝ) else 0) - (if a then (1 : ℝ) else 0)

lemma obsCount_bd (a b : Bool) : |obsCount a b| ≤ 1 := by
  cases b <;> simp [obsCount] <;> norm_num

lemma obsCount_anti (a b : Bool) : obsCount (!a) (!b) = -obsCount a b := by
  cases b <;> simp [obsCount]

lemma obsDiff_bd (a b : Bool) : |obsDiff a b| ≤ 1 := by
  cases a <;> cases b <;> simp [obsDiff]

lemma obsDiff_anti (a b : Bool) : obsDiff (!a) (!b) = -obsDiff a b := by
  cases a <;> cases b <;> simp [obsDiff]

lemma sum_obsCount_eq (n : ℕ) (s t : State n) :
    ∑ v : Site n, obsCount (s v) (t v) = (ones t : ℝ) - ((n + 3) ^ 2 : ℝ) / 2 := by
  have h1 : ∀ v : Site n, obsCount (s v) (t v) = (if t v = true then (1 : ℝ) else 0) - 1 / 2 := by
    intro v; cases t v <;> (simp [obsCount]; try norm_num)
  simp_rw [h1, Finset.sum_sub_distrib]
  have hones : (∑ v : Site n, if t v = true then (1 : ℝ) else 0) = (ones t : ℝ) := by
    simp [ones, Finset.sum_boole]
  rw [hones, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
  ring

lemma sum_obsDiff_eq (n : ℕ) (s t : State n) :
    ∑ v : Site n, obsDiff (s v) (t v) = (ones t : ℝ) - (ones s : ℝ) := by
  simp_rw [obsDiff, Finset.sum_sub_distrib]
  simp [ones, Finset.sum_boole]

/-- Helper: `localFinal` depends only on sites in `Finset.univ.image (embedBox n L v)`. -/
lemma localFinal_depends_box (n L K : ℕ) (v : Site n)
    (s₁ s₂ : State n) (ω₁ ω₂ : Fin K → Site n → Bool)
    (hs : ∀ w ∈ Finset.univ.image (embedBox n L v), s₁ w = s₂ w)
    (hω : ∀ t, ∀ w ∈ Finset.univ.image (embedBox n L v), ω₁ t w = ω₂ t w) :
    localFinal n L K v s₁ ω₁ = localFinal n L K v s₂ ω₂ := by
  unfold localFinal
  have hs' : (fun u => s₁ (embedBox n L v u)) = (fun u => s₂ (embedBox n L v u)) :=
    funext (fun u => hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
  have hω' : (fun t u => ω₁ t (embedBox n L v u)) = (fun t u => ω₂ t (embedBox n L v u)) :=
    funext (fun t => funext (fun u => hω t _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))))
  rw [hs', hω']

/-- **EXPONENTIAL COVARIANCE DECAY** on `torusExp n` for any bounded antisymmetric observable `Y`. -/
theorem cov_exp_decay (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1) (hanti : ∀ a b, Y (!a) (!b) = -Y a b) :
    ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
      ∀ (n : ℕ) (u v : Site n),
        |torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v))| ≤
          C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) := by
  let c₁ : ℝ := hloc.c / 3
  have hc₁ : 0 < c₁ := by have := hloc.hc; positivity
  let C₁ : ℝ := max (Real.exp (12 * c₁)) ((4 * hloc.C + 4 * hloc.C ^ 2) * Real.exp hloc.c)
  have hC₁ : 0 < C₁ := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  refine ⟨C₁, c₁, hC₁, hc₁, fun n u v => ?_⟩
  let d := torusDist n u v
  by_cases hd : d < 12
  · -- Small distance: `|E[Y_u Y_v]| ≤ 1 ≤ exp(12 c₁) * exp(-c₁ d) ≤ C₁ * exp(-c₁ d)`
    have htriv : |torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v))| ≤ 1 := by
      unfold torusExp
      have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := State n)
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard_pos.le)]
      calc
        (Fintype.card (State n) : ℝ)⁻¹ *
            |∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v))|
            ≤ (Fintype.card (State n) : ℝ)⁻¹ *
              ∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * 1 := by
              apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun t _ => ?_))
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul]
              exact mul_le_mul_of_nonneg_left
                ((mul_le_mul (hbd _ _) (hbd _ _) (abs_nonneg _) zero_le_one).trans (by norm_num))
                ENNReal.toReal_nonneg
        _ = 1 := by
              have hrun_sum : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := by
                intro s
                have hts := (run ((n + 3) ^ 2) s).tsum_coe
                rw [tsum_fintype] at hts
                rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
              simp_rw [mul_one, hrun_sum]
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
              exact inv_mul_cancel₀ hcard_pos.ne'
    have h1 : (1 : ℝ) ≤ Real.exp (12 * c₁) * Real.exp (-c₁ * (d : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by
        have hd' : (d : ℝ) ≤ 12 := by exact_mod_cast hd.le
        nlinarith)
    have h2 : Real.exp (12 * c₁) * Real.exp (-c₁ * (d : ℝ)) ≤ C₁ * Real.exp (-c₁ * (d : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    exact htriv.trans (h1.trans h2)
  · -- Large distance `d ≥ 12`: use radius `L = d / 3`!
    push Not at hd
    let L : ℕ := d / 3
    have hd_half : d ≤ (n + 3) / 2 := torusDist_le_half n u v
    have h4L : 4 * L + 4 ≤ n + 3 := by omega
    have h2L : 2 * L + 1 ≤ d := by omega
    have hdisj : Disjoint (Finset.univ.image (embedBox n L u))
        (Finset.univ.image (embedBox n L v)) :=
      embedBox_disjoint n L (by omega) u v h2L
    -- Bound `|clockExp n p K (Y_u * Y_v)| ≤ (4 * C + 4 * C^2) * exp(-c * L)` for any valid `p, K`!
    have hclk : ∀ {p : ℝ} (hp0 : 0 < p) (hp : p ≤ hloc.p₀) {K : ℕ} (hKT : hloc.T₀ ≤ (K : ℝ) * p),
        |clockExp n p K (fun s t => Y (s u) (t u) * Y (s v) (t v))| ≤
          (4 * hloc.C + 4 * hloc.C ^ 2) * Real.exp (-hloc.c * (L : ℝ)) := by
      intro p hp0 hp K hKT
      have hp1 : p ≤ 1 := hp.trans hloc.hp₀_le
      let Yu (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
        Y (s u) (execFin (torusGraph n) false s ω u)
      let Yv (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
        Y (s v) (execFin (torusGraph n) false s ω v)
      let Lu (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
        Y (s u) (localFinal n L K u s ω)
      let Lv (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
        Y (s v) (localFinal n L K v s ω)
      have hYu_zero : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * Yu s ω = 0 := by
        have hce : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω * Yu s ω = clockExp n p K (fun s t => Y (s u) (t u)) := by
          unfold torusWeight clockExp; simp_rw [Finset.mul_sum, mul_assoc]; rfl
        rw [hce]
        have hfl := clockExp_flip n p K (fun s t => Y (s u) (t u))
        have hneg : clockExp n p K (fun s t => Y (!s u) (!t u)) =
            -clockExp n p K (fun s t => Y (s u) (t u)) := by
          unfold clockExp; simp_rw [hanti, mul_neg, Finset.sum_neg_distrib, mul_neg]
        linarith
      have hYv_zero : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * Yv s ω = 0 := by
        have hce : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω * Yv s ω = clockExp n p K (fun s t => Y (s v) (t v)) := by
          unfold torusWeight clockExp; simp_rw [Finset.mul_sum, mul_assoc]; rfl
        rw [hce]
        have hfl := clockExp_flip n p K (fun s t => Y (s v) (t v))
        have hneg : clockExp n p K (fun s t => Y (!s v) (!t v)) =
            -clockExp n p K (fun s t => Y (s v) (t v)) := by
          unfold clockExp; simp_rw [hanti, mul_neg, Finset.sum_neg_distrib, mul_neg]
        linarith
      -- Bound `|E[Lu]| ≤ 2 * C * exp(-c L)` and `|E[Lv]| ≤ 2 * C * exp(-c L)`!
      have hLu_bd : |∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * Lu s ω| ≤ 2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
        have hsub : ∑ s, ∑ ω, torusWeight n p K s ω * Lu s ω =
            ∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω - Yu s ω) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hYu_zero, sub_zero]
        rw [hsub]
        calc
          |∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω - Yu s ω)|
              ≤ ∑ s, ∑ ω, torusWeight n p K s ω *
                  (2 * if execFin (torusGraph n) false s ω u ≠ localFinal n L K u s ω then 1 else 0) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
                rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
                apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
                by_cases heq : execFin (torusGraph n) false s ω u = localFinal n L K u s ω
                · simp [Lu, Yu, heq]
                · rw [if_pos heq, mul_one]
                  have := abs_sub (Lu s ω) (Yu s ω)
                  have := hbd (s u) (localFinal n L K u s ω)
                  have := hbd (s u) (execFin (torusGraph n) false s ω u)
                  linarith
          _ = 2 * ∑ s, ∑ ω, torusWeight n p K s ω *
                (if execFin (torusGraph n) false s ω u ≠ localFinal n L K u s ω then 1 else 0) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
          _ ≤ 2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
                mul_le_mul_of_nonneg_left (hloc.approx n L h4L u hp0 hp K hKT) (by norm_num)
          _ = 2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by ring
      have hLv_bd : |∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * Lv s ω| ≤ 2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
        have hsub : ∑ s, ∑ ω, torusWeight n p K s ω * Lv s ω =
            ∑ s, ∑ ω, torusWeight n p K s ω * (Lv s ω - Yv s ω) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, hYv_zero, sub_zero]
        rw [hsub]
        calc
          |∑ s, ∑ ω, torusWeight n p K s ω * (Lv s ω - Yv s ω)|
              ≤ ∑ s, ∑ ω, torusWeight n p K s ω *
                  (2 * if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
                rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
                apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
                by_cases heq : execFin (torusGraph n) false s ω v = localFinal n L K v s ω
                · simp [Lv, Yv, heq]
                · rw [if_pos heq, mul_one]
                  have := abs_sub (Lv s ω) (Yv s ω)
                  have := hbd (s v) (localFinal n L K v s ω)
                  have := hbd (s v) (execFin (torusGraph n) false s ω v)
                  linarith
          _ = 2 * ∑ s, ∑ ω, torusWeight n p K s ω *
                (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0) := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
          _ ≤ 2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
                mul_le_mul_of_nonneg_left (hloc.approx n L h4L v hp0 hp K hKT) (by norm_num)
          _ = 2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by ring
      -- Independence of `Lu` and `Lv`!
      have hindep :
          ∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω * Lv s ω) =
          (∑ s, ∑ ω, torusWeight n p K s ω * Lu s ω) *
          (∑ s, ∑ ω, torusWeight n p K s ω * Lv s ω) := by
        apply torusWeight_indep_disjoint n p K _ _ hdisj
        · intro s₁ s₂ ω₁ ω₂ hs hω
          have hu_mem : u ∈ Finset.univ.image (embedBox n L u) :=
            Finset.mem_image.mpr ⟨boxCenter L, Finset.mem_univ _, embedBox_center n L u⟩
          dsimp [Lu]
          rw [hs u hu_mem, localFinal_depends_box n L K u s₁ s₂ ω₁ ω₂ hs hω]
        · intro s₁ s₂ ω₁ ω₂ hs hω
          have hv_mem : v ∈ Finset.univ.image (embedBox n L v) :=
            Finset.mem_image.mpr ⟨boxCenter L, Finset.mem_univ _, embedBox_center n L v⟩
          dsimp [Lv]
          rw [hs v hv_mem, localFinal_depends_box n L K v s₁ s₂ ω₁ ω₂ hs hω]
      -- Difference `|E[Yu*Yv] - E[Lu*Lv]| ≤ 4 * C * exp(-c L)`
      have hdiff_prod :
          |∑ s, ∑ ω, torusWeight n p K s ω * (Yu s ω * Yv s ω) -
           ∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω * Lv s ω)| ≤
          4 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
        have hrew :
            ∑ s, ∑ ω, torusWeight n p K s ω * (Yu s ω * Yv s ω) -
            ∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω * Lv s ω) =
            ∑ s, ∑ ω, torusWeight n p K s ω * ((Yu s ω - Lu s ω) * Yv s ω + Lu s ω * (Yv s ω - Lv s ω)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro ω _; ring
        rw [hrew]
        calc
          |∑ s, ∑ ω, torusWeight n p K s ω * ((Yu s ω - Lu s ω) * Yv s ω + Lu s ω * (Yv s ω - Lv s ω))|
              ≤ ∑ s, ∑ ω, torusWeight n p K s ω *
                  (2 * (if execFin (torusGraph n) false s ω u ≠ localFinal n L K u s ω then 1 else 0) +
                   2 * (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0)) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
                rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
                apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                · rw [abs_mul]
                  by_cases heq : execFin (torusGraph n) false s ω u = localFinal n L K u s ω
                  · simp [Yu, Lu, heq]
                  · rw [if_pos heq, mul_one]
                    have h1 : |Yu s ω - Lu s ω| ≤ 2 := by
                      have ha := abs_sub (Yu s ω) (Lu s ω)
                      have hb1 := hbd (s u) (execFin (torusGraph n) false s ω u)
                      have hb2 := hbd (s u) (localFinal n L K u s ω)
                      dsimp [Yu, Lu] at ha ⊢; linarith
                    have h2 : |Yv s ω| ≤ 1 := hbd _ _
                    nlinarith [abs_nonneg (Yu s ω - Lu s ω), abs_nonneg (Yv s ω)]
                · rw [abs_mul]
                  by_cases heq : execFin (torusGraph n) false s ω v = localFinal n L K v s ω
                  · simp [Yv, Lv, heq]
                  · rw [if_pos heq, mul_one]
                    have h1 : |Yv s ω - Lv s ω| ≤ 2 := by
                      have ha := abs_sub (Yv s ω) (Lv s ω)
                      have hb1 := hbd (s v) (execFin (torusGraph n) false s ω v)
                      have hb2 := hbd (s v) (localFinal n L K v s ω)
                      dsimp [Yv, Lv] at ha ⊢; linarith
                    have h2 : |Lu s ω| ≤ 1 := hbd _ _
                    nlinarith [abs_nonneg (Yv s ω - Lv s ω), abs_nonneg (Lu s ω)]
          _ = 2 * (∑ s, ∑ ω, torusWeight n p K s ω *
                (if execFin (torusGraph n) false s ω u ≠ localFinal n L K u s ω then 1 else 0)) +
              2 * (∑ s, ∑ ω, torusWeight n p K s ω *
                (if execFin (torusGraph n) false s ω v ≠ localFinal n L K v s ω then 1 else 0)) := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1 <;> (apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro ω _; ring)
          _ ≤ 2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) +
              2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
                add_le_add (mul_le_mul_of_nonneg_left (hloc.approx n L h4L u hp0 hp K hKT) (by norm_num))
                  (mul_le_mul_of_nonneg_left (hloc.approx n L h4L v hp0 hp K hKT) (by norm_num))
          _ = 4 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by ring
      have hce : clockExp n p K (fun s t => Y (s u) (t u) * Y (s v) (t v)) =
          ∑ s, ∑ ω, torusWeight n p K s ω * (Yu s ω * Yv s ω) := by
        unfold clockExp torusWeight; simp_rw [Finset.mul_sum, mul_assoc]; rfl
      rw [hce]
      have htri := abs_sub_le (∑ s, ∑ ω, torusWeight n p K s ω * (Yu s ω * Yv s ω))
        (∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω * Lv s ω)) 0
      rw [sub_zero, sub_zero] at htri
      have hprod_bd : |∑ s, ∑ ω, torusWeight n p K s ω * (Lu s ω * Lv s ω)| ≤
          4 * hloc.C ^ 2 * Real.exp (-hloc.c * (L : ℝ)) := by
        rw [hindep, abs_mul]
        have hexp1 : Real.exp (-hloc.c * (L : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := hloc.hc; nlinarith [Nat.cast_nonneg (α := ℝ) L])
        calc
          _ ≤ (2 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) *
              (2 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
            mul_le_mul hLu_bd hLv_bd (abs_nonneg _) (by have := hloc.hC; positivity)
          _ = 4 * hloc.C ^ 2 * Real.exp (-hloc.c * (L : ℝ)) * Real.exp (-hloc.c * (L : ℝ)) := by ring
          _ ≤ 4 * hloc.C ^ 2 * Real.exp (-hloc.c * (L : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hexp1 (by have := hloc.hC; positivity)
          _ = 4 * hloc.C ^ 2 * Real.exp (-hloc.c * (L : ℝ)) := mul_one _
      linarith
    -- Transfer `hclk` to `torusExp` via `abs_le` + `torusExp_le_of_clockExp`!
    have hexp_L : (4 * hloc.C + 4 * hloc.C ^ 2) * Real.exp (-hloc.c * (L : ℝ)) ≤
        C₁ * Real.exp (-c₁ * (d : ℝ)) := by
      have hL_ge : (d : ℝ) / 3 - 1 ≤ (L : ℝ) := by
        have hnat : d ≤ 3 * L + 2 := by dsimp [L]; omega
        have hr : (d : ℝ) ≤ 3 * (L : ℝ) + 2 := by exact_mod_cast hnat
        linarith
      have hexp_cmp : Real.exp (-hloc.c * (L : ℝ)) ≤ Real.exp hloc.c * Real.exp (-c₁ * (d : ℝ)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [c₁]
        have := hloc.hc
        nlinarith
      calc
        (4 * hloc.C + 4 * hloc.C ^ 2) * Real.exp (-hloc.c * (L : ℝ))
            ≤ (4 * hloc.C + 4 * hloc.C ^ 2) * (Real.exp hloc.c * Real.exp (-c₁ * (d : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp_cmp (by have := hloc.hC; positivity)
        _ = ((4 * hloc.C + 4 * hloc.C ^ 2) * Real.exp hloc.c) * Real.exp (-c₁ * (d : ℝ)) := by ring
        _ ≤ C₁ * Real.exp (-c₁ * (d : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    rw [abs_le]
    constructor
    · have hneg : torusExp n (fun s t => -(Y (s u) (t u) * Y (s v) (t v))) ≤
          C₁ * Real.exp (-c₁ * (d : ℝ)) := by
        apply torusExp_le_of_clockExp
        intro δ hδ
        obtain ⟨p, L_blk, K, hp0, hp, hp1, hKT, hK, htv, _⟩ :=
          exists_bridge_params n hloc.hp₀ hloc.hT₀ hδ
        refine ⟨p, L_blk, K, hp0.le, hp1, hK, htv, ?_⟩
        have hcg : clockExp n p K (fun s t => -(Y (s u) (t u) * Y (s v) (t v))) =
            -clockExp n p K (fun s t => Y (s u) (t u) * Y (s v) (t v)) := by
          unfold clockExp; simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg]
        rw [hcg]
        have := (abs_le.mp (hclk hp0 hp hKT)).1
        linarith
      rw [torusExp_neg] at hneg; linarith
    · apply torusExp_le_of_clockExp
      intro δ hδ
      obtain ⟨p, L_blk, K, hp0, hp, hp1, hKT, hK, htv, _⟩ :=
        exists_bridge_params n hloc.hp₀ hloc.hT₀ hδ
      refine ⟨p, L_blk, K, hp0.le, hp1, hK, htv, ?_⟩
      have := (abs_le.mp (hclk hp0 hp hKT)).2
      linarith

/-- Elementary summability of `(2*d + 2)^2 * exp(-c * d)` for any `c > 0`. -/
lemma summable_poly_exp {c : ℝ} (hc : 0 < c) :
    Summable (fun d : ℕ => ((2 * (d : ℝ) + 2) ^ 2) * Real.exp (-c * (d : ℝ))) := by
  have hdom : ∀ d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * Real.exp (-c * (d : ℝ)) ≤
      (128 / c ^ 2 + 8) * (Real.exp (-(c / 2))) ^ d := by
    intro d
    have h1 : (c / 4) * (d : ℝ) ≤ Real.exp ((c / 4) * (d : ℝ)) := by
      linarith [Real.add_one_le_exp ((c / 4) * (d : ℝ))]
    have hsq : ((c / 4) * (d : ℝ)) ^ 2 ≤ Real.exp ((c / 2) * (d : ℝ)) := by
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [← Real.exp_nat_mul] at h2
      have heq : (2 : ℕ) * ((c / 4) * (d : ℝ)) = (c / 2) * (d : ℝ) := by push_cast; ring
      rwa [heq] at h2
    have hd2 : (d : ℝ) ^ 2 ≤ (16 / c ^ 2) * Real.exp ((c / 2) * (d : ℝ)) := by
      have hc2 : 0 < c ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 16 / c ^ 2)
      refine le_trans ?_ hmul
      field_simp [hc2.ne']; ring_nf; rfl
    have h1e : (1 : ℝ) ≤ Real.exp ((c / 2) * (d : ℝ)) := Real.one_le_exp (by positivity)
    have hpoly : (2 * (d : ℝ) + 2) ^ 2 ≤ (128 / c ^ 2 + 8) * Real.exp ((c / 2) * (d : ℝ)) := by
      have h8 : (2 * (d : ℝ) + 2) ^ 2 ≤ 8 * (d : ℝ) ^ 2 + 8 := by nlinarith [sq_nonneg ((d : ℝ) - 1)]
      calc (2 * (d : ℝ) + 2) ^ 2 ≤ 8 * (d : ℝ) ^ 2 + 8 := h8
        _ ≤ 8 * ((16 / c ^ 2) * Real.exp ((c / 2) * (d : ℝ))) + 8 * Real.exp ((c / 2) * (d : ℝ)) := by linarith
        _ = (128 / c ^ 2 + 8) * Real.exp ((c / 2) * (d : ℝ)) := by ring
    have hmul := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-c * (d : ℝ))).le
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 2; ring
  have hgeom : Summable (fun d : ℕ => (128 / c ^ 2 + 8) * (Real.exp (-(c / 2))) ^ d) := by
    apply Summable.mul_left
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
  exact Summable.of_nonneg_of_le (fun d => by positivity) hdom hgeom

/-- Sum of `C₁ * exp(-c₁ * torusDist n u v)` over `v : Site n` with `torusDist n u v ≥ R`
is bounded by the infinite tail `∑' d, if R ≤ d then (2d+2)^2 * C₁ * exp(-c₁ * d) else 0`. -/
lemma sum_exp_torusDist_tail_le {C₁ c₁ : ℝ} (hC₁ : 0 < C₁) (hc₁ : 0 < c₁)
    (n : ℕ) (u : Site n) (R : ℕ) :
    ∑ v ∈ Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v),
      C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) ≤
    ∑' d : ℕ, if R ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0 := by
  let M : ℕ := (n + 3) / 2
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v),
      torusDist n u v ∈ Finset.range (M + 1) := fun v _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (torusDist_le_half n u v))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ d ∈ Finset.range (M + 1),
      ∑ v ∈ (Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v)).filter
        (fun v => torusDist n u v = d), C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) ≤
      if R ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0 := by
    intro d _
    by_cases hRd : R ≤ d
    · rw [if_pos hRd]
      have hcongr : ∀ v ∈ (Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v)).filter
          (fun v => torusDist n u v = d),
          C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) = C₁ * Real.exp (-c₁ * (d : ℝ)) := by
        intro v hv; rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hsub : (Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v)).filter
          (fun v => torusDist n u v = d) ⊆
          Finset.univ.filter (fun v : Site n => torusDist n u v ≤ d) := by
        intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, le_of_eq (Finset.mem_filter.mp hv).2⟩
      have hcard := (Finset.card_le_card hsub).trans (card_torusDist_le n u d)
      exact_mod_cast hcard
    · rw [if_neg hRd]
      have hemp : (Finset.univ.filter (fun v : Site n => R ≤ torusDist n u v)).filter
          (fun v => torusDist n u v = d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hd_eq
        exact hRd (hd_eq ▸ (Finset.mem_filter.mp hv).2)
      rw [hemp, Finset.sum_empty]
  refine (Finset.sum_le_sum hfib).trans ?_
  have hsum_all : Summable (fun d : ℕ =>
      if R ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) := by
    have hs : Summable (fun d : ℕ => ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ)))) := by
      have h := (summable_poly_exp hc₁).mul_left C₁
      refine h.congr (fun d => by ring)
    exact Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
      (fun d => by split_ifs; exact le_rfl; positivity) hs
  exact Summable.sum_le_tsum (Finset.range (M + 1)) (fun d _ => by split_ifs <;> positivity) hsum_all

/-- **SUBSET VARIANCE BOUND `O(|A|)`** for any bounded antisymmetric single-site observable `Y`. -/
theorem subset_var_bound (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1) (hanti : ∀ a b, Y (!a) (!b) = -Y a b) :
    ∃ M_var : ℝ, 0 < M_var ∧
      ∀ (n : ℕ) (A : Finset (Site n)),
        torusExp n (fun s t => (∑ v ∈ A, Y (s v) (t v)) ^ 2) ≤ M_var * (A.card : ℝ) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hcov⟩ := cov_exp_decay hloc Y hbd hanti
  let M_var : ℝ := (∑' d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ)))) + 1
  have htsum_nn : 0 ≤ ∑' d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) :=
    tsum_nonneg (fun d => by positivity)
  refine ⟨M_var, by linarith, fun n A => ?_⟩
  have hexp : torusExp n (fun s t => (∑ v ∈ A, Y (s v) (t v)) ^ 2) =
      ∑ u ∈ A, ∑ v ∈ A, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v)) := by
    unfold torusExp
    have h1 : ∀ s t : State n,
        (run ((n + 3) ^ 2) s t).toReal * (∑ v ∈ A, Y (s v) (t v)) ^ 2 =
        ∑ u ∈ A, ∑ v ∈ A, (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) := by
      intro s t
      rw [pow_two (∑ v ∈ A, Y (s v) (t v)), Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum]
    simp_rw [h1]
    have h2 : ∀ s : State n,
        ∑ t : State n, ∑ u ∈ A, ∑ v ∈ A, (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) =
        ∑ u ∈ A, ∑ v ∈ A, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) := by
      intro s
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]
    simp_rw [h2]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]
  rw [hexp]
  have hrow : ∀ u ∈ A,
      ∑ v ∈ A, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v)) ≤ M_var := by
    intro u _
    calc
      ∑ v ∈ A, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v))
          ≤ ∑ v ∈ A, C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) := by
            apply Finset.sum_le_sum; intro v _
            exact (le_abs_self _).trans (hcov n u v)
      _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Site n => 0 ≤ torusDist n u v),
            C₁ * Real.exp (-c₁ * (torusDist n u v : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ v, Nat.zero_le _⟩)
            intro v _ _; positivity
      _ ≤ ∑' d : ℕ, if 0 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0 :=
            sum_exp_torusDist_tail_le hC₁ hc₁ n u 0
      _ ≤ M_var := by
            simp only [Nat.zero_le, ↓reduceIte]; dsimp [M_var]; linarith
  calc
    ∑ u ∈ A, ∑ v ∈ A, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v))
        ≤ ∑ _u ∈ A, M_var := Finset.sum_le_sum hrow
    _ = M_var * (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Helper: `embedBox n L (embedBox n R v u) w = embedBox n (L + R) v (u.1 + w.1, u.2 + w.2)`! -/
lemma embedBox_nest (n L R : ℕ) (hLR : 2 * (L + R) + 1 ≤ n + 3) (v : Site n)
    (u : Fin (2 * R + 1) × Fin (2 * R + 1)) (w : Fin (2 * L + 1) × Fin (2 * L + 1)) :
    embedBox n L (embedBox n R v u) w =
      embedBox n (L + R) v (⟨u.1.val + w.1.val, by omega⟩, ⟨u.2.val + w.2.val, by omega⟩) := by
  have hLm : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
  have hRm : R % (n + 3) = R := Nat.mod_eq_of_lt (by omega)
  have hLRm : (L + R) % (n + 3) = L + R := Nat.mod_eq_of_lt (by omega)
  unfold embedBox
  ext <;> dsimp only <;> rw [hLm, hRm, hLRm]
  · have hu := u.1.isLt; have hw := w.1.isLt; have hv := v.1.isLt
    have h1 : ((v.1.val + u.1.val + (n + 3) - R) % (n + 3) + w.1.val + (n + 3) - L) % (n + 3) =
        ((v.1.val + u.1.val + (n + 3) - R) + w.1.val + (n + 3) - L) % (n + 3) := by
      have hle : L ≤ (v.1.val + u.1.val + (n + 3) - R) % (n + 3) + w.1.val + (n + 3) := by omega
      have hrew1 : (v.1.val + u.1.val + (n + 3) - R) % (n + 3) + w.1.val + (n + 3) - L =
          (v.1.val + u.1.val + (n + 3) - R) % (n + 3) + (w.1.val + (n + 3) - L) := by omega
      have hrew2 : (v.1.val + u.1.val + (n + 3) - R) + w.1.val + (n + 3) - L =
          (v.1.val + u.1.val + (n + 3) - R) + (w.1.val + (n + 3) - L) := by omega
      rw [hrew1, hrew2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : (v.1.val + u.1.val + (n + 3) - R) + w.1.val + (n + 3) - L =
        (v.1.val + (u.1.val + w.1.val) + (n + 3) - (L + R)) + (n + 3) := by omega
    rw [h2, Nat.add_mod_right]
  · have hu := u.2.isLt; have hw := w.2.isLt; have hv := v.2.isLt
    have h1 : ((v.2.val + u.2.val + (n + 3) - R) % (n + 3) + w.2.val + (n + 3) - L) % (n + 3) =
        ((v.2.val + u.2.val + (n + 3) - R) + w.2.val + (n + 3) - L) % (n + 3) := by
      have hrew1 : (v.2.val + u.2.val + (n + 3) - R) % (n + 3) + w.2.val + (n + 3) - L =
          (v.2.val + u.2.val + (n + 3) - R) % (n + 3) + (w.2.val + (n + 3) - L) := by omega
      have hrew2 : (v.2.val + u.2.val + (n + 3) - R) + w.2.val + (n + 3) - L =
          (v.2.val + u.2.val + (n + 3) - R) + (w.2.val + (n + 3) - L) := by omega
      rw [hrew1, hrew2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : (v.2.val + u.2.val + (n + 3) - R) + w.2.val + (n + 3) - L =
        (v.2.val + (u.2.val + w.2.val) + (n + 3) - (L + R)) + (n + 3) := by omega
    rw [h2, Nat.add_mod_right]

/-- `embedBox n R (0, 0)` maps `Fin (2*R+1) × Fin (2*R+1)` bijectively onto `{v | torusDist n (0,0) v ≤ R}`
whenever `2 * R + 1 ≤ n + 3`. -/
lemma image_embedBox_zero_eq_ball (n R : ℕ) (hR : 2 * R + 1 ≤ n + 3) :
    Finset.univ.image (embedBox n R ((0 : Fin (n + 3)), (0 : Fin (n + 3)))) =
      Finset.univ.filter (fun v : Site n => torusDist n ((0 : Fin (n + 3)), (0 : Fin (n + 3))) v ≤ R) := by
  have hRm : R % (n + 3) = R := Nat.mod_eq_of_lt (by omega)
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, torusDist, max_le_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩
    simp only [embedBox, Fin.val_zero, zero_add, hRm, Prod.mk.injEq, Fin.ext_iff] at hab
    have ha := a.isLt; have hb := b.isLt
    constructor
    · unfold finDist; simp only [Fin.val_zero, zero_add, Nat.sub_zero, min_le_iff, ← hab.1]
      by_cases haR : R ≤ a.val
      · right
        have : (a.val + (n + 3) - R) % (n + 3) = a.val - R := by
          have h1 : a.val + (n + 3) - R = (a.val - R) + (n + 3) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · left
        have h1 : (a.val + (n + 3) - R) % (n + 3) = a.val + (n + 3) - R := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : n + 3 - (a.val + (n + 3) - R) = R - a.val := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]; omega
    · unfold finDist; simp only [Fin.val_zero, zero_add, Nat.sub_zero, min_le_iff, ← hab.2]
      by_cases hbR : R ≤ b.val
      · right
        have : (b.val + (n + 3) - R) % (n + 3) = b.val - R := by
          have h1 : b.val + (n + 3) - R = (b.val - R) + (n + 3) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · left
        have h1 : (b.val + (n + 3) - R) % (n + 3) = b.val + (n + 3) - R := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : n + 3 - (b.val + (n + 3) - R) = R - b.val := by omega
        rw [h2, Nat.mod_eq_of_lt (by omega)]; omega
  · rintro ⟨hx, hy⟩
    have hex1 : ∃ a : Fin (2 * R + 1), (a.val + (n + 3) - R) % (n + 3) = x.val := by
      unfold finDist at hx; simp only [Fin.val_zero, zero_add, Nat.sub_zero, min_le_iff] at hx
      have hxlt := x.isLt
      rcases hx with h1 | h2
      · by_cases hx0 : x.val = 0
        · refine ⟨⟨R, by omega⟩, ?_⟩; simp [hx0]
        · have hlt : n + 3 - x.val < n + 3 := by omega
          rw [Nat.mod_eq_of_lt hlt] at h1
          refine ⟨⟨R - (n + 3 - x.val), by omega⟩, ?_⟩
          have heq : R - (n + 3 - x.val) + (n + 3) - R = x.val := by omega
          rw [heq, Nat.mod_eq_of_lt hxlt]
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hxlt] at h2
        refine ⟨⟨R + x.val, by omega⟩, ?_⟩
        have heq : R + x.val + (n + 3) - R = x.val + (n + 3) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
    have hex2 : ∃ b : Fin (2 * R + 1), (b.val + (n + 3) - R) % (n + 3) = y.val := by
      unfold finDist at hy; simp only [Fin.val_zero, zero_add, Nat.sub_zero, min_le_iff] at hy
      have hylt := y.isLt
      rcases hy with h1 | h2
      · by_cases hy0 : y.val = 0
        · refine ⟨⟨R, by omega⟩, ?_⟩; simp [hy0]
        · have hlt : n + 3 - y.val < n + 3 := by omega
          rw [Nat.mod_eq_of_lt hlt] at h1
          refine ⟨⟨R - (n + 3 - y.val), by omega⟩, ?_⟩
          have heq : R - (n + 3 - y.val) + (n + 3) - R = y.val := by omega
          rw [heq, Nat.mod_eq_of_lt hylt]
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hylt] at h2
        refine ⟨⟨R + y.val, by omega⟩, ?_⟩
        have heq : R + y.val + (n + 3) - R = y.val + (n + 3) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]
    obtain ⟨a, ha⟩ := hex1
    obtain ⟨b, hb⟩ := hex2
    refine ⟨(a, b), ?_⟩
    unfold embedBox; ext <;> dsimp only <;> simp [hRm, ha, hb]

/-- **CROSS-TORUS COVARIANCE CAUCHY ESTIMATE**:
For any fixed displacement `u : Fin (2*R+1) × Fin (2*R+1)` and any `n₁, n₂` with
`4 * (L + R) + 4 ≤ min (n₁ + 3) (n₂ + 3)`, the covariances at `u` differ by at most `8 * C * exp(-c L)`. -/
lemma cov_cross_torus_close (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1)
    (R L n₁ n₂ : ℕ) (hn₁ : 4 * (L + R) + 4 ≤ n₁ + 3) (hn₂ : 4 * (L + R) + 4 ≤ n₂ + 3)
    (u : Fin (2 * R + 1) × Fin (2 * R + 1)) :
    let z₁ : Site n₁ := (0, 0)
    let z₂ : Site n₂ := (0, 0)
    |torusExp n₁ (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))) -
     torusExp n₂ (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u)))| ≤
    8 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
  intro z₁ z₂
  -- Compare both `clockExp n₁ p K` and `clockExp n₂ p K` to the SAME local-box expectation
  -- on `Box (2*(L+R) + 1)`!
  let BoxLR := Fin (2 * (L + R) + 1) × Fin (2 * (L + R) + 1)
  let c0 (w : Fin (2 * L + 1) × Fin (2 * L + 1)) : BoxLR :=
    (⟨R + w.1.val, by omega⟩, ⟨R + w.2.val, by omega⟩)
  let cu (w : Fin (2 * L + 1) × Fin (2 * L + 1)) : BoxLR :=
    (⟨u.1.val + w.1.val, by omega⟩, ⟨u.2.val + w.2.val, by omega⟩)
  let localPair (K : ℕ) (sB : BoxLR → Bool) (ωB : Fin K → BoxLR → Bool) : ℝ :=
    Y (sB (c0 (boxCenter L)))
      (execFin (boxGraph (2 * L + 1)) false (fun w => sB (c0 w)) (fun t w => ωB t (c0 w)) (boxCenter L)) *
    Y (sB (cu (boxCenter L)))
      (execFin (boxGraph (2 * L + 1)) false (fun w => sB (cu w)) (fun t w => ωB t (cu w)) (boxCenter L))
  have hlocal_eq : ∀ (n : ℕ) (hn : 4 * (L + R) + 4 ≤ n + 3) (K : ℕ) (s : State n)
      (ω : Fin K → Site n → Bool),
      let z : Site n := (0, 0)
      Y (s z) (localFinal n L K z s ω) *
        Y (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω) =
      localPair K (fun x => s (embedBox n (L + R) z x)) (fun t x => ω t (embedBox n (L + R) z x)) := by
    intro n hn K s ω z
    have hc0 : ∀ w, embedBox n L z w = embedBox n (L + R) z (c0 w) := fun w => by
      have h := embedBox_nest n L R (by omega) z (boxCenter R) w
      rw [embedBox_center] at h
      exact h
    have hcu : ∀ w, embedBox n L (embedBox n R z u) w = embedBox n (L + R) z (cu w) := fun w =>
      embedBox_nest n L R (by omega) z u w
    have hz0 : embedBox n (L + R) z (c0 (boxCenter L)) = z := by
      rw [← hc0 (boxCenter L), embedBox_center]
    have hzu : embedBox n (L + R) z (cu (boxCenter L)) = embedBox n R z u := by
      rw [← hcu (boxCenter L), embedBox_center]
    dsimp only [localPair, localFinal]
    simp_rw [hz0, hzu, ← hc0, ← hcu]
  have hone_side : ∀ (n : ℕ) (hn : 4 * (L + R) + 4 ≤ n + 3) {p : ℝ}
      (hp0 : 0 < p) (hp : p ≤ hloc.p₀) {K : ℕ} (hKT : hloc.T₀ ≤ (K : ℝ) * p),
      let z : Site n := (0, 0)
      |clockExp n p K (fun s t => Y (s z) (t z) * Y (s (embedBox n R z u)) (t (embedBox n R z u))) -
       (Fintype.card (BoxLR → Bool) : ℝ)⁻¹ *
         ∑ sB : BoxLR → Bool, ∑ ωB : Fin K → BoxLR → Bool, clockWeight p K ωB * localPair K sB ωB| ≤
      4 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
    intro n hn p hp0 hp K hKT z
    have hp1 : p ≤ 1 := hp.trans hloc.hp₀_le
    have hbox_eq := torusWeight_restrict_inj n p K (embedBox n (L + R) z)
      (embedBox_injective n (L + R) (by omega) z) (localPair K)
    have hbox_eq2 :
        (Fintype.card (BoxLR → Bool) : ℝ)⁻¹ *
          ∑ sB : BoxLR → Bool, ∑ ωB : Fin K → BoxLR → Bool, clockWeight p K ωB * localPair K sB ωB =
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω *
          (Y (s z) (localFinal n L K z s ω) *
           Y (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω)) := by
      rw [← hbox_eq]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro ω _
      rw [hlocal_eq n hn K s ω]
    have hce : clockExp n p K (fun s t => Y (s z) (t z) * Y (s (embedBox n R z u)) (t (embedBox n R z u))) =
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω *
          (Y (s z) (execFin (torusGraph n) false s ω z) *
           Y (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u))) := by
      unfold clockExp torusWeight; simp_rw [Finset.mul_sum, mul_assoc]
    rw [hce, hbox_eq2, ← Finset.sum_sub_distrib]
    calc
      |∑ s : State n, (∑ ω, torusWeight n p K s ω * _ - ∑ ω, torusWeight n p K s ω * _)|
          ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω *
              (2 * (if execFin (torusGraph n) false s ω z ≠ localFinal n L K z s ω then 1 else 0) +
               2 * (if execFin (torusGraph n) false s ω (embedBox n R z u) ≠
                       localFinal n L K (embedBox n R z u) s ω then 1 else 0)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
            rw [← mul_sub, abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
            apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
            have hdecomp : ∀ a₁ a₂ b₁ b₂ : ℝ, a₁ * a₂ - b₁ * b₂ = (a₁ - b₁) * a₂ + b₁ * (a₂ - b₂) :=
              fun _ _ _ _ => by ring
            rw [hdecomp]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              by_cases heq : execFin (torusGraph n) false s ω z = localFinal n L K z s ω
              · simp [heq]
              · rw [if_pos heq, mul_one]
                have h1 : |Y (s z) (execFin (torusGraph n) false s ω z) - Y (s z) (localFinal n L K z s ω)| ≤ 2 := by
                  have := abs_sub (Y (s z) (execFin (torusGraph n) false s ω z)) (Y (s z) (localFinal n L K z s ω))
                  have := hbd (s z) (execFin (torusGraph n) false s ω z)
                  have := hbd (s z) (localFinal n L K z s ω); linarith
                have h2 := hbd (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u))
                nlinarith [abs_nonneg (Y (s z) (execFin (torusGraph n) false s ω z) - Y (s z) (localFinal n L K z s ω)),
                  abs_nonneg (Y (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u)))]
            · rw [abs_mul]
              by_cases heq : execFin (torusGraph n) false s ω (embedBox n R z u) =
                  localFinal n L K (embedBox n R z u) s ω
              · simp [heq]
              · rw [if_pos heq, mul_one]
                have h1 : |Y (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u)) -
                           Y (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω)| ≤ 2 := by
                  have := abs_sub (Y (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u)))
                    (Y (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω))
                  have := hbd (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u))
                  have := hbd (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω); linarith
                have h2 := hbd (s z) (localFinal n L K z s ω)
                nlinarith [abs_nonneg (Y (s (embedBox n R z u)) (execFin (torusGraph n) false s ω (embedBox n R z u)) -
                    Y (s (embedBox n R z u)) (localFinal n L K (embedBox n R z u) s ω)),
                  abs_nonneg (Y (s z) (localFinal n L K z s ω))]
      _ = 2 * (∑ s, ∑ ω, torusWeight n p K s ω *
            (if execFin (torusGraph n) false s ω z ≠ localFinal n L K z s ω then 1 else 0)) +
          2 * (∑ s, ∑ ω, torusWeight n p K s ω *
            (if execFin (torusGraph n) false s ω (embedBox n R z u) ≠
                localFinal n L K (embedBox n R z u) s ω then 1 else 0)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> (apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro ω _; ring)
      _ ≤ 2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) +
          2 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_left (hloc.approx n L (by omega) z hp0 hp K hKT) (by norm_num))
              (mul_le_mul_of_nonneg_left (hloc.approx n L (by omega) (embedBox n R z u) hp0 hp K hKT) (by norm_num))
      _ = 4 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by ring
  -- Now choose common `(p, L_blk, K)` working for BOTH `n₁` and `n₂` via `exists_bridge_params (max n₁ n₂)`!
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p, L_blk, K, hp0, hp, hp1, hKT, hK, htv, _⟩ :=
    exists_bridge_params (max n₁ n₂) hloc.hp₀ hloc.hT₀ (by positivity : 0 < ε / 2)
  have hK1 : (n₁ + 3) ^ 2 * L_blk ≤ K := le_trans (Nat.mul_le_mul_right L_blk
    (Nat.pow_le_pow_left (by omega) 2)) hK
  have hK2 : (n₂ + 3) ^ 2 * L_blk ≤ K := le_trans (Nat.mul_le_mul_right L_blk
    (Nat.pow_le_pow_left (by omega) 2)) hK
  have htv1 : 2 * (K : ℝ) * (((n₁ + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
      2 * (((n₁ + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ ε / 2 := by
    refine le_trans ?_ htv
    have hle : (((n₁ + 3) ^ 2 : ℕ) : ℝ) ≤ (((max n₁ n₂ + 3) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left (by omega) 2
    have h1p : 0 ≤ (1 - p) ^ L_blk := pow_nonneg (by linarith) _
    gcongr
  have htv2 : 2 * (K : ℝ) * (((n₂ + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
      2 * (((n₂ + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ ε / 2 := by
    refine le_trans ?_ htv
    have hle : (((n₂ + 3) ^ 2 : ℕ) : ℝ) ≤ (((max n₁ n₂ + 3) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left (by omega) 2
    have h1p : 0 ≤ (1 - p) ^ L_blk := pow_nonneg (by linarith) _
    gcongr
  have hbd_prod : ∀ {n : ℕ} (v : Site n) (s t : State n), |Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)| ≤ 1 := by
    intro n v s t; rw [abs_mul]
    exact (mul_le_mul (hbd _ _) (hbd _ _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hb1 : |clockExp n₁ p K (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))) -
      torusExp n₁ (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u)))| ≤ ε / 2 :=
    (abs_clockExp_sub_torusExp_le n₁ hp0.le hp1 L_blk K hK1 _ zero_le_one (hbd_prod _)).trans (by simpa using htv1)
  have hb2 : |clockExp n₂ p K (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u))) -
      torusExp n₂ (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u)))| ≤ ε / 2 :=
    (abs_clockExp_sub_torusExp_le n₂ hp0.le hp1 L_blk K hK2 _ zero_le_one (hbd_prod _)).trans (by simpa using htv2)
  have hs1 := hone_side n₁ hn₁ hp0 hp hKT
  have hs2 := hone_side n₂ hn₂ hp0 hp hKT
  have htri1 := abs_sub_le (torusExp n₁ (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))))
    (clockExp n₁ p K (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))))
    (torusExp n₂ (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u))))
  have htri2 := abs_sub_le (clockExp n₁ p K (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))))
    (clockExp n₂ p K (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u))))
    (torusExp n₂ (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u))))
  have htri3 := abs_sub_le (clockExp n₁ p K (fun s t => Y (s z₁) (t z₁) * Y (s (embedBox n₁ R z₁ u)) (t (embedBox n₁ R z₁ u))))
    ((Fintype.card (BoxLR → Bool) : ℝ)⁻¹ * ∑ sB : BoxLR → Bool, ∑ ωB : Fin K → BoxLR → Bool,
      clockWeight p K ωB * localPair K sB ωB)
    (clockExp n₂ p K (fun s t => Y (s z₂) (t z₂) * Y (s (embedBox n₂ R z₂ u)) (t (embedBox n₂ R z₂ u))))
  dsimp only [z₁, z₂] at hb1 hb2 hs1 hs2 htri1 htri2 htri3 ⊢
  rw [abs_sub_comm] at hb1 hs2
  linarith

/-- **CAUCHY CONVERGENCE OF NORMALIZED VARIANCE `Var(S_n) / (n + 3)^2 → τ^2 > 0`**! -/
theorem var_limit_exists (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1) (hanti : ∀ a b, Y (!a) (!b) = -Y a b)
    {c_lb : ℝ} (hc_lb : 0 < c_lb)
    (hlb : ∀ n : ℕ, 3 ≤ n →
      c_lb * ((n + 3 : ℝ) ^ 2) ≤ torusExp n (fun s t => (∑ v : Site n, Y (s v) (t v)) ^ 2)) :
    ∃ τ : ℝ, 0 < τ ∧
      Tendsto (fun n => torusExp n (fun s t => (∑ v : Site n, Y (s v) (t v)) ^ 2) / ((n + 3 : ℝ) ^ 2))
        atTop (𝓝 (τ ^ 2)) := by
  let a : ℕ → ℝ := fun n =>
    torusExp n (fun s t => (∑ v : Site n, Y (s v) (t v)) ^ 2) / ((n + 3 : ℝ) ^ 2)
  -- First rewrite `a n = ∑ v : Site n, torusExp n (Y_0 * Y_v)` by translation invariance!
  have ha_eq : ∀ n : ℕ, a n =
      ∑ v : Site n, torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)) := by
    intro n
    have hsq : torusExp n (fun s t => (∑ v : Site n, Y (s v) (t v)) ^ 2) =
        ∑ u : Site n, ∑ v : Site n, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v)) := by
      unfold torusExp
      have h1 : ∀ s t : State n,
          (run ((n + 3) ^ 2) s t).toReal * (∑ v : Site n, Y (s v) (t v)) ^ 2 =
          ∑ u : Site n, ∑ v : Site n, (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) := by
        intro s t
        rw [pow_two (∑ v : Site n, Y (s v) (t v)), Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
      simp_rw [h1]
      have h2 : ∀ s : State n,
          ∑ t : State n, ∑ u : Site n, ∑ v : Site n,
            (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) =
          ∑ u : Site n, ∑ v : Site n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal * (Y (s u) (t u) * Y (s v) (t v)) := by
        intro s
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_comm]
      simp_rw [h2]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; arg 2; ext u; rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]
    have hrow : ∀ u : Site n,
        ∑ v : Site n, torusExp n (fun s t => Y (s u) (t u) * Y (s v) (t v)) =
        ∑ v : Site n, torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)) := by
      intro u
      let e : Site n ≃ Site n :=
        { toFun := fun v => (v.1 + u.1, v.2 + u.2)
          invFun := fun v => (v.1 - u.1, v.2 - u.2)
          left_inv := fun ⟨i, j⟩ => by simp
          right_inv := fun ⟨i, j⟩ => by simp }
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro v _
      have hsh := torusExp_shift n u (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v))
      simpa [e, shiftState] using hsh
    dsimp [a]
    rw [hsq]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Site n) : ℝ) = ((n + 3 : ℝ) ^ 2) := by
      simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
    rw [hcard, mul_div_cancel_left₀ _ (by positivity)]
  -- Prove `CauchySeq a`!
  obtain ⟨C₁, c₁, hC₁, hc₁, hcov⟩ := cov_exp_decay hloc Y hbd hanti
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    -- Pick `R` so tail `∑_{d ≥ R + 1} (2d+2)^2 C₁ exp(-c₁ d) < ε / 4`
    have hsumm : Summable (fun d : ℕ => ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ)))) :=
      ((summable_poly_exp hc₁).mul_left C₁).congr (fun d => by ring)
    have htail_lim : Tendsto (fun R : ℕ =>
        ∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0)
        atTop (𝓝 0) := by
      -- Express as `tsum - ∑_{d ∈ range (R+1)}`
      have hrew : ∀ R : ℕ,
          (∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) =
          (∑' d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ)))) -
          ∑ d ∈ Finset.range (R + 1), ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) := by
        intro R
        have h1 := hsumm.sum_add_tsum_nat_add (R + 1)
        have hshift :
            (∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) =
            ∑' k : ℕ, ((2 * ((k + (R + 1) : ℕ) : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * ((k + (R + 1) : ℕ) : ℝ))) := by
          have hhs : Summable (fun d : ℕ =>
              if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) :=
            Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
              (fun d => by split_ifs; exact le_rfl; positivity) hsumm
          rw [← hhs.sum_add_tsum_nat_add (R + 1)]
          have h0 : ∑ d ∈ Finset.range (R + 1),
              (if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro d hd
            have hlt : d < R + 1 := Finset.mem_range.mp hd
            rw [if_neg (by omega)]
          rw [h0, zero_add]
          apply tsum_congr; intro k; rw [if_pos (by omega)]
        rw [hshift]; linarith
      simp_rw [hrew]
      have hconv : Tendsto (fun R : ℕ =>
          ∑ d ∈ Finset.range (R + 1), ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))))
          atTop (𝓝 (∑' d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))))) :=
        (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have hsub := (tendsto_const_nhds (x := ∑' d : ℕ, ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))))).sub hconv
      rwa [sub_self] at hsub
    obtain ⟨R, hR⟩ := (htail_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
    -- Pick `L` so `(2*R+1)^2 * (8 * hloc.C * exp(-hloc.c * L)) < ε / 2`
    have hL_lim : Tendsto (fun L : ℕ =>
        ((2 * R + 1 : ℝ) ^ 2) * (8 * hloc.C * Real.exp (-hloc.c * (L : ℝ)))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun L : ℕ => Real.exp (-hloc.c * (L : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun L : ℕ => (Real.exp (-hloc.c)) ^ L) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith [hloc.hc]))
        refine h1.congr (fun L => by rw [← Real.exp_nat_mul]; congr 1; ring)
      simpa using (hexp.const_mul (8 * hloc.C)).const_mul ((2 * R + 1 : ℝ) ^ 2)
    obtain ⟨L, hL⟩ := (hL_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
    refine ⟨4 * (L + R) + 4, fun n₁ hn₁ n₂ hn₂ => ?_⟩
    rw [Real.dist_eq, ha_eq n₁, ha_eq n₂]
    -- Split both sums into `torusDist ≤ R` and `R + 1 ≤ torusDist`!
    have hsplit : ∀ n : ℕ, 4 * (L + R) + 4 ≤ n →
        ∑ v : Site n, torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)) =
        (∑ u : Fin (2 * R + 1) × Fin (2 * R + 1),
          torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) *
            Y (s (embedBox n R (0, 0) u)) (t (embedBox n R (0, 0) u)))) +
        ∑ v ∈ Finset.univ.filter (fun v : Site n => R + 1 ≤ torusDist n (0, 0) v),
          torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)) := by
      intro n hn
      have hball := image_embedBox_zero_eq_ball n R (by omega)
      have hcompl : Finset.univ.filter (fun v : Site n => R + 1 ≤ torusDist n (0, 0) v) =
          Finset.univ \ Finset.univ.image (embedBox n R (0, 0)) := by
        rw [hball]; ext v; simp
      have hsd := Finset.sum_sdiff (s₁ := Finset.univ.image (embedBox n R (0, 0))) (s₂ := (Finset.univ : Finset (Site n)))
        (f := fun v : Site n => torusExp n (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v)))
        (Finset.subset_univ _)
      refine hsd.symm.trans ?_
      rw [hcompl, add_comm]
      congr 1
      exact Finset.sum_image (fun u₁ _ u₂ _ h => embedBox_injective n R (by omega) (0, 0) h)
    rw [hsplit n₁ hn₁, hsplit n₂ hn₂]
    have hrew : ∀ x₁ y₁ x₂ y₂ : ℝ, (x₁ + y₁) - (x₂ + y₂) = (x₁ - x₂) + y₁ - y₂ := fun _ _ _ _ => by ring
    rw [hrew]
    have hcore :
        |(∑ u : Fin (2 * R + 1) × Fin (2 * R + 1),
            torusExp n₁ (fun s t => Y (s (0, 0)) (t (0, 0)) *
              Y (s (embedBox n₁ R (0, 0) u)) (t (embedBox n₁ R (0, 0) u)))) -
         (∑ u : Fin (2 * R + 1) × Fin (2 * R + 1),
            torusExp n₂ (fun s t => Y (s (0, 0)) (t (0, 0)) *
              Y (s (embedBox n₂ R (0, 0) u)) (t (embedBox n₂ R (0, 0) u))))| ≤
        ((2 * R + 1 : ℝ) ^ 2) * (8 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ u : Fin (2 * R + 1) × Fin (2 * R + 1), |_ - _|
            ≤ ∑ _u : Fin (2 * R + 1) × Fin (2 * R + 1), (8 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) := by
              apply Finset.sum_le_sum; intro u _
              exact cov_cross_torus_close hloc Y hbd R L n₁ n₂ (by omega) (by omega) u
        _ = ((2 * R + 1 : ℝ) ^ 2) * (8 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
              push_cast; ring
    have ht1 : |∑ v ∈ Finset.univ.filter (fun v : Site n₁ => R + 1 ≤ torusDist n₁ (0, 0) v),
        torusExp n₁ (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v))| ≤
        ∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun v _ => hcov n₁ (0, 0) v)).trans ?_
      exact sum_exp_torusDist_tail_le hC₁ hc₁ n₁ (0, 0) (R + 1)
    have ht2 : |∑ v ∈ Finset.univ.filter (fun v : Site n₂ => R + 1 ≤ torusDist n₂ (0, 0) v),
        torusExp n₂ (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v))| ≤
        ∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (fun v _ => hcov n₂ (0, 0) v)).trans ?_
      exact sum_exp_torusDist_tail_le hC₁ hc₁ n₂ (0, 0) (R + 1)
    set S₁ : ℝ := ∑ u : Fin (2 * R + 1) × Fin (2 * R + 1),
        torusExp n₁ (fun s t => Y (s (0, 0)) (t (0, 0)) *
          Y (s (embedBox n₁ R (0, 0) u)) (t (embedBox n₁ R (0, 0) u)))
    set S₂ : ℝ := ∑ u : Fin (2 * R + 1) × Fin (2 * R + 1),
        torusExp n₂ (fun s t => Y (s (0, 0)) (t (0, 0)) *
          Y (s (embedBox n₂ R (0, 0) u)) (t (embedBox n₂ R (0, 0) u)))
    set T₁ : ℝ := ∑ v ∈ Finset.univ.filter (fun v : Site n₁ => R + 1 ≤ torusDist n₁ (0, 0) v),
        torusExp n₁ (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v))
    set T₂ : ℝ := ∑ v ∈ Finset.univ.filter (fun v : Site n₂ => R + 1 ≤ torusDist n₂ (0, 0) v),
        torusExp n₂ (fun s t => Y (s (0, 0)) (t (0, 0)) * Y (s v) (t v))
    have htri := abs_sub (S₁ - S₂ + T₁) T₂
    have htri' := abs_add_le (S₁ - S₂) T₁
    change (∑' d : ℕ, if R + 1 ≤ d then ((2 * (d : ℝ) + 2) ^ 2) * (C₁ * Real.exp (-c₁ * (d : ℝ))) else 0) < ε / 4 at hR
    change ((2 * R + 1 : ℝ) ^ 2) * (8 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) < ε / 2 at hL
    linarith
  obtain ⟨v_lim, hv_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_ge : c_lb ≤ v_lim := by
    apply ge_of_tendsto hv_lim
    filter_upwards [eventually_ge_atTop 3] with n hn
    dsimp [a]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (n + 3 : ℝ) ^ 2)).mpr (hlb n hn)
  have hv_pos : 0 < v_lim := lt_of_lt_of_le hc_lb hv_ge
  refine ⟨Real.sqrt v_lim, Real.sqrt_pos.mpr hv_pos, ?_⟩
  rw [Real.sq_sqrt hv_pos.le]
  exact hv_lim

/-! ## 4. 4-Block Coupling and Characteristic Function Subdivision (`H1`) -/

/-- Complex characteristic function of `g s t` under `torusExp n`. -/
noncomputable def torusCharFun (n : ℕ) (g : State n → State n → ℝ) (t : ℝ) : ℂ :=
  (Fintype.card (State n) : ℂ)⁻¹ *
    ∑ s : State n, ∑ t' : State n,
      ((run ((n + 3) ^ 2) s t').toReal : ℂ) * Complex.exp (((t * g s t' : ℝ) : ℂ) * Complex.I)

/-- Complex characteristic function under `clockWeight p K`. -/
noncomputable def clockCharFun (n : ℕ) (p : ℝ) (K : ℕ) (g : State n → State n → ℝ) (t : ℝ) : ℂ :=
  ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
    (torusWeight n p K s ω : ℂ) *
      Complex.exp (((t * g s (execFin (torusGraph n) false s ω) : ℝ) : ℂ) * Complex.I)

lemma norm_exp_I_sub_exp_I_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have h1 : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set u := x - y
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 ≤ u ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    have htrig : (Real.cos u - 1) * (Real.cos u - 1) + Real.sin u * Real.sin u =
        4 * (Real.sin (u / 2)) ^ 2 := by
      have hc : Real.cos u = 1 - 2 * (Real.sin (u / 2)) ^ 2 := by
        have h := Real.cos_two_mul (u / 2)
        have h2 : 2 * (u / 2) = u := by ring
        rw [h2] at h
        nlinarith [Real.sin_sq_add_cos_sq (u / 2)]
      have hsc := Real.sin_sq_add_cos_sq u
      nlinarith
    have hsin : (Real.sin (u / 2)) ^ 2 ≤ (u / 2) ^ 2 := by
      have hs := Real.abs_sin_le_abs (x := u / 2)
      have := sq_le_sq.mpr (by simpa [abs_abs] using hs)
      nlinarith [sq_abs (Real.sin (u / 2)), sq_abs (u / 2)]
    linarith
  have hnn : 0 ≤ ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

lemma norm_clockCharFun_sub_torusCharFun_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (L_blk K : ℕ) (hK : (n + 3) ^ 2 * L_blk ≤ K) (g : State n → State n → ℝ) (t : ℝ) :
    ‖clockCharFun n p K g t - torusCharFun n g t‖ ≤
      2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
      2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk := by
  have hclk_eq : clockCharFun n p K g t =
      (Fintype.card (State n) : ℂ)⁻¹ *
        ∑ s : State n, ∑ t' : State n,
          (execProb n p K s t' : ℂ) * Complex.exp (((t * g s t' : ℝ) : ℂ) * Complex.I) := by
    unfold clockCharFun torusWeight execProb
    simp_rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_assoc, ← Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro s _
    simp_rw [Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro ω _
    rw [Finset.sum_eq_single (execFin (torusGraph n) false s ω)]
    · simp
    · intro t' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hclk_eq, torusCharFun, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast,
      ← Finset.sum_sub_distrib]
  have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := State n)
  calc
    (Fintype.card (State n) : ℝ)⁻¹ * ‖∑ s : State n, _‖
        ≤ (Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n,
            tvDist n (execProb n p K s) (fun t' => (run ((n + 3) ^ 2) s t').toReal) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun t' _ => ?_))
          rw [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (Fintype.card (State n) : ℝ)⁻¹ * ∑ _s : State n,
          (2 * (K : ℝ) * (((n + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
           2 * (((n + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
          apply Finset.sum_le_sum; intro s _
          exact bridge_tv n hp0 hp1 L_blk ((n + 3) ^ 2) s (totalEnergy_torus_le n false s) K hK
    _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

lemma norm_torusCharFun_le_one (n : ℕ) (g : State n → State n → ℝ) (t : ℝ) :
    ‖torusCharFun n g t‖ ≤ 1 := by
  unfold torusCharFun
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := State n)
  have hrun_sum : ∀ s : State n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal = 1 := by
    intro s
    have hts := (run ((n + 3) ^ 2) s).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun r _ => PMF.apply_ne_top _ r), hts, ENNReal.toReal_one]
  calc
    (Fintype.card (State n) : ℝ)⁻¹ *
        ‖∑ s : State n, ∑ r : State n, ((run ((n + 3) ^ 2) s r).toReal : ℂ) *
          Complex.exp (((t * g s r : ℝ) : ℂ) * Complex.I)‖
        ≤ (Fintype.card (State n) : ℝ)⁻¹ *
            ∑ s : State n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := by
          simp_rw [hrun_sum]
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos.ne']

lemma norm_clockCharFun_le_one (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ)
    (g : State n → State n → ℝ) (t : ℝ) :
    ‖clockCharFun n p K g t‖ ≤ 1 := by
  unfold clockCharFun
  calc
    ‖∑ s : State n, ∑ ω : Fin K → Site n → Bool, (torusWeight n p K s ω : ℂ) *
        Complex.exp (((t * g s (execFin (torusGraph n) false s ω) : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ω _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (torusWeight_nonneg n hp0 hp1 K s ω),
              Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := sum_torusWeight_eq_one n p K

lemma fourth_lipschitz_C (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a ^ 4 - b ^ 4‖ ≤ 4 * ‖a - b‖ := by
  have hab : ‖a + b‖ ≤ 2 := (norm_add_le a b).trans (by linarith)
  have hsq : ‖a ^ 2 + b ^ 2‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_pow]
    nlinarith [norm_nonneg a, norm_nonneg b]
  rw [show a ^ 4 - b ^ 4 = (a ^ 2 + b ^ 2) * (a + b) * (a - b) by ring, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hsq hab (norm_nonneg _) (by norm_num)).trans (by norm_num)) (norm_nonneg _)

lemma norm_torusCharFun_sub_le_L2 (n : ℕ) (g₁ g₂ : State n → State n → ℝ) (t : ℝ) :
    ‖torusCharFun n g₁ t - torusCharFun n g₂ t‖ ≤
      |t| * Real.sqrt (torusExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) := by
  let w (p : State n × State n) : ℝ :=
    (Fintype.card (State n) : ℝ)⁻¹ * (run ((n + 3) ^ 2) p.1 p.2).toReal
  have hw_nn : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
  have hsum_w : ∑ p : State n × State n, w p = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ s : State n, ∑ r : State n, w (s, r) = torusExp n (fun _ _ => 1) := by
      unfold torusExp w; simp_rw [← Finset.mul_sum, mul_one]
    rw [h1, torusExp_const]
  have hcs : (∑ p : State n × State n, w p * |g₁ p.1 p.2 - g₂ p.1 p.2|) ^ 2 ≤
      ∑ p : State n × State n, w p * (g₁ p.1 p.2 - g₂ p.1 p.2) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (State n × State n))
      (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * |g₁ p.1 p.2 - g₂ p.1 p.2|)
    have hL : ∀ p, Real.sqrt (w p) * (Real.sqrt (w p) * |g₁ p.1 p.2 - g₂ p.1 p.2|) =
        w p * |g₁ p.1 p.2 - g₂ p.1 p.2| := fun p => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn p)]
    have hR1 : ∀ p, (Real.sqrt (w p)) ^ 2 = w p := fun p => Real.sq_sqrt (hw_nn p)
    have hR2 : ∀ p, (Real.sqrt (w p) * |g₁ p.1 p.2 - g₂ p.1 p.2|) ^ 2 =
        w p * (g₁ p.1 p.2 - g₂ p.1 p.2) ^ 2 := fun p => by
      rw [mul_pow, Real.sq_sqrt (hw_nn p), sq_abs]
    simp_rw [hL, hR1, hR2] at h
    rw [hsum_w, one_mul] at h
    exact h
  have hL1 : ∑ p : State n × State n, w p * |g₁ p.1 p.2 - g₂ p.1 p.2| ≤
      Real.sqrt (torusExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) := by
    have h2 : ∑ p : State n × State n, w p * (g₁ p.1 p.2 - g₂ p.1 p.2) ^ 2 =
        torusExp n (fun s r => (g₁ s r - g₂ s r) ^ 2) := by
      rw [Fintype.sum_prod_type]; unfold torusExp w; simp_rw [Finset.mul_sum, mul_assoc]
    rw [← h2]
    exact Real.le_sqrt_of_sq_le hcs
  have hcard_pos : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := State n)
  calc
    ‖torusCharFun n g₁ t - torusCharFun n g₂ t‖
        = (Fintype.card (State n) : ℝ)⁻¹ *
            ‖∑ s : State n, ∑ r : State n, ((run ((n + 3) ^ 2) s r).toReal : ℂ) *
              (Complex.exp (((t * g₁ s r : ℝ) : ℂ) * Complex.I) -
               Complex.exp (((t * g₂ s r : ℝ) : ℂ) * Complex.I))‖ := by
          unfold torusCharFun
          rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
          congr 2
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro r _; ring
    _ ≤ (Fintype.card (State n) : ℝ)⁻¹ *
          ∑ s : State n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal *
            (|t| * |g₁ s r - g₂ s r|) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          refine (norm_exp_I_sub_exp_I_le (t * g₁ s r) (t * g₂ s r)).trans_eq ?_
          rw [← mul_sub, abs_mul]
    _ = |t| * ∑ p : State n × State n, w p * |g₁ p.1 p.2 - g₂ p.1 p.2| := by
          rw [Fintype.sum_prod_type]
          unfold w
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro r _; ring
    _ ≤ |t| * Real.sqrt (torusExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) :=
          mul_le_mul_of_nonneg_left hL1 (abs_nonneg t)

/-- Map `Fin 4 × (Fin ((n+3)/2) × Fin ((n+3)/2))` injectively into `Site n` as 4 disjoint packed squares. -/
def bigMap (n : ℕ) (j : Fin 4) (u : Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) : Site n :=
  let d := (n + 3) / 2
  match j with
  | 0 => (⟨u.1.val, by omega⟩, ⟨u.2.val, by omega⟩)
  | 1 => (⟨u.1.val + d, by omega⟩, ⟨u.2.val, by omega⟩)
  | 2 => (⟨u.1.val, by omega⟩, ⟨u.2.val + d, by omega⟩)
  | 3 => (⟨u.1.val + d, by omega⟩, ⟨u.2.val + d, by omega⟩)

/-- Map `Fin ((n+3)/2) × Fin ((n+3)/2)` injectively into `Site (n / 2)`. -/
def smallMap (n : ℕ) (u : Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) : Site (n / 2) :=
  (⟨u.1.val, by omega⟩, ⟨u.2.val, by omega⟩)

lemma bigMap_injective (n : ℕ) :
    Function.Injective (fun p : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) =>
      bigMap n p.1 p.2) := by
  rintro ⟨j₁, ⟨x₁, y₁⟩⟩ ⟨j₂, ⟨x₂, y₂⟩⟩ h
  dsimp only at h
  have hx₁ := x₁.isLt; have hy₁ := y₁.isLt; have hx₂ := x₂.isLt; have hy₂ := y₂.isLt
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp only [bigMap, Prod.mk.injEq, Fin.ext_iff] at h ⊢ <;>
    first
    | (exfalso; omega)
    | exact ⟨trivial, by omega, by omega⟩

lemma smallMap_injective (n : ℕ) : Function.Injective (smallMap n) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [smallMap, Prod.mk.injEq, Fin.ext_iff] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- Interior of the `d × d` square at margin `L`. -/
def intSquare (n L : ℕ) : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) :=
  Finset.univ.filter (fun u => L ≤ u.1.val ∧ u.1.val + L < (n + 3) / 2 ∧
    L ≤ u.2.val ∧ u.2.val + L < (n + 3) / 2)

lemma card_compl_intSquare_le (n L : ℕ) :
    ((Finset.univ : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2))) \ intSquare n L).card ≤
      4 * ((n + 3) / 2) * L := by
  let d := (n + 3) / 2
  let S1 := Finset.univ.filter (fun u : Fin d × Fin d => u.1.val < L)
  let S2 := Finset.univ.filter (fun u : Fin d × Fin d => d ≤ u.1.val + L)
  let S3 := Finset.univ.filter (fun u : Fin d × Fin d => u.2.val < L)
  let S4 := Finset.univ.filter (fun u : Fin d × Fin d => d ≤ u.2.val + L)
  have hsub : Finset.univ \ intSquare n L ⊆ (S1 ∪ S2) ∪ (S3 ∪ S4) := by
    intro u hu
    simp only [intSquare, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
      not_and_or, not_le, not_lt] at hu
    simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h1 : S1.card ≤ d * L := by
    have hs : S1 ⊆ (Finset.univ.filter (fun x : Fin d => x.val < L)) ×ˢ (Finset.univ : Finset (Fin d)) := by
      intro ⟨x, y⟩ h; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h ⊢; exact ⟨h, trivial⟩
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hflt : (Finset.univ.filter (fun x : Fin d => x.val < L)).card ≤ L := by
      have hi : (Finset.univ.filter (fun x : Fin d => x.val < L)).image Fin.val ⊆ Finset.range L := by
        intro k hk; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card hi).trans (by simp)
    nlinarith
  have h2 : S2.card ≤ d * L := by
    have hs : S2 ⊆ (Finset.univ.filter (fun x : Fin d => d ≤ x.val + L)) ×ˢ (Finset.univ : Finset (Fin d)) := by
      intro ⟨x, y⟩ h; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h ⊢; exact ⟨h, trivial⟩
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hflt : (Finset.univ.filter (fun x : Fin d => d ≤ x.val + L)).card ≤ L := by
      have hi : (Finset.univ.filter (fun x : Fin d => d ≤ x.val + L)).image (fun x : Fin d => d - 1 - x.val) ⊆
          Finset.range L := by
        intro k hk; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        have hx1 := (Finset.mem_filter.mp hx).2; have hx2 := x.isLt
        exact Finset.mem_range.mpr (by omega)
      have hinj : Function.Injective (fun x : Fin d => d - 1 - x.val) := by
        intro x y h; dsimp only at h; ext; have := x.isLt; have := y.isLt; omega
      rw [← Finset.card_image_of_injective _ hinj]
      exact (Finset.card_le_card hi).trans (by simp)
    nlinarith
  have h3 : S3.card ≤ d * L := by
    have hs : S3 ⊆ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ.filter (fun y : Fin d => y.val < L)) := by
      intro ⟨x, y⟩ h; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h ⊢; exact h
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hflt : (Finset.univ.filter (fun y : Fin d => y.val < L)).card ≤ L := by
      have hi : (Finset.univ.filter (fun y : Fin d => y.val < L)).image Fin.val ⊆ Finset.range L := by
        intro k hk; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      exact (Finset.card_le_card hi).trans (by simp)
    nlinarith
  have h4 : S4.card ≤ d * L := by
    have hs : S4 ⊆ (Finset.univ : Finset (Fin d)) ×ˢ (Finset.univ.filter (fun y : Fin d => d ≤ y.val + L)) := by
      intro ⟨x, y⟩ h; simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h ⊢; exact h
    refine (Finset.card_le_card hs).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hflt : (Finset.univ.filter (fun y : Fin d => d ≤ y.val + L)).card ≤ L := by
      have hi : (Finset.univ.filter (fun y : Fin d => d ≤ y.val + L)).image (fun y : Fin d => d - 1 - y.val) ⊆
          Finset.range L := by
        intro k hk; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
        have hy1 := (Finset.mem_filter.mp hy).2; have hy2 := y.isLt
        exact Finset.mem_range.mpr (by omega)
      have hinj : Function.Injective (fun y : Fin d => d - 1 - y.val) := by
        intro x y h; dsimp only at h; ext; have := x.isLt; have := y.isLt; omega
      rw [← Finset.card_image_of_injective _ hinj]
      exact (Finset.card_le_card hi).trans (by simp)
    nlinarith
  have hu1 := Finset.card_union_le (S1 ∪ S2) (S3 ∪ S4)
  have hu2 := Finset.card_union_le S1 S2
  have hu3 := Finset.card_union_le S3 S4
  have hc := Finset.card_le_card hsub
  dsimp only [d] at h1 h2 h3 h4
  nlinarith

/-- On an interior coordinate `u ∈ intSquare n L`, `embedBox` around `bigMap n j u` and around
`smallMap n u` land at matching coordinates inside the `d × d` square (no wraparound!). -/
lemma embedBox_bigMap_int (n L : ℕ) (hL : 2 * L + 1 ≤ (n + 3) / 2)
    (j : Fin 4) (u : Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) (hu : u ∈ intSquare n L)
    (w : Fin (2 * L + 1) × Fin (2 * L + 1)) :
    embedBox n L (bigMap n j u) w =
      bigMap n j (⟨u.1.val + w.1.val - L, by
        simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩,
        ⟨u.2.val + w.2.val - L, by
        simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩) := by
  simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hLm : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
  fin_cases j <;>
    (unfold embedBox bigMap; ext <;> dsimp only <;> rw [hLm] <;>
     · have hw1 := w.1.isLt; have hw2 := w.2.isLt
       have hrew : ∀ A B : ℕ, L ≤ A → A + B - L < n + 3 →
           (A + B + (n + 3) - L) % (n + 3) = A + B - L := fun A B h1 h2 => by
         have : A + B + (n + 3) - L = (A + B - L) + (n + 3) := by omega
         rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
       first
       | (have := hrew u.1.val w.1.val (by omega) (by omega); omega)
       | (have := hrew (u.1.val + (n + 3) / 2) w.1.val (by omega) (by omega); omega)
       | (have := hrew u.2.val w.2.val (by omega) (by omega); omega)
       | (have := hrew (u.2.val + (n + 3) / 2) w.2.val (by omega) (by omega); omega))

lemma embedBox_smallMap_int (n L : ℕ) (hL : 2 * L + 1 ≤ (n + 3) / 2)
    (u : Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) (hu : u ∈ intSquare n L)
    (w : Fin (2 * L + 1) × Fin (2 * L + 1)) :
    embedBox (n / 2) L (smallMap n u) w =
      smallMap n (⟨u.1.val + w.1.val - L, by
        simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩,
        ⟨u.2.val + w.2.val - L, by
        simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu; omega⟩) := by
  simp only [intSquare, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hLm : L % (n / 2 + 3) = L := Nat.mod_eq_of_lt (by omega)
  unfold embedBox smallMap
  ext <;> dsimp only <;> rw [hLm]
  · have hw1 := w.1.isLt
    have : u.1.val + w.1.val + (n / 2 + 3) - L = (u.1.val + w.1.val - L) + (n / 2 + 3) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hw2 := w.2.isLt
    have : u.2.val + w.2.val + (n / 2 + 3) - L = (u.2.val + w.2.val - L) + (n / 2 + 3) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma four_block_marginal (n : ℕ) (p : ℝ) (K : ℕ)
    (F : State n → (Fin K → Site n → Bool) → ℝ) :
    let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
    let Big := State n × (Fin K → Site n → Bool)
    let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
    let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
    let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ j : Fin 4, wS (xy.1 j)) * wB xy.2
    let sBig (xy : (Fin 4 → Small) × Big) : State n := fun v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).1 (smallMap n q.2)
      else xy.2.1 v
    let ωBig (xy : (Fin 4 → Small) × Big) : Fin K → Site n → Bool := fun k v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).2 k (smallMap n q.2)
      else xy.2.2 k v
    ∑ xy : (Fin 4 → Small) × Big, W xy * F (sBig xy) (ωBig xy) =
    ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * F s ω := by
  intro Small Big wS wB W sBig ωBig
  let d := (n + 3) / 2
  let BigSet : Finset (Site n) :=
    Finset.univ.image (fun p : Fin 4 × (Fin d × Fin d) => bigMap n p.1 p.2)
  have hsBig_in : ∀ xy j u, sBig xy (bigMap n j u) = (xy.1 j).1 (smallMap n u) := by
    intro xy j u
    dsimp [sBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  have hωBig_in : ∀ xy k j u, ωBig xy k (bigMap n j u) = (xy.1 j).2 k (smallMap n u) := by
    intro xy k j u
    dsimp [ωBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  let eS : State n ≃ ({v // v ∈ BigSet} → Bool) × ({v // v ∉ BigSet} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => v ∈ BigSet) (fun _ => Bool)
  let eW := clockSplitEquiv (V := Site n) K BigSet
  let eQ : (Fin 4 × (Fin d × Fin d)) ≃ {v // v ∈ BigSet} :=
    Equiv.ofBijective (fun q => ⟨bigMap n q.1 q.2, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩)
      ⟨fun q₁ q₂ h => bigMap_injective n (congrArg Subtype.val h),
       fun ⟨v, hv⟩ => by obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hv; exact ⟨q, rfl⟩⟩
  let mkS (sIn : Fin 4 → (Fin d × Fin d → Bool)) (sOut : {v // v ∉ BigSet} → Bool) : State n :=
    eS.symm (fun v => sIn (eQ.symm v).1 (eQ.symm v).2, sOut)
  let mkW (ωIn : Fin 4 → (Fin K → Fin d × Fin d → Bool))
      (ωOut : Fin K → {v // v ∉ BigSet} → Bool) : Fin K → Site n → Bool :=
    eW.symm (fun k v => ωIn (eQ.symm v).1 k (eQ.symm v).2, ωOut)
  have hmk_eq : ∀ xy : (Fin 4 → Small) × Big,
      sBig xy = mkS (fun j u => (xy.1 j).1 (smallMap n u)) (eS xy.2.1).2 ∧
      ωBig xy = mkW (fun j k u => (xy.1 j).2 k (smallMap n u)) (eW xy.2.2).2 := by
    intro xy
    constructor
    · ext v
      by_cases hv : v ∈ BigSet
      · obtain ⟨⟨j, u⟩, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hsBig_in xy j u]
        have h1 : eQ.symm ⟨bigMap n j u, hv⟩ = (j, u) := by
          apply eQ.injective; rw [Equiv.apply_symm_apply]; rfl
        simp [mkS, eS, hv, h1]
      · have hnot : ¬ ∃ q : Fin 4 × (Fin d × Fin d), bigMap n q.1 q.2 = v := by
          rintro ⟨q, rfl⟩; exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        dsimp [sBig, mkS, eS]
        rw [dif_neg hnot]
        simp [hv]
    · ext k v
      by_cases hv : v ∈ BigSet
      · obtain ⟨⟨j, u⟩, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hωBig_in xy k j u]
        have h1 : eQ.symm ⟨bigMap n j u, hv⟩ = (j, u) := by
          apply eQ.injective; rw [Equiv.apply_symm_apply]; rfl
        simp [mkW, eW, clockSplitEquiv, hv, h1]
      · have hnot : ¬ ∃ q : Fin 4 × (Fin d × Fin d), bigMap n q.1 q.2 = v := by
          rintro ⟨q, rfl⟩; exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        dsimp [ωBig, mkW, eW, clockSplitEquiv]
        rw [dif_neg hnot]
        simp [hv]
  have hcard_d : (Fintype.card (Fin d × Fin d → Bool) : ℝ) ^ 4 =
      (Fintype.card ({v // v ∈ BigSet} → Bool) : ℝ) := by
    have h1 : Fintype.card ({v // v ∈ BigSet} → Bool) =
        Fintype.card (Fin 4 → (Fin d × Fin d → Bool)) := by
      have hcur : (Fin 4 × (Fin d × Fin d) → Bool) ≃ (Fin 4 → (Fin d × Fin d → Bool)) :=
        Equiv.curry _ _ _
      exact Fintype.card_congr ((Equiv.arrowCongr eQ.symm (Equiv.refl Bool)).trans hcur)
    rw [h1]
    conv_rhs => rw [Fintype.card_fun, Fintype.card_fin]
    norm_cast
  have hLHS : ∑ xy : (Fin 4 → Small) × Big, W xy * F (sBig xy) (ωBig xy) =
      ∑ sIn : Fin 4 → (Fin d × Fin d → Bool),
      ∑ ωIn : Fin 4 → (Fin K → Fin d × Fin d → Bool),
      ∑ sOut : {v // v ∉ BigSet} → Bool,
      ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
        ((Fintype.card ({v // v ∈ BigSet} → Bool) : ℝ)⁻¹ * (∏ j : Fin 4, clockWeight p K (ωIn j))) *
        ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
        F (mkS sIn sOut) (mkW ωIn ωOut) := by
    rw [Fintype.sum_prod_type]
    have hy_step : ∀ xs : Fin 4 → Small,
        ∑ y : Big, W (xs, y) * F (sBig (xs, y)) (ωBig (xs, y)) =
        (∏ j : Fin 4, wS (xs j)) *
          ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ *
            ∑ sOut : {v // v ∉ BigSet} → Bool, ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
              clockWeight p K ωOut *
                F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
                  (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut)) := by
      intro xs
      have hcongr : ∀ y : Big, W (xs, y) * F (sBig (xs, y)) (ωBig (xs, y)) =
          (∏ j : Fin 4, wS (xs j)) * (wB y *
            F (mkS (fun j u => (xs j).1 (smallMap n u)) (fun v => y.1 v.1))
              (mkW (fun j k u => (xs j).2 k (smallMap n u)) (fun k v => y.2 k v.1))) := by
        intro y
        have hm := hmk_eq (xs, y)
        rw [hm.1, hm.2]
        have hs2 : (eS y.1).2 = fun v => y.1 v.1 := by ext v; simp [eS]
        have hω2 : (eW y.2).2 = fun k v => y.2 k v.1 := rfl
        rw [hs2, hω2]
        dsimp [W]; ring
      simp_rw [hcongr, ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_prod_type]
      exact torusWeight_restrict_inj n p K (Subtype.val : {v // v ∉ BigSet} → Site n)
        Subtype.val_injective (fun sOut ωOut =>
          F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
            (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut))
    simp_rw [hy_step]
    have hcomm :
        ∑ xs : Fin 4 → Small,
          (∏ j : Fin 4, wS (xs j)) *
            ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ *
              ∑ sOut : {v // v ∉ BigSet} → Bool, ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
                clockWeight p K ωOut *
                  F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
                    (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut)) =
        ∑ sOut : {v // v ∉ BigSet} → Bool, ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
          ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
            ∑ xs : Fin 4 → Small, (∏ j : Fin 4, wS (xs j)) *
              F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
                (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut) := by
      have hexp : ∀ xs : Fin 4 → Small,
          (∏ j : Fin 4, wS (xs j)) *
            ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ *
              ∑ sOut : {v // v ∉ BigSet} → Bool, ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
                clockWeight p K ωOut *
                  F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
                    (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut)) =
          ∑ sOut : {v // v ∉ BigSet} → Bool, ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
            ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
              ((∏ j : Fin 4, wS (xs j)) *
                F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
                  (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut)) := by
        intro xs
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro sOut _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ωOut _; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro sOut _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ωOut _
      rw [← Finset.mul_sum]
    rw [hcomm]
    have hfour : ∀ (G : (Fin 4 → (Fin d × Fin d → Bool)) →
          (Fin 4 → (Fin K → Fin d × Fin d → Bool)) → ℝ),
        ∑ xs : Fin 4 → Small, (∏ j : Fin 4, wS (xs j)) *
          G (fun j u => (xs j).1 (smallMap n u)) (fun j k u => (xs j).2 k (smallMap n u)) =
        (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ 4 *
          ∑ sIn : Fin 4 → (Fin d × Fin d → Bool),
          ∑ ωIn : Fin 4 → (Fin K → Fin d × Fin d → Bool),
            (∏ j : Fin 4, clockWeight p K (ωIn j)) * G sIn ωIn := by
      suffices hind : ∀ (r : ℕ) (G : (Fin r → (Fin d × Fin d → Bool)) →
          (Fin r → (Fin K → Fin d × Fin d → Bool)) → ℝ),
          ∑ xs : Fin r → Small, (∏ j : Fin r, wS (xs j)) *
            G (fun j u => (xs j).1 (smallMap n u)) (fun j k u => (xs j).2 k (smallMap n u)) =
          (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
            ∑ sIn : Fin r → (Fin d × Fin d → Bool),
            ∑ ωIn : Fin r → (Fin K → Fin d × Fin d → Bool),
              (∏ j : Fin r, clockWeight p K (ωIn j)) * G sIn ωIn from hind 4
      intro r
      induction r with
      | zero =>
        intro G
        simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, Fintype.sum_unique]
        congr 1 <;> (ext j; exact j.elim0)
      | succ r ihr =>
        intro G
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Small)), Fintype.sum_prod_type]
        have hstep0 : ∀ x0 : Small,
            ∑ xs' : Fin r → Small,
              (∏ j : Fin (r + 1), wS (Fin.cons (α := fun _ => Small) x0 xs' j)) *
                G (fun j u => (Fin.cons (α := fun _ => Small) x0 xs' j).1 (smallMap n u))
                  (fun j k u => (Fin.cons (α := fun _ => Small) x0 xs' j).2 k (smallMap n u)) =
            wS x0 * ((Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
              ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
              ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                  G (Fin.cons (fun u => x0.1 (smallMap n u)) sIn')
                    (Fin.cons (fun k u => x0.2 k (smallMap n u)) ωIn')) := by
          intro x0
          have h1 : ∀ xs' : Fin r → Small,
              (∏ j : Fin (r + 1), wS (Fin.cons (α := fun _ => Small) x0 xs' j)) *
                G (fun j u => (Fin.cons (α := fun _ => Small) x0 xs' j).1 (smallMap n u))
                  (fun j k u => (Fin.cons (α := fun _ => Small) x0 xs' j).2 k (smallMap n u)) =
              wS x0 * ((∏ j : Fin r, wS (xs' j)) *
                G (Fin.cons (fun u => x0.1 (smallMap n u)) (fun j u => (xs' j).1 (smallMap n u)))
                  (Fin.cons (fun k u => x0.2 k (smallMap n u)) (fun j k u => (xs' j).2 k (smallMap n u)))) := by
            intro xs'
            rw [Fin.prod_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
            have hc1 : (fun j u => (Fin.cons (α := fun _ => Small) x0 xs' j).1 (smallMap n u)) =
                Fin.cons (fun u => x0.1 (smallMap n u)) (fun j u => (xs' j).1 (smallMap n u)) := by
              ext j u; refine Fin.cases ?_ ?_ j <;> simp
            have hc2 : (fun j k u => (Fin.cons (α := fun _ => Small) x0 xs' j).2 k (smallMap n u)) =
                Fin.cons (fun k u => x0.2 k (smallMap n u)) (fun j k u => (xs' j).2 k (smallMap n u)) := by
              ext j k u; refine Fin.cases ?_ ?_ j <;> simp
            rw [hc1, hc2]; ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          exact ihr (fun sIn' ωIn' =>
            G (Fin.cons (fun u => x0.1 (smallMap n u)) sIn')
              (Fin.cons (fun k u => x0.2 k (smallMap n u)) ωIn'))
        simp_rw [Fin.consEquiv_apply, hstep0]
        have hx0_rew :
            ∑ x0 : Small, wS x0 * ((Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
              ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
              ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                  G (Fin.cons (fun u => x0.1 (smallMap n u)) sIn')
                    (Fin.cons (fun k u => x0.2 k (smallMap n u)) ωIn')) =
            (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ *
              ∑ s0 : Fin d × Fin d → Bool, ∑ ω0 : Fin K → Fin d × Fin d → Bool,
                clockWeight p K ω0 * ((Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
                  ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
                  ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                    (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                      G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn')) := by
          rw [Fintype.sum_prod_type]
          exact torusWeight_restrict_inj (n / 2) p K (smallMap n) (smallMap_injective n)
            (fun s0 ω0 => (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
              ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
              ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                  G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn'))
        rw [hx0_rew]
        have hRHS_step :
            (∑ sIn : Fin (r + 1) → (Fin d × Fin d → Bool),
             ∑ ωIn : Fin (r + 1) → (Fin K → Fin d × Fin d → Bool),
               (∏ j : Fin (r + 1), clockWeight p K (ωIn j)) * G sIn ωIn) =
            ∑ s0 : Fin d × Fin d → Bool, ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
            ∑ ω0 : Fin K → Fin d × Fin d → Bool, ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
              (∏ j : Fin (r + 1), clockWeight p K (Fin.cons (α := fun _ => Fin K → Fin d × Fin d → Bool) ω0 ωIn' j)) *
                G (Fin.cons (α := fun _ => Fin d × Fin d → Bool) s0 sIn')
                  (Fin.cons (α := fun _ => Fin K → Fin d × Fin d → Bool) ω0 ωIn') := by
          rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Fin d × Fin d → Bool)),
              Fintype.sum_prod_type]
          simp_rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => Fin K → Fin d × Fin d → Bool)),
              Fintype.sum_prod_type]
          rfl
        rw [hRHS_step, pow_succ', mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s0 _
        rw [Finset.mul_sum]
        have hswap :
            ∑ ω0 : Fin K → Fin d × Fin d → Bool,
              (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
                (clockWeight p K ω0 *
                  ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
                  ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                    (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                      G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn')) =
            ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
              (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
                ∑ ω0 : Fin K → Fin d × Fin d → Bool,
                ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                  (∏ j : Fin (r + 1), clockWeight p K (Fin.cons (α := fun _ => Fin K → Fin d × Fin d → Bool) ω0 ωIn' j)) *
                    G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn') := by
          have h1 : ∀ ω0 : Fin K → Fin d × Fin d → Bool,
              (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
                (clockWeight p K ω0 *
                  ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
                  ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                    (∏ j : Fin r, clockWeight p K (ωIn' j)) *
                      G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn')) =
              ∑ sIn' : Fin r → (Fin d × Fin d → Bool),
                (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ r *
                  ∑ ωIn' : Fin r → (Fin K → Fin d × Fin d → Bool),
                    (∏ j : Fin (r + 1), clockWeight p K (Fin.cons (α := fun _ => Fin K → Fin d × Fin d → Bool) ω0 ωIn' j)) *
                      G (Fin.cons s0 sIn') (Fin.cons ω0 ωIn') := by
            intro ω0
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro sIn' _
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro ωIn' _
            rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro sIn' _
          rw [← Finset.mul_sum]
        rw [← hswap]
        apply Finset.sum_congr rfl; intro ω0 _; ring
    have hfour_inst : ∀ sOut ωOut,
        ∑ xs : Fin 4 → Small, (∏ j : Fin 4, wS (xs j)) *
          F (mkS (fun j u => (xs j).1 (smallMap n u)) sOut)
            (mkW (fun j k u => (xs j).2 k (smallMap n u)) ωOut) =
        (Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ 4 *
          ∑ sIn, ∑ ωIn, (∏ j : Fin 4, clockWeight p K (ωIn j)) * F (mkS sIn sOut) (mkW ωIn ωOut) :=
      fun sOut ωOut => hfour (fun sIn ωIn => F (mkS sIn sOut) (mkW ωIn ωOut))
    simp_rw [hfour_inst]
    rw [← hcard_d, ← inv_pow]
    have hpull : ∀ sOut ωOut,
        ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
          ((Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ 4 *
            ∑ sIn, ∑ ωIn, (∏ j : Fin 4, clockWeight p K (ωIn j)) * F (mkS sIn sOut) (mkW ωIn ωOut)) =
        ∑ sIn, ∑ ωIn,
          ((Fintype.card (Fin d × Fin d → Bool) : ℝ)⁻¹ ^ 4 * (∏ j : Fin 4, clockWeight p K (ωIn j))) *
          ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
          F (mkS sIn sOut) (mkW ωIn ωOut) := by
      intro sOut ωOut
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro sIn _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro ωIn _; ring
    simp_rw [hpull]
    have hswap4 : ∀ (H : ({v // v ∉ BigSet} → Bool) → (Fin K → {v // v ∉ BigSet} → Bool) →
          (Fin 4 → (Fin d × Fin d → Bool)) → (Fin 4 → (Fin K → Fin d × Fin d → Bool)) → ℝ),
        (∑ sOut, ∑ ωOut, ∑ sIn, ∑ ωIn, H sOut ωOut sIn ωIn) =
        ∑ sIn, ∑ ωIn, ∑ sOut, ∑ ωOut, H sOut ωOut sIn ωIn := by
      intro H
      calc
        ∑ sOut, ∑ ωOut, ∑ sIn, ∑ ωIn, H sOut ωOut sIn ωIn
            = ∑ sOut, ∑ sIn, ∑ ωOut, ∑ ωIn, H sOut ωOut sIn ωIn := by
              apply Finset.sum_congr rfl; intro sOut _; exact Finset.sum_comm
        _ = ∑ sIn, ∑ sOut, ∑ ωOut, ∑ ωIn, H sOut ωOut sIn ωIn := Finset.sum_comm
        _ = ∑ sIn, ∑ sOut, ∑ ωIn, ∑ ωOut, H sOut ωOut sIn ωIn := by
              apply Finset.sum_congr rfl; intro sIn _
              apply Finset.sum_congr rfl; intro sOut _; exact Finset.sum_comm
        _ = ∑ sIn, ∑ ωIn, ∑ sOut, ∑ ωOut, H sOut ωOut sIn ωIn := by
              apply Finset.sum_congr rfl; intro sIn _; exact Finset.sum_comm
    exact hswap4 _
  have hRHS : ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * F s ω =
      ∑ sIn : Fin 4 → (Fin d × Fin d → Bool),
      ∑ ωIn : Fin 4 → (Fin K → Fin d × Fin d → Bool),
      ∑ sOut : {v // v ∉ BigSet} → Bool,
      ∑ ωOut : Fin K → {v // v ∉ BigSet} → Bool,
        ((Fintype.card ({v // v ∈ BigSet} → Bool) : ℝ)⁻¹ * (∏ j : Fin 4, clockWeight p K (ωIn j))) *
        ((Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ)⁻¹ * clockWeight p K ωOut) *
        F (mkS sIn sOut) (mkW ωIn ωOut) := by
    let eSA : (Fin 4 → (Fin d × Fin d → Bool)) ≃ ({v // v ∈ BigSet} → Bool) :=
      (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr eQ (Equiv.refl Bool))
    let eWA : (Fin 4 → (Fin K → Fin d × Fin d → Bool)) ≃ (Fin K → {v // v ∈ BigSet} → Bool) :=
      { toFun := fun ωIn k v => ωIn (eQ.symm v).1 k (eQ.symm v).2
        invFun := fun ω₁ j k u => ω₁ k (eQ (j, u))
        left_inv := fun ωIn => by ext j k u; simp
        right_inv := fun ω₁ => by ext k v; simp }
    have hcardS : (Fintype.card (State n) : ℝ) =
        (Fintype.card ({v // v ∈ BigSet} → Bool) : ℝ) * (Fintype.card ({v // v ∉ BigSet} → Bool) : ℝ) := by
      have h := Fintype.card_congr eS; rw [Fintype.card_prod] at h; exact_mod_cast h
    unfold torusWeight
    rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp eSA]
    simp_rw [← Equiv.sum_comp eW.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eWA]
    conv_lhs => arg 2; ext sIn; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro sIn _
    apply Finset.sum_congr rfl; intro ωIn _
    apply Finset.sum_congr rfl; intro sOut _
    apply Finset.sum_congr rfl; intro ωOut _
    have hcw_tot : clockWeight p K (eW.symm (eWA ωIn, ωOut)) =
        (∏ j : Fin 4, clockWeight p K (ωIn j)) * clockWeight p K ωOut := by
      rw [clockWeight_split p K BigSet]
      have h1 : (fun t (v : {v // v ∈ BigSet}) => eW.symm (eWA ωIn, ωOut) t v.1) = eWA ωIn := by
        ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
      have h2 : (fun t (v : {v // v ∉ BigSet}) => eW.symm (eWA ωIn, ωOut) t v.1) = ωOut := by
        ext t ⟨v, hv⟩; simp [eW, clockSplitEquiv, hv]
      rw [h1, h2]
      congr 1
      unfold clockWeight
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl; intro k _
      unfold bernWeight
      rw [← Equiv.prod_comp eQ, Fintype.prod_prod_type]
      simp [eWA]
    have hs_eq : eS.symm (eSA sIn, sOut) = mkS sIn sOut := rfl
    have hω_eq : eW.symm (eWA ωIn, ωOut) = mkW ωIn ωOut := rfl
    rw [hcw_tot, hs_eq, hω_eq, hcardS, mul_inv_rev]
    ring
  rw [hLHS, hRHS]

private lemma four_block_marginal_j (n : ℕ) (p : ℝ) (K : ℕ)
    (j : Fin 4)
    (f : (State (n / 2) × (Fin K → Site (n / 2) → Bool)) → ℝ) :
    let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
    let Big := State n × (Fin K → Site n → Bool)
    let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
    let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
    let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ i : Fin 4, wS (xy.1 i)) * wB xy.2
    ∑ xy : (Fin 4 → Small) × Big, W xy * f (xy.1 j) = ∑ x : Small, wS x * f x := by
  intro Small Big wS wB W
  have hsum_wS : ∑ x : Small, wS x = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_torusWeight_eq_one (n / 2) p K
  have hsum_wB : ∑ y : Big, wB y = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_torusWeight_eq_one n p K
  rw [Fintype.sum_prod_type]
  have hy : ∀ xs : Fin 4 → Small,
      ∑ y : Big, W (xs, y) * f (xs j) = (∏ i : Fin 4, wS (xs i)) * f (xs j) := by
    intro xs; dsimp [W]
    have hr : ∀ y : Big, (∏ i : Fin 4, wS (xs i)) * wB y * f (xs j) =
        ((∏ i : Fin 4, wS (xs i)) * f (xs j)) * wB y := fun y => by ring
    simp_rw [hr, ← Finset.mul_sum, hsum_wB, mul_one]
  simp_rw [hy]
  let eJ : (Fin 4 → Small) ≃ Small × ({i : Fin 4 // i ≠ j} → Small) :=
    Equiv.piEquivPiSubtypeProd (fun i => i = j) (fun _ => Small) |>.trans
      (Equiv.prodCongr (Equiv.funUnique {i : Fin 4 // i = j} Small) (Equiv.refl _))
  rw [← Equiv.sum_comp eJ.symm, Fintype.sum_prod_type]
  have hterm_j : ∀ (x : Small) (rest : {i : Fin 4 // i ≠ j} → Small),
      (∏ i : Fin 4, wS (eJ.symm (x, rest) i)) * f (eJ.symm (x, rest) j) =
      (wS x * f x) * (∏ i : {i : Fin 4 // i ≠ j}, wS (rest i)) := by
    intro x rest
    have hj_eq : eJ.symm (x, rest) j = x := by simp [eJ]
    rw [hj_eq, ← Finset.mul_prod_erase Finset.univ (fun i => wS (eJ.symm (x, rest) i)) (Finset.mem_univ j), hj_eq]
    have hrest : ∏ i ∈ Finset.univ.erase j, wS (eJ.symm (x, rest) i) =
        ∏ i : {i : Fin 4 // i ≠ j}, wS (rest i) := by
      apply Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _; exact ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, rfl⟩
      · intro i hi; simp [eJ, (Finset.mem_erase.mp hi).1]
    rw [hrest]; ring
  simp_rw [hterm_j, ← Finset.mul_sum]
  have hsum_rest : ∑ rest : {i : Fin 4 // i ≠ j} → Small,
      ∏ i : {i : Fin 4 // i ≠ j}, wS (rest i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : {i : Fin 4 // i ≠ j}) (x : Small) => wS x)]
    simp [hsum_wS]
  simp_rw [hsum_rest, mul_one]

private lemma four_block_CF_cs (Y : Bool → Bool → ℝ) {τ : ℝ} (n : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) (t : ℝ) :
    let m : ℝ := (n + 3 : ℝ)
    let b : ℝ := ((n / 2 : ℕ) : ℝ) + 3
    let Sbig (s r : State n) : ℝ := ∑ v : Site n, Y (s v) (r v)
    let Ssmall (s r : State (n / 2)) : ℝ := ∑ v : Site (n / 2), Y (s v) (r v)
    let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
    let Big := State n × (Fin K → Site n → Bool)
    let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
    let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
    let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ j : Fin 4, wS (xy.1 j)) * wB xy.2
    let sBig (xy : (Fin 4 → Small) × Big) : State n := fun v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).1 (smallMap n q.2)
      else xy.2.1 v
    let ωBig (xy : (Fin 4 → Small) × Big) : Fin K → Site n → Bool := fun k v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).2 k (smallMap n q.2)
      else xy.2.2 k v
    let Ubig (xy : (Fin 4 → Small) × Big) : ℝ :=
      Sbig (sBig xy) (execFin (torusGraph n) false (sBig xy) (ωBig xy)) / (τ * m)
    let Usmall (j : Fin 4) (xy : (Fin 4 → Small) × Big) : ℝ :=
      Ssmall (xy.1 j).1 (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2) / (τ * b)
    let Uavg (xy : (Fin 4 → Small) × Big) : ℝ := (1 / 2 : ℝ) * ∑ j : Fin 4, Usmall j xy
    ‖clockCharFun n p K (fun s r => Sbig s r / (τ * m)) t -
     (clockCharFun (n / 2) p K (fun s r => Ssmall s r / (τ * b)) (t / 2)) ^ 4‖ ≤
    |t| * Real.sqrt (∑ xy : (Fin 4 → Small) × Big, W xy * (Ubig xy - Uavg xy) ^ 2) := by
  intro m b Sbig Ssmall Small Big wS wB W sBig ωBig Ubig Usmall Uavg
  have hW_nn : ∀ xy, 0 ≤ W xy := fun xy =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => torusWeight_nonneg _ hp0 hp1 K _ _))
      (torusWeight_nonneg _ hp0 hp1 K _ _)
  have hsum_wS : ∑ x : Small, wS x = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_torusWeight_eq_one (n / 2) p K
  have hsum_wB : ∑ y : Big, wB y = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_torusWeight_eq_one n p K
  have hsum_W : ∑ xy : (Fin 4 → Small) × Big, W xy = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [W, ← Finset.mul_sum, hsum_wB, mul_one]
    rw [← Fintype.prod_sum (fun (_ : Fin 4) (x : Small) => wS x)]
    simp [hsum_wS]
  have hmarg_R : ∀ F : State n → (Fin K → Site n → Bool) → ℝ,
      ∑ xy : (Fin 4 → Small) × Big, W xy * F (sBig xy) (ωBig xy) =
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * F s ω :=
    four_block_marginal n p K
  have hmarg_C : ∀ F : State n → (Fin K → Site n → Bool) → ℂ,
      ∑ xy : (Fin 4 → Small) × Big, (W xy : ℂ) * F (sBig xy) (ωBig xy) =
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, (torusWeight n p K s ω : ℂ) * F s ω := by
    intro F
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact hmarg_R (fun s ω => (F s ω).re)
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact hmarg_R (fun s ω => (F s ω).im)
  have hCF_big : clockCharFun n p K (fun s r => Sbig s r / (τ * m)) t =
      ∑ xy : (Fin 4 → Small) × Big, (W xy : ℂ) * Complex.exp (((t * Ubig xy : ℝ) : ℂ) * Complex.I) :=
    (hmarg_C (fun s ω => Complex.exp (((t * (Sbig s (execFin (torusGraph n) false s ω) / (τ * m)) : ℝ) : ℂ) * Complex.I))).symm
  have hCF_small : (clockCharFun (n / 2) p K (fun s r => Ssmall s r / (τ * b)) (t / 2)) ^ 4 =
      ∑ xy : (Fin 4 → Small) × Big, (W xy : ℂ) * Complex.exp (((t * Uavg xy : ℝ) : ℂ) * Complex.I) := by
    rw [Fintype.sum_prod_type]
    have hpull_y : ∀ xs : Fin 4 → Small,
        ∑ y : Big, (W (xs, y) : ℂ) * Complex.exp (((t * Uavg (xs, y) : ℝ) : ℂ) * Complex.I) =
        (∏ j : Fin 4, (wS (xs j) : ℂ) *
          Complex.exp ((((t / 2) * (Ssmall (xs j).1 (execFin (torusGraph (n / 2)) false (xs j).1 (xs j).2) / (τ * b)) : ℝ) : ℂ) * Complex.I)) := by
      intro xs
      have hfactor : ∀ y : Big,
          (W (xs, y) : ℂ) * Complex.exp (((t * Uavg (xs, y) : ℝ) : ℂ) * Complex.I) =
          (wB y : ℂ) * (∏ j : Fin 4, (wS (xs j) : ℂ) *
            Complex.exp ((((t / 2) * (Ssmall (xs j).1 (execFin (torusGraph (n / 2)) false (xs j).1 (xs j).2) / (τ * b)) : ℝ) : ℂ) * Complex.I)) := by
        intro y
        rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
        dsimp [W, Uavg, Usmall]
        have hexp_eq :
            ((t * (1 / 2 * ∑ j : Fin 4, Ssmall (xs j).1 (execFin (torusGraph (n / 2)) false (xs j).1 (xs j).2) / (τ * b)) : ℝ) : ℂ) * Complex.I =
            ∑ j : Fin 4, (((t / 2) * (Ssmall (xs j).1 (execFin (torusGraph (n / 2)) false (xs j).1 (xs j).2) / (τ * b)) : ℝ) : ℂ) * Complex.I := by
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]
          congr 2; ring
        rw [hexp_eq]
        push_cast; ring
      simp_rw [hfactor, ← Finset.sum_mul]
      have hwB_C : ∑ y : Big, (wB y : ℂ) = 1 := by
        rw [← Complex.ofReal_sum, hsum_wB, Complex.ofReal_one]
      rw [hwB_C, one_mul]
    simp_rw [hpull_y]
    rw [← Fintype.prod_sum (fun (_ : Fin 4) (x : Small) => (wS x : ℂ) *
      Complex.exp ((((t / 2) * (Ssmall x.1 (execFin (torusGraph (n / 2)) false x.1 x.2) / (τ * b)) : ℝ) : ℂ) * Complex.I))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    unfold clockCharFun
    rw [Fintype.sum_prod_type]
  rw [hCF_big, hCF_small, ← Finset.sum_sub_distrib]
  have h1 : ‖∑ xy : (Fin 4 → Small) × Big,
      ((W xy : ℂ) * Complex.exp (((t * Ubig xy : ℝ) : ℂ) * Complex.I) -
       (W xy : ℂ) * Complex.exp (((t * Uavg xy : ℝ) : ℂ) * Complex.I))‖ ≤
      |t| * ∑ xy : (Fin 4 → Small) × Big, W xy * |Ubig xy - Uavg xy| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro xy _
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW_nn xy)]
    have hne := norm_exp_I_sub_exp_I_le (t * Ubig xy) (t * Uavg xy)
    rw [← mul_sub, abs_mul] at hne
    calc W xy * ‖_‖ ≤ W xy * (|t| * |Ubig xy - Uavg xy|) := mul_le_mul_of_nonneg_left hne (hW_nn xy)
      _ = |t| * (W xy * |Ubig xy - Uavg xy|) := by ring
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg t))
  have hsq : (∑ xy : (Fin 4 → Small) × Big, W xy * |Ubig xy - Uavg xy|) ^ 2 ≤
      ∑ xy : (Fin 4 → Small) × Big, W xy * (Ubig xy - Uavg xy) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin 4 → Small) × Big))
      (fun xy => Real.sqrt (W xy)) (fun xy => Real.sqrt (W xy) * |Ubig xy - Uavg xy|)
    have hl : ∀ xy, Real.sqrt (W xy) * (Real.sqrt (W xy) * |Ubig xy - Uavg xy|) =
        W xy * |Ubig xy - Uavg xy| := fun xy => by
      rw [← mul_assoc, Real.mul_self_sqrt (hW_nn xy)]
    have hr1 : ∀ xy, (Real.sqrt (W xy)) ^ 2 = W xy := fun xy => Real.sq_sqrt (hW_nn xy)
    have hr2 : ∀ xy, (Real.sqrt (W xy) * |Ubig xy - Uavg xy|) ^ 2 = W xy * (Ubig xy - Uavg xy) ^ 2 :=
      fun xy => by rw [mul_pow, Real.sq_sqrt (hW_nn xy), sq_abs]
    simp_rw [hl, hr1, hr2, hsum_W, one_mul] at hcs
    exact hcs
  exact Real.le_sqrt_of_sq_le hsq

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f

private lemma four_block_E1_bound (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (n L : ℕ) (hL : 4 * L + 4 ≤ n / 2 + 3)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ hloc.p₀) {K : ℕ} (hKT : hloc.T₀ ≤ (K : ℝ) * p) :
    let m : ℝ := (n + 3 : ℝ)
    let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
    let Big := State n × (Fin K → Site n → Bool)
    let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
    let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
    let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ j : Fin 4, wS (xy.1 j)) * wB xy.2
    let sBig (xy : (Fin 4 → Small) × Big) : State n := fun v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).1 (smallMap n q.2)
      else xy.2.1 v
    let ωBig (xy : (Fin 4 → Small) × Big) : Fin K → Site n → Bool := fun k v =>
      if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
        let q := Classical.choose h
        (xy.1 q.1).2 k (smallMap n q.2)
      else xy.2.2 k v
    let E1 (xy : (Fin 4 → Small) × Big) : ℝ :=
      (∑ j : Fin 4, ∑ u ∈ intSquare n L,
        (Y (sBig xy (bigMap n j u)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u)) -
         Y ((xy.1 j).1 (smallMap n u)) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u)))) /
      (τ * m)
    ∑ xy : (Fin 4 → Small) × Big, W xy * (E1 xy) ^ 2 ≤
      (8 * hloc.C / τ ^ 2) * m ^ 2 * Real.exp (-hloc.c * (L : ℝ)) := by
  intro m Small Big wS wB W sBig ωBig E1
  have hp1 : p ≤ 1 := hp.trans hloc.hp₀_le
  have hm_pos : 0 < m := by positivity
  have hL_d : 2 * L + 1 ≤ (n + 3) / 2 := by omega
  have h4L_n : 4 * L + 4 ≤ n + 3 := by omega
  have hW_nn : ∀ xy, 0 ≤ W xy := fun xy =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => torusWeight_nonneg _ hp0.le hp1 K _ _))
      (torusWeight_nonneg _ hp0.le hp1 K _ _)
  have hsBig_in : ∀ xy j u, sBig xy (bigMap n j u) = (xy.1 j).1 (smallMap n u) := by
    intro xy j u
    dsimp [sBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  have hωBig_in : ∀ xy k j u, ωBig xy k (bigMap n j u) = (xy.1 j).2 k (smallMap n u) := by
    intro xy k j u
    dsimp [ωBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  have hloc_match : ∀ xy (j : Fin 4) (u : Fin ((n + 3) / 2) × Fin ((n + 3) / 2)),
      u ∈ intSquare n L →
      localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy) =
      localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 := by
    intro xy j u hu
    unfold localFinal
    congr 1
    · ext w
      rw [embedBox_bigMap_int n L hL_d j u hu w, embedBox_smallMap_int n L hL_d u hu w, hsBig_in]
    · ext k w
      rw [embedBox_bigMap_int n L hL_d j u hu w, embedBox_smallMap_int n L hL_d u hu w, hωBig_in]
  have hE1_pt : ∀ xy,
      (E1 xy) ^ 2 ≤
      (m ^ 2 / (τ * m) ^ 2) * ∑ j : Fin 4, ∑ u ∈ intSquare n L,
        (4 * (if execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u) ≠
                 localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy) then (1 : ℝ) else 0) +
         4 * (if execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u) ≠
                 localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 then (1 : ℝ) else 0)) := by
    intro xy
    dsimp [E1]
    rw [div_pow]
    have hcs := sq_sum_le_card_mul_sum_sq' ((Finset.univ : Finset (Fin 4)) ×ˢ intSquare n L)
      (fun q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) =>
        Y (sBig xy (bigMap n q.1 q.2)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n q.1 q.2)) -
        Y ((xy.1 q.1).1 (smallMap n q.2)) (execFin (torusGraph (n / 2)) false (xy.1 q.1).1 (xy.1 q.1).2 (smallMap n q.2)))
    rw [Finset.sum_product, Finset.sum_product] at hcs
    have hcard_le : (((Finset.univ : Finset (Fin 4)) ×ˢ intSquare n L).card : ℝ) ≤ m ^ 2 := by
      have h1 : ((Finset.univ : Finset (Fin 4)) ×ˢ intSquare n L).card ≤ 4 * ((n + 3) / 2) ^ 2 := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        have h2 : (intSquare n L).card ≤ ((n + 3) / 2) ^ 2 := by
          calc (intSquare n L).card ≤ (Finset.univ : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2))).card :=
                Finset.card_le_univ _
            _ = ((n + 3) / 2) ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
        omega
      have h2 : 4 * ((n + 3) / 2) ^ 2 ≤ (n + 3) ^ 2 := by
        have : 2 * ((n + 3) / 2) ≤ n + 3 := by omega
        nlinarith
      simpa [m] using (Nat.cast_le (α := ℝ)).mpr (h1.trans h2)
    have hterm : ∀ j : Fin 4, ∀ u ∈ intSquare n L,
        (Y (sBig xy (bigMap n j u)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u)) -
         Y ((xy.1 j).1 (smallMap n u)) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u))) ^ 2 ≤
        4 * (if execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u) ≠
                localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy) then (1 : ℝ) else 0) +
        4 * (if execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u) ≠
                localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 then (1 : ℝ) else 0) := by
      intro j u hu
      rw [hsBig_in xy j u]
      set a := (xy.1 j).1 (smallMap n u)
      set b₁ := execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u)
      set b₂ := execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u)
      have hsq4 : (Y a b₁ - Y a b₂) ^ 2 ≤ 4 := by
        have h1 := abs_le.mp (hbd a b₁)
        have h2 := abs_le.mp (hbd a b₂)
        nlinarith
      by_cases h1 : b₁ = localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy)
      · by_cases h2 : b₂ = localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2
        · rw [h1, h2, hloc_match xy j u hu, sub_self, zero_pow (by norm_num)]
          positivity
        · rw [if_neg (not_not.mpr h1), if_pos h2, mul_zero, zero_add, mul_one]
          exact hsq4
      · rw [if_pos h1, mul_one]
        have hnn2 : 0 ≤ 4 * (if b₂ ≠ localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 then (1 : ℝ) else 0) := by
          positivity
        linarith
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine hcs.trans ?_
    calc
      _ ≤ m ^ 2 * ∑ j : Fin 4, ∑ u ∈ intSquare n L, _ :=
            mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      _ ≤ m ^ 2 * ∑ j : Fin 4, ∑ u ∈ intSquare n L, _ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (hterm j))) (by positivity)
  calc
    ∑ xy, W xy * (E1 xy) ^ 2
        ≤ ∑ xy, W xy * ((m ^ 2 / (τ * m) ^ 2) * ∑ j : Fin 4, ∑ u ∈ intSquare n L,
            (4 * (if execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u) ≠
                     localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy) then (1 : ℝ) else 0) +
             4 * (if execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u) ≠
                     localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 then (1 : ℝ) else 0))) := by
          apply Finset.sum_le_sum; intro xy _
          exact mul_le_mul_of_nonneg_left (hE1_pt xy) (hW_nn xy)
    _ = (m ^ 2 / (τ * m) ^ 2) * ∑ j : Fin 4, ∑ u ∈ intSquare n L,
          (4 * (∑ xy, W xy * if execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u) ≠
                  localFinal n L K (bigMap n j u) (sBig xy) (ωBig xy) then (1 : ℝ) else 0) +
           4 * (∑ xy, W xy * if execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u) ≠
                  localFinal (n / 2) L K (smallMap n u) (xy.1 j).1 (xy.1 j).2 then (1 : ℝ) else 0)) := by
          have hswap : ∀ (f : (Fin 4 → Small) × Big → Fin 4 → (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)) → ℝ),
              ∑ xy, W xy * ((m ^ 2 / (τ * m) ^ 2) * ∑ j : Fin 4, ∑ u ∈ intSquare n L, f xy j u) =
              (m ^ 2 / (τ * m) ^ 2) * ∑ j : Fin 4, ∑ u ∈ intSquare n L, ∑ xy, W xy * f xy j u := by
            intro f
            simp_rw [mul_left_comm (W _) (m ^ 2 / (τ * m) ^ 2), ← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_comm]
          refine (hswap _).trans ?_
          congr 1
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro u _
          simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (W _) 4, ← Finset.mul_sum]
    _ ≤ (m ^ 2 / (τ * m) ^ 2) * ∑ _j : Fin 4, ∑ _u ∈ intSquare n L,
          (4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) +
           4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro u _
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rw [four_block_marginal n p K (fun s ω => if execFin (torusGraph n) false s ω (bigMap n j u) ≠
                localFinal n L K (bigMap n j u) s ω then (1 : ℝ) else 0)]
            exact hloc.approx n L h4L_n (bigMap n j u) hp0 hp K hKT
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rw [four_block_marginal_j n p K j (fun x =>
                if execFin (torusGraph (n / 2)) false x.1 x.2 (smallMap n u) ≠
                  localFinal (n / 2) L K (smallMap n u) x.1 x.2 then (1 : ℝ) else 0)]
            rw [Fintype.sum_prod_type]
            exact hloc.approx (n / 2) L hL (smallMap n u) hp0 hp K hKT
    _ ≤ (8 * hloc.C / τ ^ 2) * m ^ 2 * Real.exp (-hloc.c * (L : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcard_int : ((intSquare n L).card : ℝ) ≤ m ^ 2 / 4 := by
            have h1 : 4 * (intSquare n L).card ≤ 4 * ((n + 3) / 2) ^ 2 := by
              have h2 : (intSquare n L).card ≤ ((n + 3) / 2) ^ 2 := by
                calc (intSquare n L).card ≤ (Finset.univ : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2))).card :=
                      Finset.card_le_univ _
                  _ = ((n + 3) / 2) ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
              omega
            have h2 : 4 * ((n + 3) / 2) ^ 2 ≤ (n + 3) ^ 2 := by
              have : 2 * ((n + 3) / 2) ≤ n + 3 := by omega
              nlinarith
            have h3 : (4 : ℝ) * ((intSquare n L).card : ℝ) ≤ m ^ 2 := by
              simpa [m] using (Nat.cast_le (α := ℝ)).mpr (h1.trans h2)
            linarith
          have h1 : m ^ 2 / (τ * m) ^ 2 = 1 / τ ^ 2 := by field_simp [hm_pos.ne', hτ.ne']
          rw [h1]
          have hpos : 0 ≤ hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by have := hloc.hC; positivity
          calc
            (1 / τ ^ 2) * (4 * (((intSquare n L).card : ℝ) *
                (4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) + 4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))))))
                ≤ (1 / τ ^ 2) * (4 * ((m ^ 2 / 4) *
                    (4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) + 4 * (hloc.C * Real.exp (-hloc.c * (L : ℝ)))))) := by
                  gcongr
            _ = (8 * hloc.C / τ ^ 2) * m ^ 2 * Real.exp (-hloc.c * (L : ℝ)) := by ring

private lemma four_block_E3_bound
    (Y : Bool → Bool → ℝ) {M_var : ℝ} (hM_pos : 0 < M_var)
    {τ : ℝ} (hτ : 0 < τ) (n L : ℕ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ)
    (hvar_half : ∀ A : Finset (Site (n / 2)),
      clockExp (n / 2) p K (fun s t => (∑ v ∈ A, Y (s v) (t v)) ^ 2) ≤ M_var * (A.card : ℝ) + 1) :
    let m : ℝ := (n + 3 : ℝ)
    let b : ℝ := ((n / 2 : ℕ) : ℝ) + 3
    let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
    let Big := State n × (Fin K → Site n → Bool)
    let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
    let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
    let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ j : Fin 4, wS (xy.1 j)) * wB xy.2
    let SmallBdry : Finset (Site (n / 2)) := Finset.univ \ (intSquare n L).image (smallMap n)
    let E3 (xy : (Fin 4 → Small) × Big) : ℝ :=
      -(∑ j : Fin 4, ∑ v ∈ SmallBdry,
        Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)) / (τ * m)
    ∑ xy : (Fin 4 → Small) × Big, W xy * (E3 xy) ^ 2 ≤
      16 * ((M_var * (4 * b * ((L : ℝ) + 1)) + 1) / (τ * m) ^ 2) := by
  intro m b Small Big wS wB W SmallBdry E3
  have hW_nn : ∀ xy, 0 ≤ W xy := fun xy =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => torusWeight_nonneg _ hp0 hp1 K _ _))
      (torusWeight_nonneg _ hp0 hp1 K _ _)
  have hE3_pt : ∀ xy, (E3 xy) ^ 2 ≤
      (4 / (τ * m) ^ 2) * ∑ j : Fin 4,
        (∑ v ∈ SmallBdry, Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)) ^ 2 := by
    intro xy
    dsimp [E3]
    rw [div_pow, neg_sq, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin 4))
      (fun j : Fin 4 => ∑ v ∈ SmallBdry, Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v))
    simpa [Fintype.card_fin] using hcs
  have hcard_sb : (SmallBdry.card : ℝ) ≤ 4 * b * ((L : ℝ) + 1) := by
    let IntSetSmall : Finset (Site (n / 2)) := (intSquare n L).image (smallMap n)
    have hInt : IntSetSmall.card = (intSquare n L).card :=
      Finset.card_image_of_injective _ (smallMap_injective n)
    have hsub := card_compl_intSquare_le n L
    have hd_tot : (intSquare n L).card + (Finset.univ \ intSquare n L).card = ((n + 3) / 2) ^ 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (intSquare n L))
      have h2 : (Finset.univ : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2))).card = ((n + 3) / 2) ^ 2 := by
        simp [Fintype.card_prod, Fintype.card_fin, sq]
      omega
    have hSm_tot : SmallBdry.card + IntSetSmall.card = (n / 2 + 3) ^ 2 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ IntSetSmall)
      have h2 : (Finset.univ : Finset (Site (n / 2))).card = (n / 2 + 3) ^ 2 := by
        simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
      exact h1.trans h2
    have hnat : SmallBdry.card ≤ 4 * (n / 2 + 3) * (L + 1) := by
      have hbd_d : (n + 3) / 2 + 1 ≤ n / 2 + 3 := by omega
      have hdiff_d : n / 2 + 3 ≤ (n + 3) / 2 + 2 := by omega
      have hsq_diff : (n / 2 + 3) ^ 2 ≤ ((n + 3) / 2) ^ 2 + 4 * (n / 2 + 3) := by
        calc (n / 2 + 3) ^ 2 ≤ ((n + 3) / 2 + 2) ^ 2 := Nat.pow_le_pow_left hdiff_d 2
          _ = ((n + 3) / 2) ^ 2 + 4 * ((n + 3) / 2) + 4 := by ring
          _ ≤ ((n + 3) / 2) ^ 2 + 4 * (n / 2 + 3) := by omega
      have hmul_L : 4 * ((n + 3) / 2) * L ≤ 4 * (n / 2 + 3) * L :=
        Nat.mul_le_mul_right L (by omega)
      nlinarith
    simpa [b] using (Nat.cast_le (α := ℝ)).mpr hnat
  calc
    ∑ xy, W xy * (E3 xy) ^ 2
        ≤ ∑ xy, W xy * ((4 / (τ * m) ^ 2) * ∑ j : Fin 4,
            (∑ v ∈ SmallBdry, Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)) ^ 2) := by
          apply Finset.sum_le_sum; intro xy _
          exact mul_le_mul_of_nonneg_left (hE3_pt xy) (hW_nn xy)
    _ = (4 / (τ * m) ^ 2) * ∑ j : Fin 4,
          ∑ xy, W xy * (∑ v ∈ SmallBdry, Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)) ^ 2 := by
          simp_rw [mul_left_comm (W _) (4 / (τ * m) ^ 2), ← Finset.mul_sum]
          congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ (4 / (τ * m) ^ 2) * ∑ _j : Fin 4, (M_var * (4 * b * ((L : ℝ) + 1)) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro j _
          rw [four_block_marginal_j n p K j (fun x => (∑ v ∈ SmallBdry, Y (x.1 v) (execFin (torusGraph (n / 2)) false x.1 x.2 v)) ^ 2)]
          have hce : ∑ x : Small, wS x * (∑ v ∈ SmallBdry, Y (x.1 v) (execFin (torusGraph (n / 2)) false x.1 x.2 v)) ^ 2 =
              clockExp (n / 2) p K (fun s r => (∑ v ∈ SmallBdry, Y (s v) (r v)) ^ 2) := by
            rw [Fintype.sum_prod_type]
            unfold wS clockExp torusWeight; simp_rw [Finset.mul_sum, mul_assoc]
          rw [hce]
          refine (hvar_half SmallBdry).trans ?_
          nlinarith
    _ = 16 * ((M_var * (4 * b * ((L : ℝ) + 1)) + 1) / (τ * m) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **CORE 4-BLOCK `L^2` COUPLING & CHARACTERISTIC FUNCTION BOUND AT FIXED SCALE `n`**.
Given `L` with `4 * L + 4 ≤ n / 2 + 3` and `(p, K)` meeting `hloc`, the coupled characteristic
functions at scale `τ * m` and `τ * b` satisfy an explicit error bound! -/
lemma four_block_clockCharFun_bound (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1)
    {M_var : ℝ} (hM_pos : 0 < M_var)
    {τ : ℝ} (hτ : 0 < τ) (n L : ℕ) (hL : 4 * L + 4 ≤ n / 2 + 3)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ hloc.p₀) {K : ℕ} (hKT : hloc.T₀ ≤ (K : ℝ) * p)
    (hvar_n : ∀ A : Finset (Site n),
      clockExp n p K (fun s t => (∑ v ∈ A, Y (s v) (t v)) ^ 2) ≤ M_var * (A.card : ℝ) + 1)
    (hvar_half : ∀ A : Finset (Site (n / 2)),
      clockExp (n / 2) p K (fun s t => (∑ v ∈ A, Y (s v) (t v)) ^ 2) ≤ M_var * (A.card : ℝ) + 1)
    (t : ℝ) :
    let m : ℝ := (n + 3 : ℝ)
    let b : ℝ := ((n / 2 : ℕ) : ℝ) + 3
    let Sbig (s r : State n) : ℝ := ∑ v : Site n, Y (s v) (r v)
    let Ssmall (s r : State (n / 2)) : ℝ := ∑ v : Site (n / 2), Y (s v) (r v)
    ‖clockCharFun n p K (fun s r => Sbig s r / (τ * m)) t -
     (clockCharFun (n / 2) p K (fun s r => Ssmall s r / (τ * b)) (t / 2)) ^ 4‖ ≤
    |t| * Real.sqrt (
      4 * ((8 * hloc.C / τ ^ 2) * m ^ 2 * Real.exp (-hloc.c * (L : ℝ)) +
           (M_var * (10 * m * ((L : ℝ) + 1)) + 1) / (τ * m) ^ 2 +
           16 * ((M_var * (4 * b * ((L : ℝ) + 1)) + 1) / (τ * m) ^ 2) +
           ((2 * b / m - 1) ^ 2) * (4 * (M_var * b ^ 2 + 1) / (τ * b) ^ 2))) := by
  intro m b Sbig Ssmall
  have hp1 : p ≤ 1 := hp.trans hloc.hp₀_le
  have hm_pos : 0 < m := by positivity
  have hb_pos : 0 < b := by positivity
  have hL_d : 2 * L + 1 ≤ (n + 3) / 2 := by omega
  have h4L_n : 4 * L + 4 ≤ n + 3 := by omega
  let Small := State (n / 2) × (Fin K → Site (n / 2) → Bool)
  let Big := State n × (Fin K → Site n → Bool)
  let wS (x : Small) : ℝ := torusWeight (n / 2) p K x.1 x.2
  let wB (y : Big) : ℝ := torusWeight n p K y.1 y.2
  let W (xy : (Fin 4 → Small) × Big) : ℝ := (∏ j : Fin 4, wS (xy.1 j)) * wB xy.2
  have hW_nn : ∀ xy, 0 ≤ W xy := fun xy =>
    mul_nonneg (Finset.prod_nonneg (fun j _ => torusWeight_nonneg _ hp0.le hp1 K _ _))
      (torusWeight_nonneg _ hp0.le hp1 K _ _)
  let sBig (xy : (Fin 4 → Small) × Big) : State n := fun v =>
    if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
      let q := Classical.choose h
      (xy.1 q.1).1 (smallMap n q.2)
    else xy.2.1 v
  let ωBig (xy : (Fin 4 → Small) × Big) : Fin K → Site n → Bool := fun k v =>
    if h : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = v then
      let q := Classical.choose h
      (xy.1 q.1).2 k (smallMap n q.2)
    else xy.2.2 k v
  have hsBig_in : ∀ xy j u, sBig xy (bigMap n j u) = (xy.1 j).1 (smallMap n u) := by
    intro xy j u
    dsimp [sBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  have hωBig_in : ∀ xy k j u, ωBig xy k (bigMap n j u) = (xy.1 j).2 k (smallMap n u) := by
    intro xy k j u
    dsimp [ωBig]
    have hex : ∃ q : Fin 4 × (Fin ((n + 3) / 2) × Fin ((n + 3) / 2)), bigMap n q.1 q.2 = bigMap n j u :=
      ⟨(j, u), rfl⟩
    rw [dif_pos hex]
    have hq : Classical.choose hex = (j, u) := bigMap_injective n (Classical.choose_spec hex)
    rw [hq]
  have hmarg_R : ∀ F : State n → (Fin K → Site n → Bool) → ℝ,
      ∑ xy : (Fin 4 → Small) × Big, W xy * F (sBig xy) (ωBig xy) =
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * F s ω :=
    four_block_marginal n p K
  let Ubig (xy : (Fin 4 → Small) × Big) : ℝ :=
    Sbig (sBig xy) (execFin (torusGraph n) false (sBig xy) (ωBig xy)) / (τ * m)
  let Usmall (j : Fin 4) (xy : (Fin 4 → Small) × Big) : ℝ :=
    Ssmall (xy.1 j).1 (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2) / (τ * b)
  let Uavg (xy : (Fin 4 → Small) × Big) : ℝ :=
    (1 / 2 : ℝ) * ∑ j : Fin 4, Usmall j xy
  have hCS : ‖clockCharFun n p K (fun s r => Sbig s r / (τ * m)) t -
      (clockCharFun (n / 2) p K (fun s r => Ssmall s r / (τ * b)) (t / 2)) ^ 4‖ ≤
      |t| * Real.sqrt (∑ xy : (Fin 4 → Small) × Big, W xy * (Ubig xy - Uavg xy) ^ 2) :=
    four_block_CF_cs Y (τ := τ) n hp0.le hp1 K t
  refine hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (abs_nonneg t))
  -- Now bound `∑ xy, W xy * (Ubig xy - Uavg xy)^2` by splitting into 4 terms!
  let IntSetBig : Finset (Site n) :=
    (Finset.univ ×ˢ intSquare n L).image (fun q => bigMap n q.1 q.2)
  let BigBdry : Finset (Site n) := Finset.univ \ IntSetBig
  let IntSetSmall : Finset (Site (n / 2)) := (intSquare n L).image (smallMap n)
  let SmallBdry : Finset (Site (n / 2)) := Finset.univ \ IntSetSmall
  let E1 (xy : (Fin 4 → Small) × Big) : ℝ :=
    (∑ j : Fin 4, ∑ u ∈ intSquare n L,
      (Y (sBig xy (bigMap n j u)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u)) -
       Y ((xy.1 j).1 (smallMap n u)) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u)))) /
    (τ * m)
  let E2 (xy : (Fin 4 → Small) × Big) : ℝ :=
    (∑ v ∈ BigBdry, Y (sBig xy v) (execFin (torusGraph n) false (sBig xy) (ωBig xy) v)) / (τ * m)
  let E3 (xy : (Fin 4 → Small) × Big) : ℝ :=
    -(∑ j : Fin 4, ∑ v ∈ SmallBdry,
      Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)) / (τ * m)
  let E4 (xy : (Fin 4 → Small) × Big) : ℝ :=
    (2 * b / m - 1) * Uavg xy
  have hdecomp : ∀ xy, Ubig xy - Uavg xy = E1 xy + E2 xy + E3 xy + E4 xy := by
    intro xy
    -- Decompose `Sbig` into `IntSetBig + BigBdry`, and each `Ssmall` into `IntSetSmall + SmallBdry`!
    have hSb : Sbig (sBig xy) (execFin (torusGraph n) false (sBig xy) (ωBig xy)) =
        (∑ j : Fin 4, ∑ u ∈ intSquare n L,
          Y (sBig xy (bigMap n j u)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u))) +
        ∑ v ∈ BigBdry, Y (sBig xy v) (execFin (torusGraph n) false (sBig xy) (ωBig xy) v) := by
      dsimp [Sbig, BigBdry]
      rw [← Finset.sum_sdiff (Finset.subset_univ IntSetBig), add_comm]
      congr 1
      rw [Finset.sum_image (fun q₁ _ q₂ _ h => bigMap_injective n h), Finset.sum_product]
    have hSs : ∀ j : Fin 4,
        Ssmall (xy.1 j).1 (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2) =
        (∑ u ∈ intSquare n L,
          Y ((xy.1 j).1 (smallMap n u)) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u))) +
        ∑ v ∈ SmallBdry,
          Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v) := by
      intro j
      dsimp [Ssmall, SmallBdry]
      rw [← Finset.sum_sdiff (Finset.subset_univ IntSetSmall), add_comm]
      congr 1
      rw [Finset.sum_image (fun u₁ _ u₂ _ h => smallMap_injective n h)]
    have hUavg_scale : Uavg xy + E4 xy =
        (∑ j : Fin 4, Ssmall (xy.1 j).1 (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2)) / (τ * m) := by
      dsimp [E4, Uavg, Usmall]
      rw [← Finset.sum_div]
      set X := ∑ j : Fin 4, Ssmall (xy.1 j).1 (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2)
      have hτm : τ * m ≠ 0 := mul_ne_zero hτ.ne' hm_pos.ne'
      have hτb : τ * b ≠ 0 := mul_ne_zero hτ.ne' hb_pos.ne'
      field_simp [hτm, hτb, hm_pos.ne', hb_pos.ne']
      ring
    have h1 : Ubig xy - (Uavg xy + E4 xy) = E1 xy + E2 xy + E3 xy := by
      rw [hUavg_scale]
      dsimp [Ubig, E1, E2, E3]
      rw [hSb]
      simp_rw [hSs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      set A := ∑ j : Fin 4, ∑ u ∈ intSquare n L,
        Y (sBig xy (bigMap n j u)) (execFin (torusGraph n) false (sBig xy) (ωBig xy) (bigMap n j u))
      set B := ∑ v ∈ BigBdry, Y (sBig xy v) (execFin (torusGraph n) false (sBig xy) (ωBig xy) v)
      set C := ∑ j : Fin 4, ∑ u ∈ intSquare n L,
        Y ((xy.1 j).1 (smallMap n u)) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 (smallMap n u))
      set D := ∑ j : Fin 4, ∑ v ∈ SmallBdry,
        Y ((xy.1 j).1 v) (execFin (torusGraph (n / 2)) false (xy.1 j).1 (xy.1 j).2 v)
      ring
    linarith
  have hsq4 : ∀ a₁ a₂ a₃ a₄ : ℝ, (a₁ + a₂ + a₃ + a₄) ^ 2 ≤ 4 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) := by
    intro a₁ a₂ a₃ a₄
    nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - a₃), sq_nonneg (a₁ - a₄),
      sq_nonneg (a₂ - a₃), sq_nonneg (a₂ - a₄), sq_nonneg (a₃ - a₄)]
  have hsplit_E :
      ∑ xy : (Fin 4 → Small) × Big, W xy * (Ubig xy - Uavg xy) ^ 2 ≤
      4 * ((∑ xy, W xy * (E1 xy) ^ 2) + (∑ xy, W xy * (E2 xy) ^ 2) +
           (∑ xy, W xy * (E3 xy) ^ 2) + (∑ xy, W xy * (E4 xy) ^ 2)) := by
    calc
      ∑ xy, W xy * (Ubig xy - Uavg xy) ^ 2
          ≤ ∑ xy, W xy * (4 * ((E1 xy) ^ 2 + (E2 xy) ^ 2 + (E3 xy) ^ 2 + (E4 xy) ^ 2)) := by
            apply Finset.sum_le_sum; intro xy _
            rw [hdecomp xy]; exact mul_le_mul_of_nonneg_left (hsq4 _ _ _ _) (hW_nn xy)
      _ = 4 * ((∑ xy, W xy * (E1 xy) ^ 2) + (∑ xy, W xy * (E2 xy) ^ 2) +
               (∑ xy, W xy * (E3 xy) ^ 2) + (∑ xy, W xy * (E4 xy) ^ 2)) := by
            have hterm : ∀ xy,
                W xy * (4 * ((E1 xy) ^ 2 + (E2 xy) ^ 2 + (E3 xy) ^ 2 + (E4 xy) ^ 2)) =
                4 * (W xy * (E1 xy) ^ 2) + 4 * (W xy * (E2 xy) ^ 2) +
                4 * (W xy * (E3 xy) ^ 2) + 4 * (W xy * (E4 xy) ^ 2) := fun xy => by ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  refine hsplit_E.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) (by norm_num))
  · exact four_block_E1_bound hloc Y hbd hτ n L hL hp0 hp hKT
  · -- Term 2: Big boundary `E[E2^2] ≤ (M_var * 10 * m * (L + 1) + 1) / (τ * m)^2`!
    have hE2 : ∑ xy, W xy * (E2 xy) ^ 2 =
        clockExp n p K (fun s r => (∑ v ∈ BigBdry, Y (s v) (r v)) ^ 2) / (τ * m) ^ 2 := by
      have hrew : ∀ xy, W xy * (E2 xy) ^ 2 =
          (W xy * (∑ v ∈ BigBdry, Y (sBig xy v) (execFin (torusGraph n) false (sBig xy) (ωBig xy) v)) ^ 2) / (τ * m) ^ 2 := by
        intro xy; dsimp [E2]; rw [div_pow, mul_div_assoc]
      simp_rw [hrew, ← Finset.sum_div]
      rw [hmarg_R (fun s ω => (∑ v ∈ BigBdry, Y (s v) (execFin (torusGraph n) false s ω v)) ^ 2)]
      congr 1
      unfold clockExp torusWeight; simp_rw [Finset.mul_sum, mul_assoc]
    rw [hE2]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (hvar_n BigBdry).trans ?_
    have hcard_bdry : (BigBdry.card : ℝ) ≤ 10 * m * ((L : ℝ) + 1) := by
      have hInt : IntSetBig.card = 4 * (intSquare n L).card := by
        dsimp [IntSetBig]
        rw [Finset.card_image_of_injective _ (bigMap_injective n), Finset.card_product,
            Finset.card_univ, Fintype.card_fin]
      have hsub := card_compl_intSquare_le n L
      have hd_tot : (intSquare n L).card + (Finset.univ \ intSquare n L).card = ((n + 3) / 2) ^ 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (intSquare n L))
        have h2 : (Finset.univ : Finset (Fin ((n + 3) / 2) × Fin ((n + 3) / 2))).card = ((n + 3) / 2) ^ 2 := by
          simp [Fintype.card_prod, Fintype.card_fin, sq]
        omega
      have hBig_tot : BigBdry.card + IntSetBig.card = (n + 3) ^ 2 := by
        have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ IntSetBig)
        have h2 : (Finset.univ : Finset (Site n)).card = (n + 3) ^ 2 := by
          simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
        dsimp [BigBdry]; omega
      have hnat : BigBdry.card ≤ 10 * (n + 3) * (L + 1) := by
        have hrem : (n + 3) ^ 2 ≤ 4 * ((n + 3) / 2) ^ 2 + 2 * (n + 3) := by
          have : n + 3 ≤ 2 * ((n + 3) / 2) + 1 := by omega
          nlinarith
        have h2d : 2 * ((n + 3) / 2) ≤ n + 3 := by omega
        nlinarith
      simpa [m] using (Nat.cast_le (α := ℝ)).mpr hnat
    nlinarith
  · exact four_block_E3_bound Y hM_pos hτ n L hp0.le hp1 K hvar_half
  · -- Term 4: Scale term `E[E4^2] ≤ (2*b/m - 1)^2 * (4 * (M_var * b^2 + 1) / (τ * b)^2)`!
    have hE4_pt : ∀ xy, (E4 xy) ^ 2 ≤
        (2 * b / m - 1) ^ 2 * ∑ j : Fin 4, (Usmall j xy) ^ 2 := by
      intro xy
      dsimp [E4, Uavg]
      rw [mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hcs := sq_sum_le_card_mul_sum_sq' (Finset.univ : Finset (Fin 4)) (fun j => Usmall j xy)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hcs
      nlinarith
    calc
      ∑ xy, W xy * (E4 xy) ^ 2
          ≤ ∑ xy, W xy * ((2 * b / m - 1) ^ 2 * ∑ j : Fin 4, (Usmall j xy) ^ 2) := by
            apply Finset.sum_le_sum; intro xy _
            exact mul_le_mul_of_nonneg_left (hE4_pt xy) (hW_nn xy)
      _ = (2 * b / m - 1) ^ 2 * ∑ j : Fin 4, ∑ xy, W xy * (Usmall j xy) ^ 2 := by
            simp_rw [mul_left_comm (W _) ((2 * b / m - 1) ^ 2), ← Finset.mul_sum]
            congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ (2 * b / m - 1) ^ 2 * ∑ _j : Fin 4, ((M_var * b ^ 2 + 1) / (τ * b) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            apply Finset.sum_le_sum; intro j _
            rw [four_block_marginal_j n p K j (fun x => (Ssmall x.1 (execFin (torusGraph (n / 2)) false x.1 x.2) / (τ * b)) ^ 2)]
            have hce : ∑ x : Small, wS x * (Ssmall x.1 (execFin (torusGraph (n / 2)) false x.1 x.2) / (τ * b)) ^ 2 =
                clockExp (n / 2) p K (fun s r => (∑ v : Site (n / 2), Y (s v) (r v)) ^ 2) / (τ * b) ^ 2 := by
              rw [Fintype.sum_prod_type]
              unfold wS clockExp torusWeight Ssmall
              have h1 : ∀ s ω, ((Fintype.card (State (n / 2)) : ℝ)⁻¹ * clockWeight p K ω) *
                  ((∑ v : Site (n / 2), Y (s v) (execFin (torusGraph (n / 2)) false s ω v)) / (τ * b)) ^ 2 =
                  ((Fintype.card (State (n / 2)) : ℝ)⁻¹ * (clockWeight p K ω *
                    (∑ v : Site (n / 2), Y (s v) (execFin (torusGraph (n / 2)) false s ω v)) ^ 2)) / (τ * b) ^ 2 :=
                fun s ω => by ring
              simp_rw [h1, ← Finset.sum_div, ← Finset.mul_sum]
            rw [hce]
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hcard_b : ((Finset.univ : Finset (Site (n / 2))).card : ℝ) = b ^ 2 := by
              simp [Site, b, Fintype.card_prod, Fintype.card_fin, sq]
            have hv := hvar_half Finset.univ
            rwa [hcard_b] at hv
      _ = (2 * b / m - 1) ^ 2 * (4 * (M_var * b ^ 2 + 1) / (τ * b) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **4-BLOCK CHARACTERISTIC FUNCTION SUBDIVISION** for ANY bounded antisymmetric single-site
observable `Y` with linear variance lower bound! -/
theorem four_block_charFun_tendsto (hloc : LocalApproxSpec)
    (Y : Bool → Bool → ℝ) (hbd : ∀ a b, |Y a b| ≤ 1) (hanti : ∀ a b, Y (!a) (!b) = -Y a b)
    {c_lb : ℝ} (hc_lb : 0 < c_lb)
    (hlb : ∀ n : ℕ, 3 ≤ n →
      c_lb * ((n + 3 : ℝ) ^ 2) ≤ torusExp n (fun s t => (∑ v : Site n, Y (s v) (t v)) ^ 2)) :
    let S (n : ℕ) (s r : State n) : ℝ := ∑ v : Site n, Y (s v) (r v)
    let σ (n : ℕ) : ℝ := Real.sqrt (torusExp n (fun s r => (S n s r) ^ 2))
    ∃ τ : ℝ, 0 < τ ∧
      Tendsto (fun n => σ n / (n + 3 : ℝ)) atTop (𝓝 τ) ∧
      ∀ t : ℝ, Tendsto (fun n =>
        torusCharFun n (fun s r => S n s r / σ n) t -
        (torusCharFun (n / 2) (fun s r => S (n / 2) s r / σ (n / 2)) (t / 2)) ^ 4)
        atTop (𝓝 0) := by
  intro S σ
  obtain ⟨M_var, hM_pos, hvar⟩ := subset_var_bound hloc Y hbd hanti
  obtain ⟨τ, hτ, hvar_lim⟩ := var_limit_exists hloc Y hbd hanti hc_lb hlb
  have hσ_lim : Tendsto (fun n => σ n / (n + 3 : ℝ)) atTop (𝓝 τ) := by
    have h1 := (Real.continuous_sqrt.tendsto (τ ^ 2)).comp hvar_lim
    rw [Real.sqrt_sq hτ.le] at h1
    refine h1.congr (fun n => ?_)
    dsimp [σ, S]
    rw [Real.sqrt_div (by
      unfold torusExp
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))))),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n + 3 : ℝ))]
  refine ⟨τ, hτ, hσ_lim, fun t => ?_⟩
  -- Step 1: Show `torusCharFun n (S / (τ*m)) t - (torusCharFun (n/2) (S / (τ*b)) (t/2))^4 → 0`
  have hfixed_scale : Tendsto (fun n =>
      torusCharFun n (fun s r => S n s r / (τ * (n + 3 : ℝ))) t -
      (torusCharFun (n / 2) (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)) ^ 4)
      atTop (𝓝 0) := by
    -- Pick `L(n) = Nat.ceil ((4 / hloc.c) * Real.log (n + 3 : ℝ))`
    let Ln : ℕ → ℕ := fun n => Nat.ceil ((4 / hloc.c) * Real.log (n + 3 : ℝ))
    have hLn_log : Tendsto (fun n : ℕ => ((Ln n : ℝ) + 1) / (n + 3 : ℝ)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun n : ℕ => Real.log (n + 3 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa [pow_one, one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hcomp : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact h0.comp hcomp
      have hinv : Tendsto (fun n : ℕ => (2 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa using tendsto_const_nhds.div_atTop hcomp
      refine squeeze_zero (fun n => by positivity) (fun n => ?_)
        (by simpa using (hlog.const_mul (4 / hloc.c)).add hinv)
      have hle : (Ln n : ℝ) ≤ (4 / hloc.c) * Real.log (n + 3 : ℝ) + 1 := by
        have hnn : 0 ≤ (4 / hloc.c) * Real.log (n + 3 : ℝ) := by
          have : (1 : ℝ) ≤ (n + 3 : ℝ) := by linarith
          exact mul_nonneg (by have := hloc.hc; positivity) (Real.log_nonneg this)
        exact (Nat.ceil_lt_add_one hnn).le
      have hdiv : ((Ln n : ℝ) + 1) / (n + 3 : ℝ) ≤
          ((4 / hloc.c) * Real.log (n + 3 : ℝ) + 2) / (n + 3 : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      refine hdiv.trans_eq ?_; ring
    have h4L_ev : ∀ᶠ n in atTop, 4 * Ln n + 4 ≤ n / 2 + 3 := by
      have hlt := hLn_log.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))
      filter_upwards [hlt, eventually_ge_atTop 100] with n hn h100
      have hm : (0 : ℝ) < (n + 3 : ℝ) := by positivity
      have h1 : ((Ln n : ℝ) + 1) < (n + 3 : ℝ) / 16 := by
        have := (div_lt_iff₀ hm).mp hn; linarith
      have h2 : (4 * Ln n + 4 : ℝ) < (n + 3 : ℝ) / 4 := by linarith
      have h3 : (4 * Ln n + 4 : ℕ) < n / 2 + 3 := by
        have hcast : ((4 * Ln n + 4 : ℕ) : ℝ) < ((n / 2 + 3 : ℕ) : ℝ) := by
          have hn2 : (n + 3 : ℝ) / 4 ≤ ((n / 2 + 3 : ℕ) : ℝ) := by
            have : n + 3 ≤ 4 * (n / 2 + 3) := by omega
            have hr : (n + 3 : ℝ) ≤ 4 * ((n / 2 + 3 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have h4c : ((4 * Ln n + 4 : ℕ) : ℝ) = 4 * (Ln n : ℝ) + 4 := by push_cast; ring
          linarith
        exact_mod_cast hcast
      omega
    -- Bound on `torusCharFun` error for all large `n`:
    have hrad_lim : Tendsto (fun n : ℕ =>
        let m : ℝ := (n + 3 : ℝ)
        let b : ℝ := ((n / 2 : ℕ) : ℝ) + 3
        |t| * Real.sqrt (
          4 * ((8 * hloc.C / τ ^ 2) * m ^ 2 * Real.exp (-hloc.c * (Ln n : ℝ)) +
               (M_var * (10 * m * ((Ln n : ℝ) + 1)) + 1) / (τ * m) ^ 2 +
               16 * ((M_var * (4 * b * ((Ln n : ℝ) + 1)) + 1) / (τ * m) ^ 2) +
               ((2 * b / m - 1) ^ 2) * (4 * (M_var * b ^ 2 + 1) / (τ * b) ^ 2)))) atTop (𝓝 0) := by
      have hm_atTop : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hinv_m : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hm_atTop
      have hinv_m2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ) ^ 2) atTop (𝓝 0) := by
        simpa [one_div, sq] using hinv_m.mul hinv_m
      -- Term A: `m^2 * exp(-c * Ln n) ≤ 1 / m^2 → 0`
      have hA : Tendsto (fun n : ℕ => (8 * hloc.C / τ ^ 2) * (n + 3 : ℝ) ^ 2 * Real.exp (-hloc.c * (Ln n : ℝ)))
          atTop (𝓝 0) := by
        refine squeeze_zero (fun n => by have := hloc.hC; positivity) (fun n => ?_)
          (by simpa [one_div] using hinv_m2.const_mul (8 * hloc.C / τ ^ 2))
        have hLn_ge : (4 / hloc.c) * Real.log (n + 3 : ℝ) ≤ (Ln n : ℝ) := Nat.le_ceil _
        have hexp : Real.exp (-hloc.c * (Ln n : ℝ)) ≤ ((n + 3 : ℝ) ^ 4)⁻¹ := by
          have hm : (0 : ℝ) < (n + 3 : ℝ) := by positivity
          calc Real.exp (-hloc.c * (Ln n : ℝ))
              ≤ Real.exp (-((4 : ℕ) * Real.log (n + 3 : ℝ))) := by
                apply Real.exp_le_exp.mpr
                have := hloc.hc
                have hmul := mul_le_mul_of_nonneg_left hLn_ge this.le
                have heq : hloc.c * (4 / hloc.c * Real.log (n + 3 : ℝ)) = 4 * Real.log (n + 3 : ℝ) := by
                  field_simp [this.ne']
                push_cast; linarith
            _ = ((Real.exp (Real.log (n + 3 : ℝ))) ^ 4)⁻¹ := by
                rw [Real.exp_neg, Real.exp_nat_mul]
            _ = ((n + 3 : ℝ) ^ 4)⁻¹ := by rw [Real.exp_log hm]
        have hm : (0 : ℝ) < (n + 3 : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hexp (by have := hloc.hC; positivity : 0 ≤ (8 * hloc.C / τ ^ 2) * (n + 3 : ℝ) ^ 2)
        refine hmul.trans_eq ?_
        field_simp [hm.ne']
      -- Term B: `(M_var * 10 * m * (Ln + 1) + 1) / (τ * m)^2 → 0`
      have hB : Tendsto (fun n : ℕ =>
          (M_var * (10 * (n + 3 : ℝ) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2) atTop (𝓝 0) := by
        have hrew : ∀ n : ℕ,
            (M_var * (10 * (n + 3 : ℝ) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2 =
            (10 * M_var / τ ^ 2) * (((Ln n : ℝ) + 1) / (n + 3 : ℝ)) +
            (1 / τ ^ 2) * (1 / (n + 3 : ℝ) ^ 2) := fun n => by
          have hm : (n + 3 : ℝ) ≠ 0 := by positivity
          field_simp [hm, hτ.ne']
        simp_rw [hrew]
        simpa only [add_zero, mul_zero] using (hLn_log.const_mul (10 * M_var / τ ^ 2)).add (hinv_m2.const_mul (1 / τ ^ 2))
      -- Term C: `16 * ((M_var * 4 * b * (Ln + 1) + 1) / (τ * m)^2) → 0` (use `b ≤ m`)
      have hC : Tendsto (fun n : ℕ =>
          16 * ((M_var * (4 * (((n / 2 : ℕ) : ℝ) + 3) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2)) atTop (𝓝 0) := by
        have hupper : Tendsto (fun n : ℕ =>
            (64 * M_var / τ ^ 2) * (((Ln n : ℝ) + 1) / (n + 3 : ℝ)) +
            (16 / τ ^ 2) * (1 / (n + 3 : ℝ) ^ 2)) atTop (𝓝 0) := by
          simpa only [add_zero, mul_zero] using (hLn_log.const_mul (64 * M_var / τ ^ 2)).add (hinv_m2.const_mul (16 / τ ^ 2))
        refine squeeze_zero (fun n => by positivity) (fun n => ?_) hupper
        have hbm : (((n / 2 : ℕ) : ℝ) + 3) ≤ (n + 3 : ℝ) := by
          have : n / 2 + 3 ≤ n + 3 := by omega
          exact_mod_cast this
        have h1 : 16 * ((M_var * (4 * (((n / 2 : ℕ) : ℝ) + 3) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2) ≤
            16 * ((M_var * (4 * (n + 3 : ℝ) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2) := by
          gcongr
        refine h1.trans_eq ?_
        have hm : (n + 3 : ℝ) ≠ 0 := by positivity
        field_simp [hm, hτ.ne']; ring
      -- Term D: `(2*b/m - 1)^2 * (4 * (M_var * b^2 + 1) / (τ * b)^2) → 0` (`|2b - m| ≤ 4`)
      have hD : Tendsto (fun n : ℕ =>
          ((2 * (((n / 2 : ℕ) : ℝ) + 3) / (n + 3 : ℝ) - 1) ^ 2) *
            (4 * (M_var * (((n / 2 : ℕ) : ℝ) + 3) ^ 2 + 1) / (τ * (((n / 2 : ℕ) : ℝ) + 3)) ^ 2)) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => by positivity) (fun n => ?_)
          (by simpa [one_div] using hinv_m2.const_mul (16 * (4 * (M_var + 1) / τ ^ 2)))
        have hbm : |2 * (((n / 2 : ℕ) : ℝ) + 3) - (n + 3 : ℝ)| ≤ 4 := by
          have h1 : 2 * (n / 2 + 3) ≤ n + 6 := by omega
          have h2 : n + 5 ≤ 2 * (n / 2 + 3) := by omega
          have hr1 : 2 * (((n / 2 : ℕ) : ℝ) + 3) ≤ (n + 3 : ℝ) + 3 := by
            have : ((2 * (n / 2 + 3) : ℕ) : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast h1
            push_cast at this; linarith
          have hr2 : (n + 3 : ℝ) + 2 ≤ 2 * (((n / 2 : ℕ) : ℝ) + 3) := by
            have : ((n + 5 : ℕ) : ℝ) ≤ ((2 * (n / 2 + 3) : ℕ) : ℝ) := by exact_mod_cast h2
            push_cast at this; linarith
          rw [abs_le]; constructor <;> linarith
        have hsq1 : (2 * (((n / 2 : ℕ) : ℝ) + 3) / (n + 3 : ℝ) - 1) ^ 2 ≤ 16 * ((n + 3 : ℝ) ^ 2)⁻¹ := by
          have hm : (n + 3 : ℝ) ≠ 0 := by positivity
          have heq : 2 * (((n / 2 : ℕ) : ℝ) + 3) / (n + 3 : ℝ) - 1 =
              (2 * (((n / 2 : ℕ) : ℝ) + 3) - (n + 3 : ℝ)) / (n + 3 : ℝ) := by field_simp [hm]
          rw [heq, div_pow]
          have hs : (2 * (((n / 2 : ℕ) : ℝ) + 3) - (n + 3 : ℝ)) ^ 2 ≤ 16 := by
            nlinarith [abs_le.mp hbm]
          have hdiv := div_le_div_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (n + 3 : ℝ) ^ 2)
          simpa [div_eq_mul_inv] using hdiv
        have hfac2 : 4 * (M_var * (((n / 2 : ℕ) : ℝ) + 3) ^ 2 + 1) / (τ * (((n / 2 : ℕ) : ℝ) + 3)) ^ 2 ≤
            4 * (M_var + 1) / τ ^ 2 := by
          have hb : (1 : ℝ) ≤ (((n / 2 : ℕ) : ℝ) + 3) := by linarith [Nat.cast_nonneg (α := ℝ) (n / 2)]
          have hb2 : (1 : ℝ) ≤ (((n / 2 : ℕ) : ℝ) + 3) ^ 2 := by nlinarith
          have hb_pos : (0 : ℝ) < (((n / 2 : ℕ) : ℝ) + 3) := by positivity
          calc
            4 * (M_var * (((n / 2 : ℕ) : ℝ) + 3) ^ 2 + 1) / (τ * (((n / 2 : ℕ) : ℝ) + 3)) ^ 2
                ≤ 4 * (M_var * (((n / 2 : ℕ) : ℝ) + 3) ^ 2 + (((n / 2 : ℕ) : ℝ) + 3) ^ 2) / (τ * (((n / 2 : ℕ) : ℝ) + 3)) ^ 2 := by
                  gcongr
            _ = 4 * (M_var + 1) / τ ^ 2 := by field_simp [hb_pos.ne', hτ.ne']
        calc
          _ ≤ (16 * ((n + 3 : ℝ) ^ 2)⁻¹) * (4 * (M_var + 1) / τ ^ 2) :=
                mul_le_mul hsq1 hfac2 (by positivity) (by positivity)
          _ = 16 * (4 * (M_var + 1) / τ ^ 2) * ((n + 3 : ℝ) ^ 2)⁻¹ := by ring
      have hsum4 := ((hA.add hB).add hC).add hD
      have h4 := (hsum4.const_mul 4)
      simp only [add_zero, mul_zero] at h4
      have hsq := (Real.continuous_sqrt.tendsto 0).comp h4
      rw [Real.sqrt_zero] at hsq
      simpa using hsq.const_mul |t|
    -- Combine `four_block_clockCharFun_bound` + `bridge_tv` (`δ → 0`)!
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h4L_ev, hrad_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with n h4L hrad
    rw [dist_zero_right]
    -- Show the norm is `≤ |t| * √(...) + δ` for `δ = ε / 2`!
    -- Choose `(p, L_blk, K)` so bridge TV error on BOTH `n` and `n/2` is `≤ ε / 10` AND `clockExp (sum^2) ≤ M_var * |A| + 1`!
    -- Specifically, pick `δ' = min (ε / 10) (1 / ((n + 3)^4 + 1))`!
    let δ' : ℝ := min (ε / 10) (1 / (((n + 3 : ℝ) ^ 4) + 1))
    have hδ' : 0 < δ' := lt_min (by positivity) (by positivity)
    obtain ⟨p, L_blk, K, hp0, hp, hp1, hKT, hK, htv, _⟩ :=
      exists_bridge_params n hloc.hp₀ hloc.hT₀ hδ'
    have hK_half : (n / 2 + 3) ^ 2 * L_blk ≤ K :=
      le_trans (Nat.mul_le_mul_right L_blk (Nat.pow_le_pow_left (by omega) 2)) hK
    have htv_half : 2 * (K : ℝ) * (((n / 2 + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
        2 * (((n / 2 + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ δ' := by
      refine le_trans ?_ htv
      have hle : (((n / 2 + 3) ^ 2 : ℕ) : ℝ) ≤ (((n + 3) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_left (by omega) 2
      have h1p : 0 ≤ (1 - p) ^ L_blk := pow_nonneg (by linarith) _
      gcongr
    -- Verify `hvar_big` for `n` and `n/2` at this `(p, K)`!
    have hvar_n : ∀ (k : ℕ), k ≤ n → ∀ (A : Finset (Site k)),
        clockExp k p K (fun s r => (∑ v ∈ A, Y (s v) (r v)) ^ 2) ≤ M_var * (A.card : ℝ) + 1 := by
      intro k hk A
      have hKk : (k + 3) ^ 2 * L_blk ≤ K :=
        le_trans (Nat.mul_le_mul_right L_blk (Nat.pow_le_pow_left (by omega) 2)) hK
      have htv_k : 2 * (K : ℝ) * (((k + 3) ^ 2 : ℕ) : ℝ) ^ 2 * p ^ 2 +
          2 * (((k + 3) ^ 2 : ℕ) : ℝ) * (1 - p) ^ L_blk ≤ δ' := by
        refine le_trans ?_ htv
        have hle : (((k + 3) ^ 2 : ℕ) : ℝ) ≤ (((n + 3) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_left (by omega) 2
        have h1p : 0 ≤ (1 - p) ^ L_blk := pow_nonneg (by linarith) _
        gcongr
      have hbd_sq : ∀ s r : State k, |(∑ v ∈ A, Y (s v) (r v)) ^ 2| ≤ ((n + 3 : ℝ) ^ 4) := by
        intro s r
        rw [abs_of_nonneg (sq_nonneg _)]
        have hsum_le : |∑ v ∈ A, Y (s v) (r v)| ≤ (n + 3 : ℝ) ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ v ∈ A, |Y (s v) (r v)| ≤ ∑ _v ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hbd _ _)
            _ = (A.card : ℝ) := by simp
            _ ≤ (Fintype.card (Site k) : ℝ) := by exact_mod_cast Finset.card_le_univ A
            _ = (k + 3 : ℝ) ^ 2 := by simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
            _ ≤ (n + 3 : ℝ) ^ 2 := by
              have : (k + 3 : ℝ) ≤ (n + 3 : ℝ) := by exact_mod_cast (by omega : k + 3 ≤ n + 3)
              nlinarith
        nlinarith [abs_le.mp hsum_le]
      have hdiff := abs_clockExp_sub_torusExp_le k hp0.le hp1 L_blk K hKk
        (fun s r => (∑ v ∈ A, Y (s v) (r v)) ^ 2) (by positivity) hbd_sq
      have hmul : ((n + 3 : ℝ) ^ 4) * δ' ≤ 1 := by
        calc ((n + 3 : ℝ) ^ 4) * δ' ≤ ((n + 3 : ℝ) ^ 4) * (1 / (((n + 3 : ℝ) ^ 4) + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ ≤ 1 := by
              rw [mul_one_div, div_le_one (by positivity)]; linarith
      have h1 := (abs_le.mp hdiff).2
      have h2 := mul_le_mul_of_nonneg_left htv_k (by positivity : (0 : ℝ) ≤ (n + 3 : ℝ) ^ 4)
      have h3 := hvar k A
      linarith
    have hbound := four_block_clockCharFun_bound hloc Y hbd hM_pos hτ n (Ln n) h4L hp0 hp hKT
      (hvar_n n le_rfl) (hvar_n (n / 2) (Nat.div_le_self n 2)) t
    have hdiff_n :
        ‖clockCharFun n p K (fun s r => S n s r / (τ * (n + 3 : ℝ))) t -
         torusCharFun n (fun s r => S n s r / (τ * (n + 3 : ℝ))) t‖ ≤ δ' :=
      (norm_clockCharFun_sub_torusCharFun_le n hp0.le hp1 L_blk K hK _ t).trans htv
    have hdiff_half :
        ‖clockCharFun (n / 2) p K (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2) -
         torusCharFun (n / 2) (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)‖ ≤ δ' :=
      (norm_clockCharFun_sub_torusCharFun_le (n / 2) hp0.le hp1 L_blk K hK_half _ (t / 2)).trans htv_half
    have hdiff_half4 :
        ‖(clockCharFun (n / 2) p K (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)) ^ 4 -
         (torusCharFun (n / 2) (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)) ^ 4‖ ≤ 4 * δ' :=
      (fourth_lipschitz_C _ _ (norm_clockCharFun_le_one _ hp0.le hp1 K _ _)
        (norm_torusCharFun_le_one _ _ _)).trans (by linarith)
    have hδ'_le : δ' ≤ ε / 10 := min_le_left _ _
    let Tn := torusCharFun n (fun s r => S n s r / (τ * (n + 3 : ℝ))) t
    let Cn := clockCharFun n p K (fun s r => S n s r / (τ * (n + 3 : ℝ))) t
    let Th := torusCharFun (n / 2) (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)
    let Ch := clockCharFun (n / 2) p K (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)
    have hsplit : Tn - Th ^ 4 = (Tn - Cn) + (Cn - Ch ^ 4) + (Ch ^ 4 - Th ^ 4) :=
      (fun a b c d : ℂ => by ring : ∀ a b c d : ℂ, a - d = (a - b) + (b - c) + (c - d)) Tn Cn (Ch ^ 4) (Th ^ 4)
    calc
      ‖Tn - Th ^ 4‖
          ≤ ‖Tn - Cn‖ + ‖Cn - Ch ^ 4‖ + ‖Ch ^ 4 - Th ^ 4‖ := by
            rw [hsplit]
            linarith [norm_add_le (Tn - Cn) (Cn - Ch ^ 4),
              norm_add_le ((Tn - Cn) + (Cn - Ch ^ 4)) (Ch ^ 4 - Th ^ 4)]
      _ = ‖Cn - Tn‖ + ‖Cn - Ch ^ 4‖ + ‖Ch ^ 4 - Th ^ 4‖ := by rw [norm_sub_rev]
      _ ≤ δ' + (|t| * Real.sqrt (
            4 * ((8 * hloc.C / τ ^ 2) * (n + 3 : ℝ) ^ 2 * Real.exp (-hloc.c * (Ln n : ℝ)) +
                 (M_var * (10 * (n + 3 : ℝ) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2 +
                 16 * ((M_var * (4 * (((n / 2 : ℕ) : ℝ) + 3) * ((Ln n : ℝ) + 1)) + 1) / (τ * (n + 3 : ℝ)) ^ 2) +
                 ((2 * (((n / 2 : ℕ) : ℝ) + 3) / (n + 3 : ℝ) - 1) ^ 2) *
                   (4 * (M_var * (((n / 2 : ℕ) : ℝ) + 3) ^ 2 + 1) / (τ * (((n / 2 : ℕ) : ℝ) + 3)) ^ 2)))) + 4 * δ' :=
            add_le_add (add_le_add hdiff_n hbound) hdiff_half4
      _ < ε := by linarith
  -- Step 2: Replace fixed scale `τ * (n + 3)` by actual standard deviation `σ n`!
  have hscale_diff : ∀ u : ℝ, Tendsto (fun n : ℕ =>
      torusCharFun n (fun s r => S n s r / σ n) u -
      torusCharFun n (fun s r => S n s r / (τ * (n + 3 : ℝ))) u) atTop (𝓝 0) := by
    intro u
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hratio : Tendsto (fun n : ℕ => |u| * |1 - σ n / (τ * (n + 3 : ℝ))|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => σ n / (τ * (n + 3 : ℝ))) atTop (𝓝 1) := by
        have hdiv := hσ_lim.div_const τ
        rw [div_self hτ.ne'] at hdiv
        refine hdiv.congr (fun n => ?_)
        rw [div_div, mul_comm (n + 3 : ℝ) τ]
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
      rw [sub_self] at h2
      have h3 := h2.abs
      rw [abs_zero] at h3
      simpa using h3.const_mul |u|
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hratio
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hvar_pos : 0 < torusExp n (fun s r => (S n s r) ^ 2) :=
      lt_of_lt_of_le (by positivity) (hlb n hn)
    have hσ_pos : 0 < σ n := Real.sqrt_pos.mpr hvar_pos
    have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    refine (norm_torusCharFun_sub_le_L2 n _ _ u).trans_eq ?_
    have hsq_eq : torusExp n (fun s r => (S n s r / σ n - S n s r / (τ * (n + 3 : ℝ))) ^ 2) =
        (1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 := by
      have hpt : ∀ s r : State n,
          (S n s r / σ n - S n s r / (τ * (n + 3 : ℝ))) ^ 2 =
          ((1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 / (σ n) ^ 2) * (S n s r) ^ 2 := by
        intro s r
        have hlin : S n s r / σ n - S n s r / (τ * (n + 3 : ℝ)) =
            ((1 - σ n / (τ * (n + 3 : ℝ))) / σ n) * S n s r := by
          field_simp [hσ_pos.ne', hτ.ne', hm_pos.ne']
        rw [hlin, mul_pow, div_pow]
      simp_rw [hpt]
      have hpull : torusExp n (fun s r => ((1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 / (σ n) ^ 2) * (S n s r) ^ 2) =
          ((1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 / (σ n) ^ 2) * torusExp n (fun s r => (S n s r) ^ 2) := by
        unfold torusExp
        have hi : ∀ s : State n,
            ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal *
              (((1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 / (σ n) ^ 2) * (S n s r) ^ 2) =
            ((1 - σ n / (τ * (n + 3 : ℝ))) ^ 2 / (σ n) ^ 2) *
              ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * (S n s r) ^ 2 := fun s => by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        simp_rw [hi, ← Finset.mul_sum]; ring
      rw [hpull]
      have hσsq : (σ n) ^ 2 = torusExp n (fun s r => (S n s r) ^ 2) := Real.sq_sqrt hvar_pos.le
      rw [← hσsq, div_mul_cancel₀ _ (pow_ne_zero 2 hσ_pos.ne')]
    rw [hsq_eq, Real.sqrt_sq_eq_abs]
  have hdiv2 : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    Filter.tendsto_atTop.mpr (fun b => Filter.eventually_atTop.mpr ⟨2 * b, fun n hn => by omega⟩)
  have hscale_half4 : Tendsto (fun n : ℕ =>
      (torusCharFun (n / 2) (fun s r => S (n / 2) s r / (τ * (((n / 2 : ℕ) : ℝ) + 3))) (t / 2)) ^ 4 -
      (torusCharFun (n / 2) (fun s r => S (n / 2) s r / σ (n / 2)) (t / 2)) ^ 4) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := ((tendsto_zero_iff_norm_tendsto_zero.mp ((hscale_diff (t / 2)).comp hdiv2)).const_mul 4)
    rw [mul_zero] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    refine (fourth_lipschitz_C _ _ (norm_torusCharFun_le_one _ _ _) (norm_torusCharFun_le_one _ _ _)).trans_eq ?_
    dsimp [Function.comp]
    rw [norm_sub_rev]
  have hcomb := ((hscale_diff t).add hfixed_scale).add hscale_half4
  simp only [add_zero] at hcomb
  refine hcomb.congr (fun n => ?_)
  ring

/-! ## 5. Connection to `MeasureTheory.charFun` and `H1` for `countLaw` -/

lemma charFun_countLaw_map (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    MeasureTheory.charFun ((countLaw n).map g) t =
      torusCharFun n (fun _ r => g (ones r : ℝ)) t := by
  have : IsProbabilityMeasure (countLaw n) := by
    unfold countLaw; infer_instance
  rw [MeasureTheory.charFun_apply_real,
      integral_map hg.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) _)]
  have hcos_intR : Integrable (fun y : ℝ => Real.cos (t * g y)) (countLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hsin_intR : Integrable (fun y : ℝ => Real.sin (t * g y)) (countLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hcos_int : Integrable (fun y : ℝ => (Real.cos (t * g y) : ℂ)) (countLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hsin_int : Integrable (fun y : ℝ => (Real.sin (t * g y) : ℂ) * Complex.I) (countLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact Real.abs_sin_le_one _
  have hexp : ∀ y : ℝ, Complex.exp ((t : ℂ) * (g y : ℂ) * Complex.I) =
      (Real.cos (t * g y) : ℂ) + (Real.sin (t * g y) : ℂ) * Complex.I := fun y => by
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp' : ∀ y : ℝ, Complex.exp (((t * g y : ℝ) : ℂ) * Complex.I) =
      (Real.cos (t * g y) : ℂ) + (Real.sin (t * g y) : ℂ) * Complex.I := fun y => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos_c : ∫ y : ℝ, (Real.cos (t * g y) : ℂ) ∂countLaw n =
      ((∫ y : ℝ, Real.cos (t * g y) ∂countLaw n : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hcos_intR
  have hsin_c : ∫ y : ℝ, (Real.sin (t * g y) : ℂ) ∂countLaw n =
      ((∫ y : ℝ, Real.sin (t * g y) ∂countLaw n : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hsin_intR
  simp_rw [hexp]
  rw [integral_add hcos_int hsin_int, integral_mul_const,
      hcos_c, hsin_c,
      integral_countLaw n (fun y => Real.cos (t * g y)),
      integral_countLaw n (fun y => Real.sin (t * g y))]
  unfold torusCharFun
  have hterm : ∀ s r : State n,
      ((run ((n + 3) ^ 2) s r).toReal : ℂ) * Complex.exp (((t * g (ones r : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((run ((n + 3) ^ 2) s r).toReal * Real.cos (t * g (ones r : ℝ)) : ℝ) : ℂ) +
      (((run ((n + 3) ^ 2) s r).toReal * Real.sin (t * g (ones r : ℝ)) : ℝ) : ℂ) * Complex.I := by
    intro s r; rw [hexp']; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast
  ring

/-- **`H1` FOR `countLaw`**: 4-block characteristic function subdivision for standardized `countLaw n`! -/
theorem H1_countLaw (hloc : LocalApproxSpec) :
    let ν := fun n =>
      let μ := countLaw n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
      μ.map (fun y : ℝ => (y - m) / σ)
    ∀ t : ℝ, Tendsto (fun n =>
      MeasureTheory.charFun (ν n) t -
      (MeasureTheory.charFun (ν (n / 2)) (t / 2)) ^ 4) atTop (𝓝 0) := by
  intro ν t
  have hbd : ∀ a b, |obsCount a b| ≤ 1 := by
    intro a b; cases b <;> (simp [obsCount]; try norm_num)
  have hanti : ∀ a b, obsCount (!a) (!b) = -obsCount a b := by
    intro a b; cases b <;> simp [obsCount]
  have hlb : ∀ n : ℕ, 3 ≤ n →
      (1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2) ≤
        torusExp n (fun s r => (∑ v : Site n, obsCount (s v) (r v)) ^ 2) := by
    intro n hn
    have hrew : (fun s r : State n => (∑ v : Site n, obsCount (s v) (r v)) ^ 2) =
        (fun _ r : State n => ((ones r : ℝ) - ((n + 3) ^ 2 : ℝ) / 2) ^ 2) := by
      ext s r; rw [sum_obsCount_eq]
    rw [hrew]
    exact variance_count_lower_bound n hn
  obtain ⟨τ, _, _, hlim⟩ := four_block_charFun_tendsto hloc obsCount hbd hanti
    (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ 41) hlb
  have hcf_eq : ∀ (n : ℕ) (u : ℝ),
      MeasureTheory.charFun (ν n) u =
        torusCharFun n (fun s r =>
          (∑ v : Site n, obsCount (s v) (r v)) /
            Real.sqrt (torusExp n (fun s r => (∑ v : Site n, obsCount (s v) (r v)) ^ 2))) u := by
    intro n u
    dsimp only [ν]
    have hm_eq : ∫ y : ℝ, y ∂countLaw n = ((n + 3) ^ 2 : ℝ) / 2 := integral_countLaw_id n
    have hvar_eq : ∫ y : ℝ, (y - ∫ z : ℝ, z ∂countLaw n) ^ 2 ∂countLaw n =
        torusExp n (fun s r => (∑ v : Site n, obsCount (s v) (r v)) ^ 2) := by
      rw [hm_eq, integral_countLaw]
      unfold torusExp
      congr 1; apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro r _
      dsimp only
      rw [sum_obsCount_eq]
    rw [charFun_countLaw_map n _ (by fun_prop) u, hvar_eq, hm_eq]
    unfold torusCharFun
    congr 1; apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro r _
    dsimp only
    rw [sum_obsCount_eq]
  simpa only [hcf_eq] using hlim t

end MO270761


/-!
# Module 4C: Ratio-Law Linearization & Full `H1` Theorem (`H1_ratioLaw` and `H1_both`)

Parametric on `hloc : LocalApproxSpec` (proved in `Locality.lean`), this module proves:
1. Conditional expectation `ratioExp` and characteristic function `ratioCharFun` on `nonemptyStarts n`,
   with `ratioExp n g ≤ 2 * torusExp n g` (for `g ≥ 0`) and `‖ratioCharFun - torusCharFun‖ ≤ 2 / 2^N`.
2. `L^2` linearization: `ratioExp n ((m * (R - 1) - 2 * D / m)^2) → 0` using `hoeffding_ones_sqrt`
   and `subset_var_bound` for `obsDiff`.
3. Asymptotic mean & variance of `ratioLaw`: `m * (μ_R - 1) → 0`, `m * σ_R → 2 * τ_D > 0`, and
   `ratioExp n (((R - μ_R) / σ_R - D / (τ_D * m))^2) → 0`.
4. `H1_ratioLaw` and the combined theorem `H1_both` matching `OMA.R_mo_270761_R2.H1`.
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter BigOperators Topology
open OMA.S_mo_270761

/-! ## 1. Conditional expectation & characteristic function on `nonemptyStarts n` -/

lemma nonemptyStarts_eq_erase (n : ℕ) :
    nonemptyStarts n = Finset.univ.erase (fun _ : Site n => false) := by
  ext s
  simp only [nonemptyStarts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  constructor
  · intro h heq
    subst heq
    simp [ones] at h
  · intro hne
    have hex : ∃ v : Site n, s v = true := by
      by_contra hall
      push Not at hall
      apply hne
      ext v
      cases hv : s v
      · rfl
      · exact absurd hv (hall v)
    obtain ⟨v, hv⟩ := hex
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩

lemma card_nonemptyStarts_add_one (n : ℕ) :
    (nonemptyStarts n).card + 1 = Fintype.card (State n) := by
  rw [nonemptyStarts_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hpos : 0 < Fintype.card (State n) := Fintype.card_pos
  omega

lemma card_state_ge_512 (n : ℕ) : 512 ≤ Fintype.card (State n) := by
  have hcard : Fintype.card (State n) = 2 ^ ((n + 3) ^ 2) := by
    simp [State, Site, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, sq]
  rw [hcard]
  have h9 : 9 ≤ (n + 3) ^ 2 := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ (n + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 512 = 2 ^ 9 := by norm_num
    _ ≤ 2 ^ ((n + 3) ^ 2) := Nat.pow_le_pow_right (by norm_num) h9

lemma card_nonemptyStarts_pos (n : ℕ) : 0 < (nonemptyStarts n).card := by
  have h1 := card_nonemptyStarts_add_one n
  have h2 := card_state_ge_512 n
  omega

/-- Expectation over `(s, t)` with `s ~ Uniform(nonemptyStarts n)` and `t ~ run (n+3)^2 s`. -/
noncomputable def ratioExp (n : ℕ) (g : State n → State n → ℝ) : ℝ :=
  ((nonemptyStarts n).card : ℝ)⁻¹ *
    ∑ s ∈ nonemptyStarts n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t

/-- Characteristic function over `(s, t)` with `s ~ Uniform(nonemptyStarts n)`. -/
noncomputable def ratioCharFun (n : ℕ) (g : State n → State n → ℝ) (t : ℝ) : ℂ :=
  ((nonemptyStarts n).card : ℂ)⁻¹ *
    ∑ s ∈ nonemptyStarts n, ∑ r : State n,
      ((run ((n + 3) ^ 2) s r).toReal : ℂ) * Complex.exp (((t * g s r : ℝ) : ℂ) * Complex.I)

lemma ratioExp_nonneg (n : ℕ) (g : State n → State n → ℝ) (hg : ∀ s t, 0 ≤ g s t) :
    0 ≤ ratioExp n g := by
  unfold ratioExp
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun t _ =>
      mul_nonneg ENNReal.toReal_nonneg (hg s t))))

lemma ratioExp_const (n : ℕ) (c : ℝ) : ratioExp n (fun _ _ => c) = c := by
  unfold ratioExp
  have hrun_sum : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := by
    intro s
    have hts := (run ((n + 3) ^ 2) s).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
  have hinner : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * c = c := fun s => by
    rw [← Finset.sum_mul, hrun_sum s, one_mul]
  simp_rw [hinner, Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by exact_mod_cast card_nonemptyStarts_pos n
  exact inv_mul_cancel_left₀ hpos.ne' c

lemma ratioExp_add (n : ℕ) (g₁ g₂ : State n → State n → ℝ) :
    ratioExp n (fun s t => g₁ s t + g₂ s t) = ratioExp n g₁ + ratioExp n g₂ := by
  unfold ratioExp
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]

lemma ratioExp_sub (n : ℕ) (g₁ g₂ : State n → State n → ℝ) :
    ratioExp n (fun s t => g₁ s t - g₂ s t) = ratioExp n g₁ - ratioExp n g₂ := by
  unfold ratioExp
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]

lemma ratioExp_const_mul (n : ℕ) (c : ℝ) (g : State n → State n → ℝ) :
    ratioExp n (fun s t => c * g s t) = c * ratioExp n g := by
  unfold ratioExp
  have h1 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * (c * g s t) =
      c * ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t := fun s => by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
  simp_rw [h1, ← Finset.mul_sum]; ring

lemma ratioExp_mono (n : ℕ) {g₁ g₂ : State n → State n → ℝ}
    (h : ∀ s ∈ nonemptyStarts n, ∀ t : State n, g₁ s t ≤ g₂ s t) :
    ratioExp n g₁ ≤ ratioExp n g₂ := by
  unfold ratioExp
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_le_sum; intro s hs
  apply Finset.sum_le_sum; intro t _
  exact mul_le_mul_of_nonneg_left (h s hs t) ENNReal.toReal_nonneg

lemma ratioExp_le_two_mul_torusExp (n : ℕ) (g : State n → State n → ℝ)
    (hg : ∀ s t, 0 ≤ g s t) :
    ratioExp n g ≤ 2 * torusExp n g := by
  unfold ratioExp torusExp
  have hM' : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
    exact_mod_cast card_nonemptyStarts_pos n
  have hM : (0 : ℝ) < (Fintype.card (State n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := State n)
  have hinv : ((nonemptyStarts n).card : ℝ)⁻¹ ≤ 2 * (Fintype.card (State n) : ℝ)⁻¹ := by
    have hnat : Fintype.card (State n) ≤ 2 * (nonemptyStarts n).card := by
      have h1 := card_nonemptyStarts_add_one n
      have h2 := card_nonemptyStarts_pos n
      omega
    have hr : (Fintype.card (State n) : ℝ) ≤ 2 * ((nonemptyStarts n).card : ℝ) := by
      exact_mod_cast hnat
    rw [inv_le_comm₀ hM' (by positivity)]
    have : (2 * (Fintype.card (State n) : ℝ)⁻¹)⁻¹ = (Fintype.card (State n) : ℝ) / 2 := by
      rw [mul_inv, inv_inv]; ring
    rw [this]; linarith
  have hsum_le :
      ∑ s ∈ nonemptyStarts n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t ≤
      ∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro s
    exact Finset.sum_nonneg (fun t _ => mul_nonneg ENNReal.toReal_nonneg (hg s t))
  have hsum_nn : 0 ≤ ∑ s ∈ nonemptyStarts n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t :=
    Finset.sum_nonneg (fun s _ => Finset.sum_nonneg (fun t _ => mul_nonneg ENNReal.toReal_nonneg (hg s t)))
  calc
    ((nonemptyStarts n).card : ℝ)⁻¹ * ∑ s ∈ nonemptyStarts n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t
        ≤ (2 * (Fintype.card (State n) : ℝ)⁻¹) *
            ∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t :=
          mul_le_mul hinv hsum_le hsum_nn (by positivity)
    _ = 2 * ((Fintype.card (State n) : ℝ)⁻¹ *
          ∑ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t) := by ring

lemma abs_ratioExp_sub_torusExp_le (n : ℕ) (g : State n → State n → ℝ)
    {B : ℝ} (_hB : 0 ≤ B) (hbd : ∀ s t, |g s t| ≤ B) :
    |ratioExp n g - torusExp n g| ≤ 2 * B / (Fintype.card (State n) : ℝ) := by
  let s₀ : State n := fun _ => false
  let M : ℝ := (Fintype.card (State n) : ℝ)
  let M' : ℝ := ((nonemptyStarts n).card : ℝ)
  have hM_pos : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos (α := State n)
  have hM'_pos : 0 < M' := by dsimp [M']; exact_mod_cast card_nonemptyStarts_pos n
  have hMM' : M' + 1 = M := by dsimp [M, M']; exact_mod_cast card_nonemptyStarts_add_one n
  let F (s : State n) : ℝ := ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * g s t
  have hF_bd : ∀ s : State n, |F s| ≤ B := by
    intro s
    have hrun_sum : ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := by
      have hts := (run ((n + 3) ^ 2) s).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
    calc
      |F s| ≤ ∑ t : State n, |(run ((n + 3) ^ 2) s t).toReal * g s t| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * B := by
            apply Finset.sum_le_sum; intro t _
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hbd s t) ENNReal.toReal_nonneg
      _ = B := by rw [← Finset.sum_mul, hrun_sum, one_mul]
  let A : ℝ := ∑ s ∈ nonemptyStarts n, F s
  have hA_bd : |A| ≤ M' * B := by
    calc |A| ≤ ∑ s ∈ nonemptyStarts n, |F s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ nonemptyStarts n, B := Finset.sum_le_sum (fun s _ => hF_bd s)
      _ = M' * B := by simp [M']
  have hsum_all : ∑ s : State n, F s = A + F s₀ := by
    dsimp [A]
    rw [nonemptyStarts_eq_erase]
    have h := Finset.add_sum_erase (Finset.univ : Finset (State n)) F (Finset.mem_univ s₀)
    linarith
  have hdiff : ratioExp n g - torusExp n g = (M' * M)⁻¹ * A - M⁻¹ * F s₀ := by
    change M'⁻¹ * A - M⁻¹ * (∑ s : State n, F s) = (M' * M)⁻¹ * A - M⁻¹ * F s₀
    rw [hsum_all]
    have hsub : M'⁻¹ - M⁻¹ = (M' * M)⁻¹ := by
      field_simp [hM_pos.ne', hM'_pos.ne']; linarith
    calc M'⁻¹ * A - M⁻¹ * (A + F s₀) = (M'⁻¹ - M⁻¹) * A - M⁻¹ * F s₀ := by ring
      _ = (M' * M)⁻¹ * A - M⁻¹ * F s₀ := by rw [hsub]
  rw [hdiff]
  have hM1_nn : 0 ≤ (M' * M)⁻¹ := inv_nonneg.mpr (mul_nonneg hM'_pos.le hM_pos.le)
  have hM2_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr hM_pos.le
  have hcal : ∀ x y z : ℝ, x ≠ 0 → y ≠ 0 → (x * y)⁻¹ * (x * z) + y⁻¹ * z = 2 * z / y :=
    fun x y z hx hy => by field_simp [hx, hy]; ring
  calc
    |(M' * M)⁻¹ * A - M⁻¹ * F s₀|
        ≤ |(M' * M)⁻¹ * A| + |M⁻¹ * F s₀| := abs_sub _ _
    _ = (M' * M)⁻¹ * |A| + M⁻¹ * |F s₀| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hM1_nn, abs_of_nonneg hM2_nn]
    _ ≤ (M' * M)⁻¹ * (M' * B) + M⁻¹ * B :=
          add_le_add (mul_le_mul_of_nonneg_left hA_bd hM1_nn)
            (mul_le_mul_of_nonneg_left (hF_bd s₀) hM2_nn)
    _ = 2 * B / M := hcal M' M B hM'_pos.ne' hM_pos.ne'

lemma norm_ratioCharFun_sub_torusCharFun_le (n : ℕ) (g : State n → State n → ℝ) (t : ℝ) :
    ‖ratioCharFun n g t - torusCharFun n g t‖ ≤ 2 / (Fintype.card (State n) : ℝ) := by
  let s₀ : State n := fun _ => false
  let M : ℝ := (Fintype.card (State n) : ℝ)
  let M' : ℝ := ((nonemptyStarts n).card : ℝ)
  have hM_pos : 0 < M := by dsimp [M]; exact_mod_cast Fintype.card_pos (α := State n)
  have hM'_pos : 0 < M' := by dsimp [M']; exact_mod_cast card_nonemptyStarts_pos n
  have hMM' : M' + 1 = M := by dsimp [M, M']; exact_mod_cast card_nonemptyStarts_add_one n
  let F (s : State n) : ℂ :=
    ∑ r : State n, ((run ((n + 3) ^ 2) s r).toReal : ℂ) *
      Complex.exp (((t * g s r : ℝ) : ℂ) * Complex.I)
  have hF_bd : ∀ s : State n, ‖F s‖ ≤ 1 := by
    intro s
    have hrun_sum : ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal = 1 := by
      have hts := (run ((n + 3) ^ 2) s).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun r _ => PMF.apply_ne_top _ r), hts, ENNReal.toReal_one]
    calc
      ‖F s‖ ≤ ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ENNReal.toReal_nonneg, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ = 1 := hrun_sum
  let A : ℂ := ∑ s ∈ nonemptyStarts n, F s
  have hA_bd : ‖A‖ ≤ M' := by
    calc ‖A‖ ≤ ∑ s ∈ nonemptyStarts n, ‖F s‖ := norm_sum_le _ _
      _ ≤ ∑ _s ∈ nonemptyStarts n, (1 : ℝ) := Finset.sum_le_sum (fun s _ => hF_bd s)
      _ = M' := by simp [M']
  have hsum_all : ∑ s : State n, F s = A + F s₀ := by
    dsimp [A]
    rw [nonemptyStarts_eq_erase]
    have h := Finset.add_sum_erase (Finset.univ : Finset (State n)) F (Finset.mem_univ s₀)
    linear_combination h.symm
  have hdiff : ratioCharFun n g t - torusCharFun n g t =
      (((M' * M)⁻¹ : ℝ) : ℂ) * A - ((M⁻¹ : ℝ) : ℂ) * F s₀ := by
    have hrc : ratioCharFun n g t = ((M'⁻¹ : ℝ) : ℂ) * A := by
      unfold ratioCharFun; simp [M', A, F]
    have htc : torusCharFun n g t = ((M⁻¹ : ℝ) : ℂ) * (A + F s₀) := by
      unfold torusCharFun; rw [← hsum_all]; simp [M, F]
    rw [hrc, htc]
    have hsub : (M'⁻¹ - M⁻¹ : ℝ) = (M' * M)⁻¹ := by
      field_simp [hM_pos.ne', hM'_pos.ne']; linarith
    calc ((M'⁻¹ : ℝ) : ℂ) * A - ((M⁻¹ : ℝ) : ℂ) * (A + F s₀)
        = (((M'⁻¹ - M⁻¹ : ℝ) : ℂ)) * A - ((M⁻¹ : ℝ) : ℂ) * F s₀ := by push_cast; ring
      _ = (((M' * M)⁻¹ : ℝ) : ℂ) * A - ((M⁻¹ : ℝ) : ℂ) * F s₀ := by rw [hsub]
  rw [hdiff]
  have hM1_nn : 0 ≤ (M' * M)⁻¹ := inv_nonneg.mpr (mul_nonneg hM'_pos.le hM_pos.le)
  have hM2_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr hM_pos.le
  have hcal : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 → (x * y)⁻¹ * x + y⁻¹ * 1 = 2 / y :=
    fun x y hx hy => by field_simp [hx, hy]; ring
  calc
    ‖(((M' * M)⁻¹ : ℝ) : ℂ) * A - ((M⁻¹ : ℝ) : ℂ) * F s₀‖
        ≤ ‖(((M' * M)⁻¹ : ℝ) : ℂ) * A‖ + ‖((M⁻¹ : ℝ) : ℂ) * F s₀‖ := norm_sub_le _ _
    _ = (M' * M)⁻¹ * ‖A‖ + M⁻¹ * ‖F s₀‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, abs_of_nonneg hM1_nn, abs_of_nonneg hM2_nn]
    _ ≤ (M' * M)⁻¹ * M' + M⁻¹ * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hA_bd hM1_nn)
            (mul_le_mul_of_nonneg_left (hF_bd s₀) hM2_nn)
    _ = 2 / M := hcal M' M hM'_pos.ne' hM_pos.ne'

lemma norm_ratioCharFun_le_one (n : ℕ) (g : State n → State n → ℝ) (t : ℝ) :
    ‖ratioCharFun n g t‖ ≤ 1 := by
  unfold ratioCharFun
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hM'_pos : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
    exact_mod_cast card_nonemptyStarts_pos n
  have hrun_sum : ∀ s : State n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal = 1 := by
    intro s
    have hts := (run ((n + 3) ^ 2) s).tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum (fun r _ => PMF.apply_ne_top _ r), hts, ENNReal.toReal_one]
  calc
    ((nonemptyStarts n).card : ℝ)⁻¹ *
        ‖∑ s ∈ nonemptyStarts n, ∑ r : State n,
          ((run ((n + 3) ^ 2) s r).toReal : ℂ) * Complex.exp (((t * g s r : ℝ) : ℂ) * Complex.I)‖
        ≤ ((nonemptyStarts n).card : ℝ)⁻¹ *
            ∑ s ∈ nonemptyStarts n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM'_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := by
          simp_rw [hrun_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact inv_mul_cancel₀ hM'_pos.ne'

lemma ratioExp_cauchy_schwarz (n : ℕ) (g₁ g₂ : State n → State n → ℝ) :
    |ratioExp n (fun s r => g₁ s r * g₂ s r)| ≤
      Real.sqrt (ratioExp n (fun s r => (g₁ s r) ^ 2)) *
      Real.sqrt (ratioExp n (fun s r => (g₂ s r) ^ 2)) := by
  let S : Finset (State n × State n) := nonemptyStarts n ×ˢ Finset.univ
  let w (p : State n × State n) : ℝ :=
    ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) p.1 p.2).toReal
  have hw_nn : ∀ p, 0 ≤ w p := fun p =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
  have hsum_eq : ∀ f : State n → State n → ℝ,
      ratioExp n f = ∑ p ∈ S, w p * f p.1 p.2 := fun f => by
    dsimp [S]
    rw [Finset.sum_product]
    unfold ratioExp w
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hsum_eq, hsum_eq, hsum_eq]
  have h1 : |∑ p ∈ S, w p * (g₁ p.1 p.2 * g₂ p.1 p.2)| ≤
      ∑ p ∈ S, w p * |g₁ p.1 p.2 * g₂ p.1 p.2| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
    rw [abs_mul, abs_of_nonneg (hw_nn p)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p => Real.sqrt (w p) * |g₁ p.1 p.2|)
    (fun p => Real.sqrt (w p) * |g₂ p.1 p.2|)
  have hL : ∀ p, (Real.sqrt (w p) * |g₁ p.1 p.2|) * (Real.sqrt (w p) * |g₂ p.1 p.2|) =
      w p * |g₁ p.1 p.2 * g₂ p.1 p.2| := fun p => by
    rw [abs_mul]
    calc (Real.sqrt (w p) * |g₁ p.1 p.2|) * (Real.sqrt (w p) * |g₂ p.1 p.2|)
        = (Real.sqrt (w p) * Real.sqrt (w p)) * (|g₁ p.1 p.2| * |g₂ p.1 p.2|) := by ring
      _ = w p * (|g₁ p.1 p.2| * |g₂ p.1 p.2|) := by rw [Real.mul_self_sqrt (hw_nn p)]
  have hR1 : ∀ p, (Real.sqrt (w p) * |g₁ p.1 p.2|) ^ 2 = w p * (g₁ p.1 p.2) ^ 2 := fun p => by
    rw [mul_pow, Real.sq_sqrt (hw_nn p), sq_abs]
  have hR2 : ∀ p, (Real.sqrt (w p) * |g₂ p.1 p.2|) ^ 2 = w p * (g₂ p.1 p.2) ^ 2 := fun p => by
    rw [mul_pow, Real.sq_sqrt (hw_nn p), sq_abs]
  simp_rw [hL, hR1, hR2] at hcs
  have hsq : ∑ p ∈ S, w p * |g₁ p.1 p.2 * g₂ p.1 p.2| ≤
      Real.sqrt ((∑ p ∈ S, w p * (g₁ p.1 p.2) ^ 2) * (∑ p ∈ S, w p * (g₂ p.1 p.2) ^ 2)) :=
    Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_mul (Finset.sum_nonneg (fun p _ => mul_nonneg (hw_nn p) (sq_nonneg _)))] at hsq
  exact h1.trans hsq

lemma norm_ratioCharFun_sub_le_L2 (n : ℕ) (g₁ g₂ : State n → State n → ℝ) (t : ℝ) :
    ‖ratioCharFun n g₁ t - ratioCharFun n g₂ t‖ ≤
      |t| * Real.sqrt (ratioExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) := by
  have hM'_pos : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
    exact_mod_cast card_nonemptyStarts_pos n
  have hL1 : ratioExp n (fun s r => |g₁ s r - g₂ s r|) ≤
      Real.sqrt (ratioExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) := by
    have hcs := ratioExp_cauchy_schwarz n (fun _ _ => 1) (fun s r => |g₁ s r - g₂ s r|)
    simp only [one_mul, one_pow, sq_abs] at hcs
    rw [ratioExp_const, Real.sqrt_one, one_mul,
        abs_of_nonneg (ratioExp_nonneg n _ (fun _ _ => abs_nonneg _))] at hcs
    exact hcs
  calc
    ‖ratioCharFun n g₁ t - ratioCharFun n g₂ t‖
        = ((nonemptyStarts n).card : ℝ)⁻¹ *
            ‖∑ s ∈ nonemptyStarts n, ∑ r : State n, ((run ((n + 3) ^ 2) s r).toReal : ℂ) *
              (Complex.exp (((t * g₁ s r : ℝ) : ℂ) * Complex.I) -
               Complex.exp (((t * g₂ s r : ℝ) : ℂ) * Complex.I))‖ := by
          unfold ratioCharFun
          rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
          congr 2
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro s _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro r _; ring
    _ ≤ ((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ s ∈ nonemptyStarts n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal *
            (|t| * |g₁ s r - g₂ s r|) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM'_pos.le)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s _ => ?_))
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => ?_))
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
          refine (norm_exp_I_sub_exp_I_le (t * g₁ s r) (t * g₂ s r)).trans_eq ?_
          rw [← mul_sub, abs_mul]
    _ = |t| * ratioExp n (fun s r => |g₁ s r - g₂ s r|) := by
          rw [← ratioExp_const_mul]; rfl
    _ ≤ |t| * Real.sqrt (ratioExp n (fun s r => (g₁ s r - g₂ s r) ^ 2)) :=
          mul_le_mul_of_nonneg_left hL1 (abs_nonneg t)

lemma charFun_ratioLaw_map (n : ℕ) (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    MeasureTheory.charFun ((ratioLaw n).map g) t =
      ratioCharFun n (fun s r => g ((ones r : ℝ) / (ones s : ℝ))) t := by
  have : IsProbabilityMeasure (ratioLaw n) := by
    unfold ratioLaw; infer_instance
  rw [MeasureTheory.charFun_apply_real,
      integral_map hg.aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) _)]
  have hcos_intR : Integrable (fun y : ℝ => Real.cos (t * g y)) (ratioLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hsin_intR : Integrable (fun y : ℝ => Real.sin (t * g y)) (ratioLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hcos_int : Integrable (fun y : ℝ => (Real.cos (t * g y) : ℂ)) (ratioLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hsin_int : Integrable (fun y : ℝ => (Real.sin (t * g y) : ℂ) * Complex.I) (ratioLaw n) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall (fun y => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    exact Real.abs_sin_le_one _
  have hexp : ∀ y : ℝ, Complex.exp ((t : ℂ) * (g y : ℂ) * Complex.I) =
      (Real.cos (t * g y) : ℂ) + (Real.sin (t * g y) : ℂ) * Complex.I := fun y => by
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp' : ∀ y : ℝ, Complex.exp (((t * g y : ℝ) : ℂ) * Complex.I) =
      (Real.cos (t * g y) : ℂ) + (Real.sin (t * g y) : ℂ) * Complex.I := fun y => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos_c : ∫ y : ℝ, (Real.cos (t * g y) : ℂ) ∂ratioLaw n =
      ((∫ y : ℝ, Real.cos (t * g y) ∂ratioLaw n : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hcos_intR
  have hsin_c : ∫ y : ℝ, (Real.sin (t * g y) : ℂ) ∂ratioLaw n =
      ((∫ y : ℝ, Real.sin (t * g y) ∂ratioLaw n : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hsin_intR
  simp_rw [hexp]
  rw [integral_add hcos_int hsin_int, integral_mul_const,
      hcos_c, hsin_c,
      integral_ratioLaw n (fun y => Real.cos (t * g y)),
      integral_ratioLaw n (fun y => Real.sin (t * g y))]
  unfold ratioCharFun
  have hterm : ∀ s r : State n,
      ((run ((n + 3) ^ 2) s r).toReal : ℂ) * Complex.exp (((t * g ((ones r : ℝ) / (ones s : ℝ)) : ℝ) : ℂ) * Complex.I) =
      (((run ((n + 3) ^ 2) s r).toReal * Real.cos (t * g ((ones r : ℝ) / (ones s : ℝ))) : ℝ) : ℂ) +
      (((run ((n + 3) ^ 2) s r).toReal * Real.sin (t * g ((ones r : ℝ) / (ones s : ℝ))) : ℝ) : ℂ) * Complex.I := by
    intro s r; rw [hexp']; push_cast; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast
  ring

/-! ## 2. `L^2` linearization: `m * (R - 1)` vs `2 * D / m` -/

lemma ratio_L2_linearization (hloc : LocalApproxSpec) :
    Tendsto (fun n : ℕ =>
      ratioExp n (fun s r =>
        ((n + 3 : ℝ) * ((ones r : ℝ) / (ones s : ℝ) - 1) -
         2 * ((ones r : ℝ) - (ones s : ℝ)) / (n + 3 : ℝ)) ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨M_var, hM_pos, hvar⟩ := subset_var_bound hloc obsDiff obsDiff_bd obsDiff_anti
  have hm_atTop : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv_m : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm_atTop
  -- Bound `16 * m^6 * exp(-2*m) ≤ (16 * 7! / 128) / m → 0`
  have hexp_lim : Tendsto (fun n : ℕ => 16 * (n + 3 : ℝ) ^ 6 * Real.exp (-2 * (n + 3 : ℝ)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (by simpa using hinv_m.const_mul (630 : ℝ))
    have hm : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have h7 : (2 * (n + 3 : ℝ)) ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp (2 * (n + 3 : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n + 3 : ℝ)) 8
      have hterm := Finset.single_le_sum (f := fun k => (2 * (n + 3 : ℝ)) ^ k / (Nat.factorial k : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (by omega : 7 < 8))
      exact hterm.trans hsum
    have hexp_inv : Real.exp (-2 * (n + 3 : ℝ)) ≤ (Nat.factorial 7 : ℝ) / (2 * (n + 3 : ℝ)) ^ 7 := by
      rw [show -2 * (n + 3 : ℝ) = -(2 * (n + 3 : ℝ)) by ring,
          le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h7 (Real.exp_pos (-(2 * (n + 3 : ℝ)))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      have hfact : (0 : ℝ) < (Nat.factorial 7 : ℝ) := by positivity
      calc Real.exp (-(2 * (n + 3 : ℝ))) * (2 * (n + 3 : ℝ)) ^ 7
          = (Nat.factorial 7 : ℝ) * (Real.exp (-(2 * (n + 3 : ℝ))) * ((2 * (n + 3 : ℝ)) ^ 7 / (Nat.factorial 7 : ℝ))) := by
            field_simp [hfact.ne']
        _ ≤ (Nat.factorial 7 : ℝ) * 1 := mul_le_mul_of_nonneg_left hmul hfact.le
        _ = (Nat.factorial 7 : ℝ) := mul_one _
    have hmul := mul_le_mul_of_nonneg_left hexp_inv (by positivity : 0 ≤ 16 * (n + 3 : ℝ) ^ 6)
    refine hmul.trans_eq ?_
    have hf7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
    rw [hf7]
    field_simp [hm.ne']
    ring
  have hupper : Tendsto (fun n : ℕ =>
      (128 * M_var) * (1 / (n + 3 : ℝ)) + 16 * (n + 3 : ℝ) ^ 6 * Real.exp (-2 * (n + 3 : ℝ)))
      atTop (𝓝 0) := by
    simpa using (hinv_m.const_mul (128 * M_var)).add hexp_lim
  refine squeeze_zero' (Eventually.of_forall (fun n => ratioExp_nonneg n _ (fun _ _ => sq_nonneg _))) ?_ hupper
  filter_upwards [eventually_ge_atTop 13] with n hn
  let m : ℝ := (n + 3 : ℝ)
  let N : ℝ := ((n + 3) ^ 2 : ℝ)
  have hm_ge : 16 ≤ m := by dsimp [m]; exact_mod_cast (by omega : 16 ≤ n + 3)
  have hm_pos : 0 < m := by linarith
  have hN_eq : N = m ^ 2 := rfl
  have hsqrt_le : m * Real.sqrt m ≤ N / 4 := by
    have h4 : (4 : ℝ) ≤ Real.sqrt m := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]
      exact Real.sqrt_le_sqrt hm_ge
    have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
    rw [hN_eq]; nlinarith
  -- Pointwise bound on `s ∈ nonemptyStarts n` splitting at `|ones s - N/2| < m * √m`!
  let err (s r : State n) : ℝ :=
    (m * ((ones r : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones r : ℝ) - (ones s : ℝ)) / m) ^ 2
  let bound (s r : State n) : ℝ :=
    (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2 +
    4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)
  have hpt : ∀ s ∈ nonemptyStarts n, ∀ r : State n, err s r ≤ bound s r := by
    intro s hs r
    have hI_ge1 : (1 : ℝ) ≤ (ones s : ℝ) := by
      have h1 : 1 ≤ ones s := (Finset.mem_filter.mp hs).2
      exact_mod_cast h1
    have hI_pos : (0 : ℝ) < (ones s : ℝ) := by linarith
    have hI_le : (ones s : ℝ) ≤ N := by
      have : ones s ≤ Fintype.card (Site n) := Finset.card_le_univ _
      have hc : Fintype.card (Site n) = (n + 3) ^ 2 := by
        simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
      rw [hc] at this; dsimp [N]; exact_mod_cast this
    have hF_le : (ones r : ℝ) ≤ N := by
      have : ones r ≤ Fintype.card (Site n) := Finset.card_le_univ _
      have hc : Fintype.card (Site n) = (n + 3) ^ 2 := by
        simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
      rw [hc] at this; dsimp [N]; exact_mod_cast this
    by_cases hbad : m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2|
    · -- Tail event: `err s r ≤ 4 * m^6`
      have hD_le : |(ones r : ℝ) - (ones s : ℝ)| ≤ N := by
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ones r)]
      have habs : |m * ((ones r : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones r : ℝ) - (ones s : ℝ)) / m| ≤ 2 * m ^ 3 := by
        have h1 : m * ((ones r : ℝ) / (ones s : ℝ) - 1) = m * (((ones r : ℝ) - (ones s : ℝ)) / (ones s : ℝ)) := by
          field_simp [hI_pos.ne']
        have h2 : |m * ((ones r : ℝ) / (ones s : ℝ) - 1)| ≤ m * N := by
          rw [h1, abs_mul, abs_of_pos hm_pos, abs_div, abs_of_pos hI_pos]
          have hdiv : |(ones r : ℝ) - (ones s : ℝ)| / (ones s : ℝ) ≤ N := by
            rw [div_le_iff₀ hI_pos]; nlinarith
          exact mul_le_mul_of_nonneg_left hdiv hm_pos.le
        have h3 : |2 * ((ones r : ℝ) - (ones s : ℝ)) / m| ≤ 2 * N / m := by
          rw [abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
        have htri := abs_sub (m * ((ones r : ℝ) / (ones s : ℝ) - 1)) (2 * ((ones r : ℝ) - (ones s : ℝ)) / m)
        have h2Nm : 2 * N / m = 2 * m := by rw [hN_eq]; field_simp [hm_pos.ne']
        rw [h2Nm] at h3
        have hmN : m * N = m ^ 3 := by rw [hN_eq]; ring
        rw [hmN] at h2
        nlinarith [sq_nonneg m]
      have herr_le : err s r ≤ 4 * m ^ 6 := by
        dsimp [err]
        nlinarith [abs_le.mp habs]
      dsimp [bound]
      rw [if_pos hbad, mul_one]
      have hterm1 : 0 ≤ (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2 := by positivity
      linarith
    · -- Good event: `|I - N/2| < m * √m`, so `I ≥ N / 4 = m^2 / 4`!
      push Not at hbad
      have hI_ge : m ^ 2 / 4 ≤ (ones s : ℝ) := by
        have hlo := (abs_lt.mp hbad).1
        rw [hN_eq] at hlo hsqrt_le
        linarith
      have hident : m * ((ones r : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones r : ℝ) - (ones s : ℝ)) / m =
          (-2 * ((ones r : ℝ) - (ones s : ℝ)) * ((ones s : ℝ) - N / 2)) / (m * (ones s : ℝ)) := by
        rw [hN_eq]; field_simp [hI_pos.ne', hm_pos.ne']; ring
      have habs : |m * ((ones r : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones r : ℝ) - (ones s : ℝ)) / m| ≤
          (8 / (m * Real.sqrt m)) * |(ones r : ℝ) - (ones s : ℝ)| := by
        rw [hident, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (mul_pos hm_pos hI_pos)]
        have hdenom : m ^ 3 / 4 ≤ m * (ones s : ℝ) := by nlinarith
        have hnum : 2 * |(ones r : ℝ) - (ones s : ℝ)| * |(ones s : ℝ) - N / 2| ≤
            2 * |(ones r : ℝ) - (ones s : ℝ)| * (m * Real.sqrt m) :=
          mul_le_mul_of_nonneg_left hbad.le (by positivity)
        have hdiv : (2 * |(ones r : ℝ) - (ones s : ℝ)| * |(ones s : ℝ) - N / 2|) / (m * (ones s : ℝ)) ≤
            (2 * |(ones r : ℝ) - (ones s : ℝ)| * (m * Real.sqrt m)) / (m ^ 3 / 4) := by
          exact div_le_div₀ (by positivity) hnum (by positivity) hdenom
        refine hdiv.trans_eq ?_
        have hsq_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
        have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm_pos.le
        field_simp [hm_pos.ne', hsq_pos.ne']
        nlinarith
      have herr_le : err s r ≤ (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2 := by
        dsimp [err]
        have hsq : (m * ((ones r : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones r : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
            ((8 / (m * Real.sqrt m)) * |(ones r : ℝ) - (ones s : ℝ)|) ^ 2 := by
          nlinarith [abs_le.mp habs]
        have hsq_rhs : ((8 / (m * Real.sqrt m)) * |(ones r : ℝ) - (ones s : ℝ)|) ^ 2 =
            (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hm_pos.le, sq_abs]
          field_simp [hm_pos.ne']; ring
        rw [hsq_rhs] at hsq
        exact hsq
      dsimp [bound]
      have hterm2 : 0 ≤ 4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) := by
        split_ifs <;> positivity
      linarith
  -- Average over `ratioExp n`, bound by `2 * torusExp n bound`, and apply `hvar` + `hoeffding_ones_sqrt`!
  have h1 : ratioExp n err ≤ ratioExp n bound := ratioExp_mono n hpt
  have h2 : ratioExp n bound ≤ 2 * torusExp n bound :=
    ratioExp_le_two_mul_torusExp n bound (fun s r => by
      dsimp [bound]; split_ifs <;> positivity)
  have htor_bound : torusExp n bound ≤ (64 * M_var) * (1 / m) + 8 * m ^ 6 * Real.exp (-2 * m) := by
    dsimp [bound]
    rw [torusExp_add]
    have hpart1 : torusExp n (fun s r => (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2) ≤
        (64 * M_var) * (1 / m) := by
      have hpull : torusExp n (fun s r => (64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2) =
          (64 / m ^ 3) * torusExp n (fun s r => ((ones r : ℝ) - (ones s : ℝ)) ^ 2) := by
        unfold torusExp
        have hinner : ∀ s : State n,
            ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * ((64 / m ^ 3) * ((ones r : ℝ) - (ones s : ℝ)) ^ 2) =
            (64 / m ^ 3) * ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * ((ones r : ℝ) - (ones s : ℝ)) ^ 2 :=
          fun s => by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        simp_rw [hinner, ← Finset.mul_sum]; ring
      rw [hpull]
      have hD_var : torusExp n (fun s r => ((ones r : ℝ) - (ones s : ℝ)) ^ 2) ≤ M_var * m ^ 2 := by
        have hrew : (fun s r : State n => ((ones r : ℝ) - (ones s : ℝ)) ^ 2) =
            (fun s r : State n => (∑ v : Site n, obsDiff (s v) (r v)) ^ 2) := by
          ext s r; rw [sum_obsDiff_eq]
        rw [hrew]
        have hv := hvar n Finset.univ
        have hcard : ((Finset.univ : Finset (Site n)).card : ℝ) = m ^ 2 := by
          simp [Site, m, Fintype.card_prod, Fintype.card_fin, sq]
        rwa [hcard] at hv
      calc (64 / m ^ 3) * torusExp n (fun s r => ((ones r : ℝ) - (ones s : ℝ)) ^ 2)
          ≤ (64 / m ^ 3) * (M_var * m ^ 2) := mul_le_mul_of_nonneg_left hD_var (by positivity)
        _ = (64 * M_var) * (1 / m) := by field_simp [hm_pos.ne']
    have hpart2 : torusExp n (fun s _ =>
        4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)) ≤
        8 * m ^ 6 * Real.exp (-2 * m) := by
      have hrun_sum : ∀ s : State n, ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal = 1 := by
        intro s
        have hts := (run ((n + 3) ^ 2) s).tsum_coe
        rw [tsum_fintype] at hts
        rw [← ENNReal.toReal_sum (fun r _ => PMF.apply_ne_top _ r), hts, ENNReal.toReal_one]
      have hsimpl : torusExp n (fun s _ =>
          4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)) =
          4 * m ^ 6 * ((Fintype.card (State n) : ℝ)⁻¹ *
            ∑ s : State n, (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)) := by
        unfold torusExp
        have hinner : ∀ s : State n,
            ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal *
              (4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0)) =
            4 * m ^ 6 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) :=
          fun s => by rw [← Finset.sum_mul, hrun_sum s, one_mul]
        simp_rw [hinner, ← Finset.mul_sum]; ring
      rw [hsimpl]
      have hhoef := hoeffding_ones_sqrt n
      calc 4 * m ^ 6 * ((Fintype.card (State n) : ℝ)⁻¹ *
              ∑ s : State n, (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0))
          ≤ 4 * m ^ 6 * (2 * Real.exp (-2 * m)) :=
            mul_le_mul_of_nonneg_left (by simpa [m, N] using hhoef) (by positivity)
        _ = 8 * m ^ 6 * Real.exp (-2 * m) := by ring
    linarith
  calc ratioExp n err ≤ 2 * torusExp n bound := h1.trans h2
    _ ≤ 2 * ((64 * M_var) * (1 / m) + 8 * m ^ 6 * Real.exp (-2 * m)) := by linarith
    _ = (128 * M_var) * (1 / m) + 16 * m ^ 6 * Real.exp (-2 * m) := by ring

/-! ## 3. Asymptotic mean, standard deviation, and standardized `L^2` transfer for `ratioLaw` -/

lemma card_state_inv_mul_pow_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ => ((n + 3 : ℝ) ^ k) / (Fintype.card (State n) : ℝ)) atTop (𝓝 0) := by
  have hm_atTop : Tendsto (fun n : ℕ => (n + 3 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv_m : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 3 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm_atTop
  -- For `n` large, `(n + 3)^2 ≥ (k + 1) * (n + 3)`, and `2^r ≥ r`! Even simpler:
  -- `2^((n+3)^2) ≥ 2^(n+3) ≥ (n+3)^(k+1) / ...` — use `tendsto_pow_const_div_const_pow_of_one_lt`!
  have h2pow : Tendsto (fun n : ℕ => ((n + 3 : ℝ) ^ k) / (2 : ℝ) ^ (n + 3)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => (m : ℝ) ^ k / (2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
    exact (h0.comp (tendsto_add_atTop_nat 3)).congr (fun n => by dsimp [Function.comp]; push_cast; rfl)
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2pow
  have hcard : (Fintype.card (State n) : ℝ) = (2 : ℝ) ^ ((n + 3) ^ 2) := by
    have h : Fintype.card (State n) = 2 ^ ((n + 3) ^ 2) := by
      simp [State, Site, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, sq]
    rw [h]; push_cast; rfl
  rw [hcard]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith : n + 3 ≤ (n + 3) ^ 2)

lemma ratioExp_sqrt_abs_sub_le (n : ℕ) (X Z : State n → State n → ℝ) :
    |Real.sqrt (ratioExp n (fun s r => (X s r) ^ 2)) -
     Real.sqrt (ratioExp n (fun s r => (Z s r) ^ 2))| ≤
    Real.sqrt (ratioExp n (fun s r => (X s r - Z s r) ^ 2)) := by
  have htri : ∀ A B : State n → State n → ℝ,
      Real.sqrt (ratioExp n (fun s r => (A s r) ^ 2)) ≤
      Real.sqrt (ratioExp n (fun s r => (B s r) ^ 2)) +
      Real.sqrt (ratioExp n (fun s r => (A s r - B s r) ^ 2)) := by
    intro A B
    have hexp : ratioExp n (fun s r => (A s r) ^ 2) =
        ratioExp n (fun s r => (B s r) ^ 2) +
        2 * ratioExp n (fun s r => B s r * (A s r - B s r)) +
        ratioExp n (fun s r => (A s r - B s r) ^ 2) := by
      have hpt : (fun s r => (A s r) ^ 2) =
          (fun s r => (B s r) ^ 2 + 2 * (B s r * (A s r - B s r)) + (A s r - B s r) ^ 2) := by
        ext s r; ring
      rw [hpt, ratioExp_add, ratioExp_add, ratioExp_const_mul]
    have hcs := (abs_le.mp (ratioExp_cauchy_schwarz n B (fun s r => A s r - B s r))).2
    have hsq_le : ratioExp n (fun s r => (A s r) ^ 2) ≤
        (Real.sqrt (ratioExp n (fun s r => (B s r) ^ 2)) +
         Real.sqrt (ratioExp n (fun s r => (A s r - B s r) ^ 2))) ^ 2 := by
      have h1 := Real.sq_sqrt (ratioExp_nonneg n (fun s r => (B s r) ^ 2) (fun _ _ => sq_nonneg _))
      have h2 := Real.sq_sqrt (ratioExp_nonneg n (fun s r => (A s r - B s r) ^ 2) (fun _ _ => sq_nonneg _))
      rw [hexp]; nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩
  rw [abs_le]
  constructor
  · have h := htri Z X
    have hsym : (fun s r => (Z s r - X s r) ^ 2) = (fun s r => (X s r - Z s r) ^ 2) := by
      ext s r; ring
    rw [hsym] at h; linarith
  · linarith [htri X Z]

/-! ## 4. `H1` for `ratioLaw` and Combined `H1_both` -/

/-- **`H1` FOR `ratioLaw`**: 4-block characteristic function subdivision for standardized `ratioLaw n`! -/
theorem H1_ratioLaw (hloc : LocalApproxSpec) :
    let ν := fun n =>
      let μ := ratioLaw n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
      μ.map (fun y : ℝ => (y - m) / σ)
    ∀ t : ℝ, Tendsto (fun n =>
      MeasureTheory.charFun (ν n) t -
      (MeasureTheory.charFun (ν (n / 2)) (t / 2)) ^ 4) atTop (𝓝 0) := by
  intro ν t
  -- Apply `four_block_charFun_tendsto` to `obsDiff`!
  have hlb_D : ∀ n : ℕ, 3 ≤ n →
      (1 / (2 : ℝ) ^ 46) * ((n + 3 : ℝ) ^ 2) ≤
        torusExp n (fun s r => (∑ v : Site n, obsDiff (s v) (r v)) ^ 2) := by
    intro n hn
    have hrew : (fun s r : State n => (∑ v : Site n, obsDiff (s v) (r v)) ^ 2) =
        (fun s r : State n => ((ones r : ℝ) - (ones s : ℝ)) ^ 2) := by
      ext s r; rw [sum_obsDiff_eq]
    rw [hrew]
    exact variance_diff_lower_bound n hn
  obtain ⟨τ, hτ, hσD_lim, hD_four⟩ := four_block_charFun_tendsto hloc obsDiff obsDiff_bd obsDiff_anti
    (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ 46) hlb_D
  let D (n : ℕ) (s r : State n) : ℝ := (ones r : ℝ) - (ones s : ℝ)
  let σD (n : ℕ) : ℝ := Real.sqrt (torusExp n (fun s r => (D n s r) ^ 2))
  have hD_eq : ∀ n s r, ∑ v : Site n, obsDiff (s v) (r v) = D n s r := sum_obsDiff_eq
  -- Set up `X n := m * (R - 1)` and `Z n := 2 * D / m`
  let X (n : ℕ) (s r : State n) : ℝ := (n + 3 : ℝ) * ((ones r : ℝ) / (ones s : ℝ) - 1)
  let Z (n : ℕ) (s r : State n) : ℝ := 2 * D n s r / (n + 3 : ℝ)
  have hXZ_L2 : Tendsto (fun n => ratioExp n (fun s r => (X n s r - Z n s r) ^ 2)) atTop (𝓝 0) :=
    ratio_L2_linearization hloc
  -- 1. `ratioExp n (Z n) → 0`
  have hEZ : Tendsto (fun n => ratioExp n (Z n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun n : ℕ => 4 * ((n + 3 : ℝ) ^ 1 / (Fintype.card (State n) : ℝ)))
        atTop (𝓝 0) := by simpa using (card_state_inv_mul_pow_tendsto 1).const_mul 4
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
    rw [Real.norm_eq_abs]
    have htor0 : torusExp n (Z n) = 0 := by
      have hpull : torusExp n (Z n) = (2 / (n + 3 : ℝ)) * torusExp n (fun s r => D n s r) := by
        unfold torusExp Z D
        have hinner : ∀ s : State n,
            ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * (2 * ((ones r : ℝ) - (ones s : ℝ)) / (n + 3 : ℝ)) =
            (2 / (n + 3 : ℝ)) * ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * ((ones r : ℝ) - (ones s : ℝ)) :=
          fun s => by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
        simp_rw [hinner, ← Finset.mul_sum]; ring
      rw [hpull, torusExp_diff_eq_zero, mul_zero]
    have hbd_Z : ∀ s r : State n, |Z n s r| ≤ 2 * (n + 3 : ℝ) := by
      intro s r
      have hN : (Fintype.card (Site n) : ℝ) = (n + 3 : ℝ) ^ 2 := by
        simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
      have h1 : (ones s : ℝ) ≤ (n + 3 : ℝ) ^ 2 := by
        rw [← hN]; exact_mod_cast Finset.card_le_univ _
      have h2 : (ones r : ℝ) ≤ (n + 3 : ℝ) ^ 2 := by
        rw [← hN]; exact_mod_cast Finset.card_le_univ _
      have hD_le : |D n s r| ≤ (n + 3 : ℝ) ^ 2 := by
        dsimp [D]; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ones s), Nat.cast_nonneg (α := ℝ) (ones r)]
      dsimp [Z]
      have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hm_pos]
      calc 2 * |D n s r| / (n + 3 : ℝ) ≤ 2 * (n + 3 : ℝ) ^ 2 / (n + 3 : ℝ) := by gcongr
        _ = 2 * (n + 3 : ℝ) := by field_simp [hm_pos.ne']
    have hdiff := abs_ratioExp_sub_torusExp_le n (Z n) (by positivity) hbd_Z
    rw [htor0, sub_zero] at hdiff
    refine hdiff.trans_eq ?_; ring
  -- 2. `ratioExp n (X n) → 0`
  have hEX : Tendsto (fun n => ratioExp n (X n)) atTop (𝓝 0) := by
    have hdiff_lim : Tendsto (fun n => ratioExp n (fun s r => X n s r - Z n s r)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq := (Real.continuous_sqrt.tendsto 0).comp hXZ_L2
      rw [Real.sqrt_zero] at hsq
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsq
      rw [Real.norm_eq_abs]
      have hcs := ratioExp_cauchy_schwarz n (fun _ _ => 1) (fun s r => X n s r - Z n s r)
      simp only [one_mul, one_pow] at hcs
      rw [ratioExp_const, Real.sqrt_one, one_mul] at hcs
      exact hcs
    have hsum := hEZ.add hdiff_lim
    rw [add_zero] at hsum
    refine hsum.congr (fun n => ?_)
    rw [← ratioExp_add]
    congr 1; ext s r; ring
  -- 3. `ratioExp n ((Z n)^2) → 4 * τ^2`
  have hEZ2 : Tendsto (fun n => ratioExp n (fun s r => (Z n s r) ^ 2)) atTop (𝓝 (4 * τ ^ 2)) := by
    have htor_Z2 : Tendsto (fun n => torusExp n (fun s r => (Z n s r) ^ 2)) atTop (𝓝 (4 * τ ^ 2)) := by
      have hsq : Tendsto (fun n => (σD n / (n + 3 : ℝ)) ^ 2) atTop (𝓝 (τ ^ 2)) := by
        have h1 : Tendsto (fun n => σD n / (n + 3 : ℝ)) atTop (𝓝 τ) := by
          refine hσD_lim.congr (fun n => ?_)
          dsimp only [σD]; simp_rw [hD_eq]
        simpa [sq] using h1.mul h1
      have h4 := hsq.const_mul 4
      refine h4.congr (fun n => ?_)
      have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
      have hnn : 0 ≤ torusExp n (fun s r => (D n s r) ^ 2) := by
        unfold torusExp
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))))
      rw [div_pow, Real.sq_sqrt hnn]
      unfold torusExp Z
      have hinner : ∀ s : State n,
          ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * (2 * D n s r / (n + 3 : ℝ)) ^ 2 =
          (4 / (n + 3 : ℝ) ^ 2) * ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * (D n s r) ^ 2 :=
        fun s => by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
          field_simp [hm_pos.ne']; ring
      simp_rw [hinner, ← Finset.mul_sum]; ring
    have hdiff_Z2 : Tendsto (fun n =>
        ratioExp n (fun s r => (Z n s r) ^ 2) - torusExp n (fun s r => (Z n s r) ^ 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun n : ℕ => 8 * ((n + 3 : ℝ) ^ 2 / (Fintype.card (State n) : ℝ)))
          atTop (𝓝 0) := by simpa using (card_state_inv_mul_pow_tendsto 2).const_mul 8
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
      rw [Real.norm_eq_abs]
      have hbd_Z2 : ∀ s r : State n, |(Z n s r) ^ 2| ≤ 4 * (n + 3 : ℝ) ^ 2 := by
        intro s r
        rw [abs_of_nonneg (sq_nonneg _)]
        have hN : (Fintype.card (Site n) : ℝ) = (n + 3 : ℝ) ^ 2 := by
          simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
        have h1 : (ones s : ℝ) ≤ (n + 3 : ℝ) ^ 2 := by rw [← hN]; exact_mod_cast Finset.card_le_univ _
        have h2 : (ones r : ℝ) ≤ (n + 3 : ℝ) ^ 2 := by rw [← hN]; exact_mod_cast Finset.card_le_univ _
        have hD_le : |D n s r| ≤ (n + 3 : ℝ) ^ 2 := by
          dsimp [D]; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ones s), Nat.cast_nonneg (α := ℝ) (ones r)]
        have hD2 : (D n s r) ^ 2 ≤ (n + 3 : ℝ) ^ 4 := by
          nlinarith [abs_le.mp hD_le]
        dsimp [Z]
        have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
        rw [div_pow, mul_pow]
        calc 2 ^ 2 * (D n s r) ^ 2 / (n + 3 : ℝ) ^ 2
            ≤ 4 * (n + 3 : ℝ) ^ 4 / (n + 3 : ℝ) ^ 2 := by gcongr; norm_num
          _ = 4 * (n + 3 : ℝ) ^ 2 := by field_simp [hm_pos.ne']
      refine (abs_ratioExp_sub_torusExp_le n _ (by positivity) hbd_Z2).trans_eq ?_; ring
    have hsum := htor_Z2.add hdiff_Z2
    rw [add_zero] at hsum
    exact hsum.congr (fun n => by ring)
  -- 4. `m * σ_R → 2 * τ > 0`
  let μR (n : ℕ) : ℝ := ∫ y : ℝ, y ∂ratioLaw n
  let σR (n : ℕ) : ℝ := Real.sqrt (∫ y : ℝ, (y - μR n) ^ 2 ∂ratioLaw n)
  have hEX_eq : ∀ n : ℕ, ratioExp n (X n) = (n + 3 : ℝ) * (μR n - 1) := by
    intro n
    have hμ : μR n = ratioExp n (fun s r => (ones r : ℝ) / (ones s : ℝ)) := by
      dsimp [μR]; rw [integral_ratioLaw]; rfl
    rw [hμ]
    dsimp [X]
    rw [ratioExp_const_mul, ratioExp_sub, ratioExp_const]
  have hVarR_eq : ∀ n : ℕ, ((n : ℝ) + 3) ^ 2 * (∫ y : ℝ, (y - μR n) ^ 2 ∂ratioLaw n) =
      ratioExp n (fun s r => (X n s r) ^ 2) - (ratioExp n (X n)) ^ 2 := by
    intro n
    have h1 : ((n : ℝ) + 3) ^ 2 * (∫ y : ℝ, (y - μR n) ^ 2 ∂ratioLaw n) =
        ratioExp n (fun s r => (X n s r - ratioExp n (X n)) ^ 2) := by
      rw [integral_ratioLaw]
      change ((n : ℝ) + 3) ^ 2 * ratioExp n (fun s r => ((ones r : ℝ) / (ones s : ℝ) - μR n) ^ 2) = _
      rw [← ratioExp_const_mul]
      congr 1; ext s r
      rw [hEX_eq n]; dsimp [X]; ring
    rw [h1]
    have hexp : (fun s r => (X n s r - ratioExp n (X n)) ^ 2) =
        (fun s r => (X n s r) ^ 2 - 2 * ratioExp n (X n) * X n s r + (ratioExp n (X n)) ^ 2) := by
      ext s r; ring
    rw [hexp, ratioExp_add, ratioExp_sub, ratioExp_const]
    have hmid : ratioExp n (fun s r => 2 * ratioExp n (X n) * X n s r) =
        (2 * ratioExp n (X n)) * ratioExp n (X n) := ratioExp_const_mul n _ _
    rw [hmid]; ring
  have hEX2_lim : Tendsto (fun n : ℕ => ratioExp n (fun s r => (X n s r) ^ 2)) atTop (𝓝 (4 * τ ^ 2)) := by
    have hsqrtZ : Tendsto (fun n : ℕ => Real.sqrt (ratioExp n (fun s r => (Z n s r) ^ 2)))
        atTop (𝓝 (2 * τ)) := by
      have h1 := (Real.continuous_sqrt.tendsto (4 * τ ^ 2)).comp hEZ2
      have h2 : Real.sqrt (4 * τ ^ 2) = 2 * τ := by
        rw [show 4 * τ ^ 2 = (2 * τ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rwa [h2] at h1
    have hsqrtDiff : Tendsto (fun n : ℕ =>
        Real.sqrt (ratioExp n (fun s r => (X n s r) ^ 2)) -
        Real.sqrt (ratioExp n (fun s r => (Z n s r) ^ 2))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq := (Real.continuous_sqrt.tendsto 0).comp hXZ_L2
      rw [Real.sqrt_zero] at hsq
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsq
      rw [Real.norm_eq_abs]
      exact ratioExp_sqrt_abs_sub_le n (X n) (Z n)
    have hsqrtX : Tendsto (fun n : ℕ => Real.sqrt (ratioExp n (fun s r => (X n s r) ^ 2)))
        atTop (𝓝 (2 * τ)) := by
      have hsum := hsqrtZ.add hsqrtDiff
      rw [add_zero] at hsum
      exact hsum.congr (fun n => by ring)
    have hsqX := hsqrtX.mul hsqrtX
    have h4τ : (2 * τ) * (2 * τ) = 4 * τ ^ 2 := by ring
    rw [h4τ] at hsqX
    refine hsqX.congr (fun n => ?_)
    exact Real.mul_self_sqrt (ratioExp_nonneg n _ (fun _ _ => sq_nonneg _))
  have hmσR_lim : Tendsto (fun n : ℕ => ((n : ℝ) + 3) * σR n) atTop (𝓝 (2 * τ)) := by
    have hvar_lim : Tendsto (fun n : ℕ =>
        ((n : ℝ) + 3) ^ 2 * (∫ y : ℝ, (y - μR n) ^ 2 ∂ratioLaw n)) atTop (𝓝 (4 * τ ^ 2)) := by
      have hsub := hEX2_lim.sub (by simpa using hEX.pow 2)
      rw [sub_zero] at hsub
      exact hsub.congr (fun n => (hVarR_eq n).symm)
    have h1 := (Real.continuous_sqrt.tendsto (4 * τ ^ 2)).comp hvar_lim
    have h2 : Real.sqrt (4 * τ ^ 2) = 2 * τ := by
      rw [show 4 * τ ^ 2 = (2 * τ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [h2] at h1
    refine h1.congr (fun n => ?_)
    dsimp [σR]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 3))]
  -- 5. Standardized `L^2` distance `ratioExp n (((R - μR)/σR - D/(τ*m))^2) → 0`
  have hstd_L2 : Tendsto (fun n : ℕ =>
      ratioExp n (fun s r =>
        (((ones r : ℝ) / (ones s : ℝ) - μR n) / σR n - D n s r / (τ * ((n : ℝ) + 3))) ^ 2))
      atTop (𝓝 0) := by
    have hmσ_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ) + 3) * σR n :=
      hmσR_lim.eventually (lt_mem_nhds (by positivity : (0 : ℝ) < 2 * τ))
    have hinv_mσ : Tendsto (fun n : ℕ => 1 / (((n : ℝ) + 3) * σR n)) atTop (𝓝 (1 / (2 * τ))) :=
      tendsto_const_nhds.div hmσR_lim (by positivity)
    have hT1 : Tendsto (fun n : ℕ =>
        (1 / (((n : ℝ) + 3) * σR n)) ^ 2 * ratioExp n (fun s r => (X n s r - Z n s r) ^ 2))
        atTop (𝓝 0) := by
      simpa using (hinv_mσ.pow 2).mul hXZ_L2
    have hT2 : Tendsto (fun n : ℕ =>
        (1 / (((n : ℝ) + 3) * σR n)) ^ 2 * (ratioExp n (X n)) ^ 2) atTop (𝓝 0) := by
      simpa using (hinv_mσ.pow 2).mul (hEX.pow 2)
    have hT3 : Tendsto (fun n : ℕ =>
        (1 / (((n : ℝ) + 3) * σR n) - 1 / (2 * τ)) ^ 2 *
          ratioExp n (fun s r => (Z n s r) ^ 2)) atTop (𝓝 0) := by
      have hdiff0 : Tendsto (fun n : ℕ => (1 / (((n : ℝ) + 3) * σR n) - 1 / (2 * τ)) ^ 2) atTop (𝓝 0) := by
        have h1 := hinv_mσ.sub (tendsto_const_nhds (x := 1 / (2 * τ)))
        rw [sub_self] at h1
        simpa using h1.pow 2
      simpa using hdiff0.mul hEZ2
    have hsum3 : Tendsto (fun n : ℕ =>
        3 * ((1 / (((n : ℝ) + 3) * σR n)) ^ 2 * ratioExp n (fun s r => (X n s r - Z n s r) ^ 2) +
             (1 / (((n : ℝ) + 3) * σR n)) ^ 2 * (ratioExp n (X n)) ^ 2 +
             (1 / (((n : ℝ) + 3) * σR n) - 1 / (2 * τ)) ^ 2 *
               ratioExp n (fun s r => (Z n s r) ^ 2))) atTop (𝓝 0) := by
      simpa using ((hT1.add hT2).add hT3).const_mul 3
    refine squeeze_zero'
      (Eventually.of_forall (fun n => ratioExp_nonneg n _ (fun _ _ => sq_nonneg _))) ?_ hsum3
    filter_upwards [hmσ_pos_ev] with n hmσ_pos
    have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
    have hσR_pos : 0 < σR n := by nlinarith
    have hpt : ∀ s ∈ nonemptyStarts n, ∀ r : State n,
        (((ones r : ℝ) / (ones s : ℝ) - μR n) / σR n - D n s r / (τ * (n + 3 : ℝ))) ^ 2 ≤
        3 * ((1 / ((n + 3 : ℝ) * σR n)) ^ 2 * (X n s r - Z n s r) ^ 2 +
             (1 / ((n + 3 : ℝ) * σR n)) ^ 2 * (ratioExp n (X n)) ^ 2 +
             (1 / ((n + 3 : ℝ) * σR n) - 1 / (2 * τ)) ^ 2 * (Z n s r) ^ 2) := by
      intro s _ r
      have hsplit : ((ones r : ℝ) / (ones s : ℝ) - μR n) / σR n - D n s r / (τ * (n + 3 : ℝ)) =
          (1 / ((n + 3 : ℝ) * σR n)) * (X n s r - Z n s r) +
          (-(1 / ((n + 3 : ℝ) * σR n)) * ratioExp n (X n)) +
          (1 / ((n + 3 : ℝ) * σR n) - 1 / (2 * τ)) * Z n s r := by
        rw [hEX_eq n]; dsimp [X, Z]
        field_simp [hm_pos.ne', hσR_pos.ne', hτ.ne']; ring
      rw [hsplit]
      set a := (1 / ((n + 3 : ℝ) * σR n)) * (X n s r - Z n s r)
      set b := -(1 / ((n + 3 : ℝ) * σR n)) * ratioExp n (X n)
      set c := (1 / ((n + 3 : ℝ) * σR n) - 1 / (2 * τ)) * Z n s r
      have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      refine h3.trans_eq ?_
      dsimp [a, b, c]; ring
    refine (ratioExp_mono n hpt).trans_eq ?_
    simp only [ratioExp_const_mul, ratioExp_add, ratioExp_const]
  -- 6. Characteristic function transfer: `charFun (ν n) u - torusCharFun n (D / σD n) u → 0`
  have hcf_transfer : ∀ u : ℝ, Tendsto (fun n =>
      MeasureTheory.charFun (ν n) u -
      torusCharFun n (fun s r => D n s r / σD n) u) atTop (𝓝 0) := by
    intro u
    -- Part A: `ratioCharFun n ((R - μR)/σR) u - ratioCharFun n (D / (τ*m)) u → 0`
    have hA : Tendsto (fun n =>
        ratioCharFun n (fun s r => ((ones r : ℝ) / (ones s : ℝ) - μR n) / σR n) u -
        ratioCharFun n (fun s r => D n s r / (τ * (n + 3 : ℝ))) u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq := ((Real.continuous_sqrt.tendsto 0).comp hstd_L2).const_mul |u|
      rw [Real.sqrt_zero, mul_zero] at hsq
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsq
      exact norm_ratioCharFun_sub_le_L2 n _ _ u
    -- Part B: `ratioCharFun n (D / (τ*m)) u - torusCharFun n (D / (τ*m)) u → 0`
    have hB : Tendsto (fun n =>
        ratioCharFun n (fun s r => D n s r / (τ * (n + 3 : ℝ))) u -
        torusCharFun n (fun s r => D n s r / (τ * (n + 3 : ℝ))) u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbd : Tendsto (fun n : ℕ => 2 * ((n + 3 : ℝ) ^ 0 / (Fintype.card (State n) : ℝ)))
          atTop (𝓝 0) := by simpa using (card_state_inv_mul_pow_tendsto 0).const_mul 2
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbd
      refine (norm_ratioCharFun_sub_torusCharFun_le n _ u).trans_eq ?_; ring
    -- Part C: `torusCharFun n (D / (τ*m)) u - torusCharFun n (D / σD n) u → 0`
    have hC : Tendsto (fun n =>
        torusCharFun n (fun s r => D n s r / (τ * (n + 3 : ℝ))) u -
        torusCharFun n (fun s r => D n s r / σD n) u) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hratio : Tendsto (fun n : ℕ => |u| * |σD n / (τ * (n + 3 : ℝ)) - 1|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => σD n / (τ * (n + 3 : ℝ))) atTop (𝓝 1) := by
          have hσ' : Tendsto (fun n => σD n / (n + 3 : ℝ)) atTop (𝓝 τ) :=
            hσD_lim.congr (fun n => by dsimp only [σD]; simp_rw [hD_eq])
          have hdiv := hσ'.div_const τ
          rw [div_self hτ.ne'] at hdiv
          exact hdiv.congr (fun n => by rw [div_div, mul_comm (n + 3 : ℝ) τ])
        have h2 := (h1.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
        rw [sub_self, abs_zero] at h2
        simpa using h2.const_mul |u|
      refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hratio
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hvar_pos : 0 < torusExp n (fun s r => (D n s r) ^ 2) :=
        lt_of_lt_of_le (by positivity) (variance_diff_lower_bound n hn)
      have hσ_pos : 0 < σD n := Real.sqrt_pos.mpr hvar_pos
      have hm_pos : (0 : ℝ) < (n + 3 : ℝ) := by positivity
      refine (norm_torusCharFun_sub_le_L2 n _ _ u).trans_eq ?_
      have hsq_eq : torusExp n (fun s r => (D n s r / (τ * (n + 3 : ℝ)) - D n s r / σD n) ^ 2) =
          (σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 := by
        have hpt : ∀ s r : State n,
            (D n s r / (τ * (n + 3 : ℝ)) - D n s r / σD n) ^ 2 =
            ((σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 / (σD n) ^ 2) * (D n s r) ^ 2 := fun s r => by
          have hlin : D n s r / (τ * (n + 3 : ℝ)) - D n s r / σD n =
              ((σD n / (τ * (n + 3 : ℝ)) - 1) / σD n) * D n s r := by
            field_simp [hσ_pos.ne', hτ.ne', hm_pos.ne']
          rw [hlin, mul_pow, div_pow]
        simp_rw [hpt]
        have hpull : torusExp n (fun s r => ((σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 / (σD n) ^ 2) * (D n s r) ^ 2) =
            ((σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 / (σD n) ^ 2) * torusExp n (fun s r => (D n s r) ^ 2) := by
          unfold torusExp
          have hi : ∀ s : State n,
              ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal *
                (((σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 / (σD n) ^ 2) * (D n s r) ^ 2) =
              ((σD n / (τ * (n + 3 : ℝ)) - 1) ^ 2 / (σD n) ^ 2) *
                ∑ r : State n, (run ((n + 3) ^ 2) s r).toReal * (D n s r) ^ 2 := fun s => by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
          simp_rw [hi, ← Finset.mul_sum]; ring
        rw [hpull, ← Real.sq_sqrt hvar_pos.le, div_mul_cancel₀ _ (pow_ne_zero 2 hσ_pos.ne')]
      rw [hsq_eq, Real.sqrt_sq_eq_abs]
    have hsum := (hA.add hB).add hC
    simp only [add_zero] at hsum
    refine hsum.congr (fun n => ?_)
    have hcf : MeasureTheory.charFun (ν n) u =
        ratioCharFun n (fun s r => ((ones r : ℝ) / (ones s : ℝ) - μR n) / σR n) u :=
      charFun_ratioLaw_map n _ (by fun_prop) u
    rw [hcf]; ring
  -- 7. Combine `hcf_transfer` at `n` and `n/2` with `hD_four`!
  have hdiv2 : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    Filter.tendsto_atTop.mpr (fun b => Filter.eventually_atTop.mpr ⟨2 * b, fun n hn => by omega⟩)
  have hhalf4 : Tendsto (fun n =>
      (torusCharFun (n / 2) (fun s r => D (n / 2) s r / σD (n / 2)) (t / 2)) ^ 4 -
      (MeasureTheory.charFun (ν (n / 2)) (t / 2)) ^ 4) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := ((tendsto_zero_iff_norm_tendsto_zero.mp ((hcf_transfer (t / 2)).comp hdiv2)).const_mul 4)
    rw [mul_zero] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    have hcf_bd : ‖MeasureTheory.charFun (ν (n / 2)) (t / 2)‖ ≤ 1 := by
      rw [charFun_ratioLaw_map (n / 2) _ (by fun_prop) (t / 2)]
      exact norm_ratioCharFun_le_one _ _ _
    refine (fourth_lipschitz_C _ _ (norm_torusCharFun_le_one _ _ _) hcf_bd).trans_eq ?_
    dsimp [Function.comp]
    rw [norm_sub_rev]
  have hD_four' : Tendsto (fun n =>
      torusCharFun n (fun s r => D n s r / σD n) t -
      (torusCharFun (n / 2) (fun s r => D (n / 2) s r / σD (n / 2)) (t / 2)) ^ 4) atTop (𝓝 0) := by
    refine (hD_four t).congr (fun n => ?_)
    dsimp only [σD]; simp_rw [hD_eq]
  have hcomb := ((hcf_transfer t).add hD_four').add hhalf4
  simp only [add_zero] at hcomb
  refine hcomb.congr (fun n => ?_)
  ring

/-- **FULL `H1` THEOREM (BOTH `countLaw` AND `ratioLaw`)** parametric on `LocalApproxSpec`! -/
theorem H1_both (hloc : LocalApproxSpec) :
    ∀ law : ℕ → Measure ℝ, law = countLaw ∨ law = ratioLaw →
      let ν := fun n =>
        let μ := law n
        let m := ∫ y : ℝ, y ∂μ
        let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
        μ.map (fun y : ℝ => (y - m) / σ)
      ∀ t : ℝ, Tendsto (fun n =>
        MeasureTheory.charFun (ν n) t -
        (MeasureTheory.charFun (ν (n / 2)) (t / 2)) ^ 4)
        atTop (𝓝 0) := by
  rintro law (rfl | rfl)
  · exact H1_countLaw hloc
  · exact H1_ratioLaw hloc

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

theorem OMA.solution : OMA.R_mo_270761_R2_H1_R1.H2 := by
  intro hloc
  rcases hloc with ⟨C, c, p₀, T₀, hC, hc, hp₀, hp₀_le, hT₀, happrox⟩
  have spec : MO270761.LocalApproxSpec :=
    { C := C, c := c, p₀ := p₀, T₀ := T₀,
      hC := hC, hc := hc, hp₀ := hp₀, hp₀_le := hp₀_le, hT₀ := hT₀,
      approx := fun n L hL v p hp0 hp1 K hK => by
        have h := happrox n L hL v hp0 hp1 K hK
        simpa only [MO270761.torusWeight, MO270761.clockWeight, MO270761.bernWeight,
          MO270761.execFin_torus_eq_foldl, MO270761.localFinal_eq_foldl] using h }
  exact MO270761.H1_both spec
