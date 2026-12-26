import OMAReductions.R_mo_270761_R2_H2_R1

-- Proof of mo-270761.R2.H2.R1.H2 (Moment Control and Nondegeneracy from Locality)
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


namespace MO270761

open BigOperators

noncomputable def prodWeight (V : Type) [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ)
    (_s : V → Bool) (ω : Fin K → V → Bool) : ℝ :=
  (Fintype.card (V → Bool) : ℝ)⁻¹ * clockWeight p K ω

lemma sum_prodWeight_eq_one {V : Type} [Fintype V] [DecidableEq V] (p : ℝ) (K : ℕ) :
    ∑ s : V → Bool, ∑ ω : Fin K → V → Bool, prodWeight V p K s ω = 1 := by
  unfold prodWeight
  simp_rw [← Finset.mul_sum, sum_clockWeight_eq_one]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (Fintype.card (V → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact inv_mul_cancel₀ hpos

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

end MO270761

/-!
# Moment Control & Nondegeneracy (`MomentsH2.lean` → `mo-270761.R2.H2`)

Proves `OMA.R_mo_270761_R2.H2` from `Locality.localApproxSpec` and `VarianceLB`
following `FourBlocks.md` (H2 by isolating one index).
-/

namespace MO270761

open MeasureTheory ProbabilityTheory Filter Set Topology
open OMA.S_mo_270761

/-! ## 1. Torus geometry: `finDist` upper bound, `embedBox_disjoint`, and quadruple counting -/

lemma finDist_le_half {m : ℕ} (a b : Fin m) : finDist a b ≤ m / 2 := by
  unfold finDist
  have ha := a.isLt; have hb := b.isLt
  by_cases he : a.val = b.val
  · rw [he, show b.val + m - b.val = m by omega, Nat.mod_self]; simp
  · by_cases h : a.val ≤ b.val
    · have h1 : (a.val + m - b.val) % m = a.val + m - b.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (b.val + m - a.val) % m = b.val - a.val := by
        rw [show b.val + m - a.val = (b.val - a.val) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
    · have h1 : (b.val + m - a.val) % m = b.val + m - a.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (a.val + m - b.val) % m = a.val - b.val := by
        rw [show a.val + m - b.val = (a.val - b.val) + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega

lemma torusDist_le_half (n : ℕ) (u v : Site n) : torusDist n u v ≤ (n + 3) / 2 :=
  max_le (finDist_le_half u.1 v.1) (finDist_le_half u.2 v.2)

lemma embedBox_disjoint (n L : ℕ) (h4L : 4 * L + 4 ≤ n + 3) {u v : Site n}
    (hdist : 2 * L + 1 ≤ torusDist n u v)
    (a b : Fin (2 * L + 1) × Fin (2 * L + 1)) :
    embedBox n L u a ≠ embedBox n L v b := by
  intro heq
  have hcoord : ∀ (x y : Fin (n + 3)) (p q : Fin (2 * L + 1)),
      (x.val + p.val + (n + 3) - L % (n + 3)) % (n + 3) =
      (y.val + q.val + (n + 3) - L % (n + 3)) % (n + 3) →
      finDist x y ≤ 2 * L := by
    intro x y p q hmod
    have hLmod : L % (n + 3) = L := Nat.mod_eq_of_lt (by omega)
    rw [hLmod] at hmod
    have hx := x.isLt; have hy := y.isLt; have hp := p.isLt; have hq := q.isLt
    have hsub1 : L ≤ x.val + p.val + (n + 3) := by omega
    have hsub2 : L ≤ y.val + q.val + (n + 3) := by omega
    have hmodZ : ((x.val : ℤ) + p.val + (n + 3) - L) % (n + 3 : ℤ) =
        ((y.val : ℤ) + q.val + (n + 3) - L) % (n + 3 : ℤ) := by
      have h1 : (((x.val + p.val + (n + 3) - L) % (n + 3) : ℕ) : ℤ) =
          (((y.val + q.val + (n + 3) - L) % (n + 3) : ℕ) : ℤ) := by exact_mod_cast hmod
      rw [Int.natCast_emod, Int.natCast_emod, Nat.cast_sub hsub1, Nat.cast_sub hsub2] at h1
      push_cast at h1; exact h1
    have hdvd : (n + 3 : ℤ) ∣ (((x.val : ℤ) + p.val + (n + 3) - L) - ((y.val : ℤ) + q.val + (n + 3) - L)) :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmodZ)
    obtain ⟨k, hk⟩ := hdvd
    have hk_bound : k = -1 ∨ k = 0 ∨ k = 1 := by
      have h1 : -(n + 3 : ℤ) - 2 * L ≤ (n + 3 : ℤ) * k := by omega
      have h2 : (n + 3 : ℤ) * k ≤ (n + 3 : ℤ) + 2 * L := by omega
      by_contra hno
      have hbig : 2 ≤ k ∨ k ≤ -2 := by omega
      rcases hbig with hk2 | hk2 <;> nlinarith
    unfold finDist
    rcases hk_bound with rfl | rfl | rfl
    · by_cases hqp : p.val ≤ q.val
      · have h1 : (x.val + (n + 3) - y.val) % (n + 3) = q.val - p.val := by
          rw [show x.val + (n + 3) - y.val = q.val - p.val by omega, Nat.mod_eq_of_lt (by omega)]
        exact (min_le_left _ _).trans (by omega)
      · omega
    · by_cases hqp : p.val ≤ q.val
      · have h1 : (x.val + (n + 3) - y.val) % (n + 3) = q.val - p.val := by
          rw [show x.val + (n + 3) - y.val = (q.val - p.val) + (n + 3) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact (min_le_left _ _).trans (by omega)
      · have h2 : (y.val + (n + 3) - x.val) % (n + 3) = p.val - q.val := by
          rw [show y.val + (n + 3) - x.val = (p.val - q.val) + (n + 3) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact (min_le_right _ _).trans (by omega)
    · by_cases hqp : q.val ≤ p.val
      · have h2 : (y.val + (n + 3) - x.val) % (n + 3) = p.val - q.val := by
          rw [show y.val + (n + 3) - x.val = p.val - q.val by omega, Nat.mod_eq_of_lt (by omega)]
        exact (min_le_right _ _).trans (by omega)
      · omega
  have hx := hcoord u.1 v.1 a.1 b.1 (congrArg (fun s : Site n => s.1.val) heq)
  have hy := hcoord u.2 v.2 a.2 b.2 (congrArg (fun s : Site n => s.2.val) heq)
  unfold torusDist at hdist
  omega

/-- Number of sites in `Site n` within periodic Chebyshev distance `k` of `u` is at most `(2*k + 1)^2`. -/
lemma card_torusBall_le (n : ℕ) (u : Site n) (k : ℕ) :
    (Finset.univ.filter (fun v : Site n => torusDist n u v ≤ k)).card ≤ (2 * k + 1) ^ 2 := by
  have h1d : ∀ (a : Fin (n + 3)),
      (Finset.univ.filter (fun b : Fin (n + 3) => finDist a b ≤ k)).card ≤ 2 * k + 1 := by
    intro a
    let f : Fin (2 * k + 1) → Fin (n + 3) := fun i =>
      ⟨(a.val + i.val + (n + 3) - (k % (n + 3))) % (n + 3), Nat.mod_lt _ (by omega)⟩
    have hsub : Finset.univ.filter (fun b : Fin (n + 3) => finDist a b ≤ k) ⊆ Finset.univ.image f := by
      intro b hb
      have hfd : finDist a b ≤ k := (Finset.mem_filter.mp hb).2
      unfold finDist at hfd
      have hdm := Nat.div_add_mod k (n + 3)
      have hkm : k % (n + 3) < n + 3 := Nat.mod_lt k (by omega)
      have ha := a.isLt; have hb_lt := b.isLt
      rcases min_le_iff.mp hfd with h1 | h2
      · let d := (a.val + (n + 3) - b.val) % (n + 3)
        have hd : d ≤ k := h1
        have hdm_ab := Nat.div_add_mod (a.val + (n + 3) - b.val) (n + 3)
        refine Finset.mem_image.mpr ⟨⟨k - d, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only [f]
        have hnat : a.val + (k - d) + (n + 3) - k % (n + 3) =
            b.val + (n + 3) * ((a.val + (n + 3) - b.val) / (n + 3) + k / (n + 3)) := by
          rw [Nat.mul_add]; dsimp only [d] at hdm_ab ⊢; omega
        rw [hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
      · let d := (b.val + (n + 3) - a.val) % (n + 3)
        have hd : d ≤ k := h2
        have hdm_ba := Nat.div_add_mod (b.val + (n + 3) - a.val) (n + 3)
        have hq_le : (b.val + (n + 3) - a.val) / (n + 3) ≤ 1 := by
          have : b.val + (n + 3) - a.val < 2 * (n + 3) := by omega
          have := Nat.div_lt_of_lt_mul (by omega : b.val + (n + 3) - a.val < (n + 3) * 2)
          omega
        refine Finset.mem_image.mpr ⟨⟨k + d, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only [f]
        have hnat : a.val + (k + d) + (n + 3) - k % (n + 3) =
            b.val + (n + 3) * (2 - (b.val + (n + 3) - a.val) / (n + 3) + k / (n + 3)) := by
          rw [Nat.mul_add, Nat.mul_sub]; dsimp only [d] at hdm_ba ⊢; omega
        rw [hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
    calc
      _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card := Finset.card_image_le
      _ = 2 * k + 1 := by simp
  have hprod : Finset.univ.filter (fun v : Site n => torusDist n u v ≤ k) =
      (Finset.univ.filter (fun a : Fin (n + 3) => finDist u.1 a ≤ k)) ×ˢ
      (Finset.univ.filter (fun b : Fin (n + 3) => finDist u.2 b ≤ k)) := by
    ext ⟨a, b⟩; simp [torusDist]
  rw [hprod, Finset.card_product, sq]
  exact Nat.mul_le_mul (h1d u.1) (h1d u.2)

/-- Isolation radius of a 4-tuple of torus sites: `max_i min_{j ≠ i} d(v_i, v_j)`. -/
def quadIso (n : ℕ) (v : Fin 4 → Site n) : ℕ :=
  let d (i j : Fin 4) := torusDist n (v i) (v j)
  max (max (min (d 0 1) (min (d 0 2) (d 0 3)))
           (min (d 1 0) (min (d 1 2) (d 1 3))))
      (max (min (d 2 0) (min (d 2 1) (d 2 3)))
           (min (d 3 0) (min (d 3 1) (d 3 2))))

lemma quadIso_le_half (n : ℕ) (v : Fin 4 → Site n) : quadIso n v ≤ (n + 3) / 2 := by
  simp only [quadIso]
  exact max_le (max_le ((min_le_left _ _).trans (torusDist_le_half n _ _))
      ((min_le_left _ _).trans (torusDist_le_half n _ _)))
    (max_le ((min_le_left _ _).trans (torusDist_le_half n _ _))
      ((min_le_left _ _).trans (torusDist_le_half n _ _)))

/-- Number of 4-tuples `v : Fin 4 → Site n` with `quadIso n v ≤ k` is at most
`15 * (n + 3)^4 * (2*k + 1)^6`! -/
lemma card_quadIso_le (n k : ℕ) :
    (Finset.univ.filter (fun v : Fin 4 → Site n => quadIso n v ≤ k)).card ≤
    15 * (n + 3) ^ 4 * (2 * k + 1) ^ 6 := by
  let N := (n + 3) ^ 2
  have hN : Fintype.card (Site n) = N := by simp [Site, N, sq]
  have hNpos : 1 ≤ N := by dsimp [N]; exact Nat.one_le_pow 2 (n + 3) (by omega)
  have hB : 1 ≤ (2 * k + 1) ^ 2 := Nat.one_le_pow 2 (2 * k + 1) (by omega)
  -- Helper: given a pair `(a, b)` of distinct indices and remaining `(c, d)`, count tuples where
  -- `d(v a, v b) ≤ k` and EITHER `d(v c, v d) ≤ k` OR both `v c, v d` are within `k` of `{v a, v b}`.
  have hpair_count : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (Finset.univ.filter (fun v : Fin 4 → Site n =>
        torusDist n (v a) (v b) ≤ k ∧
        (torusDist n (v c) (v d) ≤ k ∨
          ((torusDist n (v c) (v a) ≤ k ∨ torusDist n (v c) (v b) ≤ k) ∧
           (torusDist n (v d) (v a) ≤ k ∨ torusDist n (v d) (v b) ≤ k))))).card ≤
      5 * N ^ 2 * (2 * k + 1) ^ 6 := by
    intro a b c d hab hac had hbc hbd hcd
    let e4 : (Fin 4 → Site n) ≃ (Site n × Site n) × (Site n × Site n) :=
      { toFun := fun v => ((v a, v b), (v c, v d))
        invFun := fun p i =>
          if i = a then p.1.1 else if i = b then p.1.2 else if i = c then p.2.1 else p.2.2
        left_inv := fun v => by
          funext i
          have hfin : i = a ∨ i = b ∨ i = c ∨ i = d := by
            fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
              first | contradiction | (fin_cases i <;> decide)
          rcases hfin with rfl | rfl | rfl | rfl
          · simp
          · simp [hab.symm]
          · simp [hac.symm, hbc.symm]
          · simp [had.symm, hbd.symm, hcd.symm]
        right_inv := fun ⟨⟨x, y⟩, ⟨z, w⟩⟩ => by
          simp [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm] }
    let P1 := (Finset.univ : Finset (Site n)).sigma (fun x => Finset.univ.filter (fun y => torusDist n x y ≤ k))
    have hP1 : P1.card ≤ N * (2 * k + 1) ^ 2 := by
      rw [Finset.card_sigma]
      calc ∑ x : Site n, (Finset.univ.filter (fun y => torusDist n x y ≤ k)).card
            ≤ ∑ _x : Site n, (2 * k + 1) ^ 2 := Finset.sum_le_sum (fun x _ => card_torusBall_le n x k)
        _ = N * (2 * k + 1) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, hN, smul_eq_mul]
    -- Case 1: `(x, y) ∈ P1` and `(z, w) ∈ P1` → at most `P1.card^2 ≤ N^2 * (2*k+1)^4 ≤ N^2 * (2*k+1)^6`
    let S1 : Finset (Fin 4 → Site n) := Finset.univ.filter (fun v => torusDist n (v a) (v b) ≤ k ∧ torusDist n (v c) (v d) ≤ k)
    have hS1 : S1.card ≤ N ^ 2 * (2 * k + 1) ^ 6 := by
      have hcard : S1.card ≤ (P1 ×ˢ P1).card := by
        refine Finset.card_le_card_of_injOn (fun v => (⟨v a, v b⟩, ⟨v c, v d⟩)) ?_ ?_
        · intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          exact Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1⟩⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.2⟩⟩⟩
        · intro v₁ _ v₂ _ heq
          apply e4.injective
          have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
          exact Prod.ext (Prod.ext (congrArg Sigma.fst h1) (congrArg Sigma.snd h1))
            (Prod.ext (congrArg Sigma.fst h2) (congrArg Sigma.snd h2))
      rw [Finset.card_product] at hcard
      have h2 := Nat.mul_le_mul hP1 hP1
      have h3 : (N * (2 * k + 1) ^ 2) * (N * (2 * k + 1) ^ 2) = N ^ 2 * (2 * k + 1) ^ 4 := by ring
      have h4 : (2 * k + 1) ^ 4 ≤ (2 * k + 1) ^ 6 := by
        have : (2 * k + 1) ^ 6 = (2 * k + 1) ^ 4 * (2 * k + 1) ^ 2 := by ring
        rw [this]; exact Nat.le_mul_of_pos_right _ (by positivity)
      nlinarith
    -- Case 2: `(x, y) ∈ P1`, and each of `z, w` lies in `Ball(x, k) ∪ Ball(y, k)` (size `≤ 2 * (2*k+1)^2`)!
    let S2 : Finset (Fin 4 → Site n) := Finset.univ.filter (fun v =>
      torusDist n (v a) (v b) ≤ k ∧
      (torusDist n (v c) (v a) ≤ k ∨ torusDist n (v c) (v b) ≤ k) ∧
      (torusDist n (v d) (v a) ≤ k ∨ torusDist n (v d) (v b) ≤ k))
    have hS2 : S2.card ≤ 4 * N ^ 2 * (2 * k + 1) ^ 6 := by
      let Bxy (p : (x : Site n) × Site n) : Finset (Site n) :=
        Finset.univ.filter (fun z => torusDist n p.1 z ≤ k) ∪
        Finset.univ.filter (fun z => torusDist n p.2 z ≤ k)
      have hBxy : ∀ p, (Bxy p).card ≤ 2 * (2 * k + 1) ^ 2 := fun p =>
        (Finset.card_union_le _ _).trans (by
          have h1 := card_torusBall_le n p.1 k; have h2 := card_torusBall_le n p.2 k; omega)
      have hcard : S2.card ≤ (P1.sigma (fun p => Bxy p ×ˢ Bxy p)).card := by
        refine Finset.card_le_card_of_injOn (fun v => ⟨⟨v a, v b⟩, (v c, v d)⟩) ?_ ?_
        · intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1⟩⟩, ?_⟩
          refine Finset.mem_product.mpr ⟨?_, ?_⟩
          · rcases hv'.2.1 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [torusDist_symm]⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [torusDist_symm]⟩)
          · rcases hv'.2.2 with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [torusDist_symm]⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [torusDist_symm]⟩)
        · intro v₁ _ v₂ _ heq
          apply e4.injective
          have h1 := congrArg Sigma.fst heq; have h2 := congrArg Sigma.snd heq
          exact Prod.ext (Prod.ext (congrArg Sigma.fst h1) (congrArg Sigma.snd h1)) h2
      rw [Finset.card_sigma] at hcard
      calc
        S2.card ≤ ∑ p ∈ P1, (Bxy p ×ˢ Bxy p).card := hcard
        _ ≤ ∑ _p ∈ P1, (2 * (2 * k + 1) ^ 2) * (2 * (2 * k + 1) ^ 2) := by
              apply Finset.sum_le_sum; intro p _
              rw [Finset.card_product]; exact Nat.mul_le_mul (hBxy p) (hBxy p)
        _ = P1.card * (4 * (2 * k + 1) ^ 4) := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ (N * (2 * k + 1) ^ 2) * (4 * (2 * k + 1) ^ 4) := Nat.mul_le_mul_right _ hP1
        _ = 4 * N * (2 * k + 1) ^ 6 := by ring
        _ ≤ 4 * N ^ 2 * (2 * k + 1) ^ 6 := by
              have : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N (by omega)
              nlinarith
    have hsub : Finset.univ.filter (fun v : Fin 4 → Site n =>
        torusDist n (v a) (v b) ≤ k ∧
        (torusDist n (v c) (v d) ≤ k ∨
          ((torusDist n (v c) (v a) ≤ k ∨ torusDist n (v c) (v b) ≤ k) ∧
           (torusDist n (v d) (v a) ≤ k ∨ torusDist n (v d) (v b) ≤ k)))) ⊆ S1 ∪ S2 := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      rcases hv'.2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.1, h2⟩)
    calc
      _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le S1 S2
      _ ≤ N ^ 2 * (2 * k + 1) ^ 6 + 4 * N ^ 2 * (2 * k + 1) ^ 6 := Nat.add_le_add hS1 hS2
      _ = 5 * N ^ 2 * (2 * k + 1) ^ 6 := by ring
  -- Partition `quadIso ≤ k` into the 3 choices of partner `b ∈ {1, 2, 3}` for index `0`!
  let T (b c d : Fin 4) := Finset.univ.filter (fun v : Fin 4 → Site n =>
    torusDist n (v 0) (v b) ≤ k ∧
    (torusDist n (v c) (v d) ≤ k ∨
      ((torusDist n (v c) (v 0) ≤ k ∨ torusDist n (v c) (v b) ≤ k) ∧
       (torusDist n (v d) (v 0) ≤ k ∨ torusDist n (v d) (v b) ≤ k))))
  have hsub3 : Finset.univ.filter (fun v : Fin 4 → Site n => quadIso n v ≤ k) ⊆
      T 1 2 3 ∪ (T 2 1 3 ∪ T 3 1 2) := by
    intro v hv
    have hq : quadIso n v ≤ k := (Finset.mem_filter.mp hv).2
    simp only [quadIso, max_le_iff, min_le_iff] at hq
    rcases hq with ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    rcases h0 with h01 | h02 | h03
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, ?_⟩
      by_cases h23 : torusDist n (v 2) (v 3) ≤ k
      · exact Or.inl h23
      · right; constructor
        · rcases h2 with a | b | c; exact Or.inl a; exact Or.inr b; exact absurd c h23
        · rcases h3 with a | b | c
          · exact Or.inl a
          · exact Or.inr b
          · rw [torusDist_symm] at c; exact absurd c h23
    · apply Finset.mem_union_right; apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h02, ?_⟩
      by_cases h13 : torusDist n (v 1) (v 3) ≤ k
      · exact Or.inl h13
      · right; constructor
        · rcases h1 with a | b | c; exact Or.inl a; exact Or.inr b; exact absurd c h13
        · rcases h3 with a | b | c
          · exact Or.inl a
          · rw [torusDist_symm] at b; exact absurd b h13
          · exact Or.inr c
    · apply Finset.mem_union_right; apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h03, ?_⟩
      by_cases h12 : torusDist n (v 1) (v 2) ≤ k
      · exact Or.inl h12
      · right; constructor
        · rcases h1 with a | b | c; exact Or.inl a; exact absurd b h12; exact Or.inr c
        · rcases h2 with a | b | c
          · exact Or.inl a
          · rw [torusDist_symm] at b; exact absurd b h12
          · exact Or.inr c
  have c1 := hpair_count 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c2 := hpair_count 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have c3 := hpair_count 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have htot := ((Finset.card_le_card hsub3).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  have hN4 : N ^ 2 = (n + 3) ^ 4 := by dsimp [N]; ring
  rw [← hN4]
  calc
    _ ≤ (T 1 2 3).card + ((T 2 1 3).card + (T 3 1 2).card) := htot
    _ ≤ 5 * N ^ 2 * (2 * k + 1) ^ 6 + (5 * N ^ 2 * (2 * k + 1) ^ 6 + 5 * N ^ 2 * (2 * k + 1) ^ 6) :=
          Nat.add_le_add c1 (Nat.add_le_add c2 c3)
    _ = 15 * N ^ 2 * (2 * k + 1) ^ 6 := by ring

/-! ## 2. Four-point exponential decay & `O(m^4)` fourth moment for `F - N/2` and `D = F - I` -/

/-- Centered single-site observable: for `isDiff = false`, `1_{t v} - 1/2`; for `isDiff = true`, `1_{t v} - 1_{s v}`. -/
noncomputable def siteObs (isDiff : Bool) {n : ℕ} (s t : State n) (v : Site n) : ℝ :=
  (if t v = true then 1 else 0) - (if isDiff then (if s v = true then 1 else 0) else 1 / 2)

lemma abs_siteObs_le_one (isDiff : Bool) {n : ℕ} (s t : State n) (v : Site n) :
    |siteObs isDiff s t v| ≤ 1 := by
  unfold siteObs
  cases isDiff <;> cases t v <;> cases s v <;> norm_num

lemma siteObs_not (isDiff : Bool) {n : ℕ} (s t : State n) (v : Site n) :
    siteObs isDiff (fun u => !s u) (fun u => !t u) v = -siteObs isDiff s t v := by
  unfold siteObs
  cases isDiff <;> cases ht : t v <;> cases hs : s v <;> simp [ht, hs] <;> norm_num

lemma sum_siteObs_count {n : ℕ} (s t : State n) :
    ∑ v : Site n, siteObs false s t v = (ones t : ℝ) - ((n + 3) ^ 2 : ℝ) / 2 := by
  unfold siteObs ones
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have h1 : (∑ v : Site n, if t v = true then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun v : Site n => t v = true)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Fintype.card (Site n) : ℝ) = ((n + 3) ^ 2 : ℝ) := by
    simp [Site, Fintype.card_prod, Fintype.card_fin, sq]
  rw [h1, hcard]; ring

lemma sum_siteObs_diff {n : ℕ} (s t : State n) :
    ∑ v : Site n, siteObs true s t v = (ones t : ℝ) - (ones s : ℝ) := by
  unfold siteObs ones
  simp only [↓reduceIte, Finset.sum_sub_distrib]
  have h1 : ∀ u : State n, (∑ v : Site n, if u v = true then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun v : Site n => u v = true)).card : ℝ) := fun u => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1 t, h1 s]

/-- **Four-point exponential decay**: for `n + 3 ≥ 20` and any `v : Fin 4 → Site n`,
`|clockExp n p K (∏ i, siteObs isDiff s t (v i))| ≤ C₄ * exp (-c₄ * quadIso n v)`. -/
lemma four_point_decay (hloc : LocalApproxSpec) (isDiff : Bool)
    {n : ℕ} (hn : 17 ≤ n) (v : Fin 4 → Site n)
    {p : ℝ} (hp0 : 0 < p) (hp_le : p ≤ hloc.p₀) {K : ℕ} (hKp : hloc.T₀ ≤ (K : ℝ) * p) :
    |clockExp n p K (fun s t => ∏ i : Fin 4, siteObs isDiff s t (v i))| ≤
      (64 * max 1 hloc.C * Real.exp hloc.c) * Real.exp (-(hloc.c / 5) * (quadIso n v : ℝ)) := by
  have hp1 : p ≤ 1 := hp_le.trans hloc.hp₀_le
  let h := quadIso n v
  let C4 := 64 * max 1 hloc.C * Real.exp hloc.c
  -- Case 1: `h < 5` → trivial bound `1 ≤ C4 * exp (-c/5 * h)`!
  by_cases hh : h < 5
  · have hle1 : |clockExp n p K (fun s t => ∏ i : Fin 4, siteObs isDiff s t (v i))| ≤ 1 := by
      unfold clockExp
      have htri : |∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          torusWeight n p K s ω * ∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i)| ≤
          ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω := by
        calc
          _ ≤ ∑ s : State n, |∑ ω : Fin K → Site n → Bool,
                torusWeight n p K s ω * ∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
                |torusWeight n p K s ω * ∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i)| :=
              Finset.sum_le_sum (fun s _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω := by
              apply Finset.sum_le_sum; intro s _
              apply Finset.sum_le_sum; intro ω _
              rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
              have hprod : |∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i)| ≤ 1 := by
                rw [Finset.abs_prod]
                exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => abs_siteObs_le_one isDiff _ _ _)
              nlinarith [torusWeight_nonneg n hp0.le hp1 K s ω]
      have hrew : (Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
          clockWeight p K ω * ∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i) =
          ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
            torusWeight n p K s ω * ∏ i : Fin 4, siteObs isDiff s (execFin (torusGraph n) false s ω) (v i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _
        unfold torusWeight; ring
      rw [hrew]
      exact htri.trans_eq (sum_torusWeight_eq_one n p K)
    have hge1 : 1 ≤ C4 * Real.exp (-(hloc.c / 5) * (h : ℝ)) := by
      dsimp only [C4]
      have h1 : 1 ≤ 64 * max 1 hloc.C := by have := le_max_left 1 hloc.C; linarith
      have h2 : 1 ≤ Real.exp hloc.c * Real.exp (-(hloc.c / 5) * (h : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        have : (h : ℝ) ≤ 5 := by exact_mod_cast hh.le
        have := hloc.hc; nlinarith
      rw [mul_assoc]
      exact one_le_mul_of_one_le_of_one_le h1 h2
    exact hle1.trans hge1
  -- Case 2: `h ≥ 5` → set `L = h / 5 ≥ 1` (`4*L + 4 ≤ n + 3` and `2*L + 1 ≤ h`)!
  push Not at hh
  let L : ℕ := h / 5
  have h4L : 4 * L + 4 ≤ n + 3 := by
    have hhalf := quadIso_le_half n v
    dsimp [L, h]; omega
  have h2L : 2 * L + 1 ≤ h := by dsimp [L]; omega
  -- Pick the isolated index `i₀ : Fin 4` attaining `∀ j ≠ i₀, h ≤ torusDist n (v i₀) (v j)`!
  have hex_iso : ∃ i₀ : Fin 4, ∀ j : Fin 4, j ≠ i₀ → h ≤ torusDist n (v i₀) (v j) := by
    let m0 := min (torusDist n (v 0) (v 1)) (min (torusDist n (v 0) (v 2)) (torusDist n (v 0) (v 3)))
    let m1 := min (torusDist n (v 1) (v 0)) (min (torusDist n (v 1) (v 2)) (torusDist n (v 1) (v 3)))
    let m2 := min (torusDist n (v 2) (v 0)) (min (torusDist n (v 2) (v 1)) (torusDist n (v 2) (v 3)))
    let m3 := min (torusDist n (v 3) (v 0)) (min (torusDist n (v 3) (v 1)) (torusDist n (v 3) (v 2)))
    have hdef : h = max (max m0 m1) (max m2 m3) := rfl
    rcases le_total (max m0 m1) (max m2 m3) with h12 | h12
    · rw [max_eq_right h12] at hdef
      rcases le_total m2 m3 with h23 | h23
      · rw [max_eq_right h23] at hdef
        refine ⟨3, fun j hj => ?_⟩
        rw [hdef]; match j with
        | ⟨0, _⟩ => exact min_le_left _ _
        | ⟨1, _⟩ => exact (min_le_right _ _).trans (min_le_left _ _)
        | ⟨2, _⟩ => exact (min_le_right _ _).trans (min_le_right _ _)
        | ⟨3, _⟩ => exact absurd rfl hj
      · rw [max_eq_left h23] at hdef
        refine ⟨2, fun j hj => ?_⟩
        rw [hdef]; match j with
        | ⟨0, _⟩ => exact min_le_left _ _
        | ⟨1, _⟩ => exact (min_le_right _ _).trans (min_le_left _ _)
        | ⟨2, _⟩ => exact absurd rfl hj
        | ⟨3, _⟩ => exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [max_eq_left h12] at hdef
      rcases le_total m0 m1 with h01 | h01
      · rw [max_eq_right h01] at hdef
        refine ⟨1, fun j hj => ?_⟩
        rw [hdef]; match j with
        | ⟨0, _⟩ => exact min_le_left _ _
        | ⟨1, _⟩ => exact absurd rfl hj
        | ⟨2, _⟩ => exact (min_le_right _ _).trans (min_le_left _ _)
        | ⟨3, _⟩ => exact (min_le_right _ _).trans (min_le_right _ _)
      · rw [max_eq_left h01] at hdef
        refine ⟨0, fun j hj => ?_⟩
        rw [hdef]; match j with
        | ⟨0, _⟩ => exact absurd rfl hj
        | ⟨1, _⟩ => exact min_le_left _ _
        | ⟨2, _⟩ => exact (min_le_right _ _).trans (min_le_left _ _)
        | ⟨3, _⟩ => exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨i₀, hi₀⟩ := hex_iso
  -- Define raw & centered local approximations for each `i : Fin 4`!
  let rawLoc (i : Fin 4) (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
    (if localFinal n L K (v i) s ω = true then 1 else 0) -
    (if isDiff then (if s (v i) = true then 1 else 0) else 1 / 2)
  let meanLoc (i : Fin 4) : ℝ :=
    ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * rawLoc i s ω
  let Yloc (i : Fin 4) (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
    rawLoc i s ω - meanLoc i
  let Ytrue (i : Fin 4) (s : State n) (ω : Fin K → Site n → Bool) : ℝ :=
    siteObs isDiff s (execFin (torusGraph n) false s ω) (v i)
  have hraw_le : ∀ i s ω, |rawLoc i s ω| ≤ 1 := by
    intro i s ω; unfold rawLoc; cases isDiff <;> cases localFinal n L K (v i) s ω <;> cases s (v i) <;> norm_num
  have hmean_le : ∀ i, |meanLoc i| ≤ 1 := by
    intro i
    calc
      |meanLoc i| ≤ ∑ s, ∑ ω, |torusWeight n p K s ω * rawLoc i s ω| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ s, ∑ ω, torusWeight n p K s ω := by
          apply Finset.sum_le_sum; intro s _
          apply Finset.sum_le_sum; intro ω _
          rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
          nlinarith [hraw_le i s ω, torusWeight_nonneg n hp0.le hp1 K s ω]
      _ = 1 := sum_torusWeight_eq_one n p K
  have hYloc_le : ∀ i s ω, |Yloc i s ω| ≤ 2 := fun i s ω =>
    (abs_sub _ _).trans (by linarith [hraw_le i s ω, hmean_le i])
  -- Mean of `Ytrue i` is 0 by bit-flip symmetry (`clockExp_flip`)!
  have hYtrue_mean0 : ∀ i : Fin 4,
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * Ytrue i s ω = 0 := by
    intro i
    have hclk_eq : clockExp n p K (fun s t => siteObs isDiff s t (v i)) =
        ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * Ytrue i s ω := by
      unfold clockExp torusWeight Ytrue
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
    rw [← hclk_eq]
    have hf := clockExp_flip n p K (fun s t => siteObs isDiff s t (v i))
    have hneg : clockExp n p K (fun s t => siteObs isDiff (fun u => !s u) (fun u => !t u) (v i)) =
        -clockExp n p K (fun s t => siteObs isDiff s t (v i)) := by
      simp_rw [siteObs_not]
      unfold clockExp; simp_rw [mul_neg, Finset.sum_neg_distrib, mul_neg]
    linarith
  -- Error between `Ytrue i` and `Yloc i` in `L¹` is at most `2 * hloc.C * exp (-hloc.c * L)`!
  have hL1_err : ∀ i : Fin 4,
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω| ≤
      2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
    intro i
    have hraw_err : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * |Ytrue i s ω - rawLoc i s ω| ≤
        hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
      refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun ω _ => ?_).trans
        (hloc.approx n L h4L (v i) hp0 hp_le K hKp)
      apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
      unfold Ytrue rawLoc siteObs
      by_cases heq : execFin (torusGraph n) false s ω (v i) = localFinal n L K (v i) s ω
      · simp [heq]
      · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte, sub_sub_sub_cancel_right]
        cases execFin (torusGraph n) false s ω (v i) <;>
          cases localFinal n L K (v i) s ω <;> norm_num
    have hmean_err : |meanLoc i| ≤ hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
      have hsub : meanLoc i = -(∑ s, ∑ ω, torusWeight n p K s ω * (Ytrue i s ω - rawLoc i s ω)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hYtrue_mean0 i, zero_sub, neg_neg]
        rfl
      rw [hsub, abs_neg]
      calc
        _ ≤ ∑ s, ∑ ω, |torusWeight n p K s ω * (Ytrue i s ω - rawLoc i s ω)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ s, ∑ ω, torusWeight n p K s ω * |Ytrue i s ω - rawLoc i s ω| := by
            apply Finset.sum_congr rfl; intro s _
            apply Finset.sum_congr rfl; intro ω _
            rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
        _ ≤ hloc.C * Real.exp (-hloc.c * (L : ℝ)) := hraw_err
    calc
      ∑ s, ∑ ω, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω|
          ≤ ∑ s, ∑ ω, torusWeight n p K s ω * (|Ytrue i s ω - rawLoc i s ω| + |meanLoc i|) := by
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro ω _
            apply mul_le_mul_of_nonneg_left _ (torusWeight_nonneg n hp0.le hp1 K s ω)
            have : Ytrue i s ω - Yloc i s ω = (Ytrue i s ω - rawLoc i s ω) + meanLoc i := by
              unfold Yloc; ring
            rw [this]; exact abs_add_le _ _
      _ = (∑ s, ∑ ω, torusWeight n p K s ω * |Ytrue i s ω - rawLoc i s ω|) +
          (∑ s, ∑ ω, torusWeight n p K s ω) * |meanLoc i| := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ hloc.C * Real.exp (-hloc.c * (L : ℝ)) + 1 * (hloc.C * Real.exp (-hloc.c * (L : ℝ))) := by
            rw [sum_torusWeight_eq_one]; linarith
      _ = 2 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by ring
  -- Key independence: `E[∏ i, Yloc i] = 0` because `embedBox n L (v i₀)` is disjoint from `embedBox n L (v j)` (`j ≠ i₀`)!
  have hYloc_prod_zero :
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (∏ i : Fin 4, Yloc i s ω) = 0 := by
    let S : Finset (Site n) := Finset.univ.image (embedBox n L (v i₀))
    have hmem_i0 : ∀ u : Fin (2 * L + 1) × Fin (2 * L + 1), embedBox n L (v i₀) u ∈ S :=
      fun u => Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
    have hnotmem_other : ∀ j : Fin 4, j ≠ i₀ → ∀ u : Fin (2 * L + 1) × Fin (2 * L + 1),
        embedBox n L (v j) u ∉ S := by
      intro j hj u hmem
      obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp hmem
      exact embedBox_disjoint n L h4L (h2L.trans (hi₀ j hj)) u0 u hu0
    have hmem_i0_v : v i₀ ∈ S := embedBox_center n L (v i₀) ▸ hmem_i0 (boxCenter L)
    have hnotmem_other_v : ∀ j : Fin 4, j ≠ i₀ → v j ∉ S :=
      fun j hj => embedBox_center n L (v j) ▸ hnotmem_other j hj (boxCenter L)
    -- Write `Yloc i₀` as a function of `(s|_S, ω|_S)` and `∏_{j ≠ i₀} Yloc j` as a function of `(s|_{Sᶜ}, ω|_{Sᶜ})`!
    let f1 : ({w // w ∈ S} → Bool) → (Fin K → {w // w ∈ S} → Bool) → ℝ := fun s₁ ω₁ =>
      ((if execFin (boxGraph (2 * L + 1)) false (fun u => s₁ ⟨embedBox n L (v i₀) u, hmem_i0 u⟩)
            (fun t u => ω₁ t ⟨embedBox n L (v i₀) u, hmem_i0 u⟩) (boxCenter L) = true then (1 : ℝ) else 0) -
       (if isDiff then (if s₁ ⟨v i₀, hmem_i0_v⟩ = true then 1 else 0) else 1 / 2)) -
      meanLoc i₀
    let f2 : ({w // w ∉ S} → Bool) → (Fin K → {w // w ∉ S} → Bool) → ℝ := fun s₂ ω₂ =>
      ∏ j ∈ Finset.univ.erase i₀,
        if hj : j ≠ i₀ then
          ((if execFin (boxGraph (2 * L + 1)) false
                (fun u => s₂ ⟨embedBox n L (v j) u, hnotmem_other j hj u⟩)
                (fun t u => ω₂ t ⟨embedBox n L (v j) u, hnotmem_other j hj u⟩) (boxCenter L) = true
            then (1 : ℝ) else 0) -
           (if isDiff then (if s₂ ⟨v j, hnotmem_other_v j hj⟩ = true then 1 else 0) else 1 / 2)) -
          meanLoc j
        else 1
    have hprod_eq : ∀ s ω,
        (∏ i : Fin 4, Yloc i s ω) =
        f1 (fun w => s w.1) (fun t w => ω t w.1) * f2 (fun w => s w.1) (fun t w => ω t w.1) := by
      intro s ω
      rw [← Finset.mul_prod_erase Finset.univ (fun i => Yloc i s ω) (Finset.mem_univ i₀)]
      congr 1
      apply Finset.prod_congr rfl; intro j hj
      have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
      dsimp only [f2]
      rw [dif_pos hne]
      rfl
    have htw : ∀ s ω, torusWeight n p K s ω = prodWeight (Site n) p K s ω := fun _ _ => rfl
    simp_rw [hprod_eq, htw]
    rw [sum_prodWeight_split S p K f1 f2]
    -- Show the first factor equals `∑ s ω, torusWeight * Yloc i₀ = meanLoc i₀ - meanLoc i₀ = 0`!
    have hf1_zero : (∑ s₁ : {w // w ∈ S} → Bool, ∑ ω₁ : Fin K → {w // w ∈ S} → Bool,
        prodWeight {w // w ∈ S} p K s₁ ω₁ * f1 s₁ ω₁) = 0 := by
      have h1 := sum_prodWeight_split S p K f1 (fun _ _ => (1 : ℝ))
      simp_rw [mul_one] at h1
      rw [sum_prodWeight_eq_one, mul_one] at h1
      rw [← h1]
      have hrew : ∀ s ω, f1 (fun w => s w.1) (fun t w => ω t w.1) = Yloc i₀ s ω := fun _ _ => rfl
      simp_rw [hrew, ← htw, Yloc, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_torusWeight_eq_one, one_mul]
      exact sub_self (meanLoc i₀)
    rw [hf1_zero, zero_mul]
  -- Telescoping bound: `|∏ a_i - ∏ b_i| ≤ 8 * ∑ |a_i - b_i|` when `|a_i| ≤ 1, |b_i| ≤ 2`!
  have hteles : ∀ (a b : Fin 4 → ℝ), (∀ i, |a i| ≤ 1) → (∀ i, |b i| ≤ 2) →
      |∏ i : Fin 4, a i - ∏ i : Fin 4, b i| ≤ 8 * ∑ i : Fin 4, |a i - b i| := by
    intro a b ha hb
    rw [Fin.prod_univ_four, Fin.prod_univ_four, Fin.sum_univ_four]
    have hdecomp : a 0 * a 1 * a 2 * a 3 - b 0 * b 1 * b 2 * b 3 =
        (a 0 - b 0) * (a 1 * a 2 * a 3) +
        b 0 * (a 1 - b 1) * (a 2 * a 3) +
        (b 0 * b 1) * (a 2 - b 2) * a 3 +
        (b 0 * b 1 * b 2) * (a 3 - b 3) := by ring
    rw [hdecomp]
    have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
    have g0 := hb 0; have g1 := hb 1; have g2 := hb 2; have g3 := hb 3
    have ha12 : |a 1| * |a 2| ≤ 1 := by
      simpa using mul_le_mul h1 h2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have ha123 : |a 1| * |a 2| * |a 3| ≤ 1 := by
      simpa using mul_le_mul ha12 h3 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have ha23 : |a 2| * |a 3| ≤ 1 := by
      simpa using mul_le_mul h2 h3 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hb01 : |b 0| * |b 1| ≤ 4 := by
      calc |b 0| * |b 1| ≤ 2 * 2 := mul_le_mul g0 g1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
        _ = 4 := by norm_num
    have hb012 : |b 0| * |b 1| * |b 2| ≤ 8 := by
      calc |b 0| * |b 1| * |b 2| ≤ 4 * 2 := mul_le_mul hb01 g2 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
        _ = 8 := by norm_num
    have t1 : |(a 0 - b 0) * (a 1 * a 2 * a 3)| ≤ 1 * |a 0 - b 0| := by
      rw [abs_mul, abs_mul, abs_mul, mul_comm |a 0 - b 0|]
      exact mul_le_mul_of_nonneg_right ha123 (abs_nonneg _)
    have t2 : |b 0 * (a 1 - b 1) * (a 2 * a 3)| ≤ 2 * |a 1 - b 1| := by
      rw [abs_mul, abs_mul, abs_mul]
      have hprod : |b 0| * (|a 2| * |a 3|) ≤ 2 := by
        simpa using mul_le_mul g0 ha23 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2)
      calc |b 0| * |a 1 - b 1| * (|a 2| * |a 3|) = (|b 0| * (|a 2| * |a 3|)) * |a 1 - b 1| := by ring
        _ ≤ 2 * |a 1 - b 1| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
    have t3 : |(b 0 * b 1) * (a 2 - b 2) * a 3| ≤ 4 * |a 2 - b 2| := by
      rw [abs_mul, abs_mul, abs_mul]
      have hprod : |b 0| * |b 1| * |a 3| ≤ 4 := by
        simpa using mul_le_mul hb01 h3 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
      calc |b 0| * |b 1| * |a 2 - b 2| * |a 3| = (|b 0| * |b 1| * |a 3|) * |a 2 - b 2| := by ring
        _ ≤ 4 * |a 2 - b 2| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
    have t4 : |(b 0 * b 1 * b 2) * (a 3 - b 3)| ≤ 8 * |a 3 - b 3| := by
      rw [abs_mul, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hb012 (abs_nonneg _)
    have htri : |((a 0 - b 0) * (a 1 * a 2 * a 3) + b 0 * (a 1 - b 1) * (a 2 * a 3) +
        (b 0 * b 1) * (a 2 - b 2) * a 3) + (b 0 * b 1 * b 2) * (a 3 - b 3)| ≤
        |(a 0 - b 0) * (a 1 * a 2 * a 3)| + |b 0 * (a 1 - b 1) * (a 2 * a 3)| +
        |(b 0 * b 1) * (a 2 - b 2) * a 3| + |(b 0 * b 1 * b 2) * (a 3 - b 3)| := by
      have hA := abs_add_le ((a 0 - b 0) * (a 1 * a 2 * a 3) + b 0 * (a 1 - b 1) * (a 2 * a 3) +
        (b 0 * b 1) * (a 2 - b 2) * a 3) ((b 0 * b 1 * b 2) * (a 3 - b 3))
      have hB := abs_add_le ((a 0 - b 0) * (a 1 * a 2 * a 3) + b 0 * (a 1 - b 1) * (a 2 * a 3))
        ((b 0 * b 1) * (a 2 - b 2) * a 3)
      have hC := abs_add_le ((a 0 - b 0) * (a 1 * a 2 * a 3)) (b 0 * (a 1 - b 1) * (a 2 * a 3))
      linarith
    linarith [abs_nonneg (a 0 - b 0), abs_nonneg (a 1 - b 1), abs_nonneg (a 2 - b 2), abs_nonneg (a 3 - b 3)]
  -- Combine!
  have hrew_clk : clockExp n p K (fun s t => ∏ i : Fin 4, siteObs isDiff s t (v i)) =
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        torusWeight n p K s ω * (∏ i : Fin 4, Ytrue i s ω - ∏ i : Fin 4, Yloc i s ω) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hYloc_prod_zero, sub_zero]
    unfold clockExp torusWeight Ytrue
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _; ring
  rw [hrew_clk]
  calc
    |∑ s, ∑ ω, torusWeight n p K s ω * (∏ i : Fin 4, Ytrue i s ω - ∏ i : Fin 4, Yloc i s ω)|
        ≤ ∑ s, ∑ ω, torusWeight n p K s ω * |∏ i : Fin 4, Ytrue i s ω - ∏ i : Fin 4, Yloc i s ω| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_))
          rw [abs_mul, abs_of_nonneg (torusWeight_nonneg n hp0.le hp1 K s ω)]
    _ ≤ ∑ s, ∑ ω, torusWeight n p K s ω * (8 * ∑ i : Fin 4, |Ytrue i s ω - Yloc i s ω|) := by
          apply Finset.sum_le_sum; intro s _
          apply Finset.sum_le_sum; intro ω _
          exact mul_le_mul_of_nonneg_left
            (hteles _ _ (fun i => abs_siteObs_le_one isDiff _ _ _) (fun i => hYloc_le i s ω))
            (torusWeight_nonneg n hp0.le hp1 K s ω)
    _ = 8 * ∑ i : Fin 4, ∑ s, ∑ ω, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω| := by
          have h1 : ∀ s ω, torusWeight n p K s ω * (8 * ∑ i : Fin 4, |Ytrue i s ω - Yloc i s ω|) =
              8 * ∑ i : Fin 4, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω| := by
            intro s ω
            simp_rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          simp_rw [h1]
          have h2 : ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
                (8 * ∑ i : Fin 4, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω|) =
              8 * ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
                ∑ i : Fin 4, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω| := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]
          rw [h2]
          congr 1
          trans (∑ s, ∑ i : Fin 4, ∑ ω, torusWeight n p K s ω * |Ytrue i s ω - Yloc i s ω|)
          · apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm
          · exact Finset.sum_comm
    _ ≤ 8 * ∑ _i : Fin 4, (2 * hloc.C * Real.exp (-hloc.c * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hL1_err i) (by norm_num)
    _ = 64 * hloc.C * Real.exp (-hloc.c * (L : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ ≤ C4 * Real.exp (-(hloc.c / 5) * (h : ℝ)) := by
          dsimp only [C4]
          rw [mul_assoc (64 * max 1 hloc.C), ← Real.exp_add]
          apply mul_le_mul (by linarith [le_max_right 1 hloc.C]) _ (Real.exp_pos _).le (by positivity)
          apply Real.exp_le_exp.mpr
          have hdiv : (h : ℝ) ≤ 5 * (L : ℝ) + 5 := by exact_mod_cast (show h ≤ 5 * (h / 5) + 5 by omega)
          have := hloc.hc; nlinarith

/-- Finite weighted polynomial-exponential sum bound: for any `α > 0`, there is `C_sum > 0`
independent of `M` such that `∑ k ∈ range M, (2*k + 1)^6 * exp (-α * k) ≤ C_sum`. -/
lemma sum_poly6_exp_le {α : ℝ} (hα : 0 < α) :
    ∃ C_sum : ℝ, 0 < C_sum ∧ ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ((2 * (k : ℝ) + 1) ^ 6) * Real.exp (-α * (k : ℝ)) ≤ C_sum := by
  let β : ℝ := α / 12
  have hβ : 0 < β := by positivity
  -- `2*k + 1 ≤ (2 / β + 1) * exp (β * k)` by `1 + β*k ≤ exp (β*k)`!
  have hlin : ∀ k : ℕ, 2 * (k : ℝ) + 1 ≤ (2 / β + 1) * Real.exp (β * (k : ℝ)) := by
    intro k
    have h1 := Real.add_one_le_exp (β * (k : ℝ))
    have h2 : (2 / β + 1) * (β * (k : ℝ) + 1) = 2 * (k : ℝ) + β * (k : ℝ) + 2 / β + 1 := by
      field_simp [hβ.ne']; ring
    have h3 : 2 * (k : ℝ) + 1 ≤ (2 / β + 1) * (β * (k : ℝ) + 1) := by
      rw [h2]; linarith [mul_nonneg hβ.le (Nat.cast_nonneg k), div_pos (by norm_num : (0 : ℝ) < 2) hβ]
    exact h3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  let r : ℝ := Real.exp (-(α / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  refine ⟨(2 / β + 1) ^ 6 * (1 - r)⁻¹, by positivity, fun M => ?_⟩
  have hterm : ∀ k : ℕ, ((2 * (k : ℝ) + 1) ^ 6) * Real.exp (-α * (k : ℝ)) ≤
      (2 / β + 1) ^ 6 * r ^ k := by
    intro k
    have hpow := pow_le_pow_left₀ (by positivity) (hlin k) 6
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-α * (k : ℝ))).le
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    dsimp [r, β]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  calc
    ∑ k ∈ Finset.range M, ((2 * (k : ℝ) + 1) ^ 6) * Real.exp (-α * (k : ℝ))
        ≤ ∑ k ∈ Finset.range M, (2 / β + 1) ^ 6 * r ^ k := Finset.sum_le_sum (fun k _ => hterm k)
    _ = (2 / β + 1) ^ 6 * ∑ k ∈ Finset.range M, r ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 / β + 1) ^ 6 * (1 - r)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [geom_sum_eq hr1.ne, inv_eq_one_div,
              show (r ^ M - 1) / (r - 1) = (1 - r ^ M) / (1 - r) by rw [← neg_div_neg_eq]; congr 1 <;> ring]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 M]) (by linarith)

private lemma clockExp_pow4_eq_sum (n : ℕ) (p : ℝ) (K : ℕ) (f : State n → State n → Site n → ℝ) :
    clockExp n p K (fun s t => (∑ v : Site n, f s t v) ^ 4) =
      ∑ v : Fin 4 → Site n, clockExp n p K (fun s t => ∏ i : Fin 4, f s t (v i)) := by
  unfold clockExp
  have hlhs : (Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        clockWeight p K ω * (∑ v : Site n, f s (execFin (torusGraph n) false s ω) v) ^ 4 =
      ∑ s : State n, ∑ ω : Fin K → Site n → Bool, ∑ v : Fin 4 → Site n,
        (Fintype.card (State n) : ℝ)⁻¹ *
          (clockWeight p K ω * ∏ i : Fin 4, f s (execFin (torusGraph n) false s ω) (v i)) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ω _
    rw [Fintype.sum_pow, Finset.mul_sum, Finset.mul_sum]
  have hrhs : (∑ v : Fin 4 → Site n, (Fintype.card (State n) : ℝ)⁻¹ * ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        clockWeight p K ω * ∏ i : Fin 4, f s (execFin (torusGraph n) false s ω) (v i)) =
      ∑ v : Fin 4 → Site n, ∑ s : State n, ∑ ω : Fin K → Site n → Bool,
        (Fintype.card (State n) : ℝ)⁻¹ *
          (clockWeight p K ω * ∏ i : Fin 4, f s (execFin (torusGraph n) false s ω) (v i)) := by
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]
  rw [hlhs, hrhs]
  trans (∑ s : State n, ∑ v : Fin 4 → Site n, ∑ ω : Fin K → Site n → Bool,
    (Fintype.card (State n) : ℝ)⁻¹ *
      (clockWeight p K ω * ∏ i : Fin 4, f s (execFin (torusGraph n) false s ω) (v i)))
  · apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm
  · exact Finset.sum_comm

private lemma sum_quadIso_bucket_le (n : ℕ) (f : (Fin 4 → Site n) → ℝ) (g : ℕ → ℝ)
    (hg_nonneg : ∀ k, 0 ≤ g k) (hfg : ∀ v, f v ≤ g (quadIso n v)) :
    ∑ v : Fin 4 → Site n, f v ≤
      ∑ k ∈ Finset.range (n + 3), ((15 * (n + 3) ^ 4 * (2 * k + 1) ^ 6 : ℕ) : ℝ) * g k := by
  have h1 : ∑ v : Fin 4 → Site n, f v ≤ ∑ v : Fin 4 → Site n, g (quadIso n v) :=
    Finset.sum_le_sum fun v _ => hfg v
  refine h1.trans ?_
  have hmap : ∀ v ∈ (Finset.univ : Finset (Fin 4 → Site n)), quadIso n v ∈ Finset.range (n + 3) :=
    fun v _ => Finset.mem_range.mpr (by have := quadIso_le_half n v; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_le_sum; intro k _
  refine (Finset.sum_le_sum fun v hv => le_of_eq (congrArg g (Finset.mem_filter.mp hv).2)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg_nonneg k)
  have hsub : ∀ {s : Finset (Fin 4 → Site n)}, (∀ v ∈ s, quadIso n v = k) →
      s.card ≤ (Finset.univ.filter (fun v : Fin 4 → Site n => quadIso n v ≤ k)).card := by
    intro s hs
    apply Finset.card_le_card_of_injOn id
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_of_eq (hs v hv)
    · intro _ _ _ _ h; exact h
  exact_mod_cast (hsub fun v hv => (Finset.mem_filter.mp hv).2).trans (card_quadIso_le n k)

private lemma clockExp_fourth_moment_le (hloc : LocalApproxSpec) (isDiff : Bool)
    {C_sum : ℝ} (hsum_le : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ((2 * (k : ℝ) + 1) ^ 6) * Real.exp (-(hloc.c / 5) * (k : ℝ)) ≤ C_sum)
    {n : ℕ} (hn : 17 ≤ n) {p : ℝ} {K : ℕ}
    (hp0 : 0 < p) (hp_le : p ≤ hloc.p₀) (hKp : hloc.T₀ ≤ (K : ℝ) * p) :
    clockExp n p K (fun s t => (∑ v : Site n, siteObs isDiff s t v) ^ 4) ≤
      15 * (64 * max 1 hloc.C * Real.exp hloc.c) * C_sum * ((n + 3 : ℝ) ^ 4) := by
  have hC4_nonneg : 0 ≤ 64 * max 1 hloc.C * Real.exp hloc.c := by
    have := hloc.hC; positivity
  rw [clockExp_pow4_eq_sum]
  refine (sum_quadIso_bucket_le n
    (fun v => clockExp n p K (fun s t => ∏ i : Fin 4, siteObs isDiff s t (v i)))
    (fun k => 64 * max 1 hloc.C * Real.exp hloc.c * Real.exp (-(hloc.c / 5) * (k : ℝ)))
    (fun k => mul_nonneg hC4_nonneg (Real.exp_pos _).le)
    (fun v => (le_abs_self _).trans (four_point_decay hloc isDiff hn v hp0 hp_le hKp))).trans ?_
  calc
    ∑ k ∈ Finset.range (n + 3),
        ((15 * (n + 3) ^ 4 * (2 * k + 1) ^ 6 : ℕ) : ℝ) *
          (64 * max 1 hloc.C * Real.exp hloc.c * Real.exp (-(hloc.c / 5) * (k : ℝ)))
        = (15 * (64 * max 1 hloc.C * Real.exp hloc.c) * ((n + 3 : ℝ) ^ 4)) *
            ∑ k ∈ Finset.range (n + 3), ((2 * (k : ℝ) + 1) ^ 6) * Real.exp (-(hloc.c / 5) * (k : ℝ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; push_cast; ring
    _ ≤ (15 * (64 * max 1 hloc.C * Real.exp hloc.c) * ((n + 3 : ℝ) ^ 4)) * C_sum :=
          mul_le_mul_of_nonneg_left (hsum_le (n + 3)) (by positivity)
    _ = 15 * (64 * max 1 hloc.C * Real.exp hloc.c) * C_sum * ((n + 3 : ℝ) ^ 4) := by ring

/-- **Fourth moment upper bound (`O(m^4)`)** for BOTH `F - N/2` (`isDiff = false`) and `D = F - I` (`isDiff = true`)! -/
theorem fourth_moment_upper_bound (hloc : LocalApproxSpec) (isDiff : Bool) :
    ∃ C_mom : ℝ, 0 < C_mom ∧ ∀ n : ℕ, 17 ≤ n →
      torusExp n (fun s t => (∑ v : Site n, siteObs isDiff s t v) ^ 4) ≤
        C_mom * ((n + 3 : ℝ) ^ 4) := by
  obtain ⟨C_sum, hC_sum, hsum_le⟩ := sum_poly6_exp_le (div_pos hloc.hc (by norm_num : (0 : ℝ) < 5))
  refine ⟨15 * (64 * max 1 hloc.C * Real.exp hloc.c) * C_sum, by positivity, fun n hn => ?_⟩
  apply torusExp_le_of_clockExp
  intro δ hδ
  obtain ⟨p, L_blk, K, hp0, hp_le, hp1, hKp, hK, htv, _⟩ :=
    exists_bridge_params n hloc.hp₀ hloc.hT₀ hδ
  exact ⟨p, L_blk, K, hp0.le, hp1, hK, htv,
    (clockExp_fourth_moment_le hloc isDiff hsum_le hn hp0 hp_le hKp).trans
      (le_add_of_nonneg_right hδ.le)⟩

/-! ## 3. Generic finite-support standardization + `H2` for `countLaw` and `ratioLaw` -/

/-- Generic standardization helper for any probability measure `μ` supported on `[0, B]` with `σ > 0`. -/
lemma std_properties {μ : Measure ℝ} [IsProbabilityMeasure μ] {B C : ℝ} (_hB : 0 ≤ B)
    (hsupp : ∀ᵐ y ∂μ, |y| ≤ B)
    (hσ : 0 < Real.sqrt (∫ y : ℝ, (y - ∫ z, z ∂μ) ^ 2 ∂μ))
    (h4 : (∫ y : ℝ, (y - ∫ z, z ∂μ) ^ 4 ∂μ) / (∫ y : ℝ, (y - ∫ z, z ∂μ) ^ 2 ∂μ) ^ 2 ≤ C) :
    let m := ∫ y : ℝ, y ∂μ
    let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
    let ν := μ.map (fun y : ℝ => (y - m) / σ)
    0 < σ ∧ MemLp id 3 ν ∧ (∫ y : ℝ, y ∂ν) = 0 ∧
      (∫ y : ℝ, y ^ 2 ∂ν) = 1 ∧ (∫ y : ℝ, |y| ^ 3 ∂ν) ≤ 1 + C := by
  intro m σ ν
  have hvar_pos : 0 < ∫ y : ℝ, (y - m) ^ 2 ∂μ := by
    by_contra hle; push Not at hle
    have : σ = 0 := Real.sqrt_eq_zero_of_nonpos hle
    linarith
  have hσ_sq : σ ^ 2 = ∫ y : ℝ, (y - m) ^ 2 ∂μ := Real.sq_sqrt hvar_pos.le
  have hmeas : AEMeasurable (fun y : ℝ => (y - m) / σ) μ := by fun_prop
  have hbound_id : ∀ᵐ y ∂μ, ‖y‖ ≤ B := hsupp
  have hint_id : Integrable (fun y : ℝ => y) μ :=
    Integrable.of_bound (by fun_prop) B hbound_id
  have hbound_std : ∀ᵐ y ∂μ, ‖(y - m) / σ‖ ≤ (B + |m|) / σ := by
    filter_upwards [hsupp] with y hy
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right ((abs_sub y m).trans (by linarith)) hσ.le
  have hmem3 : MemLp id 3 ν := by
    rw [memLp_map_measure_iff (by fun_prop) hmeas]
    exact MemLp.of_bound (by fun_prop) ((B + |m|) / σ) hbound_std
  refine ⟨hσ, hmem3, ?_, ?_, ?_⟩
  · -- Mean 0
    rw [integral_map hmeas (by fun_prop)]
    simp_rw [div_eq_mul_inv, integral_mul_const]
    rw [integral_sub hint_id (integrable_const m), integral_const, probReal_univ, one_smul]
    simp [m]
  · -- Variance 1
    rw [integral_map hmeas (by fun_prop)]
    simp_rw [div_pow, div_eq_mul_inv, integral_mul_const]
    rw [hσ_sq, mul_inv_cancel₀ hvar_pos.ne']
  · -- Third moment ≤ 1 + fourth moment ≤ 1 + C
    rw [integral_map hmeas (by fun_prop)]
    have hpt : ∀ y : ℝ, |(y - m) / σ| ^ 3 ≤ 1 + ((y - m) / σ) ^ 4 := by
      intro y
      have ha : 0 ≤ |(y - m) / σ| := abs_nonneg _
      have hsq : |(y - m) / σ| ^ 4 = ((y - m) / σ) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [← hsq]
      by_cases hle1 : |(y - m) / σ| ≤ 1
      · nlinarith [pow_nonneg ha 2, pow_nonneg ha 3]
      · nlinarith [pow_nonneg ha 2, pow_nonneg ha 3]
    have hint3 : Integrable (fun y : ℝ => |(y - m) / σ| ^ 3) μ := by
      refine Integrable.of_bound (by fun_prop) (((B + |m|) / σ) ^ 3) ?_
      filter_upwards [hbound_std] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ hy) 3
    have hint4 : Integrable (fun y : ℝ => ((y - m) / σ) ^ 4) μ := by
      refine Integrable.of_bound (by fun_prop) (((B + |m|) / σ) ^ 4) ?_
      filter_upwards [hbound_std] with y hy
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.norm_eq_abs _ ▸ hy) 4
    calc
      ∫ y : ℝ, |(y - m) / σ| ^ 3 ∂μ
          ≤ ∫ y : ℝ, (1 + ((y - m) / σ) ^ 4) ∂μ :=
            integral_mono hint3 ((integrable_const 1).add hint4) hpt
      _ = 1 + (∫ y : ℝ, (y - m) ^ 4 ∂μ) / (∫ y : ℝ, (y - m) ^ 2 ∂μ) ^ 2 := by
            rw [integral_add (integrable_const 1) hint4, integral_const, probReal_univ, one_smul]
            congr 1
            simp_rw [div_pow, div_eq_mul_inv, integral_mul_const]
            rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ_sq]
      _ ≤ 1 + C := by linarith

/-- Support bound `|y| ≤ (n + 3)^2` a.e. for both `countLaw n` and `ratioLaw n`. -/
lemma ae_bound_countLaw (n : ℕ) : ∀ᵐ y ∂countLaw n, |y| ≤ ((n + 3) ^ 2 : ℝ) := by
  have hmeas : MeasurableSet {y : ℝ | ¬ |y| ≤ ((n + 3) ^ 2 : ℝ)} :=
    (isClosed_le continuous_abs continuous_const).measurableSet.compl
  have hzero : (countLaw n) {y : ℝ | ¬ |y| ≤ ((n + 3) ^ 2 : ℝ)} = 0 := by
    unfold countLaw
    rw [PMF.toMeasure_apply_eq_zero_iff _ hmeas, Set.disjoint_left]
    intro y hy_supp hy_set
    have hy' : ((n + 3) ^ 2 : ℝ) < |y| := not_le.mp hy_set
    apply hy_supp
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
    intro s
    rw [mul_eq_zero]; right
    rw [PMF.map_apply, ENNReal.tsum_eq_zero]
    intro t
    split_ifs with heq
    · exfalso
      have hle : (ones t : ℝ) ≤ ((n + 3) ^ 2 : ℝ) := by
        have h1 : ones t ≤ Fintype.card (Site n) := Finset.card_le_univ _
        have h2 : Fintype.card (Site n) = (n + 3) ^ 2 := by simp [Site, sq]
        exact_mod_cast (h1.trans_eq h2)
      rw [heq, abs_of_nonneg (Nat.cast_nonneg _)] at hy'
      linarith
    · rfl
  exact mem_ae_iff.mpr hzero

lemma ae_bound_ratioLaw (n : ℕ) : ∀ᵐ y ∂ratioLaw n, |y| ≤ ((n + 3) ^ 2 : ℝ) := by
  have hmeas : MeasurableSet {y : ℝ | ¬ |y| ≤ ((n + 3) ^ 2 : ℝ)} :=
    (isClosed_le continuous_abs continuous_const).measurableSet.compl
  have hzero : (ratioLaw n) {y : ℝ | ¬ |y| ≤ ((n + 3) ^ 2 : ℝ)} = 0 := by
    unfold ratioLaw
    rw [PMF.toMeasure_apply_eq_zero_iff _ hmeas, Set.disjoint_left]
    intro y hy_supp hy_set
    have hy' : ((n + 3) ^ 2 : ℝ) < |y| := not_le.mp hy_set
    apply hy_supp
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
    intro s
    by_cases hs : s ∈ nonemptyStarts n
    · rw [mul_eq_zero]; right
      rw [PMF.map_apply, ENNReal.tsum_eq_zero]
      intro t
      split_ifs with heq
      · exfalso
        have hs_pos : 1 ≤ ones s := (Finset.mem_filter.mp hs).2
        have hle : (ones t : ℝ) / (ones s : ℝ) ≤ ((n + 3) ^ 2 : ℝ) := by
          have h1 : (ones t : ℝ) ≤ ((n + 3) ^ 2 : ℝ) := by
            have : ones t ≤ Fintype.card (Site n) := Finset.card_le_univ _
            have h2 : Fintype.card (Site n) = (n + 3) ^ 2 := by simp [Site, sq]
            exact_mod_cast (this.trans_eq h2)
          have h2 : (1 : ℝ) ≤ (ones s : ℝ) := by exact_mod_cast hs_pos
          exact (div_le_self (Nat.cast_nonneg _) h2).trans h1
        rw [heq, abs_of_nonneg (by positivity)] at hy'
        linarith
      · rfl
    · rw [mul_eq_zero]; left
      exact PMF.uniformOfFinset_apply_of_notMem _ hs
  exact mem_ae_iff.mpr hzero

/-- **H2 for `countLaw`**! -/
theorem H2_countLaw (hloc : LocalApproxSpec) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let μ := countLaw n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
      let ν := μ.map (fun y : ℝ => (y - m) / σ)
      0 < σ ∧ MemLp id 3 ν ∧ (∫ y : ℝ, y ∂ν) = 0 ∧
        (∫ y : ℝ, y ^ 2 ∂ν) = 1 ∧ (∫ y : ℝ, |y| ^ 3 ∂ν) ≤ C := by
  obtain ⟨C_mom, hC_mom, h4⟩ := fourth_moment_upper_bound hloc false
  let C_ratio : ℝ := C_mom * ((2 : ℝ) ^ 41) ^ 2
  refine ⟨1 + C_ratio, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 17] with n hn
  have hmean : ∫ y : ℝ, y ∂countLaw n = ((n + 3) ^ 2 : ℝ) / 2 := integral_countLaw_id n
  have hvar : ∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n =
      torusExp n (fun _ t => ((ones t : ℝ) - ((n + 3) ^ 2 : ℝ) / 2) ^ 2) := by
    rw [hmean, integral_countLaw]; rfl
  have hfour : ∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 4 ∂countLaw n =
      torusExp n (fun s t => (∑ v : Site n, siteObs false s t v) ^ 4) := by
    rw [hmean, integral_countLaw]
    unfold torusExp
    congr 1; apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro t _
    dsimp only; rw [sum_siteObs_count]
  have hvar_lb : (1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2) ≤
      ∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n := by
    rw [hvar]; exact variance_count_lower_bound n (by omega)
  have hσ_pos : 0 < Real.sqrt (∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hvar_lb)
  have h4_le : (∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 4 ∂countLaw n) /
      (∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n) ^ 2 ≤ C_ratio := by
    rw [hfour]
    have hnum := h4 n hn
    have hden_pos : (0 : ℝ) < ((1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2)) ^ 2 := by positivity
    have hden_le : ((1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2)) ^ 2 ≤
        (∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hvar_lb 2
    calc
      torusExp n (fun s t => (∑ v : Site n, siteObs false s t v) ^ 4) /
          (∫ y : ℝ, (y - ∫ z, z ∂countLaw n) ^ 2 ∂countLaw n) ^ 2
          ≤ (C_mom * ((n + 3 : ℝ) ^ 4)) / (((1 / (2 : ℝ) ^ 41) * ((n + 3 : ℝ) ^ 2)) ^ 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden_le
      _ = C_ratio := by
            dsimp [C_ratio]
            have hmpos : (n + 3 : ℝ) ≠ 0 := by positivity
            field_simp [hmpos]
  have : IsProbabilityMeasure (countLaw n) := PMF.toMeasure.isProbabilityMeasure _
  exact std_properties (by positivity) (ae_bound_countLaw n) hσ_pos h4_le

private lemma ratioLaw_card_inv_le (n : ℕ) :
    ((nonemptyStarts n).card : ℝ)⁻¹ ≤ 2 * (Fintype.card (State n) : ℝ)⁻¹ := by
  have hcard_state : (Fintype.card (State n) : ℝ) = (2 : ℝ) ^ ((n + 3) ^ 2) := by
    simp [State, Site, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, sq]
  have hcard_nonempty : ((nonemptyStarts n).card : ℝ) = (Fintype.card (State n) : ℝ) - 1 := by
    have hcomp : (nonemptyStarts n)ᶜ = {fun _ : Site n => false} := by
      ext s
      rw [Finset.mem_compl, Finset.mem_singleton]
      simp [nonemptyStarts, ones, Finset.filter_eq_empty_iff, funext_iff]
    have htot := Finset.card_add_card_compl (nonemptyStarts n)
    rw [hcomp, Finset.card_singleton] at htot
    have htot_r : ((nonemptyStarts n).card : ℝ) + 1 = (Fintype.card (State n) : ℝ) := by
      exact_mod_cast htot
    linarith
  have hcard_half : (Fintype.card (State n) : ℝ) / 2 ≤ ((nonemptyStarts n).card : ℝ) := by
    rw [hcard_nonempty, hcard_state]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n + 3) ^ 2) :=
      le_self_pow₀ (by norm_num) (by positivity)
    linarith
  have hpos1 : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
    have : (0 : ℝ) < (Fintype.card (State n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  have hpos2 : (0 : ℝ) < (Fintype.card (State n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_le_iff_one_le_mul₀ hpos1]
  have : 2 * (Fintype.card (State n) : ℝ)⁻¹ * ((nonemptyStarts n).card : ℝ) =
      ((nonemptyStarts n).card : ℝ) / ((Fintype.card (State n) : ℝ) / 2) := by
    field_simp [hpos2.ne']
  rw [this, one_le_div (by positivity)]; exact hcard_half

private lemma ratioLaw_le_2torus (n : ℕ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∫ y : ℝ, f y ∂ratioLaw n ≤
    2 * torusExp n (fun s t => if s ∈ nonemptyStarts n then f ((ones t : ℝ) / (ones s : ℝ)) else 0) := by
  rw [integral_ratioLaw]
  unfold torusExp
  rw [← mul_assoc]
  have hsum_eq : ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * f ((ones t : ℝ) / (ones s : ℝ)) =
      ∑ s : State n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal *
          (if s ∈ nonemptyStarts n then f ((ones t : ℝ) / (ones s : ℝ)) else 0) := by
    trans (∑ s ∈ nonemptyStarts n, ∑ t : State n,
      (run ((n + 3) ^ 2) s t).toReal *
        (if s ∈ nonemptyStarts n then f ((ones t : ℝ) / (ones s : ℝ)) else 0))
    · apply Finset.sum_congr rfl; intro s hs
      apply Finset.sum_congr rfl; intro t _; simp [hs]
    · exact Finset.sum_subset (Finset.subset_univ _)
        (fun s _ hs => Finset.sum_eq_zero (fun t _ => by simp [hs]))
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_right (ratioLaw_card_inv_le n) ?_
  apply Finset.sum_nonneg; intro s _
  apply Finset.sum_nonneg; intro t _
  exact mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> [exact hf _; exact le_rfl])

private lemma ratioLaw_m4_bound {C_D : ℝ} (_hC_D : 0 < C_D) {n : ℕ} (hn : 17 ≤ n)
    (hsmall1 : ((n + 3 : ℝ) ^ 16) * Real.exp (-2 * (n + 3 : ℝ)) < 1 / (2 : ℝ) ^ 55)
    (hD4_n : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) ≤ C_D * ((n + 3 : ℝ) ^ 4)) :
    ∫ y : ℝ, ((n + 3 : ℝ) * (y - 1)) ^ 4 ∂ratioLaw n ≤ 2 * (256 * C_D + 1) := by
  let m : ℝ := (n + 3 : ℝ)
  let N : ℝ := m ^ 2
  have hm_pos : 0 < m := by positivity
  have hm_ge20 : 20 ≤ m := by dsimp [m]; exact_mod_cast (show 20 ≤ n + 3 by omega)
  have h4eq : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  refine (ratioLaw_le_2torus n (fun y => (m * (y - 1)) ^ 4) (fun _ => by positivity)).trans ?_
  have hpt : ∀ s t : State n,
      (if s ∈ nonemptyStarts n then (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 4 else 0) ≤
      256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4) +
      (if (ones s : ℝ) ≤ N / 4 then (2 * m ^ 3) ^ 4 else 0) := by
    intro s t
    by_cases hs : s ∈ nonemptyStarts n
    · simp only [hs, ↓reduceIte]
      have hs_pos : (1 : ℝ) ≤ (ones s : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hs).2
      by_cases hq : (ones s : ℝ) ≤ N / 4
      · rw [if_pos hq]
        have h1 : |m * ((ones t : ℝ) / (ones s : ℝ) - 1)| ≤ 2 * m ^ 3 := by
          have ht_le : (ones t : ℝ) ≤ N := by
            have hnat : ones t ≤ (n + 3) ^ 2 :=
              (Finset.card_le_univ _).trans_eq (by simp [Site, sq])
            dsimp [N, m]; exact_mod_cast hnat
          have hdiv : (ones t : ℝ) / (ones s : ℝ) ≤ N :=
            (div_le_self (Nat.cast_nonneg _) hs_pos).trans ht_le
          rw [abs_mul, abs_of_pos hm_pos]
          have hsub : |(ones t : ℝ) / (ones s : ℝ) - 1| ≤ N + 1 := by
            rw [abs_le]; constructor <;>
              linarith [div_nonneg (Nat.cast_nonneg (ones t)) (by linarith : 0 ≤ (ones s : ℝ))]
          have : m * (N + 1) ≤ 2 * m ^ 3 := by dsimp [N]; nlinarith
          exact (mul_le_mul_of_nonneg_left hsub hm_pos.le).trans this
        have h4' : (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 4 ≤ (2 * m ^ 3) ^ 4 := by
          rw [← h4eq]; exact pow_le_pow_left₀ (abs_nonneg _) h1 4
        linarith [show 0 ≤ 256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4) by positivity]
      · rw [if_neg hq, add_zero]
        push Not at hq
        have heq : m * ((ones t : ℝ) / (ones s : ℝ) - 1) =
            m * ((ones t : ℝ) - (ones s : ℝ)) / (ones s : ℝ) := by
          field_simp [(by linarith : (ones s : ℝ) ≠ 0)]
        rw [heq]
        have habs : |m * ((ones t : ℝ) - (ones s : ℝ)) / (ones s : ℝ)| ≤
            4 * |(ones t : ℝ) - (ones s : ℝ)| / m := by
          rw [abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos (show (0 : ℝ) < (ones s : ℝ) by linarith)]
          rw [div_le_div_iff₀ (show (0 : ℝ) < (ones s : ℝ) by linarith) hm_pos]
          dsimp [N] at hq
          nlinarith [abs_nonneg ((ones t : ℝ) - (ones s : ℝ))]
        have hpow := pow_le_pow_left₀ (abs_nonneg _) habs 4
        rw [h4eq] at hpow
        have hrhs : (4 * |(ones t : ℝ) - (ones s : ℝ)| / m) ^ 4 =
            256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4) := by
          rw [div_pow, mul_pow, h4eq]; ring
        linarith
    · simp only [hs, ↓reduceIte]
      have h1 : 0 ≤ 256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4) := by positivity
      have h2 : 0 ≤ (if (ones s : ℝ) ≤ N / 4 then (2 * m ^ 3) ^ 4 else 0) := by split_ifs <;> positivity
      linarith
  have hle_exp : torusExp n (fun s t => if s ∈ nonemptyStarts n then (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 4 else 0) ≤
      256 * (torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) / m ^ 4) +
      (2 * m ^ 3) ^ 4 * ((Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, if (ones s : ℝ) ≤ N / 4 then (1 : ℝ) else 0) := by
    have h1 : torusExp n (fun s t => if s ∈ nonemptyStarts n then (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 4 else 0) ≤
        torusExp n (fun s t => 256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4) +
          (if (ones s : ℝ) ≤ N / 4 then (2 * m ^ 3) ^ 4 else 0)) := by
      unfold torusExp
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum; intro s _
      apply Finset.sum_le_sum; intro t _
      exact mul_le_mul_of_nonneg_left (hpt s t) ENNReal.toReal_nonneg
    rw [torusExp_add] at h1
    refine h1.trans_eq ?_
    congr 1
    · unfold torusExp
      have hinner : ∀ s : State n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal * (256 * (((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 4)) =
          (256 / m ^ 4) * ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 4 := by
        intro s; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
      simp_rw [hinner, ← Finset.mul_sum]; ring
    · unfold torusExp
      have hrun1 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := fun s => by
        have hts := (run ((n + 3) ^ 2) s).tsum_coe
        rw [tsum_fintype] at hts
        rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
      have h2 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal *
          (if (ones s : ℝ) ≤ N / 4 then (2 * m ^ 3) ^ 4 else 0) =
          (2 * m ^ 3) ^ 4 * (if (ones s : ℝ) ≤ N / 4 then (1 : ℝ) else 0) := by
        intro s; rw [← Finset.sum_mul, hrun1 s, one_mul]; split_ifs <;> ring
      simp_rw [h2, ← Finset.mul_sum]; ring
  have htail_q : (2 * m ^ 3) ^ 4 * ((Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n, if (ones s : ℝ) ≤ N / 4 then (1 : ℝ) else 0) ≤ 1 := by
    have hq := hoeffding_ones_quarter n
    have h1 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (2 * m ^ 3) ^ 4)
    have hexp_le : Real.exp (-N / 8) ≤ Real.exp (-2 * m) := by
      apply Real.exp_le_exp.mpr; dsimp [N]; nlinarith
    have hpoly_le : (2 * m ^ 3) ^ 4 * 2 ≤ m ^ 16 := by
      have h12 : (2 * m ^ 3) ^ 4 * 2 = 32 * m ^ 12 := by ring
      have hm2 : 400 ≤ m ^ 2 := by nlinarith
      have hm4 : 32 ≤ m ^ 4 := by nlinarith
      nlinarith [pow_nonneg hm_pos.le 12]
    calc
      _ ≤ (2 * m ^ 3) ^ 4 * (2 * Real.exp (-N / 8)) := h1
      _ ≤ ((2 * m ^ 3) ^ 4 * 2) * Real.exp (-2 * m) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity)
      _ ≤ m ^ 16 * Real.exp (-2 * m) := mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le
      _ ≤ 1 := hsmall1.le.trans (by norm_num)
  have hD_term : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) / m ^ 4 ≤ C_D :=
    (div_le_iff₀ (by positivity : 0 < m ^ 4)).mpr hD4_n
  linarith

private lemma ratioLaw_L2_diff {C_D : ℝ} (hC_D : 0 < C_D) {n : ℕ} (hn : 17 ≤ n)
    (hsmall1 : ((n + 3 : ℝ) ^ 16) * Real.exp (-2 * (n + 3 : ℝ)) < 1 / (2 : ℝ) ^ 55)
    (hsmall2 : (256 * (C_D + 1)) / (n + 3 : ℝ) < 1 / (2 : ℝ) ^ 55)
    (hD2_n : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤ (C_D + 1) * ((n + 3 : ℝ) ^ 2)) :
    torusExp n (fun s t =>
      if s ∈ nonemptyStarts n then
        ((n + 3 : ℝ) * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / (n + 3 : ℝ)) ^ 2
      else 0) ≤ 1 / (2 : ℝ) ^ 53 := by
  let m : ℝ := (n + 3 : ℝ)
  let N : ℝ := m ^ 2
  have hm_pos : 0 < m := by positivity
  have hm_ge20 : 20 ≤ m := by dsimp [m]; exact_mod_cast (show 20 ≤ n + 3 by omega)
  have hpt : ∀ s t : State n,
      (if s ∈ nonemptyStarts n then
        (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2
       else 0) ≤
      (64 / m ^ 3) * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 +
      (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (4 * m ^ 3) ^ 2 else 0) := by
    intro s t
    by_cases hs : s ∈ nonemptyStarts n
    · simp only [hs, ↓reduceIte]
      have hs_pos : (1 : ℝ) ≤ (ones s : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hs).2
      by_cases hdev : m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2|
      · rw [if_pos hdev]
        have ht_le : (ones t : ℝ) ≤ N := by
          have hnat : ones t ≤ (n + 3) ^ 2 :=
            (Finset.card_le_univ _).trans_eq (by simp [Site, sq])
          dsimp [N, m]; exact_mod_cast hnat
        have hs_le : (ones s : ℝ) ≤ N := by
          have hnat : ones s ≤ (n + 3) ^ 2 :=
            (Finset.card_le_univ _).trans_eq (by simp [Site, sq])
          dsimp [N, m]; exact_mod_cast hnat
        have h1 : |m * ((ones t : ℝ) / (ones s : ℝ) - 1)| ≤ 2 * m ^ 3 := by
          have hdiv : (ones t : ℝ) / (ones s : ℝ) ≤ N :=
            (div_le_self (Nat.cast_nonneg _) hs_pos).trans ht_le
          rw [abs_mul, abs_of_pos hm_pos]
          have hsub : |(ones t : ℝ) / (ones s : ℝ) - 1| ≤ N + 1 := by
            rw [abs_le]; constructor <;>
              linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (ones t)) (by linarith : 0 ≤ (ones s : ℝ))]
          have : m * (N + 1) ≤ 2 * m ^ 3 := by dsimp [N]; nlinarith
          exact (mul_le_mul_of_nonneg_left hsub hm_pos.le).trans this
        have h2 : |2 * ((ones t : ℝ) - (ones s : ℝ)) / m| ≤ 2 * m ^ 3 := by
          rw [abs_div, abs_mul, abs_of_pos hm_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hsub : |(ones t : ℝ) - (ones s : ℝ)| ≤ N := by
            rw [abs_le]; constructor <;>
              linarith [Nat.cast_nonneg (α := ℝ) (ones t), Nat.cast_nonneg (α := ℝ) (ones s)]
          rw [div_le_iff₀ hm_pos]; dsimp [N] at hsub ⊢; nlinarith
        have habs : |m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m| ≤ 4 * m ^ 3 :=
          (abs_sub _ _).trans (by linarith)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        linarith [show 0 ≤ (64 / m ^ 3) * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 by positivity]
      · rw [if_neg hdev, add_zero]
        push Not at hdev
        have hsqrt : Real.sqrt m ≤ m / 4 := by
          rw [Real.sqrt_le_iff]; constructor <;> [linarith; nlinarith]
        have hI_lb : N / 4 ≤ (ones s : ℝ) := by
          have h1 := (abs_lt.mp hdev).1
          dsimp [N] at h1 ⊢; nlinarith
        have halg : m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m =
            ((ones t : ℝ) - (ones s : ℝ)) * (N - 2 * (ones s : ℝ)) / ((ones s : ℝ) * m) := by
          dsimp [N]; field_simp [(by linarith : (ones s : ℝ) ≠ 0), hm_pos.ne']
        rw [halg, div_pow, mul_pow]
        have hnum : (N - 2 * (ones s : ℝ)) ^ 2 ≤ 4 * m ^ 3 := by
          have h1 : |N - 2 * (ones s : ℝ)| = 2 * |(ones s : ℝ) - N / 2| := by
            rw [show N - 2 * (ones s : ℝ) = -2 * ((ones s : ℝ) - N / 2) by ring, abs_mul]; norm_num
          have h2 : |N - 2 * (ones s : ℝ)| ≤ 2 * (m * Real.sqrt m) := by linarith
          have hsq := pow_le_pow_left₀ (abs_nonneg _) h2 2
          rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hm_pos.le] at hsq
          linarith
        have hden : (N / 4 * m) ^ 2 ≤ ((ones s : ℝ) * m) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hI_lb hm_pos.le) 2
        calc
          ((ones t : ℝ) - (ones s : ℝ)) ^ 2 * (N - 2 * (ones s : ℝ)) ^ 2 / ((ones s : ℝ) * m) ^ 2
              ≤ ((ones t : ℝ) - (ones s : ℝ)) ^ 2 * (4 * m ^ 3) / (N / 4 * m) ^ 2 :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (sq_nonneg _))
                  (by positivity) hden
          _ = (64 / m ^ 3) * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 := by
                dsimp [N]; field_simp [hm_pos.ne']; ring
    · simp only [hs, ↓reduceIte]
      have h1 : 0 ≤ (64 / m ^ 3) * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 := by positivity
      have h2 : 0 ≤ (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (4 * m ^ 3) ^ 2 else 0) := by split_ifs <;> positivity
      linarith
  have hle_exp : torusExp n (fun s t => if s ∈ nonemptyStarts n then
        (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 else 0) ≤
      (64 / m ^ 3) * torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) +
      (4 * m ^ 3) ^ 2 * ((Fintype.card (State n) : ℝ)⁻¹ *
        ∑ s : State n, if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) := by
    have h1 : torusExp n (fun s t => if s ∈ nonemptyStarts n then
          (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 else 0) ≤
        torusExp n (fun s t => (64 / m ^ 3) * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 +
          (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (4 * m ^ 3) ^ 2 else 0)) := by
      unfold torusExp
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum; intro s _
      apply Finset.sum_le_sum; intro t _
      exact mul_le_mul_of_nonneg_left (hpt s t) ENNReal.toReal_nonneg
    rw [torusExp_add] at h1
    refine h1.trans_eq ?_
    congr 1
    · unfold torusExp; simp_rw [← mul_assoc, mul_comm _ (64 / m ^ 3), mul_assoc, ← Finset.mul_sum]; ring
    · unfold torusExp
      have hrun1 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := fun s => by
        have hts := (run ((n + 3) ^ 2) s).tsum_coe
        rw [tsum_fintype] at hts
        rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
      have h2 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal *
          (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (4 * m ^ 3) ^ 2 else 0) =
          (4 * m ^ 3) ^ 2 * (if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) := by
        intro s; rw [← Finset.sum_mul, hrun1 s, one_mul]; split_ifs <;> ring
      simp_rw [h2, ← Finset.mul_sum]; ring
  have ht1 : (64 / m ^ 3) * torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤ 1 / (2 : ℝ) ^ 55 := by
    calc
      _ ≤ (64 / m ^ 3) * ((C_D + 1) * m ^ 2) := mul_le_mul_of_nonneg_left hD2_n (by positivity)
      _ = (64 * (C_D + 1)) / m := by field_simp [hm_pos.ne']
      _ ≤ (256 * (C_D + 1)) / m := div_le_div_of_nonneg_right (by linarith) hm_pos.le
      _ ≤ 1 / (2 : ℝ) ^ 55 := hsmall2.le
  have ht2 : (4 * m ^ 3) ^ 2 * ((Fintype.card (State n) : ℝ)⁻¹ *
      ∑ s : State n, if m * Real.sqrt m ≤ |(ones s : ℝ) - N / 2| then (1 : ℝ) else 0) ≤ 1 / (2 : ℝ) ^ 55 := by
    have hsq := hoeffding_ones_sqrt n
    have hpoly : (4 * m ^ 3) ^ 2 * 2 ≤ m ^ 16 := by
      have h1 : (4 * m ^ 3) ^ 2 * 2 = 32 * m ^ 6 := by ring
      have hm2 : 400 ≤ m ^ 2 := by nlinarith
      have h2 : 32 ≤ m ^ 10 := by
        have hpow : m ^ 2 ≤ m ^ 10 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ m) (by norm_num)
        linarith
      nlinarith [pow_nonneg hm_pos.le 6]
    calc
      _ ≤ (4 * m ^ 3) ^ 2 * (2 * Real.exp (-2 * m)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((4 * m ^ 3) ^ 2 * 2) * Real.exp (-2 * m) := by ring
      _ ≤ m ^ 16 * Real.exp (-2 * m) := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ ≤ 1 / (2 : ℝ) ^ 55 := hsmall1.le
  linarith [show (1 / (2 : ℝ) ^ 55) + (1 / (2 : ℝ) ^ 55) ≤ 1 / (2 : ℝ) ^ 53 by norm_num]

private lemma ratioLaw_var_lb {C_D : ℝ} (hC_D : 0 < C_D) {n : ℕ} (hn : 17 ≤ n)
    (hsmall1 : ((n + 3 : ℝ) ^ 16) * Real.exp (-2 * (n + 3 : ℝ)) < 1 / (2 : ℝ) ^ 55)
    (hsmall2 : (256 * (C_D + 1)) / (n + 3 : ℝ) < 1 / (2 : ℝ) ^ 55)
    (hD2_n : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤ (C_D + 1) * ((n + 3 : ℝ) ^ 2)) :
    (1 / (2 : ℝ) ^ 48) ≤
      ∫ y : ℝ, ((n + 3 : ℝ) * (y - ∫ z, z ∂ratioLaw n)) ^ 2 ∂ratioLaw n := by
  have : IsProbabilityMeasure (ratioLaw n) := PMF.toMeasure.isProbabilityMeasure _
  let m : ℝ := (n + 3 : ℝ)
  have hm_pos : 0 < m := by positivity
  have hinv_le := ratioLaw_card_inv_le n
  have hcard_half : (Fintype.card (State n) : ℝ) / 2 ≤ ((nonemptyStarts n).card : ℝ) := by
    have hpos1 : (0 : ℝ) < (Fintype.card (State n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hpos2 : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
      have hne : (nonemptyStarts n).Nonempty := ⟨fun _ => true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        unfold ones; rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ]; exact Fintype.card_pos⟩⟩
      exact Nat.cast_pos.mpr hne.card_pos
    have hmul := mul_le_mul_of_nonneg_left hinv_le hpos2.le
    rw [mul_inv_cancel₀ hpos2.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul hpos1.le
    have : ((nonemptyStarts n).card : ℝ) * (2 * (Fintype.card (State n) : ℝ)⁻¹) * (Fintype.card (State n) : ℝ) =
        2 * ((nonemptyStarts n).card : ℝ) := by field_simp [hpos1.ne']
    linarith
  have hL2_diff := ratioLaw_L2_diff hC_D hn hsmall1 hsmall2 hD2_n
  -- On `s ∉ nonemptyStarts n`, `s = all-false` which is frozen (`ones t = 0 = ones s`), so `D = 0`!
  have hD_allfalse : ∀ (s : State n), s ∉ nonemptyStarts n →
      ∀ t : State n, (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) = 0 := by
    intro s hs t
    have hsf : s = fun _ => false := by
      simp [nonemptyStarts, ones, Finset.filter_eq_empty_iff] at hs
      funext ⟨a, b⟩; exact hs a b
    have hfr : ∀ v : Site n, vote s v = s v := by
      intro v; rw [hsf]; simp [vote]
    rw [run_eq_pure_of_frozen n ((n + 3) ^ 2) s hfr]
    by_cases hst : t = s
    · rw [hst, sub_self, mul_zero]
    · simp [PMF.pure_apply, hst]
  -- So `E[2D/m | I > 0] = 0` AND `E[(2D/m)^2 | I > 0] ≥ E[(2D/m)^2] ≥ 4 * 2^(-46) = 2^(-44)`!
  have hD_cond_mean : ((nonemptyStarts n).card : ℝ)⁻¹ *
      ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) = 0 := by
    have hfull : ∑ s : State n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) = 0 := by
      have h0 := torusExp_diff_eq_zero n
      unfold torusExp at h0
      have hne : (Fintype.card (State n) : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      exact (mul_eq_zero.mp h0).resolve_left hne
    have hsub : ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) = 0 := by
      rw [← hfull]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      exact Finset.sum_eq_zero (fun t _ => hD_allfalse s hs t)
    have hfac : ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) =
        (2 / m) * ∑ s ∈ nonemptyStarts n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
    rw [hfac, hsub, mul_zero, mul_zero]
  have hD_cond_var : (1 / (2 : ℝ) ^ 44) ≤ ((nonemptyStarts n).card : ℝ)⁻¹ *
      ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 := by
    have hlb := variance_diff_lower_bound n (by omega)
    have hsub : ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 =
        ∑ s : State n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      apply Finset.sum_eq_zero; intro t _
      have h0 := hD_allfalse s hs t
      have : (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 =
          ((run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ))) * ((ones t : ℝ) - (ones s : ℝ)) := by ring
      rw [this, h0, zero_mul]
    have hcard_le : (Fintype.card (State n) : ℝ)⁻¹ ≤ ((nonemptyStarts n).card : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) < ((nonemptyStarts n).card : ℝ) := by
        have : (0 : ℝ) < (Fintype.card (State n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        linarith
      exact inv_anti₀ hpos (by exact_mod_cast Finset.card_le_univ (nonemptyStarts n))
    have hfac : ((nonemptyStarts n).card : ℝ)⁻¹ *
        ∑ s ∈ nonemptyStarts n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 =
        (4 / m ^ 2) * (((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2) := by
      have h1 : ∀ s t : State n, (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 =
          (4 / m ^ 2) * ((run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2) := fun s t => by ring
      simp_rw [h1, ← Finset.mul_sum]; ring
    rw [hfac, hsub]
    have hge_torus : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤
        ((nonemptyStarts n).card : ℝ)⁻¹ * ∑ s : State n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal * ((ones t : ℝ) - (ones s : ℝ)) ^ 2 := by
      unfold torusExp
      exact mul_le_mul_of_nonneg_right hcard_le
        (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    calc
      (1 / (2 : ℝ) ^ 44) = (4 / m ^ 2) * ((1 / (2 : ℝ) ^ 46) * m ^ 2) := by field_simp [hm_pos.ne']; ring
      _ ≤ (4 / m ^ 2) * torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hlb (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hge_torus (by positivity)
  -- Conditional `L²` difference `E[(A - B)^2 | I > 0] ≤ 2 / 2^53 = 1 / 2^52`!
  have hcond_err : ((nonemptyStarts n).card : ℝ)⁻¹ *
      ∑ s ∈ nonemptyStarts n, ∑ t : State n,
        (run ((n + 3) ^ 2) s t).toReal *
          (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
      1 / (2 : ℝ) ^ 52 := by
    have h1 : ((nonemptyStarts n).card : ℝ)⁻¹ *
        ∑ s ∈ nonemptyStarts n, ∑ t : State n,
          (run ((n + 3) ^ 2) s t).toReal *
            (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
        2 * torusExp n (fun s t => if s ∈ nonemptyStarts n then
            (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 else 0) := by
      unfold torusExp
      rw [← mul_assoc]
      have hsum_eq : ∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal *
              (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 =
          ∑ s : State n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal *
              (if s ∈ nonemptyStarts n then
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 else 0) := by
        trans (∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal *
              (if s ∈ nonemptyStarts n then
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 else 0))
        · apply Finset.sum_congr rfl; intro s hs; apply Finset.sum_congr rfl; intro t _; simp [hs]
        · exact Finset.sum_subset (Finset.subset_univ _)
            (fun s _ hs => Finset.sum_eq_zero (fun t _ => by simp [hs]))
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right hinv_le
        (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ =>
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
    exact h1.trans (by linarith)
  -- Elementary `L²` inequality: for `A = m*(R - 1)` and `B = 2*D/m` with `E[B] = 0`:
  -- `E[B^2] ≤ 2 * E[A^2] + 2 * E[(A - B)^2]`, and `(E[A])^2 = (E[A - B])^2 ≤ E[(A - B)^2]`,
  -- so `Var(A) = E[A^2] - (E[A])^2 ≥ E[B^2] / 2 - 2 * E[(A - B)^2] ≥ 1/2^45 - 2/2^52 ≥ 1/2^48`!!
  have hvar_mR : (1 / (2 : ℝ) ^ 48) ≤
      ∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 2 ∂ratioLaw n := by
    let μR := ∫ z : ℝ, z ∂ratioLaw n
    have hrun1 : ∀ s : State n, ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal = 1 := fun s => by
      have hts := (run ((n + 3) ^ 2) s).tsum_coe
      rw [tsum_fintype] at hts
      rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top _ t), hts, ENNReal.toReal_one]
    have hEA_sq : (m * (μR - 1)) ^ 2 ≤ 1 / (2 : ℝ) ^ 52 := by
      have hEA : m * (μR - 1) = ((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal *
              (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) := by
        have h1 : m * (μR - 1) = ∫ y : ℝ, m * (y - 1) ∂ratioLaw n := by
          dsimp [μR]
          have hint : Integrable (fun y : ℝ => y) (ratioLaw n) :=
            Integrable.of_bound (by fun_prop) ((n + 3) ^ 2 : ℝ) (ae_bound_ratioLaw n)
          rw [integral_const_mul, integral_sub hint (integrable_const 1), integral_const, probReal_univ, one_smul]
        rw [h1, integral_ratioLaw, ← sub_zero (_ * _), ← hD_cond_mean]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; apply Finset.sum_congr rfl; intro s _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro t _; ring
      rw [hEA]
      -- Cauchy-Schwarz: `(∑ w_i * x_i)^2 ≤ (∑ w_i) * (∑ w_i * x_i^2)` with `∑ w_i = 1`!
      let w (p : {s // s ∈ nonemptyStarts n} × State n) : ℝ :=
        ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) p.1.1 p.2).toReal
      let x (p : {s // s ∈ nonemptyStarts n} × State n) : ℝ :=
        m * ((ones p.2 : ℝ) / (ones p.1.1 : ℝ) - 1) - 2 * ((ones p.2 : ℝ) - (ones p.1.1 : ℝ)) / m
      have hw_nonneg : ∀ p, 0 ≤ w p := fun p =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
      have hw_sum : ∑ p : {s // s ∈ nonemptyStarts n} × State n, w p = 1 := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ s : {s // s ∈ nonemptyStarts n},
            ∑ t : State n, w (s, t) = ((nonemptyStarts n).card : ℝ)⁻¹ := fun s => by
          dsimp only [w]; rw [← Finset.mul_sum, hrun1 s.1, mul_one]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        have hpos : ((nonemptyStarts n).card : ℝ) ≠ 0 := by
          have : (0 : ℝ) < (Fintype.card (State n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          linarith
        exact mul_inv_cancel₀ hpos
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun p => Real.sqrt (w p)) (fun p => Real.sqrt (w p) * x p)
      have h1 : ∀ p, Real.sqrt (w p) * (Real.sqrt (w p) * x p) = w p * x p := fun p => by
        rw [← mul_assoc, Real.mul_self_sqrt (hw_nonneg p)]
      have h2 : ∀ p, (Real.sqrt (w p)) ^ 2 = w p := fun p => Real.sq_sqrt (hw_nonneg p)
      have h3 : ∀ p, (Real.sqrt (w p) * x p) ^ 2 = w p * x p ^ 2 := fun p => by
        rw [mul_pow, Real.sq_sqrt (hw_nonneg p)]
      simp_rw [h1, h2, h3, hw_sum, one_mul] at hcs
      have hrew1 : ((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal *
              (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) =
          ∑ p : {s // s ∈ nonemptyStarts n} × State n, w p * x p := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        have hstep : ∑ s ∈ nonemptyStarts n, ((nonemptyStarts n).card : ℝ)⁻¹ *
              ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) =
            ∑ s ∈ nonemptyStarts n, ∑ t : State n,
              ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) := by
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
        rw [hstep]
        exact (Finset.sum_coe_sort (nonemptyStarts n) (fun s => ∑ t : State n,
          ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal *
            (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m))).symm
      have hrew2 : ∑ p : {s // s ∈ nonemptyStarts n} × State n, w p * x p ^ 2 =
          ((nonemptyStarts n).card : ℝ)⁻¹ *
            ∑ s ∈ nonemptyStarts n, ∑ t : State n,
              (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        have hstep : ∑ s ∈ nonemptyStarts n, ((nonemptyStarts n).card : ℝ)⁻¹ *
              ∑ t : State n, (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 =
            ∑ s ∈ nonemptyStarts n, ∑ t : State n,
              ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 := by
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; ring
        rw [hstep]
        exact Finset.sum_coe_sort (nonemptyStarts n) (fun s => ∑ t : State n,
          ((nonemptyStarts n).card : ℝ)⁻¹ * (run ((n + 3) ^ 2) s t).toReal *
            (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2)
      rw [hrew1]; exact hcs.trans (hrew2.symm ▸ hcond_err)
    have hEA2_lb : 1 / (2 : ℝ) ^ 45 - 1 / (2 : ℝ) ^ 52 ≤ ∫ y : ℝ, (m * (y - 1)) ^ 2 ∂ratioLaw n := by
      rw [integral_ratioLaw]
      -- Pointwise: `B^2 ≤ 2 * A^2 + 2 * (A - B)^2`!
      have hpt : ∀ s t : State n,
          (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
          2 * (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 2 +
          2 * (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 := fun s t => by
        nlinarith [sq_nonneg (2 * (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) - (2 * ((ones t : ℝ) - (ones s : ℝ)) / m))]
      have hsum : ((nonemptyStarts n).card : ℝ)⁻¹ *
          ∑ s ∈ nonemptyStarts n, ∑ t : State n,
            (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
          2 * (((nonemptyStarts n).card : ℝ)⁻¹ *
            ∑ s ∈ nonemptyStarts n, ∑ t : State n,
              (run ((n + 3) ^ 2) s t).toReal * (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 2) +
          2 * (((nonemptyStarts n).card : ℝ)⁻¹ *
            ∑ s ∈ nonemptyStarts n, ∑ t : State n,
              (run ((n + 3) ^ 2) s t).toReal *
                (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2) := by
        have h2 : ∀ s t, (run ((n + 3) ^ 2) s t).toReal * (2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2 ≤
            2 * ((run ((n + 3) ^ 2) s t).toReal * (m * ((ones t : ℝ) / (ones s : ℝ) - 1)) ^ 2) +
            2 * ((run ((n + 3) ^ 2) s t).toReal *
              (m * ((ones t : ℝ) / (ones s : ℝ) - 1) - 2 * ((ones t : ℝ) - (ones s : ℝ)) / m) ^ 2) := fun s t =>
          (mul_le_mul_of_nonneg_left (hpt s t) ENNReal.toReal_nonneg).trans_eq (by ring)
        have hs := Finset.sum_le_sum fun s (_ : s ∈ nonemptyStarts n) =>
          Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => h2 s t
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
        have hmul := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (nonemptyStarts n).card))
        linarith
      linarith
    -- Variance identity: `∫ (m*(y - μR))^2 = ∫ (m*(y - 1))^2 - (m*(μR - 1))^2`!
    have hvar_id : ∫ y : ℝ, (m * (y - μR)) ^ 2 ∂ratioLaw n =
        (∫ y : ℝ, (m * (y - 1)) ^ 2 ∂ratioLaw n) - (m * (μR - 1)) ^ 2 := by
      have hint1 : Integrable (fun y : ℝ => y) (ratioLaw n) :=
        Integrable.of_bound (by fun_prop) ((n + 3) ^ 2 : ℝ) (ae_bound_ratioLaw n)
      have hint2 : Integrable (fun y : ℝ => y ^ 2) (ratioLaw n) := by
        refine Integrable.of_bound (by fun_prop) (((n + 3) ^ 2 : ℝ) ^ 2) ?_
        filter_upwards [ae_bound_ratioLaw n] with y hy
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have hrew : ∀ y : ℝ, (m * (y - μR)) ^ 2 =
          (m * (y - 1)) ^ 2 - (2 * m ^ 2 * (μR - 1)) * y + (m ^ 2 * (μR ^ 2 - 1)) := fun y => by ring
      simp_rw [hrew]
      have hintA : Integrable (fun y : ℝ => (m * (y - 1)) ^ 2) (ratioLaw n) := by
        have : (fun y : ℝ => (m * (y - 1)) ^ 2) = fun y => m ^ 2 * y ^ 2 - (2 * m ^ 2) * y + m ^ 2 := by
          funext y; ring
        rw [this]
        exact ((hint2.const_mul _).sub (hint1.const_mul _)).add (integrable_const _)
      have hsub_int : Integrable (fun y : ℝ => (m * (y - 1)) ^ 2 - (2 * m ^ 2 * (μR - 1)) * y) (ratioLaw n) :=
        hintA.sub (hint1.const_mul _)
      rw [integral_add hsub_int (integrable_const _),
          integral_sub hintA (hint1.const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
      change (∫ y, (m * (y - 1)) ^ 2 ∂ratioLaw n) - 2 * m ^ 2 * (μR - 1) * μR + m ^ 2 * (μR ^ 2 - 1) = _
      ring
    rw [hvar_id]; linarith [show (1 / (2 : ℝ) ^ 48) ≤ (1 / (2 : ℝ) ^ 45) - 2 * (1 / (2 : ℝ) ^ 52) by norm_num]
  exact hvar_mR

/-- **H2 for `ratioLaw`**! -/
theorem H2_ratioLaw (hloc : LocalApproxSpec) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let μ := ratioLaw n
      let m := ∫ y : ℝ, y ∂μ
      let σ := Real.sqrt (∫ y : ℝ, (y - m) ^ 2 ∂μ)
      let ν := μ.map (fun y : ℝ => (y - m) / σ)
      0 < σ ∧ MemLp id 3 ν ∧ (∫ y : ℝ, y ∂ν) = 0 ∧
        (∫ y : ℝ, y ^ 2 ∂ν) = 1 ∧ (∫ y : ℝ, |y| ^ 3 ∂ν) ≤ C := by
  obtain ⟨C_D, hC_D, hD4⟩ := fourth_moment_upper_bound hloc true
  have htail1 : Tendsto (fun n : ℕ => ((n + 3 : ℝ) ^ 16) * Real.exp (-2 * (n + 3 : ℝ))) atTop (𝓝 0) := by
    have hrew : ∀ n : ℕ, ((n + 3 : ℝ) ^ 16) * Real.exp (-2 * (n + 3 : ℝ)) =
        (((n + 3 : ℕ) : ℝ) ^ 16) * (Real.exp (-2)) ^ (n + 3) := by
      intro n; rw [← Real.exp_nat_mul]; push_cast; congr 1; congr 1; ring
    simp_rw [hrew]
    have h0 := tendsto_pow_const_mul_const_pow_of_lt_one 16 (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0))
    exact h0.comp (tendsto_add_atTop_nat 3)
  have htail2 : Tendsto (fun n : ℕ => (256 * (C_D + 1)) / (n + 3 : ℝ)) atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (256 * (C_D + 1))).comp (tendsto_add_atTop_nat 3)).congr
      (fun n => by dsimp only [Function.comp_apply]; push_cast; rfl)
  have hev1 := htail1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 : ℝ) ^ 55 by positivity))
  have hev2 := htail2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 : ℝ) ^ 55 by positivity))
  let C_ratio : ℝ := (32 * (256 * C_D + 1)) / (1 / (2 : ℝ) ^ 48) ^ 2
  refine ⟨1 + C_ratio, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 17, hev1, hev2] with n hn hsmall1 hsmall2
  have : IsProbabilityMeasure (ratioLaw n) := PMF.toMeasure.isProbabilityMeasure _
  let m : ℝ := (n + 3 : ℝ)
  have hm_pos : 0 < m := by positivity
  have hD4_n : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) ≤ C_D * m ^ 4 := by
    have h1 := hD4 n hn
    refine le_trans ?_ h1
    apply le_of_eq; unfold torusExp
    congr 1; apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro t _
    dsimp only; rw [sum_siteObs_diff]
  have hD2_n : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤ (C_D + 1) * m ^ 2 := by
    have hpt : ∀ s t : State n,
        ((ones t : ℝ) - (ones s : ℝ)) ^ 2 ≤ m ^ 2 + ((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 2 := by
      intro s t
      have hsq : 0 ≤ (((ones t : ℝ) - (ones s : ℝ)) ^ 2 - m ^ 2) ^ 2 := sq_nonneg _
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < m ^ 2)]
      nlinarith
    have hle : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 2) ≤
        torusExp n (fun s t => m ^ 2 + ((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 2) := by
      unfold torusExp
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_le_sum; intro s _
      apply Finset.sum_le_sum; intro t _
      exact mul_le_mul_of_nonneg_left (hpt s t) ENNReal.toReal_nonneg
    rw [torusExp_add, torusExp_const] at hle
    have hdiv : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4 / m ^ 2) =
        torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) / m ^ 2 := by
      unfold torusExp; simp_rw [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]; ring
    rw [hdiv] at hle
    have : torusExp n (fun s t => ((ones t : ℝ) - (ones s : ℝ)) ^ 4) / m ^ 2 ≤ C_D * m ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < m ^ 2)]
      exact hD4_n.trans_eq (by ring)
    linarith
  have hR4_bound := ratioLaw_m4_bound hC_D hn hsmall1 hD4_n
  have hvar_mR := ratioLaw_var_lb hC_D hn hsmall1 hsmall2 hD2_n
  -- (C) Centering fourth moment via `(a - b)^4 ≤ 8 * (a^4 + b^4)` + Jensen `(E[a])^4 ≤ E[a^4]`!
  have h4_centered : ∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 4 ∂ratioLaw n ≤
      32 * (256 * C_D + 1) := by
    let μR := ∫ z : ℝ, z ∂ratioLaw n
    have hint1 : Integrable (fun y : ℝ => y) (ratioLaw n) :=
      Integrable.of_bound (by fun_prop) ((n + 3) ^ 2 : ℝ) (ae_bound_ratioLaw n)
    have hint4 : Integrable (fun y : ℝ => (m * (y - 1)) ^ 4) (ratioLaw n) := by
      refine Integrable.of_bound (by fun_prop) ((m * (((n + 3) ^ 2 : ℝ) + 1)) ^ 4) ?_
      filter_upwards [ae_bound_ratioLaw n] with y hy
      rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos hm_pos]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((abs_sub y 1).trans (by rw [abs_one]; linarith)) hm_pos.le) 4
    have hint4c : Integrable (fun y : ℝ => (m * (y - μR)) ^ 4) (ratioLaw n) := by
      refine Integrable.of_bound (by fun_prop) ((m * (((n + 3) ^ 2 : ℝ) + |μR|)) ^ 4) ?_
      filter_upwards [ae_bound_ratioLaw n] with y hy
      rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos hm_pos]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((abs_sub y μR).trans (by linarith)) hm_pos.le) 4
    have hpt : ∀ y : ℝ, (m * (y - μR)) ^ 4 ≤ 8 * (m * (y - 1)) ^ 4 + 8 * (m * (μR - 1)) ^ 4 := by
      intro y
      have : m * (y - μR) = m * (y - 1) - m * (μR - 1) := by ring
      rw [this]
      nlinarith [sq_nonneg ((m * (y - 1)) ^ 2 - (m * (μR - 1)) ^ 2),
        sq_nonneg (m * (y - 1) + m * (μR - 1))]
    have hJ1 : (m * (μR - 1)) ^ 2 ≤ ∫ y : ℝ, (m * (y - 1)) ^ 2 ∂ratioLaw n := by
      have hnn : 0 ≤ ∫ y : ℝ, (m * (y - μR)) ^ 2 ∂ratioLaw n :=
        integral_nonneg (fun _ => sq_nonneg _)
      have hint2 : Integrable (fun y : ℝ => y ^ 2) (ratioLaw n) := by
        refine Integrable.of_bound (by fun_prop) (((n + 3) ^ 2 : ℝ) ^ 2) ?_
        filter_upwards [ae_bound_ratioLaw n] with y hy
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
      have hrew : ∀ y : ℝ, (m * (y - μR)) ^ 2 =
          (m * (y - 1)) ^ 2 - (2 * m ^ 2 * (μR - 1)) * y + (m ^ 2 * (μR ^ 2 - 1)) := fun y => by ring
      simp_rw [hrew] at hnn
      have hintA : Integrable (fun y : ℝ => (m * (y - 1)) ^ 2) (ratioLaw n) := by
        have : (fun y : ℝ => (m * (y - 1)) ^ 2) = fun y => m ^ 2 * y ^ 2 - (2 * m ^ 2) * y + m ^ 2 := by
          funext y; ring
        rw [this]; exact ((hint2.const_mul _).sub (hint1.const_mul _)).add (integrable_const _)
      have hsub_int : Integrable (fun y : ℝ => (m * (y - 1)) ^ 2 - (2 * m ^ 2 * (μR - 1)) * y) (ratioLaw n) :=
        hintA.sub (hint1.const_mul _)
      rw [integral_add hsub_int (integrable_const _),
          integral_sub hintA (hint1.const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
      change 0 ≤ (∫ y, (m * (y - 1)) ^ 2 ∂ratioLaw n) - 2 * m ^ 2 * (μR - 1) * μR + m ^ 2 * (μR ^ 2 - 1) at hnn
      linarith
    have hJ2 : (∫ y : ℝ, (m * (y - 1)) ^ 2 ∂ratioLaw n) ^ 2 ≤ ∫ y : ℝ, (m * (y - 1)) ^ 4 ∂ratioLaw n := by
      let c := ∫ y : ℝ, (m * (y - 1)) ^ 2 ∂ratioLaw n
      have hnn : 0 ≤ ∫ y : ℝ, ((m * (y - 1)) ^ 2 - c) ^ 2 ∂ratioLaw n :=
        integral_nonneg (fun _ => sq_nonneg _)
      have hint2 : Integrable (fun y : ℝ => (m * (y - 1)) ^ 2) (ratioLaw n) := by
        refine Integrable.of_bound (by fun_prop) ((m * (((n + 3) ^ 2 : ℝ) + 1)) ^ 2) ?_
        filter_upwards [ae_bound_ratioLaw n] with y hy
        rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_pos hm_pos]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left ((abs_sub y 1).trans (by rw [abs_one]; linarith)) hm_pos.le) 2
      have hrew : ∀ y : ℝ, ((m * (y - 1)) ^ 2 - c) ^ 2 =
          (m * (y - 1)) ^ 4 - (2 * c) * (m * (y - 1)) ^ 2 + c ^ 2 := fun y => by ring
      simp_rw [hrew] at hnn
      have hsub_int : Integrable (fun y : ℝ => (m * (y - 1)) ^ 4 - (2 * c) * (m * (y - 1)) ^ 2) (ratioLaw n) :=
        hint4.sub (hint2.const_mul _)
      rw [integral_add hsub_int (integrable_const _),
          integral_sub hint4 (hint2.const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
      dsimp only [c] at hnn ⊢
      linarith
    have hJ : (m * (μR - 1)) ^ 4 ≤ ∫ y : ℝ, (m * (y - 1)) ^ 4 ∂ratioLaw n := by
      have := pow_le_pow_left₀ (sq_nonneg _) hJ1 2
      rw [← pow_mul] at this
      exact this.trans hJ2
    have hrhs_int : Integrable (fun y : ℝ => 8 * (m * (y - 1)) ^ 4 + 8 * (m * (μR - 1)) ^ 4) (ratioLaw n) :=
      (hint4.const_mul 8).add (integrable_const _)
    calc
      ∫ y : ℝ, (m * (y - μR)) ^ 4 ∂ratioLaw n
          ≤ ∫ y : ℝ, (8 * (m * (y - 1)) ^ 4 + 8 * (m * (μR - 1)) ^ 4) ∂ratioLaw n :=
            integral_mono hint4c hrhs_int hpt
      _ = 8 * (∫ y : ℝ, (m * (y - 1)) ^ 4 ∂ratioLaw n) + 8 * (m * (μR - 1)) ^ 4 := by
            rw [integral_add (hint4.const_mul 8) (integrable_const _), integral_const_mul,
                integral_const, probReal_univ, one_smul]
      _ ≤ 16 * (∫ y : ℝ, (m * (y - 1)) ^ 4 ∂ratioLaw n) := by linarith only [hJ]
      _ ≤ 32 * (256 * C_D + 1) := by linarith only [hR4_bound]
  -- Conclude via `std_properties`!
  have hvar_eq : ∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 2 ∂ratioLaw n =
      m ^ 2 * ∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n := by
    simp_rw [mul_pow, integral_const_mul]
  have h4_eq : ∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 4 ∂ratioLaw n =
      m ^ 4 * ∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 4 ∂ratioLaw n := by
    simp_rw [mul_pow, integral_const_mul]
  have hvar_pos : 0 < ∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n := by
    have : (1 / (2 : ℝ) ^ 48) ≤ m ^ 2 * ∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n :=
      hvar_eq ▸ hvar_mR
    nlinarith [sq_pos_of_pos hm_pos]
  have hσ_pos : 0 < Real.sqrt (∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n) :=
    Real.sqrt_pos.mpr hvar_pos
  have h4_ratio : (∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 4 ∂ratioLaw n) /
      (∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n) ^ 2 ≤ C_ratio := by
    have hscale : (∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 4 ∂ratioLaw n) /
        (∫ y : ℝ, (y - ∫ z, z ∂ratioLaw n) ^ 2 ∂ratioLaw n) ^ 2 =
        (∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 4 ∂ratioLaw n) /
        (∫ y : ℝ, (m * (y - ∫ z, z ∂ratioLaw n)) ^ 2 ∂ratioLaw n) ^ 2 := by
      rw [h4_eq, hvar_eq, mul_pow]
      field_simp [hm_pos.ne', hvar_pos.ne']
    rw [hscale]
    exact div_le_div₀ (by positivity) h4_centered (by positivity)
      (pow_le_pow_left₀ (by positivity) hvar_mR 2)
  exact std_properties (by positivity) (ae_bound_ratioLaw n) hσ_pos h4_ratio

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

theorem OMA.solution : OMA.R_mo_270761_R2_H2_R1.H2 := by
  intro hloc
  rcases hloc with ⟨C, c, p₀, T₀, hC, hc, hp₀, hp₀_le, hT₀, happrox⟩
  have spec : MO270761.LocalApproxSpec :=
    { C := C, c := c, p₀ := p₀, T₀ := T₀,
      hC := hC, hc := hc, hp₀ := hp₀, hp₀_le := hp₀_le, hT₀ := hT₀,
      approx := fun n L hL v p hp0 hp1 K hK => by
        have h := happrox n L hL v hp0 hp1 K hK
        simpa only [MO270761.torusWeight, MO270761.clockWeight, MO270761.bernWeight,
          MO270761.execFin_torus_eq_foldl, MO270761.localFinal_eq_foldl] using h }
  intro law hl
  rcases hl with rfl | rfl
  · exact MO270761.H2_countLaw spec
  · exact MO270761.H2_ratioLaw spec
