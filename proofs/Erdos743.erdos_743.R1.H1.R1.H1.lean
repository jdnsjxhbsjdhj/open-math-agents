import OMAReductions.R_Erdos743_erdos_743_R1_H1_R1

/-!
# Packing Stars and Paths into Complete Graphs

This file proves the Gyarfas-Lehel / Zaks-Liu tree packing theorem for families
whose members are each either a star or a path: any collection of trees `T_2, ..., T_n`
on `2, ..., n` vertices, where each `T_k` is either a star or a path, packs edge-disjointly
into `K_n`.

The construction uses a two-corner staircase state machine running downward from `m = n`
to `m = 2`, maintaining either a single contiguous interval of vertices (`unsplit`) or two
anti-diagonal triangular regions (`split`) that alternate which side is active at each step.
-/

namespace Erdos743StarsPaths

private inductive St where
  | unsplit (L R : ℕ)
  | split (L sA R sB : ℕ)

private def Valid (n m : ℕ) : St → Prop
  | .unsplit L R => 2 ≤ m ∧ R < n ∧ R + 1 = L + m
  | .split L sA R sB =>
      2 ≤ m ∧ R < n ∧ sA < sB ∧
        ((sA = 2 * L + (m - 1) ∧ 2 * R = sB + (m - 2)) ∨
          (2 * R = sB + (m - 1) ∧ sA = 2 * L + (m - 2)))

private def avail (st : St) (u v : ℕ) : Prop :=
  let i := min u v
  let j := max u v
  i < j ∧
    match st with
    | .unsplit L R => L ≤ i ∧ j ≤ R
    | .split L sA R sB => (L ≤ i ∧ i + j ≤ sA) ∨ (j ≤ R ∧ sB ≤ i + j)

private def canonAdj (b : Bool) (r1 r2 : ℕ) : Prop :=
  if b then r1 ≠ r2 ∧ (r1 = 0 ∨ r2 = 0)
  else r1 + 1 = r2 ∨ r2 + 1 = r1

private def embedVal (st : St) (m : ℕ) (b : Bool) (r : ℕ) : ℕ :=
  match st with
  | .unsplit L R =>
      if b then L + r
      else if r % 2 = 0 then L + r / 2 else R - r / 2
  | .split L sA R _ =>
      if sA = 2 * L + (m - 1) then
        if b then L + r
        else if r % 2 = 0 then L + m - 1 - r / 2 else L + r / 2
      else
        if b then R - r
        else if r % 2 = 0 then R - (m - 1) + r / 2 else R - r / 2

private def step (st : St) (m : ℕ) (b : Bool) : St :=
  match st with
  | .unsplit L R =>
      if b then .unsplit (L + 1) R
      else .split L (L + R - 1) R (L + R + 2)
  | .split L sA R sB =>
      if sA = 2 * L + (m - 1) then
        if b then .split (L + 1) sA R sB
        else .split L (sA - 2) R sB
      else
        if b then .split L sA (R - 1) sB
        else .split L sA R (sB + 2)

private theorem key {n m : ℕ} {st : St} (b : Bool) {r1 r2 : ℕ}
    (h : Valid n m st) (hr1 : r1 < m) (hr2 : r2 < m) :
    embedVal st m b r1 < n ∧ (embedVal st m b r1 = embedVal st m b r2 → r1 = r2) ∧
      (canonAdj b r1 r2 → avail st (embedVal st m b r1) (embedVal st m b r2) ∧
        (3 ≤ m → ¬avail (step st m b) (embedVal st m b r1) (embedVal st m b r2))) := by
  cases st <;> simp only [Valid, canonAdj, step, embedVal] at * <;> split_ifs <;>
    simp only [avail] <;> omega

private theorem step_valid {n m : ℕ} {st : St} {b : Bool}
    (h : Valid n m st) (hm3 : 3 ≤ m) : Valid n (m - 1) (step st m b) := by
  cases st <;> simp only [Valid, step] at * <;> split_ifs <;> simp only <;> omega

private theorem step_avail {m : ℕ} {st : St} {b : Bool} {u v : ℕ}
    (ha : avail (step st m b) u v) : avail st u v := by
  cases st <;> simp only [step] at ha <;> split_ifs at ha <;> simp only [avail] at * <;> omega

private def stateAt (n : ℕ) (isStar : ℕ → Bool) : ℕ → St
  | 0 => .unsplit 0 (n - 1)
  | d + 1 => step (stateAt n isStar d) (n - d) (isStar (n - d))

private theorem stateAt_valid {n : ℕ} (isStar : ℕ → Bool) {d : ℕ} (hd : d + 2 ≤ n) :
    Valid n (n - d) (stateAt n isStar d) := by
  induction d with
  | zero => simp only [stateAt, Valid]; omega
  | succ d ih => rw [← Nat.sub_sub]; exact step_valid (ih (by omega)) (by omega)

private theorem V {n : ℕ} (isStar : ℕ → Bool) (k : Set.Icc 2 n) :
    Valid n k (stateAt n isStar (n - k)) := by
  obtain ⟨h1, h2⟩ := k.2
  have := stateAt_valid (n := n) isStar (d := n - k) (by omega)
  rwa [Nat.sub_sub_self h2] at this

private theorem stateAt_avail_mono {n : ℕ} (isStar : ℕ → Bool) {d1 d2 u v : ℕ}
    (hle : d1 ≤ d2) (ha : avail (stateAt n isStar d2) u v) : avail (stateAt n isStar d1) u v := by
  induction hle with
  | refl => exact ha
  | step _ ih => exact ih (step_avail ha)

end Erdos743StarsPaths

theorem OMA.solution : OMA.R_Erdos743_erdos_743_R1_H1_R1.H1 := by
  intro n T hT
  classical
  let isStar := fun k => decide (∃ c : Fin k, T k = .starGraph c)
  have hσ : ∀ k : Set.Icc 2 n, ∃ σ : Fin k ≃ Fin k,
      ∀ u v, (T k).Adj u v → Erdos743StarsPaths.canonAdj (isStar k) (σ u) (σ v) := by
    intro k
    have := k.2.1
    by_cases hs : ∃ c : Fin k, T k = .starGraph c
    · obtain ⟨c, hc⟩ := hs
      refine ⟨Equiv.swap ⟨0, by omega⟩ c, fun u v huv => ?_⟩
      rw [hc, SimpleGraph.starGraph_adj] at huv
      simp only [Erdos743StarsPaths.canonAdj, show isStar k from decide_eq_true ⟨c, hc⟩,
        ↓reduceIte]
      exact ⟨mt Fin.ext ((Equiv.injective _).ne huv.1), by rcases huv.2 with rfl | rfl <;> simp⟩
    · obtain ⟨e⟩ := (hT k k.2).2.resolve_left hs
      refine ⟨e.toEquiv, fun u v huv => ?_⟩
      simpa [Erdos743StarsPaths.canonAdj, isStar, hs] using
        SimpleGraph.pathGraph_adj.1 (e.map_rel_iff.2 huv)
  choose σ hσ using hσ
  refine ⟨fun k u => ⟨_, (Erdos743StarsPaths.key (isStar k) (Erdos743StarsPaths.V isStar k)
      (σ k u).2 (σ k u).2).1⟩,
    fun k u v h => (σ k).injective (Fin.ext ((Erdos743StarsPaths.key (isStar k)
      (Erdos743StarsPaths.V isStar k) (σ k u).2 (σ k v).2).2.1 (congrArg Fin.val h))),
    fun k l hkl => Set.disjoint_left.2 fun e => Sym2.ind (fun a b heK heL => ?_) e⟩
  rw [SimpleGraph.mem_edgeSet] at heK heL
  obtain ⟨-, u, v, huv, rfl, rfl⟩ := heK
  obtain ⟨-, s, t, hst, hs, ht⟩ := heL
  have := Erdos743StarsPaths.stateAt_avail_mono isStar (d1 := n - l + 1)
    (by have := l.2.2; omega)
    ((Erdos743StarsPaths.key (isStar k) (Erdos743StarsPaths.V isStar k) (σ k u).2 (σ k v).2).2.2
      (hσ k u v huv)).1
  rw [Erdos743StarsPaths.stateAt, Nat.sub_sub_self l.2.2] at this
  exact ((Erdos743StarsPaths.key (isStar l) (Erdos743StarsPaths.V isStar l) (σ l s).2
    (σ l t).2).2.2 (hσ l s t hst)).2 (by have := k.2.1; omega)
    (Fin.mk.inj hs ▸ Fin.mk.inj ht ▸ this)
