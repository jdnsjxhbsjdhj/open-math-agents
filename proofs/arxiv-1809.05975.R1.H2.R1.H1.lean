import OMAReductions.R_arxiv_1809_05975_R1_H2_R1
import Mathlib

-- Credit: @MonMothma1ABY

/-!
# The Hadwiger–Dirac theorem on minimum degree three

This proves the K₄ step of @bigdegenenergy's reduction #367267.
We use a longest path, as in the K₃ argument there, but choose its
orientation and ordering to minimize the last neighbor index j of
its initial vertex. There is a chord to an index 1 < z < j.
Reversing the prefix before z gives another longest path, so the
new first vertex (at old index z-1) has a neighbor at w ≥ j.

The four intervals [0,0], [1,z-1], [z,j-1], [j,w] give the minor.
Consecutive intervals touch along the path. The remaining pairs
are joined by the two initial chords and the edge from z-1 to w.
-/

namespace KPath

variable {V : Type}

/-- A path is indexed by 0,...,n. Values past n are irrelevant. -/
structure Line (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) : Prop where
  inj : Set.InjOn f (Set.Iic n)
  step : ∀ i, i < n → G.Adj (f i) (f (i+1))

lemma longest [Fintype V] (G : SimpleGraph V) (v : V) :
    ∃ n, (∃ f, Line G n f) ∧ ∀ g, ¬ Line G (n+1) g := by
  classical
  let P := fun k => ∃ f, Line G k f
  have h₀ : P 0 := by
    refine ⟨fun _ => v, ?_, ?_⟩
    · intro i hi j hj _
      simp only [Set.mem_Iic] at hi hj
      omega
    · intro i hi
      omega
  let n := Nat.findGreatest P (Fintype.card V)
  refine ⟨n, Nat.findGreatest_spec (Nat.zero_le _) h₀, ?_⟩
  intro f hf
  let e : Fin (n+1) ↪ V :=
    ⟨fun i => f i.val, fun i j h => Fin.ext (hf.inj
      (show i.val ≤ n+1 by omega) (show j.val ≤ n+1 by omega) h)⟩
  have le : n+1 ≤ Fintype.card V := by simpa using Fintype.card_le_of_embedding e
  exact Nat.findGreatest_is_greatest (show n < n+1 by omega) le (show P (n+1) from ⟨f,hf⟩)

lemma covers {G : SimpleGraph V} {n : ℕ} {f : ℕ → V} (h : Line G n f)
    (long : ∀ g, ¬ Line G (n+1) g) :
    ∀ v, G.Adj (f 0) v → ∃ i ≤ n, f i = v := by
  intro v hv
  by_contra! miss
  let g := fun i : ℕ => if i = 0 then v else f (i-1)
  apply long g
  constructor
  · intro i hi j hj eq
    simp only [Set.mem_Iic] at hi hj
    unfold g at eq
    split_ifs at eq with a b c
    · omega
    · exact (miss (j-1) (by omega) eq.symm).elim
    · exact (miss (i-1) (by omega) eq).elim
    · have := h.inj (show i-1 ≤ n by omega) (show j-1 ≤ n by omega) eq
      omega
  · intro i hi
    cases i with
    | zero => simpa [g] using hv.symm
    | succ i => simpa [g] using h.step i (by omega)

end KPath

namespace KRotate

def turn {V : Type} (f : ℕ → V) (z i : ℕ) := if i < z then f (z-1-i) else f i

theorem rotate {V : Type} (G : SimpleGraph V) (f : ℕ → V) (n z : ℕ)
    (inj : Set.InjOn f (Set.Iic n))
    (step : ∀ i : ℕ, i < n → G.Adj (f i) (f (i+1)))
    (hz : 1 < z) (hn : z ≤ n) (chord : G.Adj (f 0) (f z)) :
    Set.InjOn (turn f z) (Set.Iic n) ∧
      ∀ i : ℕ, i < n → G.Adj (turn f z i) (turn f z (i+1)) := by
  have hpred : z-1 < n := lt_of_lt_of_le (Nat.sub_lt (zero_lt_one.trans hz) Nat.one_pos) hn
  constructor
  · have bounds (i : ℕ) (hi : i ≤ n) :
        (if i < z then z-1-i else i) ∈ Set.Iic n := by
      rw [Set.mem_Iic]
      split <;> omega
    intro i hi j hj eq
    have h := inj (bounds i hi) (bounds j hj) (by simpa only [turn, apply_ite] using eq)
    split_ifs at h <;> omega
  · intro i hi
    unfold turn
    by_cases h : i+1 < z
    · rw [if_pos (by omega : i < z), if_pos h]
      have e := step (z-1-(i+1)) (lt_of_le_of_lt (Nat.sub_le _ _) hpred)
      rw [show z-1-(i+1)+1 = z-1-i by omega] at e
      exact e.symm
    · rw [if_neg h]
      by_cases hl : i < z
      · rw [if_pos hl, show z-1-i = 0 by omega, show i+1 = z by omega]
        exact chord
      · rw [if_neg hl]
        exact step i hi

end KRotate

namespace KPath

/-- Rotate a longest path chosen to minimize the span of the neighbors
    of its first vertex. This forces a chord back into the last block. -/
theorem chords {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (deg : ∀ v : V, 3 ≤ (Finset.univ.filter (fun u => G.Adj v u)).card) :
    ∃ (f : ℕ → V) (n z j w : ℕ), Line G n f ∧ 1 < z ∧ z < j ∧ j ≤ w ∧ w ≤ n ∧
      G.Adj (f 0) (f z) ∧ G.Adj (f 0) (f j) ∧ G.Adj (f (z-1)) (f w) := by
  classical
  obtain ⟨n,⟨g,hg⟩,long⟩ := longest G v
  let P := fun k => ∃ f, Line G n f ∧ ∀ u, G.Adj (f 0) u → ∃ i ≤ k, f i = u
  have base : P n := ⟨g,hg,covers hg long⟩
  have some : ∃ j, P j := ⟨n,base⟩
  let j := Nat.find some
  have jn : j ≤ n := Nat.find_min' some base
  obtain ⟨f,hf,front⟩ := Nat.find_spec some
  obtain ⟨z,z1,zj,chord⟩ : ∃ z, 1 < z ∧ z < j ∧ G.Adj (f 0) (f z) := by
    by_contra! no
    have subset : Finset.univ.filter (G.Adj (f 0)) ⊆ ({f 1, f j} : Finset V) := by
      intro u hu
      have adj := (Finset.mem_filter.mp hu).2
      obtain ⟨i,le,rfl⟩ := front u adj
      have ne : i ≠ 0 := by rintro rfl; exact adj.ne rfl
      rcases (by omega : i=1 ∨ i=j ∨ (1 < i ∧ i < j)) with rfl | rfl | ⟨a,b⟩
      · simp
      · simp
      · exact (no i a b adj).elim
    have sz := (deg (f 0)).trans (Finset.card_le_card subset)
    have lim := Finset.card_insert_le (f 1) ({f j} : Finset V)
    rw [Finset.card_singleton] at lim
    omega
  have far (p : ℕ → V) (hp : Line G n p) :
      ∃ i, j ≤ i ∧ i ≤ n ∧ G.Adj (p 0) (p i) := by
    by_contra! no
    apply Nat.find_min some (show j-1 < j by omega)
    refine ⟨p,hp,?_⟩
    intro u adj
    obtain ⟨i,le,rfl⟩ := covers hp long u adj
    exact ⟨i,by by_contra! bad; exact no i (by omega) le adj,rfl⟩
  obtain ⟨k,jk,kn,adj⟩ := far f hf
  obtain ⟨i,ij,eq⟩ := front _ adj
  have ik := hf.inj (show i ≤ n by omega) kn eq
  have kj : k = j := by omega
  rw [kj] at adj
  obtain ⟨r,s⟩ := KRotate.rotate G f n z hf.inj hf.step z1 (by omega) chord
  obtain ⟨w,jw,wn,edge⟩ := far (KRotate.turn f z) ⟨r,s⟩
  refine ⟨f,n,z,j,w,hf,z1,zj,jw,wn,chord,adj,?_⟩
  simpa [KRotate.turn,show 0 < z by omega,show ¬ w < z by omega] using edge

end KPath

namespace KInterval

theorem connected {V : Type} (G : SimpleGraph V) (f : ℕ → V) (n : ℕ)
    (step : ∀ i : ℕ, i < n → G.Adj (f i) (f (i+1))) (a b : ℕ) (ab : a ≤ b) (bn : b ≤ n) :
    (f '' Set.Icc a b).Nonempty ∧ (G.induce (f '' Set.Icc a b)).Connected := by
  let S := f '' Set.Icc a b
  let F (i : ℕ) (ai : a ≤ i) (ib : i ≤ b) : S := ⟨f i, i, ⟨ai, ib⟩, rfl⟩
  let x := F a le_rfl ab
  have reach (i : ℕ) (ai : a ≤ i) (ib : i ≤ b) :
      (G.induce S).Reachable x (F i ai ib) := by
    induction i, ai using Nat.le_induction with
    | base => exact SimpleGraph.Reachable.rfl
    | succ i ai ih =>
      have edge : (G.induce S).Adj (F i ai (by omega)) (F (i+1) (by omega) ib) :=
        step i (by omega)
      exact (ih (by omega)).trans edge.reachable
  have all (y : S) : (G.induce S).Reachable x y := by
    obtain ⟨y, i, hi, rfl⟩ := y
    exact reach i hi.1 hi.2
  let : Nonempty S := ⟨x⟩
  exact ⟨⟨x, x.property⟩, ⟨fun u v => (all u).symm.trans (all v)⟩⟩

end KInterval

namespace KBranch

/-- Cut the path into four intervals. Consecutive intervals touch by
path edges and the three other pairs touch by the stated chords. -/
theorem minor {V : Type} (G : SimpleGraph V) (f : ℕ → V) (n z j w : ℕ)
    (inj : Set.InjOn f (Set.Iic n))
    (step : ∀ i : ℕ, i < n → G.Adj (f i) (f (i+1)))
    (hz : 1 < z) (hj : z < j) (hw : j ≤ w) (hn : w ≤ n)
    (e1 : G.Adj (f 0) (f z)) (e2 : G.Adj (f 0) (f j))
    (e3 : G.Adj (f (z-1)) (f w)) :
    OMA.S_arxiv_1809_05975.HasCompleteMinor G 4 := by
  let a : Fin 4 → ℕ := ![0,1,z,j]
  let b : Fin 4 → ℕ := ![0,z-1,j-1,w]
  let B (i : Fin 4) := f '' Set.Icc (a i) (b i)
  have a0 : a 0 = 0 := rfl
  have a1 : a 1 = 1 := rfl
  have a2 : a 2 = z := rfl
  have a3 : a 3 = j := rfl
  have b0 : b 0 = 0 := rfl
  have b1 : b 1 = z-1 := rfl
  have b2 : b 2 = j-1 := rfl
  have b3 : b 3 = w := rfl
  have ord (i r : Fin 4) (lt : i < r) :
      (i=0 ∧ r=1) ∨ (i=0 ∧ r=2) ∨ (i=0 ∧ r=3) ∨
      (i=1 ∧ r=2) ∨ (i=1 ∧ r=3) ∨ (i=2 ∧ r=3) := by omega
  have ab (i : Fin 4) : a i ≤ b i ∧ b i ≤ n := by
    fin_cases i <;> norm_num [a,b] <;> omega
  have split (i r : Fin 4) (lt : i < r) : b i < a r := by
    rcases ord i r lt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [b0,b1,b2,a1,a2,a3] <;> omega
  have disj (i r : Fin 4) (lt : i < r) : Disjoint (B i) (B r) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    have vu : v = u := inj (hv.2.trans (ab r).2) (hu.2.trans (ab i).2) eq
    exact (not_lt_of_ge vu.le) (lt_of_le_of_lt hu.2 ((split i r lt).trans_le hv.1))
  have bridge (i r : Fin 4) (u v : ℕ) (e : G.Adj (f u) (f v))
      (hu : a i ≤ u ∧ u ≤ b i) (hv : a r ≤ v ∧ v ≤ b r) :
      ∃ x ∈ B i, ∃ y ∈ B r, G.Adj x y :=
    ⟨f u,⟨u,hu,rfl⟩,f v,⟨v,hv,rfl⟩,e⟩
  have edges (i r : Fin 4) (lt : i < r) : ∃ x ∈ B i, ∃ y ∈ B r, G.Adj x y := by
    rcases ord i r lt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply bridge 0 1 0 1 (step 0 (by omega)) <;> simp only [a0,b0,a1,b1] <;> omega
    · apply bridge 0 2 0 z e1 <;> simp only [a0,b0,a2,b2] <;> omega
    · apply bridge 0 3 0 j e2 <;> simp only [a0,b0,a3,b3] <;> omega
    · apply bridge 1 2 (z-1) ((z-1)+1) (step (z-1) (by omega)) <;> simp only [a1,b1,a2,b2] <;> omega
    · apply bridge 1 3 (z-1) w e3 <;> simp only [a1,b1,a3,b3] <;> omega
    · apply bridge 2 3 (j-1) ((j-1)+1) (step (j-1) (by omega)) <;> simp only [a2,b2,a3,b3] <;> omega
  refine ⟨B,fun i => KInterval.connected G f n step (a i) (b i) (ab i).1 (ab i).2,?_,?_⟩
  · intro i r ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact disj i r h
    · exact (disj r i h).symm
  · intro i r ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact edges i r h
    · obtain ⟨x,hx,y,hy,e⟩ := edges r i h
      exact ⟨y,hy,x,hx,e.symm⟩

end KBranch

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1_H2_R1.H1 := by
  intro V _ G _ conn deg
  obtain ⟨v⟩ := conn.nonempty
  obtain ⟨f,n,z,j,w,hf,hz,hj,hw,hn,e₁,e₂,e₃⟩ := KPath.chords G v deg
  exact KBranch.minor G f n z j w hf.inj hf.step hz hj hw hn e₁ e₂ e₃
