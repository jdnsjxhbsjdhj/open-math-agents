import OMAStatements.S_mo_141955

/-!
# Disproof of MathOverflow 141955

We disprove the conjecture that the subfactor planar algebra `P(A)` of every
finite-dimensional Kac algebra `A` embeds (as a shaded planar `*-algebra`) into the
graph planar algebra `P(G(Λ))` of the bipartite fusion graph `G(Λ)` of `Rep(A)`.

Take `A = ℂ[S₃]` (`dim_ℂ A = 6`, loop modulus `δ = √6`). Its complete ordered family of
irreducible complex representations consists of the trivial representation `H₀` (`dim 1`),
the sign representation `H₁` (`dim 1`), and the standard representation `H₂` (`dim 2`),
with `H₀ ⊗ H₀ ≅ H₀` and `H₂ ⊗ H₂ ≅ H₀ ⊕ H₁ ⊕ H₂`. The bipartite fusion multigraph `G(Λ)`
has `9` even vertices `(i, j) ∈ (Fin 3)²`, `3` odd vertices `k ∈ Fin 3`, `n_{i,j}^k` edges
between `(i, j)` and `k`, and Perron-Frobenius eigenvector `μ_+(i, j) = n_i n_j / √6`,
`μ_-(k) = n_k` with eigenvalue `δ = √6`.

We construct:
1. Jones's shaded bipartite graph planar `*-algebra` `mkGraphPlanarAlgebra G δ μ hPF`
   and verify all defining laws of `IsGraphPlanarAlgebra`, yielding `Q = P(G(Λ))`.
2. The irreducible depth-two Kac subfactor planar `*-algebra` `P = P(ℂ[S₃])` as the
   diagonal `S₃`-invariant subalgebra of the spin-model graph planar algebra `P(K_{1,6})`,
   verifying all defining laws of `IsKacSubfactorPlanarAlgebra` (including generation in
   degree `2` and the Kodiyalam-Sunder smash-product exchange relation in `P_{3,+}`).
3. Four pairwise-orthogonal minimal idempotents `e₀, e₁, e₂, e₃ ∈ ℂ[S₃]` summing to `1`
   with normalized Haar traces `(1/6, 1/6, 1/3, 1/3)`.

Given any planar `*-algebra` embedding `Φ : P ↪ Q`, the images `E_t = Φ_{2,+}(ψ_+(e_t))`
are idempotents in `Q_{2,+}` summing to `1` whose double right caps equal
`δ² · tr(e_t) ∈ {1, 1, 2, 2}`. Restricting to each endpoint block `(u, w) ∈ V_+ × V_+`,
`E_t` acts as an idempotent complex matrix of nonnegative integer trace `r_t(u, w) ∈ ℕ`.
Evaluating the double right cap at `u₀ = (0, 0)` and isolating `w₀ = (2, 2)` yields
`4 · r_t(u₀, w₀) = (μ_+(2, 2) / μ_+(0, 0)) · r_t(u₀, w₀) ≤ 2`, forcing `r_t(u₀, w₀) = 0`
for all `t`. Summing over `t` forces `|Path_{2,+}(u₀, w₀)| = 0`, contradicting the length-2
path `(0, 0) — 0 — (2, 2)` coming from `n_{0,0}^0 = n_{2,2}^0 = 1`.
-/

namespace MO141955Proof

open OMA.S_mo_141955
open scoped TensorProduct BigOperators

/-! ## Section 1: Jones's graph planar `*-algebra` for any finite bipartite multigraph -/

lemma parityShift_succ (b : Bool) (n : ℕ) : parityShift b (n + 1) = !(parityShift b n) := by
  induction n generalizing b with
  | zero => cases b <;> rfl
  | succ n ih => cases b <;> exact ih _

lemma parityShift_add_two (b : Bool) (n : ℕ) : parityShift b (n + 2) = parityShift b n := by
  rw [parityShift_succ, parityShift_succ, Bool.not_not]

lemma parityShift_not (b : Bool) (n : ℕ) : parityShift (!b) n = !(parityShift b n) := by
  rw [← parityShift_succ]; cases b <;> rfl

lemma graphPath_ext {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    {p q : GraphPath G b n} (hv : p.vert = q.vert) (he : p.edge = q.edge) : p = q := by
  cases p; cases q; simp only [GraphPath.mk.injEq]; exact ⟨hv, he⟩

lemma graphLoop_ext {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    {l₁ l₂ : GraphLoop G b n} (ht : l₁.top = l₂.top) (hb : l₁.bot = l₂.bot) : l₁ = l₂ := by
  cases l₁; cases l₂; simp only [GraphLoop.mk.injEq]; exact ⟨ht, hb⟩

noncomputable instance instDecEqPath (G : BipartiteMultigraph) (b : Bool) (n : ℕ) :
    DecidableEq (GraphPath G b n) := Classical.decEq _

noncomputable instance instDecEqLoop (G : BipartiteMultigraph) (b : Bool) (n : ℕ) :
    DecidableEq (GraphLoop G b n) := Classical.decEq _

noncomputable instance instFintypePath (G : BipartiteMultigraph) (b : Bool) (n : ℕ) :
    Fintype (GraphPath G b n) := by
  refine Fintype.ofInjective
    (fun p : GraphPath G b n =>
      (p.vert, p.edge)) ?_
  intro p q h
  exact graphPath_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

noncomputable instance instFintypeLoop (G : BipartiteMultigraph) (b : Bool) (n : ℕ) :
    Fintype (GraphLoop G b n) :=
  Fintype.ofInjective (fun l : GraphLoop G b n => (l.top, l.bot)) fun _ _ h =>
    graphLoop_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma finsum_prop {α : Type*} [AddCommMonoid α] (P : Prop) [Decidable P] (f : P → α) :
    (∑ᶠ h : P, f h) = if h : P then f h else 0 := by
  by_cases h : P
  · have : Unique P := ⟨⟨h⟩, fun _ => Subsingleton.elim _ _⟩
    rw [dif_pos h, finsum_unique]
  · have : IsEmpty P := ⟨h⟩
    rw [dif_neg h, finsum_of_isEmpty]

lemma pf_sum_eq {G : BipartiteMultigraph} {δ : ℝ} {μ : ∀ c, G.V c → ℝ}
    (hPF : IsPerronFrobenius G δ μ) (c : Bool) (w : G.V c) :
    letI : DecidableEq (G.V c) := Classical.decEq _
    (∑ e : G.E, if G.endpt c e = w then μ (!c) (G.endpt (!c) e) else 0) = δ * μ c w := by
  classical
  cases c with
  | false =>
    have h := hPF.2.2.2 w
    rw [finsum_eq_sum_of_fintype] at h
    simp_rw [finsum_prop, dite_eq_ite] at h
    exact h
  | true =>
    have h := hPF.2.2.1 w
    rw [finsum_eq_sum_of_fintype] at h
    simp_rw [finsum_prop, dite_eq_ite] at h
    exact h

lemma pf_sum_parity {G : BipartiteMultigraph} {δ : ℝ} {μ : ∀ c, G.V c → ℝ}
    (hPF : IsPerronFrobenius G δ μ) (b : Bool) (n : ℕ) (w : G.V (parityShift b n)) :
    letI : DecidableEq (G.V (parityShift b n)) := Classical.decEq _
    (∑ e : G.E, if G.endpt (parityShift b n) e = w then
      μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) else 0) =
      δ * μ (parityShift b n) w := by
  classical
  rw [parityShift_succ]
  exact pf_sum_eq hPF (parityShift b n) w

def nilPath {G : BipartiteMultigraph} {b : Bool} (v : G.V b) : GraphPath G b 0 where
  vert k := Fin.eq_zero k ▸ v
  edge i := Fin.elim0 i
  inc_left i := Fin.elim0 i
  inc_right i := Fin.elim0 i

def nilLoop {G : BipartiteMultigraph} {b : Bool} (v : G.V b) : GraphLoop G b 0 :=
  ⟨nilPath v, nilPath v, rfl, rfl⟩

lemma eq_nilPath {G : BipartiteMultigraph} {b : Bool} (p : GraphPath G b 0) :
    p = nilPath p.start := by
  refine graphPath_ext (funext fun k => ?_) (funext fun i => Fin.elim0 i)
  rcases Fin.eq_zero k with rfl; rfl

lemma eq_nilLoop {G : BipartiteMultigraph} {b : Bool} (l : GraphLoop G b 0) :
    l = nilLoop l.top.start :=
  graphLoop_ext (eq_nilPath l.top) (l.start_eq ▸ eq_nilPath l.bot)

def snocPath {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) (e : G.E) (he : G.endpt (parityShift b n) e = p.finish) :
    GraphPath G b (n + 1) where
  vert := Fin.lastCases (motive := fun k : Fin (n + 2) => G.V (parityShift b k.1))
    (G.endpt (parityShift b (n + 1)) e) p.vert
  edge := Fin.lastCases e p.edge
  inc_left := Fin.lastCases
    (by simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; exact he)
    (fun i => by simp only [Fin.lastCases_castSucc]; exact p.inc_left i)
  inc_right := Fin.lastCases
    (by simp only [Fin.val_last, Fin.lastCases_last, Fin.succ_last])
    (fun i => by simp only [Fin.lastCases_castSucc, ← Fin.castSucc_succ]; exact p.inc_right i)

lemma snocPath_init {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) (e : G.E) (he : G.endpt (parityShift b n) e = p.finish) :
    (snocPath p e he).init = p :=
  graphPath_ext (funext fun k => by simp [GraphPath.init, snocPath])
    (funext fun i => by simp [GraphPath.init, snocPath])

lemma snocPath_lastEdge {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) (e : G.E) (he : G.endpt (parityShift b n) e = p.finish) :
    (snocPath p e he).edge (Fin.last n) = e := by
  simp [snocPath]

lemma snocPath_start {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) (e : G.E) (he : G.endpt (parityShift b n) e = p.finish) :
    (snocPath p e he).start = p.start := by
  change (snocPath p e he).init.start = p.start; rw [snocPath_init]

lemma snocPath_finish {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) (e : G.E) (he : G.endpt (parityShift b n) e = p.finish) :
    (snocPath p e he).finish = G.endpt (parityShift b (n + 1)) e := by
  simp [GraphPath.finish, snocPath]

lemma snocPath_congr {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    {p₁ p₂ : GraphPath G b n} {e₁ e₂ : G.E}
    {h₁ : G.endpt (parityShift b n) e₁ = p₁.finish}
    {h₂ : G.endpt (parityShift b n) e₂ = p₂.finish}
    (hp : p₁ = p₂) (he : e₁ = e₂) : snocPath p₁ e₁ h₁ = snocPath p₂ e₂ h₂ := by
  subst hp; subst he; rfl

lemma eq_snocPath {G : BipartiteMultigraph} {b : Bool} {n : ℕ} (p : GraphPath G b (n + 1)) :
    p = snocPath p.init (p.edge (Fin.last n)) (p.inc_left (Fin.last n)) := by
  refine graphPath_ext (funext fun k => ?_) (funext fun i => ?_)
  · refine Fin.lastCases ?_ (fun j => ?_) k
    · exact (p.inc_right (Fin.last n)).symm.trans (snocPath_finish _ _ _).symm
    · simp [snocPath, GraphPath.init]
  · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [snocPath, GraphPath.init]

lemma path_init_lastEdge_inj {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    {p q : GraphPath G b (n + 1)} (hi : p.init = q.init)
    (he : p.edge (Fin.last n) = q.edge (Fin.last n)) : p = q := by
  rw [eq_snocPath p, eq_snocPath q]
  exact snocPath_congr hi he

lemma mu_endpt_add_two {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ)
    (b : Bool) (n : ℕ) (e : G.E) {w : G.V (parityShift b n)}
    (he : G.endpt (parityShift b n) e = w) :
    μ (parityShift b (n + 2)) (G.endpt (parityShift b (n + 2)) e) =
      μ (parityShift b n) w := by
  have h : ∀ (c₁ c₂ : Bool), c₁ = c₂ → μ c₁ (G.endpt c₁ e) = μ c₂ (G.endpt c₂ e) := by
    intro c₁ c₂ hc; subst hc; rfl
  rw [h _ _ (parityShift_add_two b n), he]

def backPath {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) (e : G.E) (he : G.endpt (parityShift b n) e = p.finish) :
    GraphPath G b (n + 2) :=
  snocPath (snocPath p e he) e (snocPath_finish p e he).symm

lemma backPath_congr {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    {p₁ p₂ : GraphPath G b n} {e₁ e₂ : G.E}
    {h₁ : G.endpt (parityShift b n) e₁ = p₁.finish}
    {h₂ : G.endpt (parityShift b n) e₂ = p₂.finish}
    (hp : p₁ = p₂) (he : e₁ = e₂) : backPath p₁ e₁ h₁ = backPath p₂ e₂ h₂ := by
  subst hp; subst he; rfl

lemma backPath_init {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) (e : G.E) (he : G.endpt (parityShift b n) e = p.finish) :
    (backPath p e he).init = snocPath p e he :=
  snocPath_init _ _ _

lemma backPath_init_init {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) (e : G.E) (he : G.endpt (parityShift b n) e = p.finish) :
    (backPath p e he).init.init = p := by
  rw [backPath_init, snocPath_init]

lemma backPath_edges {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) (e : G.E) (he : G.endpt (parityShift b n) e = p.finish) :
    (backPath p e he).edge (Fin.last (n + 1)) = e ∧
      (backPath p e he).init.edge (Fin.last n) = e :=
  ⟨snocPath_lastEdge _ _ _, by rw [backPath_init, snocPath_lastEdge]⟩

lemma backPath_start {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b n) (e : G.E) (he : G.endpt (parityShift b n) e = p.finish) :
    (backPath p e he).start = p.start := by
  unfold backPath; rw [snocPath_start, snocPath_start]

lemma backPath_finish_eq {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p q : GraphPath G b n) (e₁ e₂ : G.E)
    (h₁ : G.endpt (parityShift b n) e₁ = p.finish)
    (h₂ : G.endpt (parityShift b n) e₂ = q.finish)
    (hpq : p.finish = q.finish) :
    (backPath p e₁ h₁).finish = (backPath q e₂ h₂).finish := by
  unfold backPath
  rw [snocPath_finish, snocPath_finish]
  have h12 : G.endpt (parityShift b n) e₁ = G.endpt (parityShift b n) e₂ :=
    h₁.trans (hpq.trans h₂.symm)
  have hgen : ∀ (c₁ c₂ : Bool), c₁ = c₂ →
      G.endpt c₂ e₁ = G.endpt c₂ e₂ → G.endpt c₁ e₁ = G.endpt c₁ e₂ := by
    intro c₁ c₂ hc h; subst hc; exact h
  exact hgen _ _ (parityShift_add_two b n) h12

lemma eq_backPath {G : BipartiteMultigraph} {b : Bool} {n : ℕ} (p : GraphPath G b (n + 2))
    (he : p.edge (Fin.last (n + 1)) = p.init.edge (Fin.last n)) :
    p = backPath p.init.init (p.init.edge (Fin.last n)) (p.init.inc_left (Fin.last n)) := by
  refine path_init_lastEdge_inj ?_ ?_
  · exact (eq_snocPath p.init).trans (backPath_init _ _ _).symm
  · exact he.trans (backPath_edges _ _ _).1.symm

def consPath {G : BipartiteMultigraph} :
    {b : Bool} → {n : ℕ} → (e : G.E) → (p : GraphPath G b n) →
    G.endpt b e = p.start → GraphPath G (!b) (n + 1)
  | true, _, e, p, he =>
    { vert := Fin.cases (motive := fun k => G.V (parityShift false k.1)) (G.dst e) p.vert
      edge := Fin.cases e p.edge
      inc_left := Fin.cases rfl (fun i => p.inc_left i)
      inc_right := Fin.cases he (fun i => p.inc_right i) }
  | false, _, e, p, he =>
    { vert := Fin.cases (motive := fun k => G.V (parityShift true k.1)) (G.src e) p.vert
      edge := Fin.cases e p.edge
      inc_left := Fin.cases rfl (fun i => p.inc_left i)
      inc_right := Fin.cases he (fun i => p.inc_right i) }

lemma consPath_tail {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (e : G.E) (p : GraphPath G b n) (he : G.endpt b e = p.start) :
    (consPath e p he).tail = p := by
  cases b <;> exact graphPath_ext (funext fun _ => rfl) (funext fun _ => rfl)

lemma consPath_firstEdge {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (e : G.E) (p : GraphPath G b n) (he : G.endpt b e = p.start) :
    (consPath e p he).edge 0 = e := by
  cases b <;> rfl

lemma consPath_start {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (e : G.E) (p : GraphPath G b n) (he : G.endpt b e = p.start) :
    (consPath e p he).start = G.endpt (!b) e := by
  cases b <;> rfl

lemma tail_start_eq {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G (!b) (n + 1)) : G.endpt b (p.edge 0) = p.tail.start := by
  cases b <;> exact p.inc_right 0

lemma eq_consPath {G : BipartiteMultigraph} {b : Bool} {n : ℕ} (p : GraphPath G (!b) (n + 1)) :
    p = consPath (p.edge 0) p.tail (tail_start_eq p) := by
  cases b <;>
  · refine graphPath_ext (funext fun k => ?_) (funext fun i => ?_)
    · exact Fin.cases (p.inc_left 0).symm (fun _ => rfl) k
    · exact Fin.cases rfl (fun _ => rfl) i

lemma consPath_congr {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    {e₁ e₂ : G.E} {p₁ p₂ : GraphPath G b n}
    {h₁ : G.endpt b e₁ = p₁.start} {h₂ : G.endpt b e₂ = p₂.start}
    (he : e₁ = e₂) (hp : p₁ = p₂) : consPath e₁ p₁ h₁ = consPath e₂ p₂ h₂ := by
  subst he; subst hp; rfl

lemma path_firstEdge_tail_inj {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    {p q : GraphPath G (!b) (n + 1)} (he : p.edge 0 = q.edge 0) (ht : p.tail = q.tail) :
    p = q := by
  rw [eq_consPath p, eq_consPath q]; exact consPath_congr he ht

lemma init_tail_comm {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G (!b) (n + 2)) : p.init.tail = p.tail.init := by
  cases b <;> exact graphPath_ext (funext fun _ => rfl) (funext fun _ => rfl)

lemma tail_lastEdge {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G (!b) (n + 2)) : p.tail.edge (Fin.last n) = p.edge (Fin.last (n + 1)) := by
  cases b <;> rfl

lemma init_firstEdge {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (p : GraphPath G b (n + 2)) : p.init.edge 0 = p.edge 0 := rfl

lemma snocPath_consPath {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (eL : G.E) (p : GraphPath G b n) (eR : G.E)
    (hL : G.endpt b eL = p.start) (hR : G.endpt (parityShift b n) eR = p.finish)
    (hR' : G.endpt (parityShift (!b) (n + 1)) eR = (consPath eL p hL).finish) :
    snocPath (consPath eL p hL) eR hR' =
      consPath eL (snocPath p eR hR) (hL.trans (snocPath_start p eR hR).symm) := by
  refine path_firstEdge_tail_inj ?_ ?_
  · rw [consPath_firstEdge, ← init_firstEdge, snocPath_init, consPath_firstEdge]
  · rw [consPath_tail]
    refine path_init_lastEdge_inj ?_ ?_
    · rw [← init_tail_comm, snocPath_init, snocPath_init, consPath_tail]
    · rw [tail_lastEdge, snocPath_lastEdge, snocPath_lastEdge]

def snocLoop {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (l : GraphLoop G b n) (e : G.E) (he : G.endpt (parityShift b n) e = l.top.finish) :
    GraphLoop G b (n + 1) :=
  ⟨snocPath l.top e he, snocPath l.bot e (he.trans l.finish_eq),
    (snocPath_start _ _ _).trans (l.start_eq.trans (snocPath_start _ _ _).symm),
    (snocPath_finish _ _ _).trans (snocPath_finish _ _ _).symm⟩

def consLoop {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (e : G.E) (l : GraphLoop G b n) (he : G.endpt b e = l.top.start) :
    GraphLoop G (!b) (n + 1) :=
  ⟨consPath e l.top he, consPath e l.bot (he.trans l.start_eq),
    (consPath_start _ _ _).trans (consPath_start _ _ _).symm,
    by cases b <;> exact l.finish_eq⟩

/-! ### Explicit `Finset.sum` evaluation formulas -/

lemma gpaMul_apply {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (f g : GraphBox G n b) (l : GraphLoop G b n) :
    letI : DecidableEq (G.V b) := Classical.decEq _
    letI : DecidableEq (G.V (parityShift b n)) := Classical.decEq _
    gpaMul f g l = ∑ m : GraphPath G b n,
      if h : l.top.start = m.start ∧ l.top.finish = m.finish then
        f ⟨l.top, m, h.1, h.2⟩ *
          g ⟨m, l.bot, h.1.symm.trans l.start_eq, h.2.symm.trans l.finish_eq⟩
      else 0 := by
  classical
  unfold gpaMul
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [finsum_prop]
  by_cases hs : l.top.start = m.start
  · rw [dif_pos hs, finsum_prop]
    by_cases hf : l.top.finish = m.finish
    · rw [dif_pos hf, dif_pos ⟨hs, hf⟩]
    · rw [dif_neg hf, dif_neg fun h => hf h.2]
  · rw [dif_neg hs, dif_neg fun h => hs h.1]

lemma gpaOne_apply {G : BipartiteMultigraph} {n : ℕ} {b : Bool} (l : GraphLoop G b n) :
    gpaOne l = if l.top = l.bot then (1 : ℂ) else 0 := by
  classical
  unfold gpaOne; rw [finsum_prop]; by_cases h : l.top = l.bot <;> simp [h]

lemma gpaInclR_apply {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (f : GraphBox G n b) (l : GraphLoop G b (n + 1)) :
    letI : DecidableEq G.E := Classical.decEq _
    gpaInclR f l =
      if he : l.top.edge (Fin.last n) = l.bot.edge (Fin.last n) then
        f ⟨l.top.init, l.bot.init, l.start_eq,
          (l.top.inc_left (Fin.last n)).symm.trans
            ((congrArg (G.endpt (parityShift b n)) he).trans (l.bot.inc_left (Fin.last n)))⟩
      else 0 := by
  classical
  unfold gpaInclR; exact finsum_prop _ _

lemma loop_tail_start_eq {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (l : GraphLoop G (!b) (n + 1)) (he : l.top.edge 0 = l.bot.edge 0) :
    l.top.tail.start = l.bot.tail.start := by
  rw [← tail_start_eq l.top, ← tail_start_eq l.bot, he]

lemma loop_tail_finish_eq {G : BipartiteMultigraph} {b : Bool} {n : ℕ}
    (l : GraphLoop G (!b) (n + 1)) : l.top.tail.finish = l.bot.tail.finish := by
  cases b <;> exact l.finish_eq

lemma gpaInclL_apply {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (f : GraphBox G n b) (l : GraphLoop G (!b) (n + 1)) :
    letI : DecidableEq G.E := Classical.decEq _
    gpaInclL f l =
      if he : l.top.edge 0 = l.bot.edge 0 then
        f ⟨l.top.tail, l.bot.tail, loop_tail_start_eq l he, loop_tail_finish_eq l⟩
      else 0 := by
  classical
  cases b <;> (unfold gpaInclL; exact finsum_prop _ _)

lemma sum_dite_subtype {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (P : ι → Prop) [DecidablePred P] (g : (i : ι) → P i → α) :
    (∑ i : ι, if h : P i then g i h else 0) = ∑ x : { i : ι // P i }, g x.1 x.2 := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun x _ => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : { i : ι // P i }))
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ _ x₂ _ h => Subtype.ext (congrArg (Subtype.val (p := P)) h))
    (fun y _ => ⟨⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩,
      Finset.mem_attach _ _, rfl⟩)
    (fun _ _ => rfl)

lemma gpaCapR_apply {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) {n : ℕ} {b : Bool}
    (f : GraphBox G (n + 1) b) (l : GraphLoop G b n) :
    letI : DecidableEq (G.V (parityShift b n)) := Classical.decEq _
    gpaCapR μ f l = ∑ e : G.E,
      if he : G.endpt (parityShift b n) e = l.top.finish then
        ((μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) /
            μ (parityShift b n) l.top.finish : ℝ) : ℂ) * f (snocLoop l e he)
      else 0 := by
  classical
  unfold gpaCapR
  rw [finsum_eq_sum_of_fintype]
  simp_rw [finsum_prop]
  rw [sum_dite_subtype, sum_dite_subtype]
  symm
  let eqv : { e : G.E // G.endpt (parityShift b n) e = l.top.finish } ≃
      { l' : GraphLoop G b (n + 1) // l'.top.init = l.top ∧ l'.bot.init = l.bot ∧
          l'.top.edge (Fin.last n) = l'.bot.edge (Fin.last n) } :=
    { toFun := fun e => ⟨snocLoop l e.1 e.2, snocPath_init l.top e.1 e.2,
        snocPath_init l.bot e.1 (e.2.trans l.finish_eq),
        (snocPath_lastEdge l.top e.1 e.2).trans
          (snocPath_lastEdge l.bot e.1 (e.2.trans l.finish_eq)).symm⟩
      invFun := fun l' => ⟨l'.1.top.edge (Fin.last n),
        (l'.1.top.inc_left (Fin.last n)).trans
          (congrArg GraphPath.finish l'.2.1 : l'.1.top.init.finish = l.top.finish)⟩
      left_inv := fun e => Subtype.ext (snocPath_lastEdge l.top e.1 e.2)
      right_inv := fun l' => by
        let e' := l'.1.top.edge (Fin.last n)
        have he' : G.endpt (parityShift b n) e' = l.top.finish :=
          (l'.1.top.inc_left (Fin.last n)).trans
            (congrArg GraphPath.finish l'.2.1 : l'.1.top.init.finish = l.top.finish)
        exact Subtype.ext (graphLoop_ext
          (path_init_lastEdge_inj ((snocPath_init l.top e' he').trans l'.2.1.symm)
            (snocPath_lastEdge l.top e' he'))
          (path_init_lastEdge_inj
            ((snocPath_init l.bot e' (he'.trans l.finish_eq)).trans l'.2.2.1.symm)
            ((snocPath_lastEdge l.bot e' (he'.trans l.finish_eq)).trans l'.2.2.2))) }
  refine Fintype.sum_equiv eqv _ _ fun e =>
    congrArg₂ (· * ·) (congrArg Complex.ofReal (congrArg (· / _)
      (congrArg (μ (parityShift b (n + 1))) (snocPath_finish l.top e.1 e.2).symm))) rfl

lemma gpaCapL_apply {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) {n : ℕ} {b : Bool}
    (f : GraphBox G (n + 1) (!b)) (l : GraphLoop G b n) :
    letI : DecidableEq (G.V b) := Classical.decEq _
    gpaCapL μ f l = ∑ e : G.E,
      if he : G.endpt b e = l.top.start then
        ((μ (!b) (G.endpt (!b) e) / μ b l.top.start : ℝ) : ℂ) * f (consLoop e l he)
      else 0 := by
  classical
  unfold gpaCapL
  rw [finsum_eq_sum_of_fintype]
  simp_rw [finsum_prop]
  rw [sum_dite_subtype, sum_dite_subtype]
  symm
  refine Fintype.sum_equiv
    { toFun := fun e => ⟨consLoop e.1 l e.2, consPath_tail _ _ _, consPath_tail _ _ _,
        (consPath_firstEdge _ _ _).trans (consPath_firstEdge _ _ _).symm⟩
      invFun := fun l' =>
        ⟨l'.1.top.edge 0, (tail_start_eq l'.1.top).trans (congrArg GraphPath.start l'.2.1)⟩
      left_inv := fun e => Subtype.ext (by dsimp only [consLoop]; exact consPath_firstEdge _ _ _)
      right_inv := fun l' => Subtype.ext (graphLoop_ext
        (path_firstEdge_tail_inj (consPath_firstEdge _ _ _)
          ((consPath_tail _ _ _).trans l'.2.1.symm))
        (path_firstEdge_tail_inj ((consPath_firstEdge _ _ _).trans l'.2.2.2)
          ((consPath_tail _ _ _).trans l'.2.2.1.symm))) }
    _ _ fun e => congrArg₂ (· * ·) (congrArg Complex.ofReal (congrArg (· / _)
      (congrArg (μ (!b)) (consPath_start e.1 l.top e.2).symm))) rfl

lemma gpaJones_apply {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) (n : ℕ) (b : Bool)
    (l : GraphLoop G b (n + 2)) :
    letI : DecidableEq G.E := Classical.decEq _
    gpaJones μ n b l =
      if l.top.init.init = l.bot.init.init ∧
          l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
          l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n) then
        ((Real.sqrt (μ (parityShift b (n + 1)) l.top.init.finish *
            μ (parityShift b (n + 1)) l.bot.init.finish) /
            μ (parityShift b n) l.top.init.init.finish : ℝ) : ℂ)
      else 0 := by
  classical
  unfold gpaJones; rw [finsum_prop]; split_ifs <;> rfl

lemma gpaMul_jones_left {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) (n : ℕ) (b : Bool)
    (f : GraphBox G (n + 2) b) (l : GraphLoop G b (n + 2)) :
    letI : DecidableEq G.E := Classical.decEq _
    letI : DecidableEq (G.V (parityShift b n)) := Classical.decEq _
    gpaMul (gpaJones μ n b) f l =
      if ht : l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) then
        let p := l.top.init.init
        ∑ e : G.E, if he : G.endpt (parityShift b n) e = p.finish then
          ((Real.sqrt (μ (parityShift b (n + 1)) l.top.init.finish *
              μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e)) /
              μ (parityShift b n) p.finish : ℝ) : ℂ) *
            f ⟨backPath p e he, l.bot,
              (backPath_start p e he).trans l.start_eq,
              (backPath_finish_eq p p e (l.top.init.edge (Fin.last n)) he
                (l.top.init.inc_left (Fin.last n)) rfl).trans
                ((congrArg GraphPath.finish (eq_backPath l.top ht)).symm.trans l.finish_eq)⟩
        else 0
      else 0 := by
  classical
  rw [gpaMul_apply]
  by_cases ht : l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n)
  · rw [dif_pos ht]
    set p := l.top.init.init
    set e₁ := l.top.init.edge (Fin.last n)
    have h₁ : G.endpt (parityShift b n) e₁ = p.finish := l.top.init.inc_left (Fin.last n)
    have htop : l.top = backPath p e₁ h₁ := eq_backPath l.top ht
    have hmf : ∀ (m : GraphPath G b (n + 2)),
        p = m.init.init → m.edge (Fin.last (n + 1)) = m.init.edge (Fin.last n) →
        l.top.finish = m.finish := fun m hpm hme =>
      (congrArg GraphPath.finish htop).trans
        ((backPath_finish_eq p m.init.init e₁ (m.init.edge (Fin.last n)) h₁
          (m.init.inc_left (Fin.last n)) (congrArg GraphPath.finish hpm)).trans
          (congrArg GraphPath.finish (eq_backPath m hme)).symm)
    have hrewrite : ∀ m : GraphPath G b (n + 2),
        (if h : l.top.start = m.start ∧ l.top.finish = m.finish then
          gpaJones μ n b ⟨l.top, m, h.1, h.2⟩ *
            f ⟨m, l.bot, h.1.symm.trans l.start_eq, h.2.symm.trans l.finish_eq⟩ else 0) =
        if hm : p = m.init.init ∧ m.edge (Fin.last (n + 1)) = m.init.edge (Fin.last n) then
          ((Real.sqrt (μ (parityShift b (n + 1)) l.top.init.finish *
              μ (parityShift b (n + 1)) m.init.finish) /
              μ (parityShift b n) p.finish : ℝ) : ℂ) *
            f ⟨m, l.bot, (congrArg GraphPath.start hm.1).symm.trans l.start_eq,
              (hmf m hm.1 hm.2).symm.trans l.finish_eq⟩
        else 0 := by
      intro m
      by_cases hm : p = m.init.init ∧ m.edge (Fin.last (n + 1)) = m.init.edge (Fin.last n)
      · have hsm : l.top.start = m.start :=
          (congrArg GraphPath.start hm.1 : p.start = m.init.init.start)
        rw [dif_pos ⟨hsm, hmf m hm.1 hm.2⟩, dif_pos hm,
          gpaJones_apply, if_pos ⟨hm.1, ht, hm.2⟩]
      · rw [dif_neg hm]
        split_ifs with h
        · rw [gpaJones_apply, if_neg (fun h' => hm ⟨h'.1, h'.2.2⟩), zero_mul]
        · rfl
    simp_rw [hrewrite]
    rw [sum_dite_subtype, sum_dite_subtype]
    symm
    refine Fintype.sum_equiv
      { toFun := fun e => ⟨backPath p e.1 e.2, (backPath_init_init p e.1 e.2).symm,
          (backPath_edges p e.1 e.2).1.trans (backPath_edges p e.1 e.2).2.symm⟩
        invFun := fun m => ⟨m.1.init.edge (Fin.last n),
          (m.1.init.inc_left (Fin.last n)).trans
            (congrArg GraphPath.finish m.2.1.symm : m.1.init.init.finish = p.finish)⟩
        left_inv := fun e => Subtype.ext (by dsimp only; rw [backPath_init, snocPath_lastEdge])
        right_inv := fun m => Subtype.ext
          ((backPath_congr m.2.1 rfl).trans (eq_backPath m.1 m.2.2).symm) }
      _ _ fun e => congrArg₂ (· * ·) (congrArg Complex.ofReal (congrArg (· / _)
        (congrArg Real.sqrt (congrArg (_ * ·) (congrArg (μ (parityShift b (n + 1)))
          ((congrArg GraphPath.finish (backPath_init p e.1 e.2)).trans
            (snocPath_finish p e.1 e.2)).symm))))) rfl
  · rw [dif_neg ht]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with h
    · rw [gpaJones_apply, if_neg (fun h' => ht h'.2.1), zero_mul]
    · rfl

lemma gpaMul_jones_right {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) (n : ℕ) (b : Bool)
    (f : GraphBox G (n + 2) b) (l : GraphLoop G b (n + 2)) :
    gpaMul f (gpaJones μ n b) l =
      star (gpaMul (gpaJones μ n b) (gpaStar f)
        ⟨l.bot, l.top, l.start_eq.symm, l.finish_eq.symm⟩) := by
  classical
  have hjstar : ∀ l', gpaJones μ n b ⟨l'.bot, l'.top, l'.start_eq.symm, l'.finish_eq.symm⟩ =
      star (gpaJones μ n b l') := by
    intro l'
    simp only [gpaJones_apply]
    by_cases h : l'.top.init.init = l'.bot.init.init ∧
        l'.top.edge (Fin.last (n + 1)) = l'.top.init.edge (Fin.last n) ∧
        l'.bot.edge (Fin.last (n + 1)) = l'.bot.init.edge (Fin.last n)
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.2, h.2.1⟩, Complex.star_def, Complex.conj_ofReal,
        mul_comm, h.1]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩), star_zero]
  rw [gpaMul_apply, gpaMul_apply, star_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : l.top.start = m.start ∧ l.top.finish = m.finish
  · have h' : l.bot.start = m.start ∧ l.bot.finish = m.finish :=
      ⟨l.start_eq.symm.trans h.1, l.finish_eq.symm.trans h.2⟩
    rw [dif_pos h, dif_pos h', star_mul', gpaStar, star_star, mul_comm]
    congr 1
    have := congrArg star (hjstar ⟨m, l.bot, h'.1.symm, h'.2.symm⟩)
    simpa using this.symm
  · have h' : ¬(l.bot.start = m.start ∧ l.bot.finish = m.finish) := fun h' =>
      h ⟨l.start_eq.trans h'.1, l.finish_eq.trans h'.2⟩
    rw [dif_neg h, dif_neg h', star_zero]

/-! ### Wrapper type and `*-algebra` instances for `GraphBox G n b` -/

structure GpaBox (G : BipartiteMultigraph) (n : ℕ) (b : Bool) : Type where
  val : GraphBox G n b

lemma gpaBox_ext {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    {x y : GpaBox G n b} (h : ∀ l, x.val l = y.val l) : x = y := by
  cases x; cases y; exact congrArg GpaBox.mk (funext h)

noncomputable instance instGpaAddCommGroup (G : BipartiteMultigraph) (n : ℕ) (b : Bool) :
    AddCommGroup (GpaBox G n b) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc _ _ _ := gpaBox_ext fun _ => add_assoc _ _ _
  zero_add _ := gpaBox_ext fun _ => zero_add _
  add_zero _ := gpaBox_ext fun _ => add_zero _
  add_comm _ _ := gpaBox_ext fun _ => add_comm _ _
  neg_add_cancel _ := gpaBox_ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := gpaBox_ext fun _ => sub_eq_add_neg _ _
  nsmul_zero _ := gpaBox_ext fun _ => zero_nsmul _
  nsmul_succ _ _ := gpaBox_ext fun _ => succ_nsmul _ _
  zsmul_zero' _ := gpaBox_ext fun _ => zero_zsmul _
  zsmul_succ' _ _ := gpaBox_ext fun _ => SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := gpaBox_ext fun _ => SubNegMonoid.zsmul_neg' _ _

lemma gpaMul_assoc {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (f g h : GraphBox G n b) : gpaMul (gpaMul f g) h = gpaMul f (gpaMul g h) := by
  classical
  funext l
  simp only [gpaMul_apply]
  trans ∑ m₁ : GraphPath G b n, ∑ m₂ : GraphPath G b n,
    if h1 : l.top.start = m₁.start ∧ l.top.finish = m₁.finish then
      if h2 : l.top.start = m₂.start ∧ l.top.finish = m₂.finish then
        f ⟨l.top, m₁, h1.1, h1.2⟩ *
          g ⟨m₁, m₂, h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩ *
          h ⟨m₂, l.bot, h2.1.symm.trans l.start_eq, h2.2.symm.trans l.finish_eq⟩
      else 0
    else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    by_cases h2 : l.top.start = m₂.start ∧ l.top.finish = m₂.finish
    · simp only [dif_pos h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      split_ifs <;> simp
    · simp [dif_neg h2]
  · refine Finset.sum_congr rfl fun m₁ _ => ?_
    by_cases h1 : l.top.start = m₁.start ∧ l.top.finish = m₁.finish
    · simp only [dif_pos h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      by_cases h2 : l.top.start = m₂.start ∧ l.top.finish = m₂.finish
      · have h12 : m₁.start = m₂.start ∧ m₁.finish = m₂.finish :=
          ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
        rw [dif_pos h2, dif_pos h12, mul_assoc]
      · have h12 : ¬(m₁.start = m₂.start ∧ m₁.finish = m₂.finish) := fun h' =>
          h2 ⟨h1.1.trans h'.1, h1.2.trans h'.2⟩
        rw [dif_neg h2, dif_neg h12, mul_zero]
    · simp [dif_neg h1]

lemma gpaOne_mul {G : BipartiteMultigraph} {n : ℕ} {b : Bool} (f : GraphBox G n b) :
    gpaMul gpaOne f = f := by
  classical
  funext l; rw [gpaMul_apply]
  rw [Finset.sum_eq_single l.top]
  · simp [gpaOne_apply]
  · intro m _ hm; split_ifs with h
    · rw [gpaOne_apply, if_neg (Ne.symm hm), zero_mul]
    · rfl
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma gpaMul_one {G : BipartiteMultigraph} {n : ℕ} {b : Bool} (f : GraphBox G n b) :
    gpaMul f gpaOne = f := by
  classical
  funext l; rw [gpaMul_apply]
  rw [Finset.sum_eq_single l.bot]
  · rw [dif_pos ⟨l.start_eq, l.finish_eq⟩, gpaOne_apply, if_pos rfl, mul_one]
  · intro m _ hm; split_ifs with h
    · rw [gpaOne_apply, if_neg hm, mul_zero]
    · rfl
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma gpaMul_add {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (f g h : GraphBox G n b) : gpaMul f (g + h) = gpaMul f g + gpaMul f h := by
  classical
  funext l; simp only [Pi.add_apply, gpaMul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp [mul_add]

lemma gpaAdd_mul {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (f g h : GraphBox G n b) : gpaMul (f + g) h = gpaMul f h + gpaMul g h := by
  classical
  funext l; simp only [Pi.add_apply, gpaMul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp [add_mul]

lemma gpaSmul_mul {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (c : ℂ) (f g : GraphBox G n b) : gpaMul (c • f) g = c • gpaMul f g := by
  classical
  funext l; simp only [Pi.smul_apply, smul_eq_mul, gpaMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp [mul_assoc]

lemma gpaMul_smul {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (c : ℂ) (f g : GraphBox G n b) : gpaMul f (c • g) = c • gpaMul f g := by
  classical
  funext l; simp only [Pi.smul_apply, smul_eq_mul, gpaMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp [mul_left_comm]

noncomputable instance instGpaRing (G : BipartiteMultigraph) (n : ℕ) (b : Bool) :
    Ring (GpaBox G n b) :=
  { instGpaAddCommGroup G n b with
    one := ⟨gpaOne⟩
    mul x y := ⟨gpaMul x.val y.val⟩
    mul_assoc _ _ _ := gpaBox_ext fun l => congrFun (gpaMul_assoc _ _ _) l
    one_mul _ := gpaBox_ext fun l => congrFun (gpaOne_mul _) l
    mul_one _ := gpaBox_ext fun l => congrFun (gpaMul_one _) l
    left_distrib _ _ _ := gpaBox_ext fun l => congrFun (gpaMul_add _ _ _) l
    right_distrib _ _ _ := gpaBox_ext fun l => congrFun (gpaAdd_mul _ _ _) l
    zero_mul x := gpaBox_ext fun l => by
      change gpaMul 0 x.val l = 0
      have := congrFun (gpaSmul_mul 0 (gpaOne (G := G) (n := n) (b := b)) x.val) l
      rw [zero_smul, zero_smul] at this; exact this
    mul_zero x := gpaBox_ext fun l => by
      change gpaMul x.val 0 l = 0
      have := congrFun (gpaMul_smul 0 x.val (gpaOne (G := G) (n := n) (b := b))) l
      rw [zero_smul, zero_smul] at this; exact this }

noncomputable instance instGpaModule (G : BipartiteMultigraph) (n : ℕ) (b : Bool) :
    Module ℂ (GpaBox G n b) where
  smul c x := ⟨c • x.val⟩
  one_smul x := gpaBox_ext fun l => one_mul (x.val l)
  mul_smul c d x := gpaBox_ext fun l => mul_assoc c d (x.val l)
  smul_zero c := gpaBox_ext fun _ => mul_zero c
  smul_add c x y := gpaBox_ext fun l => mul_add c (x.val l) (y.val l)
  add_smul c d x := gpaBox_ext fun l => add_mul c d (x.val l)
  zero_smul x := gpaBox_ext fun l => zero_mul (x.val l)

noncomputable instance instGpaAlgebra (G : BipartiteMultigraph) (n : ℕ) (b : Bool) :
    Algebra ℂ (GpaBox G n b) :=
  Algebra.ofModule
    (fun c x y => gpaBox_ext (congrFun (gpaSmul_mul c x.val y.val)))
    (fun c x y => gpaBox_ext (congrFun (gpaMul_smul c x.val y.val)))

def gpaBoxEquiv (G : BipartiteMultigraph) (n : ℕ) (b : Bool) :
    GpaBox G n b ≃ₗ[ℂ] GraphBox G n b where
  toFun x := x.val
  invFun f := ⟨f⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := by rfl

noncomputable instance instGpaFinDim (G : BipartiteMultigraph) (n : ℕ) (b : Bool) :
    FiniteDimensional ℂ (GpaBox G n b) :=
  Module.Finite.equiv (gpaBoxEquiv G n b).symm

noncomputable instance instGpaStarRing (G : BipartiteMultigraph) (n : ℕ) (b : Bool) :
    StarRing (GpaBox G n b) where
  star x := ⟨gpaStar x.val⟩
  star_involutive _ := gpaBox_ext fun _ => star_star _
  star_add _ _ := gpaBox_ext fun _ => star_add _ _
  star_mul x y := gpaBox_ext fun l => by
    classical
    change star (gpaMul x.val y.val ⟨l.bot, l.top, l.start_eq.symm, l.finish_eq.symm⟩) =
      gpaMul (gpaStar y.val) (gpaStar x.val) l
    rw [gpaMul_apply, gpaMul_apply, star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : l.top.start = m.start ∧ l.top.finish = m.finish
    · have h' : l.bot.start = m.start ∧ l.bot.finish = m.finish :=
        ⟨l.start_eq.symm.trans h.1, l.finish_eq.symm.trans h.2⟩
      dsimp only; rw [dif_pos h', dif_pos h, star_mul']; exact mul_comm _ _
    · have h' : ¬(l.bot.start = m.start ∧ l.bot.finish = m.finish) := fun h' =>
        h ⟨l.start_eq.trans h'.1, l.finish_eq.trans h'.2⟩
      rw [dif_neg h', dif_neg h, star_zero]

noncomputable instance instGpaStarModule (G : BipartiteMultigraph) (n : ℕ) (b : Bool) :
    StarModule ℂ (GpaBox G n b) where
  star_smul c x := gpaBox_ext fun l => star_mul' c (x.val ⟨l.bot, l.top,
    l.start_eq.symm, l.finish_eq.symm⟩)

lemma gpa_cstar_pos {G : BipartiteMultigraph} {n : ℕ} {b : Bool}
    (x : GpaBox G n b) (hx : star x * x = 0) : x = 0 := by
  classical
  refine gpaBox_ext fun l => ?_
  have hdiag : gpaMul (gpaStar x.val) x.val ⟨l.bot, l.bot, rfl, rfl⟩ = 0 :=
    congrFun (congrArg GpaBox.val hx) ⟨l.bot, l.bot, rfl, rfl⟩
  rw [gpaMul_apply] at hdiag
  have hre : (∑ m : GraphPath G b n,
      if h : l.bot.start = m.start ∧ l.bot.finish = m.finish then
        Complex.normSq (x.val ⟨m, l.bot, h.1.symm, h.2.symm⟩)
      else 0) = 0 := by
    have h0 := congrArg Complex.re hdiag
    simp only [Complex.zero_re, Complex.re_sum] at h0
    refine (Finset.sum_congr rfl fun m _ => ?_).trans h0
    by_cases h : l.bot.start = m.start ∧ l.bot.finish = m.finish
    · rw [dif_pos h, dif_pos h]; dsimp only [gpaStar]
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    · rw [dif_neg h, dif_neg h, Complex.zero_re]
  have hnn : ∀ m ∈ (Finset.univ : Finset (GraphPath G b n)),
      0 ≤ (if h : l.bot.start = m.start ∧ l.bot.finish = m.finish then
        Complex.normSq (x.val ⟨m, l.bot, h.1.symm, h.2.symm⟩) else 0) := by
    intro m _; split_ifs; exact Complex.normSq_nonneg _; exact le_refl 0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hre l.top (Finset.mem_univ _)
  rw [dif_pos ⟨l.start_eq.symm, l.finish_eq.symm⟩] at hall
  exact Complex.normSq_eq_zero.mp hall

/-! ### Construction of `mkGraphPlanarAlgebra G δ μ hPF` -/

noncomputable def gpaInclRHom (G : BipartiteMultigraph) (n : ℕ) (b : Bool) :
    StarAlgHom ℂ (GpaBox G n b) (GpaBox G (n + 1) b) where
  toFun x := ⟨gpaInclR x.val⟩
  map_one' := gpaBox_ext fun l => by
    classical
    change gpaInclR gpaOne l = gpaOne l
    rw [gpaInclR_apply, gpaOne_apply]
    by_cases he : l.top.edge (Fin.last n) = l.bot.edge (Fin.last n)
    · rw [dif_pos he, gpaOne_apply]
      by_cases hi : l.top.init = l.bot.init
      · rw [if_pos hi, if_pos (path_init_lastEdge_inj hi he)]
      · rw [if_neg hi, if_neg (fun h => hi (congrArg GraphPath.init h))]
    · rw [dif_neg he, if_neg (fun h => he (congrArg (fun p => p.edge (Fin.last n)) h))]
  map_mul' x y := gpaBox_ext fun l => by
    classical
    change gpaInclR (gpaMul x.val y.val) l = gpaMul (gpaInclR x.val) (gpaInclR y.val) l
    rw [gpaInclR_apply, gpaMul_apply]
    by_cases he : l.top.edge (Fin.last n) = l.bot.edge (Fin.last n)
    · rw [dif_pos he, gpaMul_apply]
      set e := l.top.edge (Fin.last n)
      have hterm : ∀ m : GraphPath G b (n + 1),
          (if h : l.top.start = m.start ∧ l.top.finish = m.finish then
            gpaInclR x.val ⟨l.top, m, h.1, h.2⟩ *
              gpaInclR y.val ⟨m, l.bot, h.1.symm.trans l.start_eq, h.2.symm.trans l.finish_eq⟩
          else 0) =
          if hm : l.top.init.start = m.init.start ∧ l.top.init.finish = m.init.finish ∧
              m.edge (Fin.last n) = e then
            x.val ⟨l.top.init, m.init, hm.1, hm.2.1⟩ *
              y.val ⟨m.init, l.bot.init, hm.1.symm.trans l.start_eq,
                hm.2.1.symm.trans ((l.top.inc_left (Fin.last n)).symm.trans
                  ((congrArg (G.endpt (parityShift b n)) he).trans (l.bot.inc_left (Fin.last n))))⟩
          else 0 := by
        intro m
        by_cases hm : l.top.init.start = m.init.start ∧ l.top.init.finish = m.init.finish ∧
            m.edge (Fin.last n) = e
        · have hf : l.top.finish = m.finish :=
            (l.top.inc_right (Fin.last n)).symm.trans
              ((congrArg (G.endpt (parityShift b (n + 1))) hm.2.2.symm).trans
                (m.inc_right (Fin.last n)))
          rw [dif_pos ⟨hm.1, hf⟩, dif_pos hm, gpaInclR_apply, dif_pos hm.2.2.symm,
            gpaInclR_apply, dif_pos (hm.2.2.trans he)]
        · rw [dif_neg hm]
          split_ifs with h
          · rw [gpaInclR_apply]
            by_cases hme : e = m.edge (Fin.last n)
            · exfalso; refine hm ⟨h.1, ?_, hme.symm⟩
              exact (l.top.inc_left (Fin.last n)).symm.trans
                ((congrArg _ hme).trans (m.inc_left (Fin.last n)))
            · rw [dif_neg hme, zero_mul]
          · rfl
      simp_rw [hterm]
      rw [sum_dite_subtype, sum_dite_subtype]
      let fto (m₀ : { p : GraphPath G b n //
          l.top.init.start = p.start ∧ l.top.init.finish = p.finish }) :
          { m : GraphPath G b (n + 1) //
            l.top.start = m.start ∧ l.top.init.finish = m.init.finish ∧
              m.edge (Fin.last n) = e } :=
        let hm0e : G.endpt (parityShift b n) e = m₀.1.finish :=
          (l.top.inc_left (Fin.last n)).trans m₀.2.2
        ⟨snocPath m₀.1 e hm0e,
          m₀.2.1.trans (snocPath_start m₀.1 e hm0e).symm,
          m₀.2.2.trans (congrArg GraphPath.finish (snocPath_init m₀.1 e hm0e)).symm,
          snocPath_lastEdge m₀.1 e hm0e⟩
      refine Fintype.sum_equiv
        { toFun := fto
          invFun := fun m => ⟨m.1.init, m.2.1, m.2.2.1⟩
          left_inv := fun m₀ => Subtype.ext
            (snocPath_init m₀.1 e ((l.top.inc_left (Fin.last n)).trans m₀.2.2))
          right_inv := fun m => Subtype.ext (path_init_lastEdge_inj
            (snocPath_init m.1.init e ((l.top.inc_left (Fin.last n)).trans m.2.2.1))
            ((snocPath_lastEdge m.1.init e
              ((l.top.inc_left (Fin.last n)).trans m.2.2.1)).trans m.2.2.2.symm)) }
        _ _ fun m₀ => by
          have hsi : m₀.1 = (fto m₀).1.init :=
            (snocPath_init m₀.1 e ((l.top.inc_left (Fin.last n)).trans m₀.2.2)).symm
          exact congrArg₂ (· * ·)
            (congrArg x.val (graphLoop_ext rfl hsi))
            (congrArg y.val (graphLoop_ext hsi rfl))
    · rw [dif_neg he]; symm
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with h
      · rw [gpaInclR_apply, gpaInclR_apply]
        by_cases h1 : l.top.edge (Fin.last n) = m.edge (Fin.last n)
        · rw [dif_neg (fun h2 => he (h1.trans h2)), mul_zero]
        · rw [dif_neg h1, zero_mul]
      · rfl
  map_zero' := gpaBox_ext fun l => by
    classical change gpaInclR 0 l = 0; rw [gpaInclR_apply]; split_ifs <;> rfl
  map_add' x y := gpaBox_ext fun l => by
    classical
    change gpaInclR (x.val + y.val) l = gpaInclR x.val l + gpaInclR y.val l
    simp only [gpaInclR_apply]; split_ifs <;> simp [Pi.add_apply]
  commutes' c := gpaBox_ext fun l => by
    classical
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change gpaInclR (c • gpaOne) l = (c • gpaOne) l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [gpaInclR_apply, gpaOne_apply]
    by_cases he : l.top.edge (Fin.last n) = l.bot.edge (Fin.last n)
    · rw [dif_pos he, Pi.smul_apply, smul_eq_mul, gpaOne_apply]
      by_cases hi : l.top.init = l.bot.init
      · rw [if_pos hi, if_pos (path_init_lastEdge_inj hi he)]
      · rw [if_neg hi, if_neg (fun h => hi (congrArg GraphPath.init h))]
    · rw [dif_neg he, if_neg (fun h => he (congrArg (fun p => p.edge (Fin.last n)) h)), mul_zero]
  map_star' x := gpaBox_ext fun l => by
    classical
    change gpaInclR (gpaStar x.val) l = gpaStar (gpaInclR x.val) l
    simp only [gpaStar, gpaInclR_apply]
    by_cases he : l.top.edge (Fin.last n) = l.bot.edge (Fin.last n)
    · rw [dif_pos he, dif_pos he.symm]
    · rw [dif_neg he, dif_neg (Ne.symm he), star_zero]

noncomputable def gpaInclLHom (G : BipartiteMultigraph) (n : ℕ) (b : Bool) :
    StarAlgHom ℂ (GpaBox G n b) (GpaBox G (n + 1) (!b)) where
  toFun x := ⟨gpaInclL x.val⟩
  map_one' := gpaBox_ext fun l => by
    classical
    change gpaInclL gpaOne l = gpaOne l
    rw [gpaInclL_apply, gpaOne_apply]
    by_cases he : l.top.edge 0 = l.bot.edge 0
    · rw [dif_pos he, gpaOne_apply]
      by_cases ht : l.top.tail = l.bot.tail
      · rw [if_pos ht, if_pos (path_firstEdge_tail_inj he ht)]
      · rw [if_neg ht, if_neg (fun h => ht (congrArg GraphPath.tail h))]
    · rw [dif_neg he, if_neg (fun h => he (congrArg (fun p => p.edge 0) h))]
  map_mul' x y := gpaBox_ext fun l => by
    classical
    change gpaInclL (gpaMul x.val y.val) l = gpaMul (gpaInclL x.val) (gpaInclL y.val) l
    rw [gpaInclL_apply, gpaMul_apply]
    by_cases he : l.top.edge 0 = l.bot.edge 0
    · rw [dif_pos he, gpaMul_apply]
      set e := l.top.edge 0
      have hterm : ∀ m : GraphPath G (!b) (n + 1),
          (if h : l.top.start = m.start ∧ l.top.finish = m.finish then
            gpaInclL x.val ⟨l.top, m, h.1, h.2⟩ *
              gpaInclL y.val ⟨m, l.bot, h.1.symm.trans l.start_eq, h.2.symm.trans l.finish_eq⟩
          else 0) =
          if hm : l.top.tail.start = m.tail.start ∧ l.top.tail.finish = m.tail.finish ∧
              m.edge 0 = e then
            x.val ⟨l.top.tail, m.tail, hm.1, hm.2.1⟩ *
              y.val ⟨m.tail, l.bot.tail, hm.1.symm.trans (loop_tail_start_eq l he),
                hm.2.1.symm.trans (loop_tail_finish_eq l)⟩
          else 0 := by
        intro m
        by_cases hm : l.top.tail.start = m.tail.start ∧ l.top.tail.finish = m.tail.finish ∧
            m.edge 0 = e
        · have hs : l.top.start = m.start :=
            (l.top.inc_left 0).symm.trans
              ((congrArg (G.endpt (!b)) hm.2.2.symm).trans (m.inc_left 0))
          have hf : l.top.finish = m.finish := by cases b <;> exact hm.2.1
          rw [dif_pos ⟨hs, hf⟩, dif_pos hm, gpaInclL_apply, dif_pos hm.2.2.symm,
            gpaInclL_apply, dif_pos (hm.2.2.trans he)]
        · rw [dif_neg hm]
          split_ifs with h
          · rw [gpaInclL_apply]
            by_cases hme : e = m.edge 0
            · exfalso; refine hm ⟨?_, by cases b <;> exact h.2, hme.symm⟩
              rw [← tail_start_eq l.top, ← tail_start_eq m]; exact congrArg (G.endpt b) hme
            · rw [dif_neg hme, zero_mul]
          · rfl
      simp_rw [hterm]
      rw [sum_dite_subtype, sum_dite_subtype]
      refine Fintype.sum_equiv
        { toFun := fun m₀ => ⟨consPath e m₀.1 ((tail_start_eq l.top).trans m₀.2.1),
            by rw [consPath_tail]; exact m₀.2.1,
            by rw [consPath_tail]; exact m₀.2.2,
            consPath_firstEdge _ _ _⟩
          invFun := fun m => ⟨m.1.tail, m.2.1, m.2.2.1⟩
          left_inv := fun m₀ => Subtype.ext (consPath_tail _ _ _)
          right_inv := fun m => Subtype.ext (path_firstEdge_tail_inj
            ((consPath_firstEdge _ _ _).trans m.2.2.2.symm) (consPath_tail _ _ _)) }
        _ _ fun m₀ => congrArg₂ (· * ·)
          (congrArg x.val (graphLoop_ext rfl
            (consPath_tail e m₀.1 _).symm))
          (congrArg y.val (graphLoop_ext
            (consPath_tail e m₀.1 _).symm rfl))
    · rw [dif_neg he]; symm
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with h
      · rw [gpaInclL_apply, gpaInclL_apply]
        by_cases h1 : l.top.edge 0 = m.edge 0
        · rw [dif_neg (fun h2 => he (h1.trans h2)), mul_zero]
        · rw [dif_neg h1, zero_mul]
      · rfl
  map_zero' := gpaBox_ext fun l => by
    classical change gpaInclL 0 l = 0; rw [gpaInclL_apply]; split_ifs <;> rfl
  map_add' x y := gpaBox_ext fun l => by
    classical
    change gpaInclL (x.val + y.val) l = gpaInclL x.val l + gpaInclL y.val l
    simp only [gpaInclL_apply]; split_ifs <;> simp [Pi.add_apply]
  commutes' c := gpaBox_ext fun l => by
    classical
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change gpaInclL (c • gpaOne) l = (c • gpaOne) l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [gpaInclL_apply, gpaOne_apply]
    by_cases he : l.top.edge 0 = l.bot.edge 0
    · rw [dif_pos he, Pi.smul_apply, smul_eq_mul, gpaOne_apply]
      by_cases ht : l.top.tail = l.bot.tail
      · rw [if_pos ht, if_pos (path_firstEdge_tail_inj he ht)]
      · rw [if_neg ht, if_neg (fun h => ht (congrArg GraphPath.tail h))]
    · rw [dif_neg he, if_neg (fun h => he (congrArg (fun p => p.edge 0) h)), mul_zero]
  map_star' x := gpaBox_ext fun l => by
    classical
    change gpaInclL (gpaStar x.val) l = gpaStar (gpaInclL x.val) l
    simp only [gpaStar, gpaInclL_apply]
    by_cases he : l.top.edge 0 = l.bot.edge 0
    · rw [dif_pos he, dif_pos he.symm]
    · rw [dif_neg he, dif_neg (Ne.symm he), star_zero]

noncomputable def gpaCapRMap (G : BipartiteMultigraph) (μ : ∀ c, G.V c → ℝ) (n : ℕ) (b : Bool) :
    GpaBox G (n + 1) b →ₗ[ℂ] GpaBox G n b where
  toFun x := ⟨gpaCapR μ x.val⟩
  map_add' x y := gpaBox_ext fun l => by
    classical
    change gpaCapR μ (x.val + y.val) l = gpaCapR μ x.val l + gpaCapR μ y.val l
    simp only [gpaCapR_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp [mul_add]
  map_smul' c x := gpaBox_ext fun l => by
    classical
    dsimp only [RingHom.id_apply]
    change gpaCapR μ (c • x.val) l = (c • gpaCapR μ x.val) l
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [gpaCapR_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp [mul_left_comm]

noncomputable def gpaCapLMap (G : BipartiteMultigraph) (μ : ∀ c, G.V c → ℝ) (n : ℕ) (b : Bool) :
    GpaBox G (n + 1) (!b) →ₗ[ℂ] GpaBox G n b where
  toFun x := ⟨gpaCapL μ x.val⟩
  map_add' x y := gpaBox_ext fun l => by
    classical
    change gpaCapL μ (x.val + y.val) l = gpaCapL μ x.val l + gpaCapL μ y.val l
    simp only [gpaCapL_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp [mul_add]
  map_smul' c x := gpaBox_ext fun l => by
    classical
    dsimp only [RingHom.id_apply]
    change gpaCapL μ (c • x.val) l = (c • gpaCapL μ x.val) l
    simp only [Pi.smul_apply, smul_eq_mul]
    simp only [gpaCapL_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_; split_ifs <;> simp [mul_left_comm]

lemma gpaCapR_mul_inclR_left {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) {n : ℕ} {b : Bool}
    (a : GraphBox G n b) (x : GraphBox G (n + 1) b) :
    gpaCapR μ (gpaMul (gpaInclR a) x) = gpaMul a (gpaCapR μ x) := by
  classical
  funext l
  simp only [gpaCapR_apply, gpaMul_apply]
  trans ∑ e : G.E, ∑ m₀ : GraphPath G b n,
    if he : G.endpt (parityShift b n) e = l.top.finish then
      if hm : l.top.start = m₀.start ∧ l.top.finish = m₀.finish then
        ((μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) /
            μ (parityShift b n) l.top.finish : ℝ) : ℂ) *
          (a ⟨l.top, m₀, hm.1, hm.2⟩ *
            x (snocLoop ⟨m₀, l.bot, hm.1.symm.trans l.start_eq, hm.2.symm.trans l.finish_eq⟩ e
              (he.trans hm.2)))
      else 0
    else 0
  · refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : G.endpt (parityShift b n) e = l.top.finish
    · simp only [dif_pos he]
      have hpull : (∑ m₀ : GraphPath G b n,
          if hm : l.top.start = m₀.start ∧ l.top.finish = m₀.finish then
            ((μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) /
              μ (parityShift b n) l.top.finish : ℝ) : ℂ) *
              (a ⟨l.top, m₀, hm.1, hm.2⟩ *
                x (snocLoop ⟨m₀, l.bot, hm.1.symm.trans l.start_eq,
                  hm.2.symm.trans l.finish_eq⟩ e (he.trans hm.2)))
          else 0) =
          ((μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) /
            μ (parityShift b n) l.top.finish : ℝ) : ℂ) *
          ∑ m₀ : GraphPath G b n,
            if hm : l.top.start = m₀.start ∧ l.top.finish = m₀.finish then
              a ⟨l.top, m₀, hm.1, hm.2⟩ *
                x (snocLoop ⟨m₀, l.bot, hm.1.symm.trans l.start_eq,
                  hm.2.symm.trans l.finish_eq⟩ e (he.trans hm.2))
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₀ _ => ?_; split_ifs <;> simp
      rw [hpull]
      congr 1
      have hterm : ∀ m : GraphPath G b (n + 1),
          (if h : (snocLoop l e he).top.start = m.start ∧
              (snocLoop l e he).top.finish = m.finish then
            gpaInclR a ⟨(snocLoop l e he).top, m, h.1, h.2⟩ *
              x ⟨m, (snocLoop l e he).bot, h.1.symm.trans (snocLoop l e he).start_eq,
                h.2.symm.trans (snocLoop l e he).finish_eq⟩ else 0) =
          if hm : l.top.start = m.init.start ∧ l.top.finish = m.init.finish ∧
              m.edge (Fin.last n) = e then
            a ⟨l.top, m.init, hm.1, hm.2.1⟩ *
              x ⟨m, (snocLoop l e he).bot,
                hm.1.symm.trans (l.start_eq.trans
                  (snocPath_start l.bot e (he.trans l.finish_eq)).symm),
                (m.inc_right (Fin.last n)).symm.trans ((congrArg _ hm.2.2).trans
                  (snocPath_finish l.bot e (he.trans l.finish_eq)).symm)⟩
          else 0 := by
        intro m
        by_cases hm : l.top.start = m.init.start ∧ l.top.finish = m.init.finish ∧
            m.edge (Fin.last n) = e
        · have hs : (snocLoop l e he).top.start = m.start :=
            (snocPath_start l.top e he).trans hm.1
          have hf : (snocLoop l e he).top.finish = m.finish :=
            (snocPath_finish l.top e he).trans
              ((congrArg _ hm.2.2.symm).trans (m.inc_right (Fin.last n)))
          have hle : (snocLoop l e he).top.edge (Fin.last n) = m.edge (Fin.last n) :=
            (snocPath_lastEdge l.top e he).trans hm.2.2.symm
          rw [dif_pos ⟨hs, hf⟩, dif_pos hm, gpaInclR_apply, dif_pos hle]
          congr 2; exact graphLoop_ext (snocPath_init l.top e he) rfl
        · rw [dif_neg hm]; split_ifs with h
          · rw [gpaInclR_apply]
            by_cases hle : (snocLoop l e he).top.edge (Fin.last n) = m.edge (Fin.last n)
            · have hme : m.edge (Fin.last n) = e :=
                hle.symm.trans (snocPath_lastEdge l.top e he)
              exfalso; refine hm ⟨(snocPath_start l.top e he).symm.trans h.1, ?_, hme⟩
              exact he.symm.trans ((congrArg _ hme.symm).trans (m.inc_left (Fin.last n)))
            · rw [dif_neg hle, zero_mul]
          · rfl
      simp_rw [hterm]
      rw [sum_dite_subtype, sum_dite_subtype]
      symm
      refine Fintype.sum_equiv
        { toFun := fun m₀ => ⟨snocPath m₀.1 e (he.trans m₀.2.2),
            by rw [snocPath_init]; exact m₀.2.1,
            by rw [snocPath_init]; exact m₀.2.2,
            snocPath_lastEdge _ _ _⟩
          invFun := fun m => ⟨m.1.init, m.2.1, m.2.2.1⟩
          left_inv := fun m₀ => Subtype.ext (snocPath_init m₀.1 e (he.trans m₀.2.2))
          right_inv := fun m => Subtype.ext (path_init_lastEdge_inj
            (snocPath_init m.1.init e (he.trans m.2.2.1))
            ((snocPath_lastEdge m.1.init e (he.trans m.2.2.1)).trans m.2.2.2.symm)) }
        _ _ fun m₀ => congrArg₂ (· * ·)
          (congrArg a (graphLoop_ext rfl (snocPath_init m₀.1 e (he.trans m₀.2.2)).symm)) rfl
    · simp [dif_neg he]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₀ _ => ?_
    by_cases hm : l.top.start = m₀.start ∧ l.top.finish = m₀.finish
    · simp only [dif_pos hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : G.endpt (parityShift b n) e = l.top.finish
      · have he' : G.endpt (parityShift b n) e = m₀.finish := he.trans hm.2
        rw [dif_pos he, dif_pos he']
        have hmu : μ (parityShift b n) m₀.finish = μ (parityShift b n) l.top.finish :=
          congrArg (μ (parityShift b n)) hm.2.symm
        rw [hmu]; ring
      · rw [dif_neg he, dif_neg (fun h => he (h.trans hm.2.symm)), mul_zero]
    · simp [dif_neg hm]

lemma gpaCapL_mul_inclL_left {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) {n : ℕ} {b : Bool}
    (a : GraphBox G n b) (x : GraphBox G (n + 1) (!b)) :
    gpaCapL μ (gpaMul (gpaInclL a) x) = gpaMul a (gpaCapL μ x) := by
  classical
  funext l
  simp only [gpaCapL_apply, gpaMul_apply]
  trans ∑ e : G.E, ∑ m₀ : GraphPath G b n,
    if he : G.endpt b e = l.top.start then
      if hm : l.top.start = m₀.start ∧ l.top.finish = m₀.finish then
        ((μ (!b) (G.endpt (!b) e) / μ b l.top.start : ℝ) : ℂ) *
          (a ⟨l.top, m₀, hm.1, hm.2⟩ *
            x (consLoop e ⟨m₀, l.bot, hm.1.symm.trans l.start_eq, hm.2.symm.trans l.finish_eq⟩
              (he.trans hm.1)))
      else 0
    else 0
  · refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : G.endpt b e = l.top.start
    · simp only [dif_pos he]
      have hpull : (∑ m₀ : GraphPath G b n,
          if hm : l.top.start = m₀.start ∧ l.top.finish = m₀.finish then
            ((μ (!b) (G.endpt (!b) e) / μ b l.top.start : ℝ) : ℂ) *
              (a ⟨l.top, m₀, hm.1, hm.2⟩ *
                x (consLoop e ⟨m₀, l.bot, hm.1.symm.trans l.start_eq,
                  hm.2.symm.trans l.finish_eq⟩ (he.trans hm.1)))
          else 0) =
          ((μ (!b) (G.endpt (!b) e) / μ b l.top.start : ℝ) : ℂ) *
          ∑ m₀ : GraphPath G b n,
            if hm : l.top.start = m₀.start ∧ l.top.finish = m₀.finish then
              a ⟨l.top, m₀, hm.1, hm.2⟩ *
                x (consLoop e ⟨m₀, l.bot, hm.1.symm.trans l.start_eq,
                  hm.2.symm.trans l.finish_eq⟩ (he.trans hm.1))
            else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₀ _ => ?_; split_ifs <;> simp
      rw [hpull]
      congr 1
      have hterm : ∀ m : GraphPath G (!b) (n + 1),
          (if h : (consLoop e l he).top.start = m.start ∧
              (consLoop e l he).top.finish = m.finish then
            gpaInclL a ⟨(consLoop e l he).top, m, h.1, h.2⟩ *
              x ⟨m, (consLoop e l he).bot, h.1.symm.trans (consLoop e l he).start_eq,
                h.2.symm.trans (consLoop e l he).finish_eq⟩ else 0) =
          if hm : l.top.start = m.tail.start ∧ l.top.finish = m.tail.finish ∧
              m.edge 0 = e then
            a ⟨l.top, m.tail, hm.1, hm.2.1⟩ *
              x ⟨m, (consLoop e l he).bot,
                (m.inc_left 0).symm.trans ((congrArg _ hm.2.2).trans (consPath_start _ _ _).symm),
                by cases b <;> exact hm.2.1.symm.trans l.finish_eq⟩
          else 0 := by
        intro m
        by_cases hm : l.top.start = m.tail.start ∧ l.top.finish = m.tail.finish ∧
            m.edge 0 = e
        · have hs : (consLoop e l he).top.start = m.start :=
            (consPath_start _ _ _).trans ((congrArg _ hm.2.2.symm).trans (m.inc_left 0))
          have hf : (consLoop e l he).top.finish = m.finish := by cases b <;> exact hm.2.1
          have hfe : (consLoop e l he).top.edge 0 = m.edge 0 :=
            (consPath_firstEdge _ _ _).trans hm.2.2.symm
          rw [dif_pos ⟨hs, hf⟩, dif_pos hm, gpaInclL_apply, dif_pos hfe]
          congr 2; exact graphLoop_ext (consPath_tail _ _ _) rfl
        · rw [dif_neg hm]; split_ifs with h
          · rw [gpaInclL_apply]
            by_cases hfe : (consLoop e l he).top.edge 0 = m.edge 0
            · have hme : m.edge 0 = e := hfe.symm.trans (consPath_firstEdge _ _ _)
              exfalso; refine hm ⟨?_, by cases b <;> exact h.2, hme⟩
              exact he.symm.trans ((congrArg _ hme.symm).trans (tail_start_eq m))
            · rw [dif_neg hfe, zero_mul]
          · rfl
      simp_rw [hterm]
      rw [sum_dite_subtype, sum_dite_subtype]
      symm
      refine Fintype.sum_equiv
        { toFun := fun m₀ => ⟨consPath e m₀.1 (he.trans m₀.2.1),
            m₀.2.1.trans (congrArg GraphPath.start (consPath_tail e m₀.1 (he.trans m₀.2.1))).symm,
            m₀.2.2.trans (congrArg GraphPath.finish (consPath_tail e m₀.1 (he.trans m₀.2.1))).symm,
            consPath_firstEdge e m₀.1 (he.trans m₀.2.1)⟩
          invFun := fun m => ⟨m.1.tail, m.2.1, m.2.2.1⟩
          left_inv := fun m₀ => Subtype.ext (consPath_tail _ _ _)
          right_inv := fun m => Subtype.ext (path_firstEdge_tail_inj
            ((consPath_firstEdge _ _ _).trans m.2.2.2.symm) (consPath_tail _ _ _)) }
        _ _ fun m₀ => congrArg₂ (· * ·)
          (congrArg a (graphLoop_ext rfl (consPath_tail e m₀.1 (he.trans m₀.2.1)).symm)) rfl
    · simp [dif_neg he]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₀ _ => ?_
    by_cases hm : l.top.start = m₀.start ∧ l.top.finish = m₀.finish
    · simp only [dif_pos hm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : G.endpt b e = l.top.start
      · have he' : G.endpt b e = m₀.start := he.trans hm.1
        rw [dif_pos he, dif_pos he']
        have hmu : μ b m₀.start = μ b l.top.start := congrArg (μ b) hm.1.symm
        rw [hmu]; ring
      · rw [dif_neg he, dif_neg (fun h => he (h.trans hm.1.symm)), mul_zero]
    · simp [dif_neg hm]

lemma gpaCapR_star_eq {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) {n : ℕ} {b : Bool}
    (f : GraphBox G (n + 1) b) : gpaCapR μ (gpaStar f) = gpaStar (gpaCapR μ f) := by
  classical
  funext l; dsimp only [gpaStar]; rw [gpaCapR_apply, gpaCapR_apply, star_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : G.endpt (parityShift b n) e = l.top.finish
  · have he' : G.endpt (parityShift b n) e = l.bot.finish := he.trans l.finish_eq
    rw [dif_pos he, dif_pos he', star_mul', Complex.star_def, Complex.conj_ofReal]
    have hmu : μ (parityShift b n) l.bot.finish = μ (parityShift b n) l.top.finish :=
      congrArg _ l.finish_eq.symm
    rw [hmu]; rfl
  · rw [dif_neg he, dif_neg (fun h => he (h.trans l.finish_eq.symm)), star_zero]

lemma gpaCapL_star_eq {G : BipartiteMultigraph} (μ : ∀ c, G.V c → ℝ) {n : ℕ} {b : Bool}
    (f : GraphBox G (n + 1) (!b)) : gpaCapL μ (gpaStar f) = gpaStar (gpaCapL μ f) := by
  classical
  funext l; dsimp only [gpaStar]; rw [gpaCapL_apply, gpaCapL_apply, star_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : G.endpt b e = l.top.start
  · have he' : G.endpt b e = l.bot.start := he.trans l.start_eq
    rw [dif_pos he, dif_pos he', star_mul', Complex.star_def, Complex.conj_ofReal]
    have hmu : μ b l.bot.start = μ b l.top.start := congrArg _ l.start_eq.symm
    rw [hmu]; rfl
  · rw [dif_neg he, dif_neg (fun h => he (h.trans l.start_eq.symm)), star_zero]

lemma gpa_jones_braid_right {G : BipartiteMultigraph} {δ : ℝ} {μ : ∀ c, G.V c → ℝ}
    (hPF : IsPerronFrobenius G δ μ) (n : ℕ) (b : Bool) :
    (⟨gpaJones μ (n + 1) b⟩ : GpaBox G (n + 3) b) *
      gpaInclRHom G (n + 2) b ⟨gpaJones μ n b⟩ * ⟨gpaJones μ (n + 1) b⟩ =
      ⟨gpaJones μ (n + 1) b⟩ := gpaBox_ext fun l => by
  classical
  change gpaMul (gpaMul (gpaJones μ (n + 1) b) (gpaInclR (gpaJones μ n b)))
    (gpaJones μ (n + 1) b) l = gpaJones μ (n + 1) b l
  rw [gpaMul_assoc, gpaMul_jones_left, gpaJones_apply]
  by_cases h : l.top.init.init = l.bot.init.init ∧
      l.top.edge (Fin.last (n + 2)) = l.top.init.edge (Fin.last (n + 1)) ∧
      l.bot.edge (Fin.last (n + 2)) = l.bot.init.edge (Fin.last (n + 1))
  · rw [dif_pos h.2.1, if_pos h]
    set p := l.top.init.init
    set e₀ := p.edge (Fin.last n)
    have he₀ : G.endpt (parityShift b (n + 1)) e₀ = p.finish := p.inc_right (Fin.last n)
    rw [Finset.sum_eq_single e₀]
    · rw [dif_pos he₀, gpaMul_jones_right, gpaMul_jones_left, dif_pos h.2.2,
        Finset.sum_eq_single e₀]
      · have he₀' : G.endpt (parityShift b (n + 1)) e₀ = l.bot.init.init.finish :=
          he₀.trans (congrArg GraphPath.finish h.1)
        rw [dif_pos he₀', gpaStar, star_mul', star_star, gpaInclR_apply,
          dif_pos (by
            dsimp only
            rw [(backPath_edges p e₀ he₀).1, (backPath_edges l.bot.init.init e₀ he₀').1]),
          gpaJones_apply, if_pos ⟨by
            dsimp only
            rw [backPath_init, backPath_init, snocPath_init, snocPath_init]
            exact congrArg GraphPath.init h.1,
            by dsimp only; rw [backPath_init, snocPath_lastEdge, snocPath_init],
            by
              dsimp only; rw [backPath_init, snocPath_lastEdge, snocPath_init]
              exact congrArg (fun q => q.edge (Fin.last n)) h.1⟩]
        have hf1 : l.top.init.finish =
            G.endpt (parityShift b (n + 2)) (l.top.init.edge (Fin.last (n + 1))) :=
          (l.top.init.inc_right (Fin.last (n + 1))).symm
        have hf2 : l.bot.init.finish =
            G.endpt (parityShift b (n + 2)) (l.bot.init.edge (Fin.last (n + 1))) :=
          (l.bot.init.inc_right (Fin.last (n + 1))).symm
        have hmu2 : μ (parityShift b (n + 2)) (G.endpt (parityShift b (n + 2)) e₀) =
            μ (parityShift b n) p.init.finish := by
          exact mu_endpt_add_two μ b n e₀ (p.inc_left (Fin.last n))
        have hu1 : 0 ≤ μ (parityShift b (n + 2)) l.top.init.finish := le_of_lt (hPF.2.1 _ _)
        have hu2 : 0 ≤ μ (parityShift b (n + 2)) l.bot.init.finish := le_of_lt (hPF.2.1 _ _)
        have hw0 : 0 < μ (parityShift b n) p.init.finish := hPF.2.1 _ _
        have hw1 : 0 < μ (parityShift b (n + 1)) p.finish := hPF.2.1 _ _
        dsimp only
        have hbot_eq : l.bot.init.init = p := h.1.symm
        simp only [backPath_init, snocPath_init, hbot_eq, hmu2,
          Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        set A := μ (parityShift b (n + 2)) l.top.init.finish
        set B := μ (parityShift b (n + 2)) l.bot.init.finish
        set C := μ (parityShift b n) p.init.finish
        set D := μ (parityShift b (n + 1)) p.finish
        have h1 : Real.sqrt (A * C) = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hu1 C
        have h2 : Real.sqrt (B * C) = Real.sqrt B * Real.sqrt C := Real.sqrt_mul hu2 C
        have h4 : Real.sqrt (D * D) = D := Real.sqrt_mul_self (le_of_lt hw1)
        simp only [h1, h2, h4, mul_comm (Real.sqrt B) (Real.sqrt C)]
        have hsq : Real.sqrt C * Real.sqrt C = C := Real.mul_self_sqrt (le_of_lt hw0)
        have hC : C ≠ 0 := ne_of_gt hw0
        have hD : D ≠ 0 := ne_of_gt hw1
        calc (Real.sqrt A * Real.sqrt C / D) *
              ((Real.sqrt C * Real.sqrt B / D) * (D / C))
            = (Real.sqrt A * Real.sqrt B) * (Real.sqrt C * Real.sqrt C) * D / (D * D * C) := by
                ring
          _ = (Real.sqrt A * Real.sqrt B) * C * D / (D * D * C) := by rw [hsq]
          _ = Real.sqrt A * Real.sqrt B / D := by field_simp [hC, hD]
          _ = Real.sqrt (A * B) / D := by rw [Real.sqrt_mul hu1 B]
      · intro e' _ he'; split_ifs with h1
        · rw [gpaStar, gpaInclR_apply, dif_neg (by
            rw [(backPath_edges _ e₀ he₀).1, (backPath_edges _ e' h1).1]
            exact Ne.symm he'), star_zero, mul_zero]
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · intro e _ he; split_ifs with h1
      · rw [gpaMul_jones_right, gpaMul_jones_left, dif_pos h.2.2]
        refine mul_eq_zero_of_right _
          ((congrArg star (Finset.sum_eq_zero fun e' _ => ?_)).trans (star_zero (R := ℂ)))
        split_ifs with h2
        · dsimp only [gpaStar]; rw [gpaInclR_apply]; split_ifs with h3
          · rw [gpaJones_apply, if_neg (by
              dsimp only; rw [backPath_init, snocPath_lastEdge, snocPath_init]
              exact fun hc => he hc.2.1), star_zero, mul_zero]
          · rw [star_zero, mul_zero]
        · rfl
      · rfl
    · intro ha; exact False.elim (ha (Finset.mem_univ _))
  · rw [if_neg h]
    split_ifs with ht
    · refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with h1
      · rw [gpaMul_jones_right, gpaMul_jones_left]
        by_cases hb : l.bot.edge (Fin.last (n + 2)) = l.bot.init.edge (Fin.last (n + 1))
        · rw [dif_pos hb]
          refine mul_eq_zero_of_right _
            ((congrArg star (Finset.sum_eq_zero fun e' _ => ?_)).trans (star_zero (R := ℂ)))
          split_ifs with h2
          · dsimp only [gpaStar]; rw [gpaInclR_apply]; split_ifs with h3
            · rw [gpaJones_apply, if_neg (fun hc => by
                have h1' := hc.1; have h2' := hc.2.1; have h3' := hc.2.2
                dsimp only at h1' h2' h3'
                rw [backPath_init, backPath_init, snocPath_init, snocPath_init] at h1'
                rw [backPath_init, snocPath_lastEdge, snocPath_init] at h2' h3'
                have hee : e = e' :=
                  (backPath_edges _ e h1).1.symm.trans (h3.trans (backPath_edges _ e' h2).1)
                exact h ⟨path_init_lastEdge_inj h1' (h2'.symm.trans (hee.trans h3')),
                  ht, hb⟩), star_zero, mul_zero]
            · rw [star_zero, mul_zero]
          · rfl
        · rw [dif_neg hb, star_zero, mul_zero]
      · rfl
    · rfl

lemma gpa_jones_braid_left {G : BipartiteMultigraph} {δ : ℝ} {μ : ∀ c, G.V c → ℝ}
    (hPF : IsPerronFrobenius G δ μ) (n : ℕ) (b : Bool) :
    gpaInclRHom G (n + 2) b ⟨gpaJones μ n b⟩ *
      (⟨gpaJones μ (n + 1) b⟩ : GpaBox G (n + 3) b) *
      gpaInclRHom G (n + 2) b ⟨gpaJones μ n b⟩ =
      gpaInclRHom G (n + 2) b ⟨gpaJones μ n b⟩ := gpaBox_ext fun l => by
  classical
  change gpaMul (gpaMul (gpaInclR (gpaJones μ n b)) (gpaJones μ (n + 1) b))
    (gpaInclR (gpaJones μ n b)) l = gpaInclR (gpaJones μ n b) l
  rw [gpaInclR_apply]
  have hstep : ∀ l' : GraphLoop G b (n + 3),
      gpaMul (gpaInclR (gpaJones μ n b)) (gpaJones μ (n + 1) b) l' =
        if h : l'.top.init.edge (Fin.last (n + 1)) = l'.top.init.init.edge (Fin.last n) ∧
            l'.bot.edge (Fin.last (n + 2)) = l'.bot.init.edge (Fin.last (n + 1)) ∧
            l'.top.init.init.init = l'.bot.init.init.init ∧
            l'.top.edge (Fin.last (n + 2)) = l'.bot.init.init.edge (Fin.last n) then
          ((Real.sqrt (μ (parityShift b (n + 1)) l'.top.init.init.finish *
              μ (parityShift b (n + 1)) l'.bot.init.init.finish) /
              μ (parityShift b n) l'.top.init.init.init.finish : ℝ) : ℂ) *
            ((Real.sqrt (μ (parityShift b n) l'.top.init.init.init.finish *
                μ (parityShift b (n + 2)) l'.bot.init.finish) /
                μ (parityShift b (n + 1)) l'.bot.init.init.finish : ℝ) : ℂ)
        else 0 := by
    intro l'
    rw [gpaMul_apply]
    by_cases h : l'.top.init.edge (Fin.last (n + 1)) = l'.top.init.init.edge (Fin.last n) ∧
        l'.bot.edge (Fin.last (n + 2)) = l'.bot.init.edge (Fin.last (n + 1)) ∧
        l'.top.init.init.init = l'.bot.init.init.init ∧
        l'.top.edge (Fin.last (n + 2)) = l'.bot.init.init.edge (Fin.last n)
    · set e₂ := l'.bot.init.init.edge (Fin.last n)
      have he₂ : G.endpt (parityShift b (n + 1)) e₂ = l'.bot.init.init.finish :=
        l'.bot.init.init.inc_right (Fin.last n)
      set m₀ := backPath l'.bot.init.init e₂ he₂
      rw [dif_pos h, Finset.sum_eq_single m₀]
      · have hs : l'.top.start = m₀.start :=
          l'.start_eq.trans (backPath_start l'.bot.init.init e₂ he₂).symm
        have hf : l'.top.finish = m₀.finish :=
          (l'.top.inc_right (Fin.last (n + 2))).symm.trans
            ((congrArg _ h.2.2.2).trans (snocPath_finish _ _ _).symm)
        rw [dif_pos ⟨hs, hf⟩, gpaInclR_apply,
          dif_pos (h.2.2.2.trans (backPath_edges _ _ _).1.symm),
          gpaJones_apply, if_pos ⟨by
            dsimp only [m₀]; rw [backPath_init, snocPath_init]; exact h.2.2.1,
            h.1, by dsimp only [m₀]; rw [backPath_init, snocPath_lastEdge, snocPath_init]⟩,
          gpaJones_apply, if_pos ⟨backPath_init_init _ _ _,
            (backPath_edges _ _ _).1.trans (backPath_edges _ _ _).2.symm, h.2.1⟩]
        have hm0f : μ (parityShift b (n + 2)) m₀.init.finish =
            μ (parityShift b n) l'.top.init.init.init.finish := by
          dsimp only [m₀]; rw [backPath_init, snocPath_finish]
          exact (mu_endpt_add_two μ b n e₂ (l'.bot.init.init.inc_left (Fin.last n))).trans
            (congrArg _ (congrArg GraphPath.finish h.2.2.1.symm))
        dsimp only; rw [hm0f]
        have hbi : m₀.init.init = l'.bot.init.init := backPath_init_init _ _ _
        have hbi2 : m₀.init.init.init = l'.bot.init.init.init := congrArg GraphPath.init hbi
        have htop_f : μ (parityShift b (n + 1)) m₀.init.init.finish =
            μ (parityShift b (n + 1)) l'.bot.init.init.finish :=
          congrArg _ (congrArg GraphPath.finish hbi)
        rw [htop_f]
      · intro m _ hm; split_ifs with hs
        · rw [gpaInclR_apply, gpaJones_apply]
          split_ifs with hi hj
          · exfalso; refine hm ?_
            exact (eq_backPath m hj.2.1).trans
              (backPath_congr hj.1 (hj.2.1.symm.trans (hi.symm.trans h.2.2.2)))
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hs
      · rw [gpaInclR_apply, gpaJones_apply]
        split_ifs with hi hj
        · rw [gpaJones_apply]
          split_ifs with hj0
          · exfalso; refine h ⟨hj0.2.1, hj.2.2, hj0.1.trans (congrArg GraphPath.init hj.1),
              hi.trans (hj.2.1.trans (hj0.2.2.trans
                (congrArg (fun q => q.edge (Fin.last n)) hj.1)))⟩
          · exact zero_mul _
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
      · rfl
  rw [gpaMul_apply]
  simp_rw [hstep]
  by_cases he : l.top.edge (Fin.last (n + 2)) = l.bot.edge (Fin.last (n + 2))
  · rw [dif_pos he, gpaJones_apply]
    by_cases hj : l.top.init.init.init = l.bot.init.init.init ∧
        l.top.init.edge (Fin.last (n + 1)) = l.top.init.init.edge (Fin.last n) ∧
        l.bot.init.edge (Fin.last (n + 1)) = l.bot.init.init.edge (Fin.last n)
    · rw [if_pos hj]
      set e₃ := l.top.edge (Fin.last (n + 2))
      have he₃ : G.endpt (parityShift b n) e₃ = l.top.init.init.init.finish := by
        have h1 : G.endpt (parityShift b (n + 2)) e₃ = l.top.init.finish :=
          l.top.inc_left (Fin.last (n + 2))
        have h2 : l.top.init.finish =
            G.endpt (parityShift b (n + 2)) (l.top.init.init.edge (Fin.last n)) :=
          (l.top.init.inc_right (Fin.last (n + 1))).symm.trans (congrArg _ hj.2.1)
        have h3 := l.top.init.init.inc_left (Fin.last n)
        have h12 := h1.trans h2
        revert h12; rw [parityShift_add_two]; intro h12; exact h12.trans h3
      set p₁ := snocPath l.top.init.init.init e₃ he₃
      have he₃' : G.endpt (parityShift b (n + 1)) e₃ = p₁.finish :=
        (snocPath_finish _ _ _).symm
      set m₀ := backPath p₁ e₃ he₃'
      rw [Finset.sum_eq_single m₀]
      · have hs : l.top.start = m₀.start :=
          (snocPath_start l.top.init.init.init e₃ he₃).symm.trans
            (backPath_start p₁ e₃ he₃').symm
        have hf : l.top.finish = m₀.finish :=
          (l.top.inc_right (Fin.last (n + 2))).symm.trans (snocPath_finish _ _ _).symm
        have hmc : l.top.init.edge (Fin.last (n + 1)) = l.top.init.init.edge (Fin.last n) ∧
            m₀.edge (Fin.last (n + 2)) = m₀.init.edge (Fin.last (n + 1)) ∧
            l.top.init.init.init = m₀.init.init.init ∧
            l.top.edge (Fin.last (n + 2)) = m₀.init.init.edge (Fin.last n) :=
          ⟨hj.2.1, (backPath_edges _ _ _).1.trans (backPath_edges _ _ _).2.symm,
            by simp [m₀, p₁, backPath_init_init, snocPath_init],
            by simp [m₀, p₁, backPath_init_init, snocPath_lastEdge, e₃]⟩
        rw [dif_pos ⟨hs, hf⟩, dif_pos hmc, gpaInclR_apply,
          dif_pos ((backPath_edges _ _ _).1.trans he),
          gpaJones_apply, if_pos ⟨by
            simp [m₀, p₁, backPath_init, snocPath_init, hj.1],
            by simp [m₀, p₁, backPath_init, snocPath_lastEdge, snocPath_init],
            hj.2.2⟩]
        have hm0f : μ (parityShift b (n + 2)) m₀.init.finish =
            μ (parityShift b n) l.top.init.init.init.finish := by
          simp only [m₀, p₁, backPath_init, snocPath_finish]
          exact mu_endpt_add_two μ b n e₃ he₃
        have hu1 : 0 ≤ μ (parityShift b (n + 1)) l.top.init.init.finish :=
          le_of_lt (hPF.2.1 _ _)
        have hu2 : 0 ≤ μ (parityShift b (n + 1)) l.bot.init.init.finish :=
          le_of_lt (hPF.2.1 _ _)
        have hu3 : 0 < μ (parityShift b (n + 1)) p₁.finish := hPF.2.1 _ _
        have hw0 : 0 < μ (parityShift b n) l.top.init.init.init.finish := hPF.2.1 _ _
        have hm0_ii : m₀.init.init = p₁ := backPath_init_init p₁ e₃ he₃'
        have hm0_iii : m₀.init.init.init = l.top.init.init.init :=
          (congrArg GraphPath.init hm0_ii).trans (snocPath_init _ _ _)
        dsimp only
        rw [hm0f, congrArg (μ (parityShift b (n + 1))) (congrArg GraphPath.finish hm0_ii),
          congrArg (μ (parityShift b n)) (congrArg GraphPath.finish hm0_iii),
          ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        rw [Real.sqrt_mul_self (le_of_lt hw0), Real.sqrt_mul hu1,
          Real.sqrt_mul (le_of_lt hu3), Real.sqrt_mul hu1]
        have hsq : Real.sqrt (μ (parityShift b (n + 1)) p₁.finish) *
            Real.sqrt (μ (parityShift b (n + 1)) p₁.finish) =
            μ (parityShift b (n + 1)) p₁.finish := Real.mul_self_sqrt (le_of_lt hu3)
        field_simp [ne_of_gt hu3, ne_of_gt hw0]
        linarith [congrArg (Real.sqrt (μ (parityShift b (n + 1)) l.top.init.init.finish) *
          Real.sqrt (μ (parityShift b (n + 1)) l.bot.init.init.finish) * ·) hsq]
      · intro m _ hm; split_ifs with hs hc
        · rw [gpaInclR_apply]
          split_ifs with hi
          · exfalso; refine hm ((eq_backPath m hc.2.1).trans (backPath_congr
              (path_init_lastEdge_inj (hc.2.2.1.symm.trans (snocPath_init _ _ _).symm)
                (hc.2.2.2.symm.trans (snocPath_lastEdge _ _ _).symm))
              (hc.2.1.symm.trans (hi.trans he.symm))))
          · exact mul_zero _
        · exact zero_mul _
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hs hc
      · rw [gpaInclR_apply]
        split_ifs with hi
        · rw [gpaJones_apply, if_neg (fun hj2 =>
            hj ⟨hc.2.2.1.trans hj2.1, hc.1, hj2.2.2⟩), mul_zero]
        · exact mul_zero _
      · exact zero_mul _
      · rfl
  · rw [dif_neg he]
    refine Finset.sum_eq_zero fun m _ => ?_
    split_ifs with hs hc
    · rw [gpaInclR_apply]
      split_ifs with hi
      · rw [gpaJones_apply, if_neg (fun hj2 =>
          he (hc.2.2.2.trans (hj2.2.1.symm.trans (hc.2.1.symm.trans hi)))), mul_zero]
      · exact mul_zero _
    · exact zero_mul _
    · rfl

lemma gpa_jones_contract_right {G : BipartiteMultigraph} {δ : ℝ} {μ : ∀ c, G.V c → ℝ}
    (hPF : IsPerronFrobenius G δ μ) (n : ℕ) (b : Bool) (x : GpaBox G (n + 1) b) :
    (⟨gpaJones μ n b⟩ : GpaBox G (n + 2) b) * gpaInclRHom G (n + 1) b x * ⟨gpaJones μ n b⟩ =
      gpaInclRHom G (n + 1) b (gpaInclRHom G n b (gpaCapRMap G μ n b x)) * ⟨gpaJones μ n b⟩ :=
  gpaBox_ext fun l => by
  classical
  change gpaMul (gpaMul (gpaJones μ n b) (gpaInclR x.val)) (gpaJones μ n b) l =
    gpaMul (gpaInclR (gpaInclR (gpaCapR μ x.val))) (gpaJones μ n b) l
  have hRHS : ∀ y : GraphBox G n b, gpaMul (gpaInclR (gpaInclR y)) (gpaJones μ n b) l =
      if h : l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
          l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n) ∧
          l.top.init.init.finish = l.bot.init.init.finish then
        y ⟨l.top.init.init, l.bot.init.init, l.start_eq, h.2.2⟩ *
          ((Real.sqrt (μ (parityShift b (n + 1)) l.top.init.finish *
              μ (parityShift b (n + 1)) l.bot.init.finish) /
              μ (parityShift b n) l.top.init.init.finish : ℝ) : ℂ)
      else 0 := fun y => by
    rw [gpaMul_jones_right, gpaMul_jones_left]
    by_cases h : l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
        l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n) ∧
        l.top.init.init.finish = l.bot.init.init.finish
    · set e₁ := l.top.init.edge (Fin.last n)
      have he₁ : G.endpt (parityShift b n) e₁ = l.bot.init.init.finish :=
        (l.top.init.inc_left (Fin.last n)).trans h.2.2
      rw [dif_pos h.2.1, dif_pos h, Finset.sum_eq_single e₁]
      · have hce1 : l.top.edge (Fin.last (n + 1)) =
            (backPath l.bot.init.init e₁ he₁).edge (Fin.last (n + 1)) :=
          h.1.trans (backPath_edges l.bot.init.init e₁ he₁).1.symm
        have hce2 : l.top.init.edge (Fin.last n) =
            (backPath l.bot.init.init e₁ he₁).init.edge (Fin.last n) :=
          (backPath_edges l.bot.init.init e₁ he₁).2.symm
        rw [dif_pos he₁, star_mul']
        dsimp only [gpaStar]
        rw [gpaInclR_apply, dif_pos hce1, gpaInclR_apply, dif_pos hce2,
          star_star, mul_comm, Complex.star_def, Complex.conj_ofReal]
        have hf1 : G.endpt (parityShift b (n + 1)) e₁ = l.top.init.finish :=
          l.top.init.inc_right (Fin.last n)
        have hmu0 : μ (parityShift b n) l.bot.init.init.finish =
            μ (parityShift b n) l.top.init.init.finish := congrArg _ h.2.2.symm
        rw [hf1, mul_comm (μ _ l.bot.init.finish), hmu0]
        congr 2; exact graphLoop_ext rfl (backPath_init_init _ _ _)
      · intro e _ he; split_ifs with h1
        · rw [gpaStar, gpaInclR_apply, dif_neg (fun h2 =>
            he ((backPath_edges _ e h1).1.symm.trans (h2.symm.trans h.1))), star_zero, mul_zero]
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · rw [dif_neg h]
      by_cases hb : l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n)
      · rw [dif_pos hb]
        refine (congrArg star (Finset.sum_eq_zero fun e _ => ?_)).trans (star_zero (R := ℂ))
        split_ifs with h1
        · dsimp only [gpaStar]; rw [gpaInclR_apply]; split_ifs with h2
          · rw [gpaInclR_apply]; split_ifs with h3
            · exfalso; refine h ⟨h2.trans ((backPath_edges _ e h1).1.trans
                ((backPath_edges _ e h1).2.symm.trans h3.symm)), hb, ?_⟩
              exact (l.top.init.inc_left (Fin.last n)).symm.trans
                ((congrArg _ (h3.trans (backPath_edges _ e h1).2)).trans h1)
            · rw [star_zero, mul_zero]
          · rw [star_zero, mul_zero]
        · rfl
      · rw [dif_neg hb, star_zero]
  rw [hRHS (gpaCapR μ x.val), gpaMul_assoc, gpaMul_jones_left]
  by_cases h : l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
      l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n) ∧
      l.top.init.init.finish = l.bot.init.init.finish
  · rw [dif_pos h.1, dif_pos h]
    rw [gpaCapR_apply, Finset.sum_mul]
    set p := l.top.init.init
    set q := l.bot.init.init
    have hu1 : 0 ≤ μ (parityShift b (n + 1)) l.top.init.finish := le_of_lt (hPF.2.1 _ _)
    have hu2 : 0 ≤ μ (parityShift b (n + 1)) l.bot.init.finish := le_of_lt (hPF.2.1 _ _)
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : G.endpt (parityShift b n) e = p.finish
    · have he' : G.endpt (parityShift b n) e = q.finish := he.trans h.2.2
      rw [dif_pos he, dif_pos he, gpaMul_jones_right, gpaMul_jones_left, dif_pos h.2.1,
        Finset.sum_eq_single e]
      · have hbe : (backPath p e he).edge (Fin.last (n + 1)) =
            (backPath q e he').edge (Fin.last (n + 1)) :=
          (backPath_edges p e he).1.trans (backPath_edges q e he').1.symm
        have hmuq : μ (parityShift b n) q.finish = μ (parityShift b n) p.finish :=
          congrArg _ h.2.2.symm
        rw [dif_pos he']
        have hqs : (backPath q e he').start = (backPath p e he).start :=
          (backPath_start q e he').trans (l.start_eq.symm.trans (backPath_start p e he).symm)
        have hps : (backPath p e he).init.start = (backPath q e he').init.start := hqs.symm
        have hst : gpaStar (gpaInclR x.val)
            ⟨backPath q e he', backPath p e he, hqs,
              backPath_finish_eq q p e e he' he h.2.2.symm⟩ =
            star (x.val ⟨(backPath p e he).init, (backPath q e he').init, hps,
              ((backPath p e he).inc_left (Fin.last (n + 1))).symm.trans
                ((congrArg _ hbe).trans ((backPath q e he').inc_left (Fin.last (n + 1))))⟩) := by
          dsimp only [gpaStar]; rw [gpaInclR_apply, dif_pos hbe]
        rw [hst, star_mul', star_star, Complex.star_def, Complex.conj_ofReal, hmuq]
        have hx : x.val ⟨(backPath p e he).init, (backPath q e he').init, hps,
            ((backPath p e he).inc_left (Fin.last (n + 1))).symm.trans
              ((congrArg _ hbe).trans ((backPath q e he').inc_left (Fin.last (n + 1))))⟩ =
            x.val (snocLoop ⟨p, q, l.start_eq, h.2.2⟩ e he) := by
          congr 1; exact graphLoop_ext (backPath_init p e he) (backPath_init q e he')
        rw [hx]
        have hue : 0 ≤ μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) :=
          le_of_lt (hPF.2.1 _ _)
        set A := μ (parityShift b (n + 1)) l.top.init.finish
        set B := μ (parityShift b (n + 1)) l.bot.init.finish
        set E := μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e)
        set W := μ (parityShift b n) p.finish
        have hcoef : ((Real.sqrt (A * E) / W : ℝ) : ℂ) * ((Real.sqrt (B * E) / W : ℝ) : ℂ) =
            ((E / W : ℝ) : ℂ) * ((Real.sqrt (A * B) / W : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
          rw [Real.sqrt_mul hu1 E, Real.sqrt_mul hu2 E, Real.sqrt_mul hu1 B]
          have hsq : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hue
          calc (Real.sqrt A * Real.sqrt E / W) * (Real.sqrt B * Real.sqrt E / W)
              = (Real.sqrt E * Real.sqrt E / W) * (Real.sqrt A * Real.sqrt B / W) := by ring
            _ = (E / W) * (Real.sqrt A * Real.sqrt B / W) := by rw [hsq]
        calc ((Real.sqrt (A * E) / W : ℝ) : ℂ) *
              (((Real.sqrt (B * E) / W : ℝ) : ℂ) *
                x.val (snocLoop ⟨p, q, l.start_eq, h.2.2⟩ e he))
            = (((Real.sqrt (A * E) / W : ℝ) : ℂ) * ((Real.sqrt (B * E) / W : ℝ) : ℂ)) *
                x.val (snocLoop ⟨p, q, l.start_eq, h.2.2⟩ e he) := (mul_assoc _ _ _).symm
          _ = (((E / W : ℝ) : ℂ) * x.val (snocLoop ⟨p, q, l.start_eq, h.2.2⟩ e he)) *
                ((Real.sqrt (A * B) / W : ℝ) : ℂ) := by rw [hcoef]; ring
      · intro e' _ he'; split_ifs with h1
        · rw [gpaStar, gpaInclR_apply, dif_neg (by
            rw [(backPath_edges p e he).1, (backPath_edges q e' h1).1]
            exact Ne.symm he'), star_zero, mul_zero]
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · rw [dif_neg he, dif_neg he, zero_mul]
  · rw [dif_neg h]
    split_ifs with ht
    · refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · rw [gpaMul_jones_right, gpaMul_jones_left]
        by_cases hb : l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n)
        · rw [dif_pos hb, mul_eq_zero]; right; rw [star_eq_zero]
          refine Finset.sum_eq_zero fun e' _ => ?_
          split_ifs with h1
          · rw [gpaStar, gpaInclR_apply]; split_ifs with h2
            · exfalso
              have hee : e = e' :=
                (backPath_edges _ e he).1.symm.trans (h2.trans (backPath_edges _ e' h1).1)
              exact h ⟨ht, hb, he.symm.trans ((congrArg _ hee).trans h1)⟩
            · rw [star_zero, mul_zero]
          · rfl
        · rw [dif_neg hb, star_zero, mul_zero]
      · rfl
    · rfl

lemma gpa_jones_contract_left_true {G : BipartiteMultigraph} {δ : ℝ} {μ : ∀ c, G.V c → ℝ}
    (hPF : IsPerronFrobenius G δ μ) (x : GpaBox G 1 false) :
    gpaMul (gpaMul (gpaJones μ 0 true) (gpaInclL (b := false) x.val)) (gpaJones μ 0 true) =
      gpaMul (gpaInclR (gpaInclR (gpaCapL (b := true) μ x.val))) (gpaJones μ 0 true) :=
  funext fun l => by
  classical
  rw [gpaMul_assoc, gpaMul_jones_left]
  have h0eq : l.top.init.init = l.bot.init.init :=
    (eq_nilPath l.top.init.init).trans ((congrArg nilPath l.start_eq).trans
      (eq_nilPath l.bot.init.init).symm)
  have hRHS : gpaMul (gpaInclR (gpaInclR (gpaCapL μ x.val))) (gpaJones μ 0 true) l =
      gpaCapL μ x.val (nilLoop l.top.start) * gpaJones μ 0 true l := by
    rw [gpaMul_apply]
    by_cases h : l.top.edge (Fin.last 1) = l.top.init.edge (Fin.last 0) ∧
        l.bot.edge (Fin.last 1) = l.bot.init.edge (Fin.last 0)
    · rw [Finset.sum_eq_single l.top]
      · rw [dif_pos ⟨rfl, rfl⟩, gpaInclR_apply, dif_pos rfl, gpaInclR_apply, dif_pos rfl]
        congr 2; exact graphLoop_ext (eq_nilPath _) (eq_nilPath _)
      · intro m _ hm; split_ifs with hs
        · rw [gpaInclR_apply]
          split_ifs with h1
          · rw [gpaInclR_apply]
            split_ifs with h2
            · exfalso; exact hm (path_init_lastEdge_inj
                (path_init_lastEdge_inj ((eq_nilPath m.init.init).trans
                  ((congrArg nilPath hs.1.symm).trans (eq_nilPath l.top.init.init).symm))
                  h2.symm) h1.symm)
            · exact zero_mul _
          · exact zero_mul _
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · rw [gpaJones_apply, if_neg (fun hc => h ⟨hc.2.1, hc.2.2⟩), mul_zero]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hs
      · rw [gpaInclR_apply]; split_ifs with h1
        · rw [gpaInclR_apply]; split_ifs with h2
          · rw [gpaJones_apply, if_neg (fun hc =>
              h ⟨h1.trans (hc.2.1.trans h2.symm), hc.2.2⟩), mul_zero]
          · exact zero_mul _
        · exact zero_mul _
      · rfl
  rw [hRHS, gpaJones_apply]
  by_cases h : l.top.edge (Fin.last 1) = l.top.init.edge (Fin.last 0) ∧
      l.bot.edge (Fin.last 1) = l.bot.init.edge (Fin.last 0)
  · rw [dif_pos h.1, if_pos ⟨h0eq, h.1, h.2⟩, gpaCapL_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : G.endpt true e = l.top.start
    · have he0 : G.endpt (parityShift true 0) e = l.top.init.init.finish := he
      have he1 : G.endpt true e = (nilLoop l.top.start).top.start := he
      rw [dif_pos he0, dif_pos he1, gpaMul_jones_right, gpaMul_jones_left, dif_pos h.2,
        Finset.sum_eq_single e]
      · have he' : G.endpt (parityShift true 0) e = l.bot.init.init.finish :=
          he.trans (congrArg GraphPath.finish h0eq)
        rw [dif_pos he', star_mul']
        let lb : GraphLoop G true 2 :=
          ⟨backPath l.top.init.init e he0, backPath l.bot.init.init e he',
            (backPath_start _ e he0).trans
              ((congrArg GraphPath.start h0eq).trans (backPath_start _ e he').symm),
            backPath_finish_eq l.top.init.init l.bot.init.init e e he0 he'
              (congrArg GraphPath.finish h0eq)⟩
        have hbe : lb.top.edge 0 = lb.bot.edge 0 := rfl
        have hst : gpaStar (gpaInclL x.val)
            ⟨lb.bot, lb.top, lb.start_eq.symm, lb.finish_eq.symm⟩ =
            star (x.val ⟨lb.top.tail, lb.bot.tail,
              @loop_tail_start_eq G false 1 lb hbe, @loop_tail_finish_eq G false 1 lb⟩) := by
          dsimp only [gpaStar]; rw [gpaInclL_apply, dif_pos hbe]
        rw [hst, star_star]
        have hloop : (⟨lb.top.tail, lb.bot.tail,
            @loop_tail_start_eq G false 1 lb hbe, @loop_tail_finish_eq G false 1 lb⟩ :
              GraphLoop G false 1) = consLoop e (nilLoop l.top.start) he :=
          graphLoop_ext
            (path_init_lastEdge_inj
              ((eq_nilPath (GraphPath.tail (b := false) lb.top).init).trans
                (eq_nilPath (consLoop e (nilLoop l.top.start) he).top.init).symm) rfl)
            (path_init_lastEdge_inj
              ((eq_nilPath (GraphPath.tail (b := false) lb.bot).init).trans
                (eq_nilPath (consLoop e (nilLoop l.top.start) he).bot.init).symm) rfl)
        rw [hloop]
        have hw : 0 < μ true l.top.start := hPF.2.1 _ _
        have hu1 : 0 ≤ μ false l.top.init.finish := le_of_lt (hPF.2.1 _ _)
        have hu2 : 0 ≤ μ false l.bot.init.finish := le_of_lt (hPF.2.1 _ _)
        have hue : 0 ≤ μ false (G.dst e) := le_of_lt (hPF.2.1 _ _)
        change ((Real.sqrt (μ false l.top.init.finish * μ false (G.dst e)) /
            μ true l.top.start : ℝ) : ℂ) *
          (star ((Real.sqrt (μ false l.bot.init.finish * μ false (G.dst e)) /
            μ true l.bot.start : ℝ) : ℂ) * x.val _) =
          (((μ false (G.dst e) / μ true l.top.start : ℝ) : ℂ) * x.val _) *
          ((Real.sqrt (μ false l.top.init.finish * μ false l.bot.init.finish) /
            μ true l.top.start : ℝ) : ℂ)
        rw [← l.start_eq, Complex.star_def, Complex.conj_ofReal]
        set r1 : ℝ := μ false l.top.init.finish
        set r2 : ℝ := μ false l.bot.init.finish
        set re : ℝ := μ false (G.dst e)
        set rw0 : ℝ := μ true l.top.start
        have hsc : ((Real.sqrt (r1 * re) / rw0 : ℝ) : ℂ) *
            ((Real.sqrt (r2 * re) / rw0 : ℝ) : ℂ) =
            ((re / rw0 : ℝ) : ℂ) * ((Real.sqrt (r1 * r2) / rw0 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          refine congrArg (fun t : ℝ => (t : ℂ)) ?_
          rw [Real.sqrt_mul hu1, Real.sqrt_mul hu2, Real.sqrt_mul hu1]
          calc (Real.sqrt r1 * Real.sqrt re / rw0) * (Real.sqrt r2 * Real.sqrt re / rw0)
              = (Real.sqrt re * Real.sqrt re) / rw0 *
                  (Real.sqrt r1 * Real.sqrt r2 / rw0) := by ring
            _ = re / rw0 * (Real.sqrt r1 * Real.sqrt r2 / rw0) := by
                rw [Real.mul_self_sqrt hue]
        rw [← mul_assoc, hsc]
        have hx : x.val (consLoop e (nilLoop l.top.start) he) =
            x.val (consLoop e (nilLoop l.top.start) he1) := rfl
        rw [hx]; ring
      · intro e' _ he'; split_ifs with h1
        · have hst0 : gpaStar (gpaInclL x.val)
              ⟨backPath l.bot.init.init e' h1, backPath l.top.init.init e he0,
                (backPath_start _ e' h1).trans
                  ((congrArg GraphPath.start h0eq.symm).trans (backPath_start _ e he0).symm),
                backPath_finish_eq l.bot.init.init l.top.init.init e' e h1 he0
                  (congrArg GraphPath.finish h0eq.symm)⟩ = 0 := by
            have hbe : (backPath l.top.init.init e he0).edge 0 ≠
                (backPath l.bot.init.init e' h1).edge 0 := Ne.symm he'
            dsimp only [gpaStar]
            rw [gpaInclL_apply, dif_neg hbe, star_zero]
          rw [hst0, mul_zero]
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · have he0 : G.endpt _ e ≠ l.top.init.init.finish := he
      have hen : G.endpt _ e ≠ (nilLoop l.top.start).top.start := he
      rw [dif_neg he0, dif_neg hen, zero_mul]
  · rw [if_neg (fun hc => h ⟨hc.2.1, hc.2.2⟩), mul_zero]
    split_ifs with ht
    · have hb : l.bot.edge (Fin.last 1) ≠ l.bot.init.edge (Fin.last 0) := fun hb => h ⟨ht, hb⟩
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · rw [gpaMul_jones_right, gpaMul_jones_left, dif_neg hb, star_zero, mul_zero]
      · rfl
    · rfl

lemma gpa_jones_contract_left_false {G : BipartiteMultigraph} {δ : ℝ} {μ : ∀ c, G.V c → ℝ}
    (hPF : IsPerronFrobenius G δ μ) (x : GpaBox G 1 true) :
    gpaMul (gpaMul (gpaJones μ 0 false) (gpaInclL (b := true) x.val)) (gpaJones μ 0 false) =
      gpaMul (gpaInclR (gpaInclR (gpaCapL (b := false) μ x.val))) (gpaJones μ 0 false) :=
  funext fun l => by
  classical
  rw [gpaMul_assoc, gpaMul_jones_left]
  have h0eq : l.top.init.init = l.bot.init.init :=
    (eq_nilPath l.top.init.init).trans ((congrArg nilPath l.start_eq).trans
      (eq_nilPath l.bot.init.init).symm)
  have hRHS : gpaMul (gpaInclR (gpaInclR (gpaCapL μ x.val))) (gpaJones μ 0 false) l =
      gpaCapL μ x.val (nilLoop l.top.start) * gpaJones μ 0 false l := by
    rw [gpaMul_apply]
    by_cases h : l.top.edge (Fin.last 1) = l.top.init.edge (Fin.last 0) ∧
        l.bot.edge (Fin.last 1) = l.bot.init.edge (Fin.last 0)
    · rw [Finset.sum_eq_single l.top]
      · rw [dif_pos ⟨rfl, rfl⟩, gpaInclR_apply, dif_pos rfl, gpaInclR_apply, dif_pos rfl]
        congr 2; exact graphLoop_ext (eq_nilPath _) (eq_nilPath _)
      · intro m _ hm; split_ifs with hs
        · rw [gpaInclR_apply]; split_ifs with h1
          · rw [gpaInclR_apply]; split_ifs with h2
            · exfalso; exact hm (path_init_lastEdge_inj
                (path_init_lastEdge_inj ((eq_nilPath m.init.init).trans
                  ((congrArg nilPath hs.1.symm).trans (eq_nilPath l.top.init.init).symm))
                  h2.symm) h1.symm)
            · exact zero_mul _
          · exact zero_mul _
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · rw [gpaJones_apply, if_neg (fun hc => h ⟨hc.2.1, hc.2.2⟩), mul_zero]
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hs
      · rw [gpaInclR_apply]; split_ifs with h1
        · rw [gpaInclR_apply]; split_ifs with h2
          · rw [gpaJones_apply, if_neg (fun hc =>
              h ⟨h1.trans (hc.2.1.trans h2.symm), hc.2.2⟩), mul_zero]
          · exact zero_mul _
        · exact zero_mul _
      · rfl
  rw [hRHS, gpaJones_apply]
  by_cases h : l.top.edge (Fin.last 1) = l.top.init.edge (Fin.last 0) ∧
      l.bot.edge (Fin.last 1) = l.bot.init.edge (Fin.last 0)
  · rw [dif_pos h.1, if_pos ⟨h0eq, h.1, h.2⟩, gpaCapL_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : G.endpt false e = l.top.start
    · have he0 : G.endpt (parityShift false 0) e = l.top.init.init.finish := he
      have he1 : G.endpt false e = (nilLoop l.top.start).top.start := he
      rw [dif_pos he0, dif_pos he1, gpaMul_jones_right, gpaMul_jones_left, dif_pos h.2,
        Finset.sum_eq_single e]
      · have he' : G.endpt (parityShift false 0) e = l.bot.init.init.finish :=
          he.trans (congrArg GraphPath.finish h0eq)
        rw [dif_pos he', star_mul']
        let lb : GraphLoop G false 2 :=
          ⟨backPath l.top.init.init e he0, backPath l.bot.init.init e he',
            (backPath_start _ e he0).trans
              ((congrArg GraphPath.start h0eq).trans (backPath_start _ e he').symm),
            backPath_finish_eq l.top.init.init l.bot.init.init e e he0 he'
              (congrArg GraphPath.finish h0eq)⟩
        have hbe : lb.top.edge 0 = lb.bot.edge 0 := rfl
        have hst : gpaStar (gpaInclL x.val)
            ⟨lb.bot, lb.top, lb.start_eq.symm, lb.finish_eq.symm⟩ =
            star (x.val ⟨lb.top.tail, lb.bot.tail,
              @loop_tail_start_eq G true 1 lb hbe, @loop_tail_finish_eq G true 1 lb⟩) := by
          dsimp only [gpaStar]; rw [gpaInclL_apply, dif_pos hbe]
        rw [hst, star_star]
        have hloop : (⟨lb.top.tail, lb.bot.tail,
            @loop_tail_start_eq G true 1 lb hbe, @loop_tail_finish_eq G true 1 lb⟩ :
              GraphLoop G true 1) = consLoop e (nilLoop l.top.start) he :=
          graphLoop_ext
            (path_init_lastEdge_inj
              ((eq_nilPath (GraphPath.tail (b := true) lb.top).init).trans
                (eq_nilPath (consLoop e (nilLoop l.top.start) he).top.init).symm) rfl)
            (path_init_lastEdge_inj
              ((eq_nilPath (GraphPath.tail (b := true) lb.bot).init).trans
                (eq_nilPath (consLoop e (nilLoop l.top.start) he).bot.init).symm) rfl)
        rw [hloop]
        have hw : 0 < μ false l.top.start := hPF.2.1 _ _
        have hu1 : 0 ≤ μ true l.top.init.finish := le_of_lt (hPF.2.1 _ _)
        have hu2 : 0 ≤ μ true l.bot.init.finish := le_of_lt (hPF.2.1 _ _)
        have hue : 0 ≤ μ true (G.src e) := le_of_lt (hPF.2.1 _ _)
        change ((Real.sqrt (μ true l.top.init.finish * μ true (G.src e)) /
            μ false l.top.start : ℝ) : ℂ) *
          (star ((Real.sqrt (μ true l.bot.init.finish * μ true (G.src e)) /
            μ false l.bot.start : ℝ) : ℂ) * x.val _) =
          (((μ true (G.src e) / μ false l.top.start : ℝ) : ℂ) * x.val _) *
          ((Real.sqrt (μ true l.top.init.finish * μ true l.bot.init.finish) /
            μ false l.top.start : ℝ) : ℂ)
        rw [← l.start_eq, Complex.star_def, Complex.conj_ofReal]
        set r1 : ℝ := μ true l.top.init.finish
        set r2 : ℝ := μ true l.bot.init.finish
        set re : ℝ := μ true (G.src e)
        set rw0 : ℝ := μ false l.top.start
        have hsc : ((Real.sqrt (r1 * re) / rw0 : ℝ) : ℂ) *
            ((Real.sqrt (r2 * re) / rw0 : ℝ) : ℂ) =
            ((re / rw0 : ℝ) : ℂ) * ((Real.sqrt (r1 * r2) / rw0 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          refine congrArg (fun t : ℝ => (t : ℂ)) ?_
          rw [Real.sqrt_mul hu1, Real.sqrt_mul hu2, Real.sqrt_mul hu1]
          calc (Real.sqrt r1 * Real.sqrt re / rw0) * (Real.sqrt r2 * Real.sqrt re / rw0)
              = (Real.sqrt re * Real.sqrt re) / rw0 *
                  (Real.sqrt r1 * Real.sqrt r2 / rw0) := by ring
            _ = re / rw0 * (Real.sqrt r1 * Real.sqrt r2 / rw0) := by
                rw [Real.mul_self_sqrt hue]
        rw [← mul_assoc, hsc]
        have hx : x.val (consLoop e (nilLoop l.top.start) he) =
            x.val (consLoop e (nilLoop l.top.start) he1) := rfl
        rw [hx]; ring
      · intro e' _ he'; split_ifs with h1
        · have hst0 : gpaStar (gpaInclL x.val)
              ⟨backPath l.bot.init.init e' h1, backPath l.top.init.init e he0,
                (backPath_start _ e' h1).trans
                  ((congrArg GraphPath.start h0eq.symm).trans (backPath_start _ e he0).symm),
                backPath_finish_eq l.bot.init.init l.top.init.init e' e h1 he0
                  (congrArg GraphPath.finish h0eq.symm)⟩ = 0 := by
            have hbe : (backPath l.top.init.init e he0).edge 0 ≠
                (backPath l.bot.init.init e' h1).edge 0 := Ne.symm he'
            dsimp only [gpaStar]
            rw [gpaInclL_apply, dif_neg hbe, star_zero]
          rw [hst0, mul_zero]
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · have he0 : G.endpt _ e ≠ l.top.init.init.finish := he
      have hen : G.endpt _ e ≠ (nilLoop l.top.start).top.start := he
      rw [dif_neg he0, dif_neg hen, zero_mul]
  · rw [if_neg (fun hc => h ⟨hc.2.1, hc.2.2⟩), mul_zero]
    split_ifs with ht
    · have hb : l.bot.edge (Fin.last 1) ≠ l.bot.init.edge (Fin.last 0) := fun hb => h ⟨ht, hb⟩
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · rw [gpaMul_jones_right, gpaMul_jones_left, dif_neg hb, star_zero, mul_zero]
      · rfl
    · rfl

noncomputable def mkGraphPlanarAlgebra (G : BipartiteMultigraph) (δ : ℝ) (μ : ∀ c, G.V c → ℝ)
    (hPF : IsPerronFrobenius G δ μ) : ShadedPlanarStarAlgebra where
  modulus := δ
  modulus_pos := hPF.1
  box n b := GpaBox G n b
  ring n b := instGpaRing G n b
  algebra n b := instGpaAlgebra G n b
  finDim n b := instGpaFinDim G n b
  starRing n b := instGpaStarRing G n b
  starModule n b := instGpaStarModule G n b
  cstar_pos _ _ x hx := gpa_cstar_pos x hx
  inclR n b := gpaInclRHom G n b
  inclL n b := gpaInclLHom G n b
  capR n b := gpaCapRMap G μ n b
  capL n b := gpaCapLMap G μ n b
  jones n b := ⟨gpaJones μ n b⟩
  capR_star _ _ x := gpaBox_ext fun l => congrFun (gpaCapR_star_eq μ x.val) l
  capL_star _ _ x := gpaBox_ext fun l => congrFun (gpaCapL_star_eq μ x.val) l
  capR_one n b := gpaBox_ext fun l => by
    classical
    change gpaCapR μ gpaOne l = ((δ : ℂ) • gpaOne) l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [gpaCapR_apply, gpaOne_apply]
    by_cases hl : l.top = l.bot
    · rw [if_pos hl, mul_one]
      have hne : μ (parityShift b n) l.top.finish ≠ 0 := ne_of_gt (hPF.2.1 _ _)
      have hsum : (∑ e : G.E, if he : G.endpt (parityShift b n) e = l.top.finish then
          ((μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) /
              μ (parityShift b n) l.top.finish : ℝ) : ℂ) * gpaOne (snocLoop l e he) else 0) =
          (((∑ e : G.E, if G.endpt (parityShift b n) e = l.top.finish then
              μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) else 0) /
              μ (parityShift b n) l.top.finish : ℝ) : ℂ) := by
        rw [Finset.sum_div, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : G.endpt (parityShift b n) e = l.top.finish
        · have he' : G.endpt (parityShift b n) e = l.bot.finish := he.trans l.finish_eq
          have htop : (snocLoop l e he).top = (snocLoop l e he).bot :=
            path_init_lastEdge_inj
              ((snocPath_init l.top e he).trans (hl.trans (snocPath_init l.bot e he').symm))
              ((snocPath_lastEdge l.top e he).trans (snocPath_lastEdge l.bot e he').symm)
          rw [dif_pos he, if_pos he, gpaOne_apply, if_pos htop, mul_one]
        · simp [dif_neg he, if_neg he]
      rw [hsum, pf_sum_parity hPF b n l.top.finish, mul_div_cancel_right₀ _ hne]
    · rw [if_neg hl, mul_zero]
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · have hne : (snocLoop l e he).top ≠ (snocLoop l e he).bot := fun h =>
          hl (by have := congrArg GraphPath.init h; simpa [snocLoop, snocPath_init] using this)
        rw [gpaOne_apply, if_neg hne, mul_zero]
      · rfl
  capL_one n b := gpaBox_ext fun l => by
    classical
    change gpaCapL μ gpaOne l = ((δ : ℂ) • gpaOne) l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [gpaCapL_apply, gpaOne_apply]
    by_cases hl : l.top = l.bot
    · rw [if_pos hl, mul_one]
      have hne : μ b l.top.start ≠ 0 := ne_of_gt (hPF.2.1 _ _)
      have hsum : (∑ e : G.E, if he : G.endpt b e = l.top.start then
          ((μ (!b) (G.endpt (!b) e) / μ b l.top.start : ℝ) : ℂ) *
            gpaOne (consLoop e l he) else 0) =
          (((∑ e : G.E, if G.endpt b e = l.top.start then
              μ (!b) (G.endpt (!b) e) else 0) / μ b l.top.start : ℝ) : ℂ) := by
        rw [Finset.sum_div, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : G.endpt b e = l.top.start
        · have htop : (consLoop e l he).top = (consLoop e l he).bot :=
            path_firstEdge_tail_inj
              ((consPath_firstEdge _ _ _).trans (consPath_firstEdge _ _ _).symm)
              ((consPath_tail _ _ _).trans (hl.trans (consPath_tail _ _ _).symm))
          rw [dif_pos he, if_pos he, gpaOne_apply, if_pos htop, mul_one]
        · simp [dif_neg he, if_neg he]
      rw [hsum, pf_sum_eq hPF b l.top.start, mul_div_cancel_right₀ _ hne]
    · rw [if_neg hl, mul_zero]
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · have hne : (consLoop e l he).top ≠ (consLoop e l he).bot := fun h =>
          hl (by have := congrArg GraphPath.tail h; simpa [consLoop, consPath_tail] using this)
        rw [gpaOne_apply, if_neg hne, mul_zero]
      · rfl
  capR_mul_left _ _ a x := gpaBox_ext fun l => congrFun (gpaCapR_mul_inclR_left μ a.val x.val) l
  capR_mul_right n b x a := by
    have h : gpaCapRMap G μ n b (gpaInclRHom G n b (star a) * star x) =
        star a * gpaCapRMap G μ n b (star x) :=
      gpaBox_ext (congrFun (gpaCapR_mul_inclR_left μ (star a).val (star x).val))
    have hst : gpaInclRHom G n b (star a) * star x = star (x * gpaInclRHom G n b a) := by
      rw [star_mul, map_star]
    rw [hst] at h
    have h' := congrArg star h
    have hcs : ∀ y : GpaBox G (n + 1) b,
        star (gpaCapRMap G μ n b y) = gpaCapRMap G μ n b (star y) := fun y =>
      gpaBox_ext fun l => (congrFun (gpaCapR_star_eq μ y.val) l).symm
    rw [hcs, star_star, star_mul, hcs, star_star, star_star] at h'
    exact h'
  capL_mul_left _ _ a x := gpaBox_ext fun l => congrFun (gpaCapL_mul_inclL_left μ a.val x.val) l
  capL_mul_right n b x a := by
    have h : gpaCapLMap G μ n b (gpaInclLHom G n b (star a) * star x) =
        star a * gpaCapLMap G μ n b (star x) :=
      gpaBox_ext (congrFun (gpaCapL_mul_inclL_left μ (star a).val (star x).val))
    have hst : gpaInclLHom G n b (star a) * star x = star (x * gpaInclLHom G n b a) := by
      rw [star_mul, map_star]
    rw [hst] at h
    have h' := congrArg star h
    have hcs : ∀ y : GpaBox G (n + 1) (!b),
        star (gpaCapLMap G μ n b y) = gpaCapLMap G μ n b (star y) := fun y =>
      gpaBox_ext fun l => (congrFun (gpaCapL_star_eq μ y.val) l).symm
    rw [hcs, star_star, star_mul, hcs, star_star, star_star] at h'
    exact h'
  inclR_inclL n b x := gpaBox_ext fun l => by
    classical
    change gpaInclR (gpaInclL x.val) l = gpaInclL (gpaInclR x.val) l
    rw [gpaInclR_apply, gpaInclL_apply]
    by_cases hR : l.top.edge (Fin.last (n + 1)) = l.bot.edge (Fin.last (n + 1))
    · rw [dif_pos hR, gpaInclL_apply]
      by_cases hL : l.top.edge 0 = l.bot.edge 0
      · have hL' : l.top.init.edge 0 = l.bot.init.edge 0 := hL
        have hR' : l.top.tail.edge (Fin.last n) = l.bot.tail.edge (Fin.last n) := by
          rw [tail_lastEdge, tail_lastEdge]; exact hR
        dsimp only; rw [dif_pos hL', dif_pos hL, gpaInclR_apply, dif_pos hR']
        congr 1; exact graphLoop_ext (init_tail_comm l.top) (init_tail_comm l.bot)
      · have hL' : l.top.init.edge 0 ≠ l.bot.init.edge 0 := hL
        dsimp only; rw [dif_neg hL', dif_neg hL]
    · rw [dif_neg hR]
      by_cases hL : l.top.edge 0 = l.bot.edge 0
      · rw [dif_pos hL, gpaInclR_apply, dif_neg (by dsimp only; rwa [tail_lastEdge, tail_lastEdge])]
      · rw [dif_neg hL]
  capR_capL n b x := gpaBox_ext fun l => by
    classical
    change gpaCapR μ (gpaCapL μ x.val) l = gpaCapL μ (gpaCapR μ x.val) l
    simp only [gpaCapR_apply, gpaCapL_apply]
    trans ∑ eR : G.E, ∑ eL : G.E,
      if hR : G.endpt (parityShift b n) eR = l.top.finish then
        if hL : G.endpt b eL = l.top.start then
          ((μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) eR) /
              μ (parityShift b n) l.top.finish : ℝ) : ℂ) *
            (((μ (!b) (G.endpt (!b) eL) / μ b l.top.start : ℝ) : ℂ) *
              x.val (consLoop eL (snocLoop l eR hR)
                (hL.trans (snocPath_start l.top eR hR).symm)))
        else 0
      else 0
    · refine Finset.sum_congr rfl fun eR _ => ?_
      by_cases hR : G.endpt (parityShift b n) eR = l.top.finish
      · simp only [dif_pos hR, Finset.mul_sum]
        refine Finset.sum_congr rfl fun eL _ => ?_
        have hs : (snocLoop l eR hR).top.start = l.top.start := snocPath_start l.top eR hR
        by_cases hL : G.endpt b eL = l.top.start
        · rw [dif_pos (hL.trans hs.symm), dif_pos hL]
          have hmu : μ b (snocLoop l eR hR).top.start = μ b l.top.start := congrArg _ hs
          rw [hmu]
        · rw [dif_neg (fun h => hL (h.trans hs)), dif_neg hL, mul_zero]
      · simp [dif_neg hR]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun eL _ => ?_
      by_cases hL : G.endpt b eL = l.top.start
      · simp only [dif_pos hL, Finset.mul_sum]
        refine Finset.sum_congr rfl fun eR _ => ?_
        cases b <;>
        · by_cases hR : G.endpt _ eR = l.top.finish
          · have hRc : G.endpt _ eR = (consLoop eL l hL).top.finish := hR
            rw [dif_pos hR, dif_pos hRc]
            have hloop : snocLoop (consLoop eL l hL) eR hRc =
                consLoop eL (snocLoop l eR hR) (hL.trans (snocPath_start l.top eR hR).symm) :=
              graphLoop_ext (snocPath_consPath eL l.top eR hL hR hR)
                (snocPath_consPath eL l.bot eR (hL.trans l.start_eq)
                  (hR.trans l.finish_eq) (hR.trans l.finish_eq))
            have hcf : μ _ (consLoop eL l hL).top.finish = μ _ l.top.finish := rfl
            rw [hloop, hcf]; exact mul_left_comm _ _ _
          · have hRc : G.endpt _ eR ≠ (consLoop eL l hL).top.finish := hR
            rw [dif_neg hR, dif_neg hRc, mul_zero]
      · simp [dif_neg hL]
  capR_inclL n b x := gpaBox_ext fun l => by
    classical
    change gpaCapR μ (gpaInclL x.val) l = gpaInclL (gpaCapR μ x.val) l
    rw [gpaCapR_apply, gpaInclL_apply]
    by_cases hL : l.top.edge 0 = l.bot.edge 0
    · rw [dif_pos hL, gpaCapR_apply]
      refine Finset.sum_congr rfl fun eR _ => ?_
      cases b <;>
      · by_cases hR : G.endpt _ eR = l.top.finish
        · have hL' : (snocLoop l eR hR).top.edge 0 = (snocLoop l eR hR).bot.edge 0 := by
            change (snocPath l.top eR hR).init.edge 0 =
              (snocPath l.bot eR (hR.trans l.finish_eq)).init.edge 0
            rw [snocPath_init, snocPath_init]; exact hL
          have hRt : G.endpt (parityShift _ n) eR = l.top.tail.finish := hR
          dsimp only; rw [dif_pos hR, dif_pos hRt, gpaInclL_apply, dif_pos hL']
          congr 2
          refine graphLoop_ext ?_ ?_
          · refine path_init_lastEdge_inj ?_ ?_
            · dsimp only [snocLoop]; rw [← init_tail_comm, snocPath_init, snocPath_init]
            · dsimp only [snocLoop]; rw [tail_lastEdge, snocPath_lastEdge, snocPath_lastEdge]
          · refine path_init_lastEdge_inj ?_ ?_
            · dsimp only [snocLoop]; rw [← init_tail_comm, snocPath_init, snocPath_init]
            · dsimp only [snocLoop]; rw [tail_lastEdge, snocPath_lastEdge, snocPath_lastEdge]
        · have hRt : G.endpt (parityShift _ n) eR ≠ l.top.tail.finish := hR
          dsimp only; rw [dif_neg hR, dif_neg hRt]
    · rw [dif_neg hL]
      refine Finset.sum_eq_zero fun eR _ => ?_
      split_ifs with hR
      · have hL' : (snocLoop l eR hR).top.edge 0 ≠ (snocLoop l eR hR).bot.edge 0 := by
          intro h
          have : l.top.edge 0 = l.bot.edge 0 := by
            simpa [snocLoop, ← init_firstEdge, snocPath_init] using h
          exact hL this
        rw [gpaInclL_apply, dif_neg hL', mul_zero]
      · rfl
  capL_inclR n b x := gpaBox_ext fun l => by
    classical
    change gpaCapL μ (gpaInclR x.val) l = gpaInclR (gpaCapL μ x.val) l
    rw [gpaCapL_apply, gpaInclR_apply]
    by_cases hR : l.top.edge (Fin.last n) = l.bot.edge (Fin.last n)
    · rw [dif_pos hR, gpaCapL_apply]
      refine Finset.sum_congr rfl fun eL _ => ?_
      by_cases hL : G.endpt b eL = l.top.start
      · have hR' : (consLoop eL l hL).top.edge (Fin.last (n + 1)) =
            (consLoop eL l hL).bot.edge (Fin.last (n + 1)) := by
          rw [← tail_lastEdge, ← tail_lastEdge]
          simpa [consLoop, consPath_tail] using hR
        have hLi : G.endpt b eL = l.top.init.start := hL
        dsimp only; rw [dif_pos hL, dif_pos hLi, gpaInclR_apply, dif_pos hR']
        congr 2
        refine graphLoop_ext ?_ ?_
        · refine path_firstEdge_tail_inj ?_ ?_
          · dsimp only [consLoop]; rw [init_firstEdge, consPath_firstEdge, consPath_firstEdge]
          · dsimp only [consLoop]; rw [init_tail_comm, consPath_tail, consPath_tail]
        · refine path_firstEdge_tail_inj ?_ ?_
          · dsimp only [consLoop]; rw [init_firstEdge, consPath_firstEdge, consPath_firstEdge]
          · dsimp only [consLoop]; rw [init_tail_comm, consPath_tail, consPath_tail]
      · have hLi : G.endpt b eL ≠ l.top.init.start := hL
        dsimp only; rw [dif_neg hL, dif_neg hLi]
    · rw [dif_neg hR]
      refine Finset.sum_eq_zero fun eL _ => ?_
      split_ifs with hL
      · have hR' : (consLoop eL l hL).top.edge (Fin.last (n + 1)) ≠
            (consLoop eL l hL).bot.edge (Fin.last (n + 1)) := by
          rw [← tail_lastEdge, ← tail_lastEdge]; simpa [consLoop, consPath_tail] using hR
        rw [gpaInclR_apply, dif_neg hR', mul_zero]
      · rfl
  jones_star n b := gpaBox_ext fun l => by
    classical
    change gpaStar (gpaJones μ n b) l = gpaJones μ n b l
    simp only [gpaStar, gpaJones_apply]
    by_cases h : l.top.init.init = l.bot.init.init ∧
        l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
        l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n)
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.2, h.2.1⟩, mul_comm, h.1,
        Complex.star_def, Complex.conj_ofReal]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.2, h'.2.1⟩), star_zero]
  jones_sq n b := gpaBox_ext fun l => by
    classical
    change gpaMul (gpaJones μ n b) (gpaJones μ n b) l = ((δ : ℂ) • gpaJones μ n b) l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [gpaMul_jones_left, gpaJones_apply]
    by_cases h : l.top.init.init = l.bot.init.init ∧
        l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
        l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n)
    · rw [dif_pos h.2.1, if_pos h]
      set p := l.top.init.init
      set e₁ := l.top.init.edge (Fin.last n)
      set e₂ := l.bot.init.edge (Fin.last n)
      have u1 : 0 ≤ μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e₁) :=
        le_of_lt (hPF.2.1 _ _)
      have u2 : 0 ≤ μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e₂) :=
        le_of_lt (hPF.2.1 _ _)
      have hw : μ (parityShift b n) p.finish ≠ 0 := ne_of_gt (hPF.2.1 _ _)
      have hf1 : l.top.init.finish = G.endpt (parityShift b (n + 1)) e₁ :=
        (l.top.init.inc_right (Fin.last n)).symm
      have hf2 : l.bot.init.finish = G.endpt (parityShift b (n + 1)) e₂ :=
        (l.bot.init.inc_right (Fin.last n)).symm
      have hsimp : ∀ e : G.E, (he : G.endpt (parityShift b n) e = p.finish) →
          ((Real.sqrt (μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e₁) *
              μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e)) /
              μ (parityShift b n) p.finish : ℝ) : ℂ) *
            gpaJones μ n b ⟨backPath p e he, l.bot,
              (backPath_start p e he).trans l.start_eq,
              (backPath_finish_eq p p e e₁ he (l.top.init.inc_left (Fin.last n)) rfl).trans
                ((congrArg GraphPath.finish (eq_backPath l.top h.2.1)).symm.trans l.finish_eq)⟩ =
          (((Real.sqrt (μ (parityShift b (n + 1)) l.top.init.finish *
              μ (parityShift b (n + 1)) l.bot.init.finish) /
              (μ (parityShift b n) p.finish * μ (parityShift b n) p.finish)) *
              μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) : ℝ) : ℂ) := by
        intro e he
        have ue : 0 ≤ μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) :=
          le_of_lt (hPF.2.1 _ _)
        rw [gpaJones_apply, if_pos ⟨(backPath_init_init p e he).trans h.1,
          (backPath_edges p e he).1.trans (backPath_edges p e he).2.symm, h.2.2⟩]
        dsimp only
        rw [congrArg (μ (parityShift b n)) (congrArg GraphPath.finish (backPath_init_init p e he))]
        simp only [backPath_init, snocPath_finish, hf1, hf2, ← Complex.ofReal_mul]
        congr 1
        rw [Real.sqrt_mul u1, Real.sqrt_mul ue, Real.sqrt_mul u1]
        have hsq : Real.sqrt (μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e)) *
            Real.sqrt (μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e)) =
            μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) :=
          Real.mul_self_sqrt ue
        set s1 := Real.sqrt (μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e₁))
        set s2 := Real.sqrt (μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e₂))
        set se := Real.sqrt (μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e))
        set wp := μ (parityShift b n) p.finish
        calc (s1 * se / wp) * (se * s2 / wp)
            = (s1 * s2) / (wp * wp) * (se * se) := by ring
          _ = (s1 * s2) / (wp * wp) *
                μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) := by rw [hsq]
      trans (((Real.sqrt (μ (parityShift b (n + 1)) l.top.init.finish *
          μ (parityShift b (n + 1)) l.bot.init.finish) /
          (μ (parityShift b n) p.finish * μ (parityShift b n) p.finish)) *
          (∑ e : G.E, if G.endpt (parityShift b n) e = p.finish then
            μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) else 0) : ℝ) : ℂ)
      · rw [Finset.mul_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : G.endpt (parityShift b n) e = p.finish
        · rw [dif_pos he, if_pos he, ← hsimp e he, hf1]
        · rw [dif_neg he, if_neg he, mul_zero, Complex.ofReal_zero]
      · rw [pf_sum_parity hPF b n p.finish, ← Complex.ofReal_mul]
        congr 1; dsimp only [p] at hw ⊢; field_simp [hw]
    · rw [if_neg h, mul_zero]
      split_ifs with ht
      · refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with he
        · rw [gpaJones_apply, if_neg (fun h' =>
            h ⟨(backPath_init_init _ e he) ▸ h'.1, ht, h'.2.2⟩), mul_zero]
        · rfl
      · rfl
  inclL_jones n b := gpaBox_ext fun l => by
    classical
    change gpaInclL (gpaJones μ n b) l = gpaJones μ (n + 1) (!b) l
    rw [gpaInclL_apply, gpaJones_apply]
    have htail_ii : ∀ p q : GraphPath G (!b) (n + 3),
        p.edge 0 = q.edge 0 →
          (p.tail.init.init = q.tail.init.init ↔ p.init.init = q.init.init) := by
      intro p q he
      rw [← init_tail_comm, ← init_tail_comm, ← init_tail_comm, ← init_tail_comm]
      exact ⟨fun h => path_firstEdge_tail_inj he h, fun h => congrArg GraphPath.tail h⟩
    by_cases he : l.top.edge 0 = l.bot.edge 0
    · rw [dif_pos he, gpaJones_apply]
      have hcond : (l.top.tail.init.init = l.bot.tail.init.init ∧
          l.top.tail.edge (Fin.last (n + 1)) = l.top.tail.init.edge (Fin.last n) ∧
          l.bot.tail.edge (Fin.last (n + 1)) = l.bot.tail.init.edge (Fin.last n)) ↔
          (l.top.init.init = l.bot.init.init ∧
          l.top.edge (Fin.last (n + 2)) = l.top.init.edge (Fin.last (n + 1)) ∧
          l.bot.edge (Fin.last (n + 2)) = l.bot.init.edge (Fin.last (n + 1))) := by
        rw [htail_ii l.top l.bot he, tail_lastEdge, tail_lastEdge, ← init_tail_comm,
          ← init_tail_comm, tail_lastEdge, tail_lastEdge]
      by_cases hc : l.top.init.init = l.bot.init.init ∧
          l.top.edge (Fin.last (n + 2)) = l.top.init.edge (Fin.last (n + 1)) ∧
          l.bot.edge (Fin.last (n + 2)) = l.bot.init.edge (Fin.last (n + 1))
      · rw [if_pos (hcond.mpr hc), if_pos hc]; cases b <;> rfl
      · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
    · rw [dif_neg he, if_neg (fun h => he (congrArg (fun p => p.edge 0) h.1))]
  jones_comm n b x := gpaBox_ext fun l => by
    classical
    set y : GraphBox G (n + 2) b := gpaInclR (gpaInclR x.val)
    change gpaMul (gpaJones μ n b) y l = gpaMul y (gpaJones μ n b) l
    have hy_eval : ∀ l' : GraphLoop G b (n + 2),
        y l' = if h : l'.top.edge (Fin.last (n + 1)) = l'.bot.edge (Fin.last (n + 1)) ∧
            l'.top.init.edge (Fin.last n) = l'.bot.init.edge (Fin.last n) then
          x.val ⟨l'.top.init.init, l'.bot.init.init, l'.start_eq,
            (l'.top.init.inc_left (Fin.last n)).symm.trans
              ((congrArg _ h.2).trans (l'.bot.init.inc_left (Fin.last n)))⟩
        else 0 := by
      intro l'
      simp only [y, gpaInclR_apply]
      by_cases h1 : l'.top.edge (Fin.last (n + 1)) = l'.bot.edge (Fin.last (n + 1))
      · rw [dif_pos h1]
        by_cases h2 : l'.top.init.edge (Fin.last n) = l'.bot.init.edge (Fin.last n)
        · rw [dif_pos h2, dif_pos ⟨h1, h2⟩]
        · rw [dif_neg h2, dif_neg (fun h => h2 h.2)]
      · rw [dif_neg h1, dif_neg (fun h => h1 h.1)]
    rw [gpaMul_apply, gpaMul_apply]
    have hL : gpaMul (gpaJones μ n b) y l =
        if h : l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
            l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n) ∧
            l.top.init.init.finish = l.bot.init.init.finish then
          ((Real.sqrt (μ (parityShift b (n + 1)) l.top.init.finish *
              μ (parityShift b (n + 1)) l.bot.init.finish) /
              μ (parityShift b n) l.top.init.init.finish : ℝ) : ℂ) *
            x.val ⟨l.top.init.init, l.bot.init.init, l.start_eq, h.2.2⟩
        else 0 := by
      rw [gpaMul_apply]
      by_cases h : l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
          l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n) ∧
          l.top.init.init.finish = l.bot.init.init.finish
      · set e₂ := l.bot.init.edge (Fin.last n)
        have he₂ : G.endpt (parityShift b n) e₂ = l.top.init.init.finish :=
          (l.bot.init.inc_left (Fin.last n)).trans h.2.2.symm
        rw [dif_pos h, Finset.sum_eq_single (backPath l.top.init.init e₂ he₂)]
        · have hs : l.top.start = (backPath l.top.init.init e₂ he₂).start :=
            (backPath_start l.top.init.init e₂ he₂).symm
          have hf : l.top.finish = (backPath l.top.init.init e₂ he₂).finish := by
            conv_lhs => rw [eq_backPath l.top h.1]
            exact backPath_finish_eq _ _ _ _ _ _ rfl
          rw [dif_pos ⟨hs, hf⟩, gpaJones_apply,
            if_pos ⟨(backPath_init_init _ _ _).symm, h.1,
              (backPath_edges _ _ _).1.trans (backPath_edges _ _ _).2.symm⟩,
            hy_eval, dif_pos ⟨(backPath_edges _ _ _).1.trans h.2.1.symm,
              (backPath_edges _ _ _).2⟩]
          have hbf : (backPath l.top.init.init e₂ he₂).init.finish = l.bot.init.finish := by
            rw [backPath_init, snocPath_finish]; exact l.bot.init.inc_right (Fin.last n)
          rw [hbf]
          congr 2; exact graphLoop_ext (backPath_init_init _ _ _) rfl
        · intro m _ hm; split_ifs with hs
          · rw [gpaJones_apply, hy_eval]
            split_ifs with hj hy
            · exfalso; refine hm ?_
              exact (eq_backPath m hj.2.2).trans (backPath_congr hj.1.symm hy.2)
            · exact mul_zero _
            · exact zero_mul _
            · exact zero_mul _
          · rfl
        · intro ha; exact False.elim (ha (Finset.mem_univ _))
      · rw [dif_neg h]
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hs
        · rw [gpaJones_apply, hy_eval]
          split_ifs with hj hy
          · exfalso; refine h ⟨hj.2.1, hy.1.symm.trans (hj.2.2.trans hy.2), ?_⟩
            rw [hj.1]; exact (m.init.inc_left (Fin.last n)).symm.trans
              ((congrArg _ hy.2).trans (l.bot.init.inc_left (Fin.last n)))
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
        · rfl
    have hR : gpaMul y (gpaJones μ n b) l =
        if h : l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
            l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n) ∧
            l.top.init.init.finish = l.bot.init.init.finish then
          x.val ⟨l.top.init.init, l.bot.init.init, l.start_eq, h.2.2⟩ *
            ((Real.sqrt (μ (parityShift b (n + 1)) l.top.init.finish *
                μ (parityShift b (n + 1)) l.bot.init.finish) /
                μ (parityShift b n) l.bot.init.init.finish : ℝ) : ℂ)
        else 0 := by
      rw [gpaMul_apply]
      by_cases h : l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
          l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n) ∧
          l.top.init.init.finish = l.bot.init.init.finish
      · set e₁ := l.top.init.edge (Fin.last n)
        have he₁ : G.endpt (parityShift b n) e₁ = l.bot.init.init.finish :=
          (l.top.init.inc_left (Fin.last n)).trans h.2.2
        rw [dif_pos h, Finset.sum_eq_single (backPath l.bot.init.init e₁ he₁)]
        · have hs : l.top.start = (backPath l.bot.init.init e₁ he₁).start :=
            l.start_eq.trans (backPath_start l.bot.init.init e₁ he₁).symm
          have hf : l.top.finish = (backPath l.bot.init.init e₁ he₁).finish := by
            rw [l.finish_eq]; conv_lhs => rw [eq_backPath l.bot h.2.1]
            exact backPath_finish_eq _ _ _ _ _ _ rfl
          rw [dif_pos ⟨hs, hf⟩, hy_eval,
            dif_pos ⟨h.1.trans (backPath_edges _ _ _).1.symm, (backPath_edges _ _ _).2.symm⟩,
            gpaJones_apply, if_pos ⟨backPath_init_init _ _ _,
              (backPath_edges _ _ _).1.trans (backPath_edges _ _ _).2.symm, h.2.1⟩]
          have htf : (backPath l.bot.init.init e₁ he₁).init.finish = l.top.init.finish := by
            rw [backPath_init, snocPath_finish]; exact l.top.init.inc_right (Fin.last n)
          have hmu : μ (parityShift b n) (backPath l.bot.init.init e₁ he₁).init.init.finish =
              μ (parityShift b n) l.bot.init.init.finish :=
            congrArg _ (congrArg GraphPath.finish (backPath_init_init l.bot.init.init e₁ he₁))
          rw [htf, hmu]
          congr 2; exact graphLoop_ext rfl (backPath_init_init _ _ _)
        · intro m _ hm; split_ifs with hs
          · rw [hy_eval, gpaJones_apply]
            split_ifs with hy hj
            · exfalso; refine hm ?_
              exact (eq_backPath m hj.2.1).trans (backPath_congr hj.1 hy.2.symm)
            · exact mul_zero _
            · exact zero_mul _
            · exact zero_mul _
          · rfl
        · intro ha; exact False.elim (ha (Finset.mem_univ _))
      · rw [dif_neg h]
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hs
        · rw [hy_eval, gpaJones_apply]
          split_ifs with hy hj
          · exfalso; refine h ⟨hy.1.trans (hj.2.1.trans hy.2.symm), hj.2.2, ?_⟩
            rw [← hj.1]; exact (l.top.init.inc_left (Fin.last n)).symm.trans
              ((congrArg _ hy.2).trans (m.init.inc_left (Fin.last n)))
          · exact mul_zero _
          · exact zero_mul _
          · exact zero_mul _
        · rfl
    rw [← gpaMul_apply, ← gpaMul_apply, hL, hR]
    split_ifs with h
    · have hmu : μ (parityShift b n) l.top.init.init.finish =
          μ (parityShift b n) l.bot.init.init.finish := congrArg _ h.2.2
      rw [hmu, mul_comm]
    · rfl
  capR_jones n b := gpaBox_ext fun l => by
    classical
    change gpaCapR μ (gpaJones μ n b) l = gpaOne l
    rw [gpaCapR_apply, gpaOne_apply]
    by_cases hl : l.top = l.bot
    · set e₀ := l.top.edge (Fin.last n)
      have he₀ : G.endpt (parityShift b (n + 1)) e₀ = l.top.finish :=
        l.top.inc_right (Fin.last n)
      rw [if_pos hl, Finset.sum_eq_single e₀]
      · rw [dif_pos he₀, gpaJones_apply, if_pos ⟨by simp [snocLoop, snocPath_init, hl],
          by simp [snocLoop, snocPath_lastEdge, snocPath_init, e₀],
          by simp [snocLoop, snocPath_lastEdge, snocPath_init, ← hl, e₀]⟩]
        simp only [snocLoop, snocPath_init, ← hl]
        have hu : 0 < μ (parityShift b (n + 1)) l.top.finish := hPF.2.1 _ _
        have hw : 0 < μ (parityShift b n) l.top.init.finish := hPF.2.1 _ _
        have hmu : μ (parityShift b (n + 2)) (G.endpt (parityShift b (n + 2)) e₀) =
            μ (parityShift b n) l.top.init.finish :=
          mu_endpt_add_two μ b n e₀ (l.top.inc_left (Fin.last n))
        rw [hmu, Real.sqrt_mul_self (le_of_lt hu), ← Complex.ofReal_mul,
          div_mul_div_cancel₀ (ne_of_gt hu), div_self (ne_of_gt hw), Complex.ofReal_one]
      · intro e _ he; split_ifs with h1
        · rw [gpaJones_apply, if_neg (by
            simp only [snocLoop, snocPath_lastEdge, snocPath_init]
            exact fun h => he h.2.1), mul_zero]
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · rw [if_neg hl]
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · rw [gpaJones_apply, if_neg (by
          simp only [snocLoop, snocPath_lastEdge, snocPath_init]
          exact fun h => hl (path_init_lastEdge_inj h.1 (h.2.1.symm.trans h.2.2))), mul_zero]
      · rfl
  capL_jones_zero b := gpaBox_ext fun l => by
    classical
    change gpaCapL μ (gpaJones μ 0 (!b)) l = gpaOne l
    rw [gpaCapL_apply, gpaOne_apply]
    have hlast1 : ∀ (e : G.E) (p : GraphPath G b 1) (he : G.endpt b e = p.start),
        (consPath e p he).edge (Fin.last 1) = p.edge 0 ∧
        (consPath e p he).init.edge (Fin.last 0) = e := by
      intro e p he; cases b <;> exact ⟨rfl, rfl⟩
    by_cases hl : l.top = l.bot
    · set e₀ := l.top.edge 0
      have he₀ : G.endpt b e₀ = l.top.start := l.top.inc_left 0
      rw [if_pos hl, Finset.sum_eq_single e₀]
      · have h1 := hlast1 e₀ l.top he₀
        have h2 := hlast1 e₀ l.bot (he₀.trans l.start_eq)
        have h0eq : (consLoop e₀ l he₀).top.init.init = (consLoop e₀ l he₀).bot.init.init :=
          (eq_nilPath (consLoop e₀ l he₀).top.init.init).trans
            ((congrArg nilPath (consLoop e₀ l he₀).start_eq).trans
              (eq_nilPath (consLoop e₀ l he₀).bot.init.init).symm)
        rw [dif_pos he₀, gpaJones_apply, if_pos ⟨h0eq,
          h1.1.trans h1.2.symm,
          (h2.1.trans (congrArg (fun p => p.edge 0) hl.symm)).trans h2.2.symm⟩]
        have hu : 0 < μ b l.top.start := hPF.2.1 _ _
        have hw : 0 < μ (!b) (G.endpt (!b) e₀) := hPF.2.1 _ _
        cases b <;>
        · have htf : μ _ (consLoop e₀ l he₀).top.init.finish = μ _ l.top.start := rfl
          have hbf : μ _ (consLoop e₀ l he₀).bot.init.finish = μ _ l.top.start :=
            congrArg _ l.start_eq.symm
          have hiif : μ _ (consLoop e₀ l he₀).top.init.init.finish = μ _ (G.endpt _ e₀) := rfl
          rw [htf, hbf, hiif]
          dsimp only [parityShift, Bool.not_true, Bool.not_false] at hu hw ⊢
          rw [← Complex.ofReal_mul, Real.sqrt_mul_self (le_of_lt hu),
            div_mul_div_cancel₀ (ne_of_gt hu), div_self (ne_of_gt hw), Complex.ofReal_one]
      · intro e _ he; split_ifs with h
        · have h1 := hlast1 e l.top h
          rw [gpaJones_apply, if_neg (fun hc => he (by
            have : l.top.edge 0 = e := (h1.1.symm.trans hc.2.1).trans h1.2
            exact this.symm)), mul_zero]
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · rw [if_neg hl]
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with he
      · have h1 := hlast1 e l.top he
        have h2 := hlast1 e l.bot (he.trans l.start_eq)
        rw [gpaJones_apply, if_neg (fun hc => hl (by
          have he1 : l.top.edge 0 = e := h1.1.symm.trans (hc.2.1.trans h1.2)
          have he2 : l.bot.edge 0 = e := h2.1.symm.trans (hc.2.2.trans h2.2)
          have h0 : l.top.init = l.bot.init :=
            (eq_nilPath l.top.init).trans (l.start_eq ▸ (eq_nilPath l.bot.init).symm)
          exact path_init_lastEdge_inj h0 (he1.trans he2.symm))), mul_zero]
      · rfl
  jones_braid_right n b := gpa_jones_braid_right hPF n b
  jones_braid_left n b := gpa_jones_braid_left hPF n b
  jones_contract_right n b x := gpa_jones_contract_right hPF n b x
  jones_contract_left_true x := gpaBox_ext (congrFun (gpa_jones_contract_left_true hPF x))
  jones_contract_left_false x := gpaBox_ext (congrFun (gpa_jones_contract_left_false hPF x))

lemma isGraphPlanarAlgebra_mk (G : BipartiteMultigraph) (δ : ℝ) (μ : ∀ c, G.V c → ℝ)
    (hPF : IsPerronFrobenius G δ μ) :
    IsGraphPlanarAlgebra G δ μ (mkGraphPlanarAlgebra G δ μ hPF) :=
  ⟨rfl, fun n b => gpaBoxEquiv G n b, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-! ## Section 2: Group subfactor planar `*-algebra` `P(R^G ⊂ R) = P(K_{1,|G|})^G` -/

lemma gpaFullCapR_apply {G : BipartiteMultigraph} {δ : ℝ} {μ : ∀ c, G.V c → ℝ}
    (hPF : IsPerronFrobenius G δ μ) (b : Bool) :
    ∀ (n : ℕ) (x : GpaBox G n b) (u : G.V b),
      letI : DecidableEq (G.V b) := Classical.decEq _
      (fullCapR (mkGraphPlanarAlgebra G δ μ hPF) b n x).val (nilLoop u) =
        ∑ p : GraphPath G b n,
          if p.start = u then
            ((μ (parityShift b n) p.finish / μ b u : ℝ) : ℂ) * x.val ⟨p, p, rfl, rfl⟩
          else 0
  | 0, x, u => by
      classical
      change x.val (nilLoop u) = _
      rw [Finset.sum_eq_single (nilPath u)]
      · have hne : μ b u ≠ 0 := ne_of_gt (hPF.2.1 b u)
        have hst : (nilPath u).start = u := rfl
        have hfn : μ (parityShift b 0) (nilPath u).finish = μ b u := rfl
        rw [if_pos hst, hfn, div_self hne, Complex.ofReal_one, one_mul]; rfl
      · intro p _ hp; split_ifs with hs
        · exact False.elim (hp ((eq_nilPath p).trans (congrArg nilPath hs)))
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
  | n + 1, x, u => by
      classical
      change (fullCapR (mkGraphPlanarAlgebra G δ μ hPF) b n (gpaCapRMap G μ n b x)).val
        (nilLoop u) = _
      rw [gpaFullCapR_apply hPF b n (gpaCapRMap G μ n b x) u]
      have hstep : ∀ p₀ : GraphPath G b n,
          (if p₀.start = u then
            ((μ (parityShift b n) p₀.finish / μ b u : ℝ) : ℂ) *
              gpaCapR μ x.val ⟨p₀, p₀, rfl, rfl⟩
          else 0) =
          ∑ e : G.E,
            if he : p₀.start = u ∧ G.endpt (parityShift b n) e = p₀.finish then
              ((μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) e) /
                μ b u : ℝ) : ℂ) *
                x.val ⟨snocPath p₀ e he.2, snocPath p₀ e he.2, rfl, rfl⟩
            else 0 := fun p₀ => by
        by_cases hs : p₀.start = u
        · rw [if_pos hs, gpaCapR_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases he : G.endpt (parityShift b n) e = p₀.finish
          · rw [dif_pos he, dif_pos ⟨hs, he⟩, ← mul_assoc, ← Complex.ofReal_mul,
              div_mul_div_cancel₀' (ne_of_gt (hPF.2.1 _ p₀.finish))]; rfl
          · rw [dif_neg he, dif_neg (fun h => he h.2), mul_zero]
        · rw [if_neg hs]; symm
          refine Finset.sum_eq_zero fun e _ => dif_neg fun h => hs h.1
      refine (Finset.sum_congr rfl fun p₀ _ => hstep p₀).trans ?_
      rw [← Fintype.sum_prod_type',
        sum_dite_subtype (fun q : GraphPath G b n × G.E =>
          q.1.start = u ∧ G.endpt (parityShift b n) q.2 = q.1.finish)
          (fun q hq => ((μ (parityShift b (n + 1)) (G.endpt (parityShift b (n + 1)) q.2) /
            μ b u : ℝ) : ℂ) * x.val ⟨snocPath q.1 q.2 hq.2, snocPath q.1 q.2 hq.2, rfl, rfl⟩)]
      symm
      have hite : (∑ p : GraphPath G b (n + 1),
          if p.start = u then
            ((μ (parityShift b (n + 1)) p.finish / μ b u : ℝ) : ℂ) *
              x.val ⟨p, p, rfl, rfl⟩
          else 0) =
          ∑ p : { p : GraphPath G b (n + 1) // p.start = u },
            ((μ (parityShift b (n + 1)) p.1.finish / μ b u : ℝ) : ℂ) *
              x.val ⟨p.1, p.1, rfl, rfl⟩ :=
        sum_dite_subtype (fun p : GraphPath G b (n + 1) => p.start = u)
          (fun p _ => ((μ (parityShift b (n + 1)) p.finish / μ b u : ℝ) : ℂ) *
            x.val ⟨p, p, rfl, rfl⟩)
      rw [hite]
      refine Fintype.sum_equiv
        { toFun := fun p => ⟨(p.1.init, p.1.edge (Fin.last n)), p.2, p.1.inc_left (Fin.last n)⟩
          invFun := fun q => ⟨snocPath q.1.1 q.1.2 q.2.2,
            (snocPath_start q.1.1 q.1.2 q.2.2).trans q.2.1⟩
          left_inv := fun p => Subtype.ext (eq_snocPath p.1).symm
          right_inv := fun q => Subtype.ext (Prod.ext (snocPath_init q.1.1 q.1.2 q.2.2)
            (snocPath_lastEdge q.1.1 q.1.2 q.2.2)) }
        _ _ fun p => by
          have hf : p.1.finish =
              G.endpt (parityShift b (n + 1)) (p.1.edge (Fin.last n)) :=
            (p.1.inc_right (Fin.last n)).symm
          have hpe : snocPath p.1.init (p.1.edge (Fin.last n)) (p.1.inc_left (Fin.last n)) =
              p.1 := (eq_snocPath p.1).symm
          exact congrArg₂ (· * ·)
            (congrArg (fun v => ((μ (parityShift b (n + 1)) v / μ b u : ℝ) : ℂ)) hf)
            (congrArg x.val (graphLoop_ext hpe.symm hpe.symm))

lemma gpaFullCapR_trace {G : BipartiteMultigraph} {δ : ℝ} {μ : ∀ c, G.V c → ℝ}
    (hPF : IsPerronFrobenius G δ μ) (b : Bool) (n : ℕ) (x y : GpaBox G n b) :
    fullCapR (mkGraphPlanarAlgebra G δ μ hPF) b n (x * y) =
      fullCapR (mkGraphPlanarAlgebra G δ μ hPF) b n (y * x) :=
  gpaBox_ext fun l => by
    classical
    rw [eq_nilLoop l, gpaFullCapR_apply hPF, gpaFullCapR_apply hPF]
    set u := l.top.start
    trans ∑ p : GraphPath G b n, ∑ q : GraphPath G b n,
      if h : p.start = u ∧ q.start = u ∧ p.finish = q.finish then
        ((μ (parityShift b n) p.finish / μ b u : ℝ) : ℂ) *
          (x.val ⟨p, q, h.1.trans h.2.1.symm, h.2.2⟩ *
            y.val ⟨q, p, h.2.1.trans h.1.symm, h.2.2.symm⟩)
      else 0
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.start = u
      · rw [if_pos hp]; change _ * gpaMul x.val y.val _ = _
        rw [gpaMul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : p.start = q.start ∧ p.finish = q.finish
        · rw [dif_pos hq, dif_pos ⟨hp, hq.1.symm.trans hp, hq.2⟩]
        · rw [dif_neg hq, dif_neg (fun h => hq ⟨h.1.trans h.2.1.symm, h.2.2⟩), mul_zero]
      · rw [if_neg hp]; symm
        exact Finset.sum_eq_zero fun q _ => dif_neg fun h => hp h.1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q.start = u
      · rw [if_pos hq]; change _ = _ * gpaMul y.val x.val _
        rw [gpaMul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : q.start = p.start ∧ q.finish = p.finish
        · rw [dif_pos hp, dif_pos ⟨hp.1.symm.trans hq, hq, hp.2.symm⟩,
            congrArg (μ (parityShift b n)) hp.2, mul_comm (x.val _) (y.val _)]
        · rw [dif_neg hp, dif_neg (fun h => hp ⟨h.2.1.trans h.1.symm, h.2.2.symm⟩), mul_zero]
      · rw [if_neg hq]
        exact Finset.sum_eq_zero fun p _ => dif_neg fun h => hq h.2.1

/-- Jones's spin-model bipartite graph `K_{1, |G|}` with `V true = PUnit` and `V false = G`. -/
abbrev spinGraph (G : Type) [Fintype G] : BipartiteMultigraph where
  V b := Bool.rec G PUnit b
  finV b := Bool.rec inferInstance inferInstance b
  E := G
  finE := inferInstance
  src _ := PUnit.unit
  dst g := g

noncomputable def spinDelta (G : Type) [Fintype G] : ℝ :=
  Real.sqrt (Fintype.card G : ℝ)

noncomputable def spinMu (G : Type) [Fintype G] : ∀ b, (spinGraph G).V b → ℝ
  | true, _ => spinDelta G
  | false, _ => 1

lemma spinDelta_pos (G : Type) [Group G] [Fintype G] : 0 < spinDelta G :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

lemma spinDelta_sq (G : Type) [Fintype G] :
    spinDelta G * spinDelta G = (Fintype.card G : ℝ) :=
  Real.mul_self_sqrt (Nat.cast_nonneg _)

lemma spinPF (G : Type) [Group G] [Fintype G] :
    IsPerronFrobenius (spinGraph G) (spinDelta G) (spinMu G) := by
  refine ⟨spinDelta_pos G, fun b v => by cases b; exact one_pos; exact spinDelta_pos G,
    fun u => ?_, fun w => ?_⟩
  · classical
    rw [finsum_eq_sum_of_fintype]
    have h1 : ∀ e : (spinGraph G).E,
        (∑ᶠ _ : (spinGraph G).src e = u, spinMu G false ((spinGraph G).dst e)) = 1 := fun e => by
      have hsu : (spinGraph G).src e = u := Subsingleton.elim _ _
      rw [finsum_prop, dif_pos hsu]; rfl
    rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    exact (spinDelta_sq G).symm
  · classical
    rw [finsum_eq_sum_of_fintype]
    have h1 : ∀ e : G,
        (∑ᶠ _ : (spinGraph G).dst e = w, spinMu G true ((spinGraph G).src e)) =
          if e = w then spinDelta G else 0 := fun e => by
      rw [finsum_prop]; rfl
    change (∑ e : G, _) = spinDelta G * 1
    rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_ite_eq', if_pos (Finset.mem_univ w)]
    exact (mul_one _).symm

def spinActV {G : Type} [Group G] [Fintype G] (g : G) :
    ∀ c, (spinGraph G).V c → (spinGraph G).V c
  | true, u => u
  | false, x => g * x

lemma spinActV_one {G : Type} [Group G] [Fintype G] (c : Bool) (v : (spinGraph G).V c) :
    spinActV (1 : G) c v = v := by
  cases c
  · exact one_mul (v : G)
  · rfl

lemma spinActV_mul {G : Type} [Group G] [Fintype G] (g h : G) (c : Bool)
    (v : (spinGraph G).V c) :
    spinActV (g * h) c v = spinActV g c (spinActV h c v) := by
  cases c
  · exact mul_assoc g h (v : G)
  · rfl

lemma spinActV_inj {G : Type} [Group G] [Fintype G] (g : G) (c : Bool) :
    Function.Injective (spinActV g c) := fun v₁ v₂ h => by
  have h' := congrArg (spinActV g⁻¹ c) h
  rwa [← spinActV_mul, ← spinActV_mul, inv_mul_cancel, spinActV_one, spinActV_one] at h'

lemma spinAct_endpt {G : Type} [Group G] [Fintype G] (g : G) (c : Bool) (e : G) :
    (spinGraph G).endpt c (g * e) = spinActV g c ((spinGraph G).endpt c e) := by
  cases c
  · rfl
  · rfl

lemma spinMu_act {G : Type} [Group G] [Fintype G] (g : G) (c : Bool) (v : (spinGraph G).V c) :
    spinMu G c (spinActV g c v) = spinMu G c v := by
  cases c <;> rfl

def actPath {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ} (g : G)
    (p : GraphPath (spinGraph G) b n) : GraphPath (spinGraph G) b n where
  vert k := spinActV g (parityShift b k.1) (p.vert k)
  edge i := g * p.edge i
  inc_left i := (spinAct_endpt g _ _).trans (congrArg _ (p.inc_left i))
  inc_right i := (spinAct_endpt g _ _).trans (congrArg _ (p.inc_right i))

lemma actPath_one {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ}
    (p : GraphPath (spinGraph G) b n) : actPath (1 : G) p = p :=
  graphPath_ext (funext fun _ => spinActV_one _ _) (funext fun i => one_mul (p.edge i : G))

lemma actPath_mul {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ} (g h : G)
    (p : GraphPath (spinGraph G) b n) : actPath (g * h) p = actPath g (actPath h p) :=
  graphPath_ext (funext fun _ => spinActV_mul g h _ _)
    (funext fun i => mul_assoc g h (p.edge i : G))

def actPathEquiv {G : Type} [Group G] [Fintype G] (b : Bool) (n : ℕ) (g : G) :
    GraphPath (spinGraph G) b n ≃ GraphPath (spinGraph G) b n where
  toFun := actPath g
  invFun := actPath g⁻¹
  left_inv p := (actPath_mul g⁻¹ g p).symm.trans ((inv_mul_cancel g).symm ▸ actPath_one p)
  right_inv p := (actPath_mul g g⁻¹ p).symm.trans ((mul_inv_cancel g).symm ▸ actPath_one p)

lemma actPath_init {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ} (g : G)
    (p : GraphPath (spinGraph G) b (n + 1)) : (actPath g p).init = actPath g p.init := rfl

lemma actPath_tail {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ} (g : G)
    (p : GraphPath (spinGraph G) (!b) (n + 1)) : (actPath g p).tail = actPath g p.tail := by
  cases b <;> rfl

lemma actPath_snoc {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ} (g : G)
    (p : GraphPath (spinGraph G) b n) (e : G)
    (he : (spinGraph G).endpt (parityShift b n) e = p.finish) :
    actPath g (snocPath p e he) = snocPath (actPath g p) (g * e)
      ((spinAct_endpt g _ e).trans (congrArg _ he)) :=
  path_init_lastEdge_inj
    ((actPath_init g _).trans ((congrArg (actPath g) (snocPath_init p e he)).trans
      (snocPath_init (actPath g p) (g * e) _).symm))
    ((congrArg (fun x : G => g * x) (snocPath_lastEdge p e he)).trans
      (snocPath_lastEdge (actPath g p) (g * e) _).symm)

lemma actPath_cons {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ} (g : G)
    (e : G) (p : GraphPath (spinGraph G) b n)
    (he : (spinGraph G).endpt b e = p.start) :
    actPath g (consPath e p he) = consPath (g * e) (actPath g p)
      ((spinAct_endpt g b e).trans (congrArg _ he)) :=
  path_firstEdge_tail_inj
    ((congrArg (fun x : G => g * x) (consPath_firstEdge e p he)).trans
      (consPath_firstEdge (g * e) (actPath g p) _).symm)
    ((actPath_tail g _).trans ((congrArg (actPath g) (consPath_tail e p he)).trans
      (consPath_tail (g * e) (actPath g p) _).symm))

lemma actPath_free {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ} {g : G}
    {p : GraphPath (spinGraph G) b (n + 1)} (h : actPath g p = p) : g = 1 :=
  mul_right_cancel (b := p.edge 0)
    ((congrArg (fun q => q.edge 0) h).trans (one_mul (p.edge 0)).symm)

def actLoop {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ} (g : G)
    (l : GraphLoop (spinGraph G) b n) : GraphLoop (spinGraph G) b n where
  top := actPath g l.top
  bot := actPath g l.bot
  start_eq := congrArg (spinActV g b) l.start_eq
  finish_eq := congrArg (spinActV g (parityShift b n)) l.finish_eq

lemma actLoop_one {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ}
    (l : GraphLoop (spinGraph G) b n) : actLoop (1 : G) l = l :=
  graphLoop_ext (actPath_one l.top) (actPath_one l.bot)

lemma actLoop_mul {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ} (g h : G)
    (l : GraphLoop (spinGraph G) b n) : actLoop (g * h) l = actLoop g (actLoop h l) :=
  graphLoop_ext (actPath_mul g h l.top) (actPath_mul g h l.bot)

lemma actLoop_free {G : Type} [Group G] [Fintype G] {b : Bool} {n : ℕ} {g : G}
    {l : GraphLoop (spinGraph G) b (n + 1)} (h : actLoop g l = l) : g = 1 :=
  actPath_free (congrArg GraphLoop.top h)

def IsGInv {G : Type} [Group G] [Fintype G] {n : ℕ} {b : Bool}
    (f : GraphBox (spinGraph G) n b) : Prop :=
  ∀ (g : G) (l : GraphLoop (spinGraph G) b n), f (actLoop g l) = f l

lemma isGInv_one {G : Type} [Group G] [Fintype G] (n : ℕ) (b : Bool) :
    IsGInv (G := G) (n := n) (b := b) gpaOne := fun g l => by
  classical
  rw [gpaOne_apply, gpaOne_apply]
  exact if_congr (actPathEquiv b n g).injective.eq_iff rfl rfl

lemma isGInv_mul {G : Type} [Group G] [Fintype G] {n : ℕ} {b : Bool}
    {f₁ f₂ : GraphBox (spinGraph G) n b} (h₁ : IsGInv f₁) (h₂ : IsGInv f₂) :
    IsGInv (gpaMul f₁ f₂) := fun g l => by
  classical
  rw [gpaMul_apply, gpaMul_apply]
  rw [← Equiv.sum_comp (actPathEquiv b n g)]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : l.top.start = m.start ∧ l.top.finish = m.finish
  · have hm' : (actLoop g l).top.start = (actPath g m).start ∧
        (actLoop g l).top.finish = (actPath g m).finish :=
      ⟨congrArg (spinActV g b) hm.1, congrArg (spinActV g (parityShift b n)) hm.2⟩
    change (if h : (actLoop g l).top.start = (actPath g m).start ∧
        (actLoop g l).top.finish = (actPath g m).finish then _ else 0) = _
    rw [dif_pos hm', dif_pos hm,
      ← h₁ g ⟨l.top, m, hm.1, hm.2⟩,
      ← h₂ g ⟨m, l.bot, hm.1.symm.trans l.start_eq, hm.2.symm.trans l.finish_eq⟩]; rfl
  · have hm' : ¬((actLoop g l).top.start = (actPath g m).start ∧
        (actLoop g l).top.finish = (actPath g m).finish) := fun h =>
      hm ⟨spinActV_inj g b h.1, spinActV_inj g _ h.2⟩
    change (if h : (actLoop g l).top.start = (actPath g m).start ∧
        (actLoop g l).top.finish = (actPath g m).finish then _ else 0) = _
    rw [dif_neg hm', dif_neg hm]

lemma isGInv_star {G : Type} [Group G] [Fintype G] {n : ℕ} {b : Bool}
    {f : GraphBox (spinGraph G) n b} (hf : IsGInv f) : IsGInv (gpaStar f) := fun g l =>
  congrArg star (hf g ⟨l.bot, l.top, l.start_eq.symm, l.finish_eq.symm⟩)

lemma isGInv_inclR {G : Type} [Group G] [Fintype G] {n : ℕ} {b : Bool}
    {f : GraphBox (spinGraph G) n b} (hf : IsGInv f) : IsGInv (gpaInclR f) := fun g l => by
  classical
  rw [gpaInclR_apply, gpaInclR_apply]
  by_cases he : l.top.edge (Fin.last n) = l.bot.edge (Fin.last n)
  · have he' : (actLoop g l).top.edge (Fin.last n) = (actLoop g l).bot.edge (Fin.last n) :=
      congrArg (fun x : G => g * x) he
    rw [dif_pos he', dif_pos he]; exact hf g ⟨l.top.init, l.bot.init, l.start_eq, _⟩
  · have he' : (actLoop g l).top.edge (Fin.last n) ≠ (actLoop g l).bot.edge (Fin.last n) :=
      fun h => he (mul_left_cancel (a := g) h)
    rw [dif_neg he', dif_neg he]

lemma isGInv_inclL {G : Type} [Group G] [Fintype G] {n : ℕ} {b : Bool}
    {f : GraphBox (spinGraph G) n b} (hf : IsGInv f) : IsGInv (gpaInclL f) := fun g l => by
  classical
  rw [gpaInclL_apply, gpaInclL_apply]
  by_cases he : l.top.edge 0 = l.bot.edge 0
  · have he' : (actLoop g l).top.edge 0 = (actLoop g l).bot.edge 0 :=
      congrArg (fun x : G => g * x) he
    cases b
    · rw [dif_pos he', dif_pos he]; exact hf g ⟨l.top.tail, l.bot.tail, _, l.finish_eq⟩
    · rw [dif_pos he', dif_pos he]; exact hf g ⟨l.top.tail, l.bot.tail, _, l.finish_eq⟩
  · have he' : (actLoop g l).top.edge 0 ≠ (actLoop g l).bot.edge 0 :=
      fun h => he (mul_left_cancel (a := g) h)
    rw [dif_neg he', dif_neg he]

lemma isGInv_capR {G : Type} [Group G] [Fintype G] {n : ℕ} {b : Bool}
    {f : GraphBox (spinGraph G) (n + 1) b} (hf : IsGInv f) :
    IsGInv (gpaCapR (spinMu G) f) := fun g l => by
  classical
  rw [gpaCapR_apply, gpaCapR_apply, ← Equiv.sum_comp (Equiv.mulLeft g : G ≃ (spinGraph G).E)]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : (spinGraph G).endpt (parityShift b n) e = l.top.finish
  · have he' : (spinGraph G).endpt (parityShift b n) (g * e) = (actLoop g l).top.finish :=
      (spinAct_endpt g _ e).trans (congrArg _ he)
    have hml : (Equiv.mulLeft g : G ≃ (spinGraph G).E) e = g * e := rfl
    rw [hml, dif_pos he', dif_pos he, spinAct_endpt, spinMu_act]
    have hmu : spinMu G (parityShift b n) (actLoop g l).top.finish =
        spinMu G (parityShift b n) l.top.finish := spinMu_act g _ l.top.finish
    rw [hmu, ← hf g (snocLoop l e he)]
    congr 2; exact graphLoop_ext (actPath_snoc g l.top e he).symm
      (actPath_snoc g l.bot e (he.trans l.finish_eq)).symm
  · have he' : (spinGraph G).endpt (parityShift b n) (g * e) ≠ (actLoop g l).top.finish :=
      fun h => he (spinActV_inj g _ ((spinAct_endpt g _ e).symm.trans h))
    have hml : (Equiv.mulLeft g : G ≃ (spinGraph G).E) e = g * e := rfl
    rw [hml, dif_neg he', dif_neg he]

lemma isGInv_capL {G : Type} [Group G] [Fintype G] {n : ℕ} {b : Bool}
    {f : GraphBox (spinGraph G) (n + 1) (!b)} (hf : IsGInv f) :
    IsGInv (gpaCapL (spinMu G) f) := fun g l => by
  classical
  rw [gpaCapL_apply, gpaCapL_apply, ← Equiv.sum_comp (Equiv.mulLeft g : G ≃ (spinGraph G).E)]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : (spinGraph G).endpt b e = l.top.start
  · have he' : (spinGraph G).endpt b (g * e) = (actLoop g l).top.start :=
      (spinAct_endpt g b e).trans (congrArg _ he)
    have hml : (Equiv.mulLeft g : G ≃ (spinGraph G).E) e = g * e := rfl
    rw [hml, dif_pos he', dif_pos he, spinAct_endpt, spinMu_act]
    have hmu : spinMu G b (actLoop g l).top.start = spinMu G b l.top.start :=
      spinMu_act g b l.top.start
    rw [hmu, ← hf g (consLoop e l he)]
    congr 2; exact graphLoop_ext (actPath_cons g e l.top he).symm
      (actPath_cons g e l.bot (he.trans l.start_eq)).symm
  · have he' : (spinGraph G).endpt b (g * e) ≠ (actLoop g l).top.start :=
      fun h => he (spinActV_inj g b ((spinAct_endpt g b e).symm.trans h))
    have hml : (Equiv.mulLeft g : G ≃ (spinGraph G).E) e = g * e := rfl
    rw [hml, dif_neg he', dif_neg he]

lemma isGInv_jones {G : Type} [Group G] [Fintype G] (n : ℕ) (b : Bool) :
    IsGInv (gpaJones (spinMu G) n b) := fun g l => by
  classical
  rw [gpaJones_apply, gpaJones_apply]
  have hiff : ((actLoop g l).top.init.init = (actLoop g l).bot.init.init ∧
      (actLoop g l).top.edge (Fin.last (n + 1)) = (actLoop g l).top.init.edge (Fin.last n) ∧
      (actLoop g l).bot.edge (Fin.last (n + 1)) = (actLoop g l).bot.init.edge (Fin.last n)) ↔
      (l.top.init.init = l.bot.init.init ∧
      l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
      l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n)) :=
    ⟨fun h => ⟨(actPathEquiv b n g).injective h.1,
      mul_left_cancel (a := g) h.2.1, mul_left_cancel (a := g) h.2.2⟩,
     fun h => ⟨congrArg (actPath g) h.1,
       congrArg (fun x : G => g * x) h.2.1, congrArg (fun x : G => g * x) h.2.2⟩⟩
  by_cases h : l.top.init.init = l.bot.init.init ∧
      l.top.edge (Fin.last (n + 1)) = l.top.init.edge (Fin.last n) ∧
      l.bot.edge (Fin.last (n + 1)) = l.bot.init.edge (Fin.last n)
  · rw [if_pos (hiff.mpr h), if_pos h]
    have h1 := spinMu_act g (parityShift b (n + 1)) l.top.init.finish
    have h2 := spinMu_act g (parityShift b (n + 1)) l.bot.init.finish
    have h3 := spinMu_act g (parityShift b n) l.top.init.init.finish
    exact congrArg Complex.ofReal
      (congrArg₂ (· / ·) (congrArg Real.sqrt (congrArg₂ (· * ·) h1 h2)) h3)
  · rw [if_neg (mt hiff.mp h), if_neg h]

noncomputable def spinInvSubalg (G : Type) [Group G] [Fintype G] (n : ℕ) (b : Bool) :
    StarSubalgebra ℂ (GpaBox (spinGraph G) n b) where
  carrier := { x | IsGInv x.val }
  mul_mem' := isGInv_mul
  one_mem' := isGInv_one n b
  add_mem' ha hb g l := congrArg₂ (· + ·) (ha g l) (hb g l)
  zero_mem' _ _ := rfl
  algebraMap_mem' c g l := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact congrArg (c * ·) (isGInv_one n b g l)
  star_mem' := isGInv_star

abbrev InvBox (G : Type) [Group G] [Fintype G] (n : ℕ) (b : Bool) : Type :=
  spinInvSubalg G n b

/-- The `G`-fixed-point planar `*-algebra` `P(R^G ⊂ R) = P(K_{1,|G|})^G`. -/
noncomputable def groupSubfactorPA (G : Type) [Group G] [Fintype G] :
    ShadedPlanarStarAlgebra :=
  let Q := mkGraphPlanarAlgebra (spinGraph G) (spinDelta G) (spinMu G) (spinPF G)
  { modulus := spinDelta G
    modulus_pos := spinDelta_pos G
    box := fun n b => InvBox G n b
    ring := fun _ _ => inferInstance
    algebra := fun _ _ => inferInstance
    finDim := fun n b =>
      inferInstanceAs (FiniteDimensional ℂ (spinInvSubalg G n b).toSubmodule)
    starRing := fun _ _ => inferInstance
    starModule := fun _ _ => inferInstance
    cstar_pos := fun _ _ x hx =>
      Subtype.ext (gpa_cstar_pos x.1 (congrArg Subtype.val hx))
    inclR := fun n b =>
      { toFun := fun x => ⟨gpaInclRHom (spinGraph G) n b x.1, isGInv_inclR x.2⟩
        map_one' := Subtype.ext (gpaInclRHom (spinGraph G) n b).map_one'
        map_mul' := fun x y => Subtype.ext ((gpaInclRHom (spinGraph G) n b).map_mul' x.1 y.1)
        map_zero' := Subtype.ext (gpaInclRHom (spinGraph G) n b).map_zero'
        map_add' := fun x y => Subtype.ext ((gpaInclRHom (spinGraph G) n b).map_add' x.1 y.1)
        commutes' := fun c => Subtype.ext ((gpaInclRHom (spinGraph G) n b).commutes' c)
        map_star' := fun x => Subtype.ext ((gpaInclRHom (spinGraph G) n b).map_star' x.1) }
    inclL := fun n b =>
      { toFun := fun x => ⟨gpaInclLHom (spinGraph G) n b x.1, isGInv_inclL x.2⟩
        map_one' := Subtype.ext (gpaInclLHom (spinGraph G) n b).map_one'
        map_mul' := fun x y => Subtype.ext ((gpaInclLHom (spinGraph G) n b).map_mul' x.1 y.1)
        map_zero' := Subtype.ext (gpaInclLHom (spinGraph G) n b).map_zero'
        map_add' := fun x y => Subtype.ext ((gpaInclLHom (spinGraph G) n b).map_add' x.1 y.1)
        commutes' := fun c => Subtype.ext ((gpaInclLHom (spinGraph G) n b).commutes' c)
        map_star' := fun x => Subtype.ext ((gpaInclLHom (spinGraph G) n b).map_star' x.1) }
    capR := fun n b =>
      { toFun := fun x => ⟨gpaCapRMap (spinGraph G) (spinMu G) n b x.1, isGInv_capR x.2⟩
        map_add' := fun x y =>
          Subtype.ext ((gpaCapRMap (spinGraph G) (spinMu G) n b).map_add' x.1 y.1)
        map_smul' := fun c x =>
          Subtype.ext ((gpaCapRMap (spinGraph G) (spinMu G) n b).map_smul' c x.1) }
    capL := fun n b =>
      { toFun := fun x => ⟨gpaCapLMap (spinGraph G) (spinMu G) n b x.1, isGInv_capL x.2⟩
        map_add' := fun x y =>
          Subtype.ext ((gpaCapLMap (spinGraph G) (spinMu G) n b).map_add' x.1 y.1)
        map_smul' := fun c x =>
          Subtype.ext ((gpaCapLMap (spinGraph G) (spinMu G) n b).map_smul' c x.1) }
    jones := fun n b => ⟨⟨gpaJones (spinMu G) n b⟩, isGInv_jones n b⟩
    capR_star := fun n b x => Subtype.ext (Q.capR_star n b x.1)
    capL_star := fun n b x => Subtype.ext (Q.capL_star n b x.1)
    capR_one := fun n b => Subtype.ext (Q.capR_one n b)
    capL_one := fun n b => Subtype.ext (Q.capL_one n b)
    capR_mul_left := fun n b a x => Subtype.ext (Q.capR_mul_left n b a.1 x.1)
    capR_mul_right := fun n b x a => Subtype.ext (Q.capR_mul_right n b x.1 a.1)
    capL_mul_left := fun n b a x => Subtype.ext (Q.capL_mul_left n b a.1 x.1)
    capL_mul_right := fun n b x a => Subtype.ext (Q.capL_mul_right n b x.1 a.1)
    inclR_inclL := fun n b x => Subtype.ext (Q.inclR_inclL n b x.1)
    capR_capL := fun n b x => Subtype.ext (Q.capR_capL n b x.1)
    capR_inclL := fun n b x => Subtype.ext (Q.capR_inclL n b x.1)
    capL_inclR := fun n b x => Subtype.ext (Q.capL_inclR n b x.1)
    jones_star := fun n b => Subtype.ext (Q.jones_star n b)
    jones_sq := fun n b => Subtype.ext (Q.jones_sq n b)
    inclL_jones := fun n b => Subtype.ext (Q.inclL_jones n b)
    jones_comm := fun n b x => Subtype.ext (Q.jones_comm n b x.1)
    capR_jones := fun n b => Subtype.ext (Q.capR_jones n b)
    capL_jones_zero := fun b => Subtype.ext (Q.capL_jones_zero b)
    jones_braid_right := fun n b => Subtype.ext (Q.jones_braid_right n b)
    jones_braid_left := fun n b => Subtype.ext (Q.jones_braid_left n b)
    jones_contract_right := fun n b x => Subtype.ext (Q.jones_contract_right n b x.1)
    jones_contract_left_true := fun x => Subtype.ext (Q.jones_contract_left_true x.1)
    jones_contract_left_false := fun x => Subtype.ext (Q.jones_contract_left_false x.1) }

/-! ### Verification of `IsKacSubfactorPlanarAlgebra (MonoidAlgebra ℂ G) (groupSubfactorPA G)` -/

section GroupSubfactor

variable (G : Type) [Group G] [Fintype G]

noncomputable abbrev maCoeff {H : Type} (a : MonoidAlgebra ℂ H) (g : H) : ℂ :=
  MonoidAlgebra.coeff a g

lemma maCoeff_add {H : Type} (a b : MonoidAlgebra ℂ H) (g : H) :
    maCoeff (a + b) g = maCoeff a g + maCoeff b g := rfl

lemma maCoeff_smul {H : Type} (c : ℂ) (a : MonoidAlgebra ℂ H) (g : H) :
    maCoeff (c • a) g = c * maCoeff a g := rfl

lemma maCoeff_sum {H ι : Type} (s : Finset ι) (f : ι → MonoidAlgebra ℂ H) (g : H) :
    maCoeff (∑ i ∈ s, f i) g = ∑ i ∈ s, maCoeff (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, maCoeff_add, ih]

lemma maCoeff_single {H : Type} [DecidableEq H] (g k : H) (c : ℂ) :
    maCoeff (MonoidAlgebra.single g c) k = if g = k then c else 0 :=
  Finsupp.single_apply

lemma maSingle_sum {H ι : Type} (s : Finset ι) (g : H) (f : ι → ℂ) :
    MonoidAlgebra.single g (∑ i ∈ s, f i) = ∑ i ∈ s, MonoidAlgebra.single g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact MonoidAlgebra.single_zero g
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.single_add, ih]

lemma monoidAlg_ext {H : Type} {a b : MonoidAlgebra ℂ H}
    (h : ∀ g : H, maCoeff a g = maCoeff b g) : a = b :=
  by ext g; exact h g

noncomputable instance instGroupAlgStarRing (H : Type) [Group H] [Fintype H] :
    StarRing (MonoidAlgebra ℂ H) where
  star a := ∑ g : H, MonoidAlgebra.single g⁻¹ (star (maCoeff a g))
  star_involutive a := by
    classical
    refine monoidAlg_ext fun k => ?_
    simp only [maCoeff_sum, maCoeff_single]
    have h1 : ∀ g : H,
        (if g⁻¹ = k then star (∑ x : H, if x⁻¹ = g then star (maCoeff a x) else 0) else 0) =
        if g = k⁻¹ then maCoeff a k else 0 := fun g => by
      by_cases hg : g = k⁻¹
      · subst hg; rw [inv_inv, if_pos rfl, if_pos rfl, Finset.sum_eq_single k]
        · rw [if_pos rfl, star_star]
        · intro x _ hx; exact if_neg fun h => hx (inv_injective h)
        · intro hm; exact False.elim (hm (Finset.mem_univ k))
      · rw [if_neg (fun h => hg (by rw [← h, inv_inv])), if_neg hg]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  star_add a b := by
    simp only [maCoeff_add, star_add, MonoidAlgebra.single_add, Finset.sum_add_distrib]
  star_mul a b := by
    classical
    have hexp : ∀ x : MonoidAlgebra ℂ H, x = ∑ g : H, MonoidAlgebra.single g (maCoeff x g) :=
      fun x => monoidAlg_ext fun k => by
        simp only [maCoeff_sum, maCoeff_single, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hst : ∀ (g : H) (c : ℂ),
        (∑ x : H, MonoidAlgebra.single x⁻¹ (star (maCoeff (MonoidAlgebra.single g c) x))) =
          MonoidAlgebra.single g⁻¹ (star c) := fun g c => by
      rw [Finset.sum_eq_single g]
      · rw [maCoeff_single, if_pos rfl]
      · intro x _ hx; rw [maCoeff_single, if_neg hx.symm, star_zero, MonoidAlgebra.single_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ g))
    change (∑ x : H, MonoidAlgebra.single x⁻¹ (star (maCoeff (a * b) x))) =
      (∑ h : H, MonoidAlgebra.single h⁻¹ (star (maCoeff b h))) *
        (∑ g : H, MonoidAlgebra.single g⁻¹ (star (maCoeff a g)))
    have hlhs : (∑ x : H, MonoidAlgebra.single x⁻¹ (star (maCoeff (a * b) x))) =
        ∑ g : H, ∑ h : H,
          MonoidAlgebra.single (g * h)⁻¹ (star (maCoeff a g * maCoeff b h)) := by
      conv_lhs => rw [hexp a, hexp b, Finset.sum_mul]
      simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, maCoeff_sum, star_sum,
        maSingle_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun h _ => hst (g * h) (maCoeff a g * maCoeff b h)
    rw [hlhs, Finset.sum_mul]
    simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
    rw [star_mul', mul_inv_rev, mul_comm (star (maCoeff a _))]

lemma groupAlg_star_single {H : Type} [Group H] [Fintype H] (g : H) (c : ℂ) :
    star (MonoidAlgebra.single g c : MonoidAlgebra ℂ H) = MonoidAlgebra.single g⁻¹ (star c) := by
  classical
  change (∑ x : H, MonoidAlgebra.single x⁻¹ (star (maCoeff (MonoidAlgebra.single g c) x))) = _
  rw [Finset.sum_eq_single g]
  · rw [maCoeff_single, if_pos rfl]
  · intro x _ hx; rw [maCoeff_single, if_neg hx.symm, star_zero, MonoidAlgebra.single_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ g))

lemma maCoeff_star {H : Type} [Group H] [Fintype H] (a : MonoidAlgebra ℂ H) (g : H) :
    maCoeff (star a) g = star (maCoeff a g⁻¹) := by
  classical
  change maCoeff (∑ x : H, MonoidAlgebra.single x⁻¹ (star (maCoeff a x))) g = _
  rw [maCoeff_sum, Finset.sum_eq_single g⁻¹]
  · rw [maCoeff_single, inv_inv, if_pos rfl]
  · intro x _ hx; rw [maCoeff_single, if_neg (fun h => hx (by rw [← h, inv_inv]))]
  · intro hm; exact False.elim (hm (Finset.mem_univ g⁻¹))

instance instGroupAlgStarModule (H : Type) [Group H] [Fintype H] :
    StarModule ℂ (MonoidAlgebra ℂ H) where
  star_smul c a := by
    classical
    refine monoidAlg_ext fun k => ?_
    rw [maCoeff_star, maCoeff_smul, maCoeff_smul, maCoeff_star, star_mul']

omit [Group G] in
noncomputable def monoidAlgEquivFun : MonoidAlgebra ℂ G ≃ₗ[ℂ] (G → ℂ) where
  toFun a g := maCoeff a g
  invFun f := ∑ g : G, MonoidAlgebra.single g (f g)
  left_inv a := by
    classical
    refine monoidAlg_ext fun k => ?_
    simp only [maCoeff_sum, maCoeff_single, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  right_inv f := by
    classical
    funext k
    simp only [maCoeff_sum, maCoeff_single, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  map_add' _ _ := rfl
  map_smul' _ _ := by rfl

omit [Group G] in
lemma finrank_monoidAlgebra : Module.finrank ℂ (MonoidAlgebra ℂ G) = Fintype.card G :=
  (LinearEquiv.finrank_eq (monoidAlgEquivFun G)).trans (Module.finrank_pi (R := ℂ))

noncomputable instance instFinDimMonoidAlg : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
  LinearEquiv.finiteDimensional (monoidAlgEquivFun G).symm

lemma monoidAlgebra_eq_sum (a : MonoidAlgebra ℂ G) :
    a = ∑ g : G, maCoeff a g • MonoidAlgebra.single g (1 : ℂ) := by
  classical
  refine monoidAlg_ext fun k => ?_
  simp only [maCoeff_sum, maCoeff_smul, maCoeff_single, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Setoid of `G`-orbits on `GraphLoop (spinGraph G) b n`. -/
def spinLoopSetoid (n : ℕ) (b : Bool) : Setoid (GraphLoop (spinGraph G) b n) where
  r l₁ l₂ := ∃ g : G, actLoop g l₁ = l₂
  iseqv :=
    { refl := fun l => ⟨1, actLoop_one l⟩
      symm := fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← actLoop_mul, inv_mul_cancel, actLoop_one]⟩
      trans := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by rw [actLoop_mul, h₁, h₂]⟩ }

noncomputable def invBoxEquivQuot (n : ℕ) (b : Bool) :
    InvBox G n b ≃ₗ[ℂ] (Quotient (spinLoopSetoid G n b) → ℂ) where
  toFun x := Quotient.lift x.1.val (fun l₁ _ h => by
    obtain ⟨g, rfl⟩ := h; exact (x.2 g l₁).symm)
  invFun f := ⟨⟨fun l => f (Quotient.mk (spinLoopSetoid G n b) l)⟩,
    fun g l => congrArg f (@Quotient.sound _ (spinLoopSetoid G n b) _ _ ⟨g, rfl⟩).symm⟩
  left_inv _ := Subtype.ext (gpaBox_ext fun _ => rfl)
  right_inv f := funext fun q => Quotient.inductionOn q fun _ => rfl
  map_add' _ _ := funext fun q => Quotient.inductionOn q fun _ => rfl
  map_smul' _ _ := funext fun q => Quotient.inductionOn q fun _ => rfl

lemma finrank_invBox_zero (b : Bool) : Module.finrank ℂ (InvBox G 0 b) = 1 := by
  classical
  let _ : Fintype (Quotient (spinLoopSetoid G 0 b)) := Quotient.fintype _
  rw [LinearEquiv.finrank_eq (invBoxEquivQuot G 0 b), Module.finrank_pi (R := ℂ)]
  have hsub : Subsingleton (Quotient (spinLoopSetoid G 0 b)) :=
    ⟨fun q₁ q₂ => Quotient.inductionOn₂ q₁ q₂ fun l₁ l₂ => Quotient.sound (by
      rw [eq_nilLoop l₁, eq_nilLoop l₂]
      cases b
      · refine ⟨l₂.top.start * (l₁.top.start)⁻¹, ?_⟩
        have hp : nilPath (l₂.top.start * (l₁.top.start)⁻¹ * l₁.top.start) =
            nilPath l₂.top.start := congrArg nilPath (inv_mul_cancel_right _ _)
        exact graphLoop_ext ((eq_nilPath _).trans hp) ((eq_nilPath _).trans hp)
      · exact ⟨1, graphLoop_ext (eq_nilPath _) (eq_nilPath _)⟩)⟩
  have hne : Nonempty (Quotient (spinLoopSetoid G 0 b)) :=
    ⟨Quotient.mk _ (nilLoop (by cases b; exact (1 : G); exact PUnit.unit))⟩
  let _ : Unique (Quotient (spinLoopSetoid G 0 b)) :=
    { default := Classical.choice hne, uniq := fun x => hsub.elim x _ }
  exact Fintype.card_unique

lemma invBox_zero_eq_smul_one {b : Bool} (x : InvBox G 0 b) (u : (spinGraph G).V b) :
    x = x.1.val (nilLoop u) • (1 : InvBox G 0 b) := by
  classical
  refine Subtype.ext (gpaBox_ext fun l => ?_)
  change x.1.val l = x.1.val (nilLoop u) * gpaOne l
  have hnil : (nilLoop l.top.start).top = (nilLoop l.top.start).bot := rfl
  rw [eq_nilLoop l, gpaOne_apply, if_pos hnil, mul_one]
  cases b
  · have hg := x.2 (l.top.start * u⁻¹) (nilLoop u)
    have hl : actLoop (l.top.start * u⁻¹) (nilLoop u) = nilLoop l.top.start :=
      graphLoop_ext ((eq_nilPath _).trans (congrArg nilPath (inv_mul_cancel_right _ _)))
        ((eq_nilPath _).trans (congrArg nilPath (inv_mul_cancel_right _ _)))
    exact hl ▸ hg
  · exact congrArg (fun v => x.1.val (nilLoop v)) (Subsingleton.elim _ u)

omit [Group G] in
lemma spin_endpt_false_eq {c : Bool} (hc : c = false) {e₁ e₂ : G}
    (h : (spinGraph G).endpt c e₁ = (spinGraph G).endpt c e₂) : e₁ = e₂ := by
  subst hc; exact h

omit [Group G] in
lemma spin_finish_true_eq {c : Bool} (hc : c = true) (v₁ v₂ : (spinGraph G).V c) : v₁ = v₂ := by
  subst hc; exact Subsingleton.elim v₁ v₂

omit [Group G] in
def spinValFalse : {c : Bool} → c = false → (spinGraph G).V c → G
  | false, _, x => x
  | true, h, _ => False.elim (Bool.noConfusion h)

omit [Group G] in
lemma spin_endpt_valFalse {c : Bool} (hc : c = false) (v : (spinGraph G).V c) :
    (spinGraph G).endpt c (spinValFalse G hc v) = v := by subst hc; rfl

omit [Group G] in
lemma spinValFalse_eq_edge {c : Bool} (hc : c = false) {e : G} {v : (spinGraph G).V c}
    (h : (spinGraph G).endpt c e = v) : spinValFalse G hc v = e := by subst hc; exact h.symm

omit [Group G] in
lemma card_spinPath_start :
    ∀ (m : ℕ) (b : Bool) (u : (spinGraph G).V b),
      letI : DecidableEq ((spinGraph G).V b) := Classical.decEq _
      Fintype.card { p : GraphPath (spinGraph G) b m // p.start = u } =
        if b then Fintype.card G ^ ((m + 1) / 2) else Fintype.card G ^ (m / 2)
  | 0, b, u => by
      classical
      have huniq : Unique { p : GraphPath (spinGraph G) b 0 // p.start = u } :=
        { default := ⟨nilPath u, rfl⟩
          uniq := fun p => Subtype.ext ((eq_nilPath p.1).trans (congrArg nilPath p.2)) }
      rw [Fintype.card_unique]; cases b <;> simp
  | m + 1, b, u => by
      classical
      by_cases hc : parityShift b m = true
      · let eqv : { p : GraphPath (spinGraph G) b (m + 1) // p.start = u } ≃
            { p₀ : GraphPath (spinGraph G) b m // p₀.start = u } × G :=
          { toFun := fun p => (⟨p.1.init, p.2⟩, p.1.edge (Fin.last m))
            invFun := fun q => ⟨snocPath q.1.1 q.2
              (spin_finish_true_eq G hc _ _), (snocPath_start _ _ _).trans q.1.2⟩
            left_inv := fun p => Subtype.ext (eq_snocPath p.1).symm
            right_inv := fun q => Prod.ext (Subtype.ext
              (snocPath_init q.1.1 q.2 (spin_finish_true_eq G hc _ _)))
              (snocPath_lastEdge q.1.1 q.2 (spin_finish_true_eq G hc _ _)) }
        rw [Fintype.card_congr eqv, Fintype.card_prod, card_spinPath_start m b u]
        have hpar : (if b then (m + 2) / 2 else (m + 1) / 2) =
            (if b then (m + 1) / 2 else m / 2) + 1 := by
          have : ∀ k b', parityShift b' k = true →
              (if b' then (k + 2) / 2 else (k + 1) / 2) =
              (if b' then (k + 1) / 2 else k / 2) + 1 := by
            intro k; induction k with
            | zero => intro b' h; subst h; rfl
            | succ k ih =>
              intro b' h; cases b'
              · have h' := ih true h; simp only [ite_true] at h'
                simp only [Bool.false_eq_true, ↓reduceIte]; exact h'
              · have h' := ih false h; simp only [Bool.false_eq_true, ↓reduceIte] at h'
                simp only [↓reduceIte]; omega
          exact this m b hc
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢; rw [hpar, pow_succ]
        · simp only [↓reduceIte] at hpar ⊢; rw [hpar, pow_succ]
      · have hcf : parityShift b m = false := Bool.eq_false_iff.mpr hc
        let eqv : { p : GraphPath (spinGraph G) b (m + 1) // p.start = u } ≃
            { p₀ : GraphPath (spinGraph G) b m // p₀.start = u } :=
          { toFun := fun p => ⟨p.1.init, p.2⟩
            invFun := fun q =>
              let e := spinValFalse G hcf q.1.finish
              let he := spin_endpt_valFalse G hcf q.1.finish
              ⟨snocPath q.1 e he, (snocPath_start q.1 e he).trans q.2⟩
            left_inv := fun p => by
              let e := spinValFalse G hcf p.1.init.finish
              let he := spin_endpt_valFalse G hcf p.1.init.finish
              exact Subtype.ext (path_init_lastEdge_inj (snocPath_init p.1.init e he)
                ((snocPath_lastEdge p.1.init e he).trans
                  (spinValFalse_eq_edge G hcf (p.1.inc_left (Fin.last m)))))
            right_inv := fun q =>
              Subtype.ext (snocPath_init q.1 (spinValFalse G hcf q.1.finish)
                (spin_endpt_valFalse G hcf q.1.finish)) }
        rw [Fintype.card_congr eqv, card_spinPath_start m b u]
        have hpar : (if b then (m + 2) / 2 else (m + 1) / 2) =
            (if b then (m + 1) / 2 else m / 2) := by
          have : ∀ k b', parityShift b' k = false →
              (if b' then (k + 2) / 2 else (k + 1) / 2) =
              (if b' then (k + 1) / 2 else k / 2) := by
            intro k; induction k with
            | zero => intro b' h; subst h; rfl
            | succ k ih =>
              intro b' h; cases b'
              · simpa [Nat.add_div_right _ (by norm_num : 0 < 2)] using ih true h
              · have hih := ih false h
                simpa [show k + 1 + 2 = (k + 1) + 2 from rfl,
                  show k + 1 + 1 = k + 2 from rfl,
                  Nat.add_div_right _ (by norm_num : 0 < 2)] using hih
          exact this m b hcf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢
          exact congrArg (Fintype.card G ^ ·) hpar.symm
        · simp only [↓reduceIte] at hpar ⊢
          exact congrArg (Fintype.card G ^ ·) hpar.symm

omit [Group G] in
lemma card_spinLoop :
    ∀ (n : ℕ) (b : Bool),
      Fintype.card (GraphLoop (spinGraph G) b (n + 1)) = Fintype.card G ^ (n + 1)
  | 0, true => by
      let p1 (g : G) : GraphPath (spinGraph G) true 1 :=
        snocPath (G := spinGraph G) (b := true) (nilPath PUnit.unit) g rfl
      let eqv : GraphLoop (spinGraph G) true 1 ≃ G :=
        { toFun := fun l => l.top.edge (Fin.last 0)
          invFun := fun g => ⟨p1 g, p1 g, rfl, rfl⟩
          left_inv := fun l => by
            have he : l.top.edge (Fin.last 0) = l.bot.edge (Fin.last 0) :=
              (l.top.inc_right (Fin.last 0)).trans
                (l.finish_eq.trans (l.bot.inc_right (Fin.last 0)).symm)
            let e0 : G := l.top.edge (Fin.last 0)
            have hi := snocPath_init (G := spinGraph G) (b := true) (nilPath PUnit.unit) e0 rfl
            have hl := snocPath_lastEdge (G := spinGraph G) (b := true) (nilPath PUnit.unit) e0 rfl
            exact graphLoop_ext
              (path_init_lastEdge_inj (hi.trans (eq_nilPath l.top.init).symm) hl)
              (path_init_lastEdge_inj (hi.trans (eq_nilPath l.bot.init).symm) (hl.trans he))
          right_inv := fun g =>
            snocPath_lastEdge (G := spinGraph G) (b := true) (nilPath PUnit.unit) g rfl }
      rw [Fintype.card_congr eqv, pow_one]
  | 0, false => by
      let p1 (g : G) : GraphPath (spinGraph G) false 1 :=
        snocPath (G := spinGraph G) (b := false) (nilPath g) g rfl
      let eqv : GraphLoop (spinGraph G) false 1 ≃ G :=
        { toFun := fun l => l.top.edge (Fin.last 0)
          invFun := fun g => ⟨p1 g, p1 g, rfl, rfl⟩
          left_inv := fun l => by
            have ht : l.top.edge (Fin.last 0) = l.top.start := l.top.inc_left (Fin.last 0)
            have hb : l.bot.edge (Fin.last 0) = l.top.start :=
              (l.bot.inc_left (Fin.last 0)).trans l.start_eq.symm
            let e0 : G := l.top.edge (Fin.last 0)
            have hi := snocPath_init (G := spinGraph G) (b := false) (nilPath e0) e0 rfl
            have hl := snocPath_lastEdge (G := spinGraph G) (b := false) (nilPath e0) e0 rfl
            exact graphLoop_ext
              (path_init_lastEdge_inj
                (hi.trans ((congrArg (nilPath (G := spinGraph G) (b := false)) ht).trans
                  (eq_nilPath l.top.init).symm)) hl)
              (path_init_lastEdge_inj
                (hi.trans ((congrArg (nilPath (G := spinGraph G) (b := false))
                  (ht.trans l.start_eq)).trans (eq_nilPath l.bot.init).symm))
                (hl.trans (ht.trans hb.symm)))
          right_inv := fun g =>
            snocPath_lastEdge (G := spinGraph G) (b := false) (nilPath g) g rfl }
      rw [Fintype.card_congr eqv, pow_one]
  | n + 1, b => by
      classical
      by_cases hc : parityShift b (n + 1) = true
      · have hc2 : parityShift b (n + 2) = false := by
          rw [parityShift_succ, hc]; rfl
        let eqv : GraphLoop (spinGraph G) b (n + 2) ≃
            GraphLoop (spinGraph G) b (n + 1) × G :=
          { toFun := fun l =>
              (⟨l.top.init, l.bot.init, l.start_eq, spin_finish_true_eq G hc _ _⟩,
               l.top.edge (Fin.last (n + 1)))
            invFun := fun q =>
              snocLoop q.1 q.2 (spin_finish_true_eq G hc _ _)
            left_inv := fun l => by
              have he : l.top.edge (Fin.last (n + 1)) = l.bot.edge (Fin.last (n + 1)) :=
                spin_endpt_false_eq G hc2
                  ((l.top.inc_right (Fin.last (n + 1))).trans
                    (l.finish_eq.trans (l.bot.inc_right (Fin.last (n + 1))).symm))
              have h1 := spin_finish_true_eq G hc
                ((spinGraph G).endpt (parityShift b (n + 1)) (l.top.edge (Fin.last (n + 1))))
                l.top.init.finish
              have h2 := spin_finish_true_eq G hc
                ((spinGraph G).endpt (parityShift b (n + 1)) (l.top.edge (Fin.last (n + 1))))
                l.bot.init.finish
              exact graphLoop_ext
                (path_init_lastEdge_inj (snocPath_init l.top.init _ h1)
                  (snocPath_lastEdge l.top.init _ h1))
                (path_init_lastEdge_inj (snocPath_init l.bot.init _ h2)
                  ((snocPath_lastEdge l.bot.init _ h2).trans he))
            right_inv := fun q =>
              let h1 := spin_finish_true_eq G hc _ q.1.top.finish
              let h2 := spin_finish_true_eq G hc _ q.1.bot.finish
              Prod.ext
                (graphLoop_ext (snocPath_init q.1.top q.2 h1) (snocPath_init q.1.bot q.2 h2))
                (snocPath_lastEdge q.1.top q.2 h1) }
        rw [Fintype.card_congr eqv, Fintype.card_prod, card_spinLoop n b]; rfl
      · have hcf : parityShift b (n + 1) = false := Bool.eq_false_iff.mpr hc
        have hc2 : parityShift b (n + 2) = true := by rw [parityShift_succ, hcf]; rfl
        let eqv : GraphLoop (spinGraph G) b (n + 2) ≃
            Sigma fun u : (spinGraph G).V b =>
              { p : GraphPath (spinGraph G) b (n + 1) // p.start = u } ×
              { p : GraphPath (spinGraph G) b (n + 1) // p.start = u } :=
          { toFun := fun l => ⟨l.top.start, ⟨l.top.init, rfl⟩, ⟨l.bot.init, l.start_eq.symm⟩⟩
            invFun := fun s =>
              let p₁ := snocPath s.2.1.1 (spinValFalse G hcf s.2.1.1.finish)
                (spin_endpt_valFalse G hcf s.2.1.1.finish)
              let p₂ := snocPath s.2.2.1 (spinValFalse G hcf s.2.2.1.finish)
                (spin_endpt_valFalse G hcf s.2.2.1.finish)
              ⟨p₁, p₂, (snocPath_start _ _ _).trans (s.2.1.2.trans
                (s.2.2.2.symm.trans (snocPath_start _ _ _).symm)),
               spin_finish_true_eq G hc2 _ _⟩
            left_inv := fun l => by
              have he1 : spinValFalse G hcf l.top.init.finish = l.top.edge (Fin.last (n + 1)) :=
                spinValFalse_eq_edge G hcf (l.top.inc_left (Fin.last (n + 1)))
              have he2 : spinValFalse G hcf l.bot.init.finish = l.bot.edge (Fin.last (n + 1)) :=
                spinValFalse_eq_edge G hcf (l.bot.inc_left (Fin.last (n + 1)))
              exact graphLoop_ext
                (path_init_lastEdge_inj
                  (snocPath_init l.top.init _ (spin_endpt_valFalse G hcf l.top.init.finish))
                  ((snocPath_lastEdge l.top.init _
                    (spin_endpt_valFalse G hcf l.top.init.finish)).trans he1))
                (path_init_lastEdge_inj
                  (snocPath_init l.bot.init _ (spin_endpt_valFalse G hcf l.bot.init.finish))
                  ((snocPath_lastEdge l.bot.init _
                    (spin_endpt_valFalse G hcf l.bot.init.finish)).trans he2))
            right_inv := fun ⟨u, p₁, p₂⟩ => by
              have h1 := snocPath_init p₁.1 (spinValFalse G hcf p₁.1.finish)
                (spin_endpt_valFalse G hcf p₁.1.finish)
              have h2 := snocPath_init p₂.1 (spinValFalse G hcf p₂.1.finish)
                (spin_endpt_valFalse G hcf p₂.1.finish)
              have hu : (snocPath p₁.1 (spinValFalse G hcf p₁.1.finish)
                (spin_endpt_valFalse G hcf p₁.1.finish)).start = u :=
                (snocPath_start p₁.1 _ (spin_endpt_valFalse G hcf p₁.1.finish)).trans p₁.2
              have hsig : ∀ {v₁ v₂ : (spinGraph G).V b} (hv : v₁ = v₂)
                  (a₁ : { p : GraphPath (spinGraph G) b (n + 1) // p.start = v₁ } ×
                    { p : GraphPath (spinGraph G) b (n + 1) // p.start = v₁ })
                  (a₂ : { p : GraphPath (spinGraph G) b (n + 1) // p.start = v₂ } ×
                    { p : GraphPath (spinGraph G) b (n + 1) // p.start = v₂ }),
                  a₁.1.1 = a₂.1.1 → a₁.2.1 = a₂.2.1 →
                  (⟨v₁, a₁⟩ : Sigma fun u : (spinGraph G).V b =>
                    { p : GraphPath (spinGraph G) b (n + 1) // p.start = u } ×
                    { p : GraphPath (spinGraph G) b (n + 1) // p.start = u }) = ⟨v₂, a₂⟩ := by
                rintro v _ rfl ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ rfl rfl; rfl
              exact hsig hu _ _ h1 h2 }
        let _ : Fintype ((spinGraph G).V b) := (spinGraph G).finV b
        rw [Fintype.card_congr eqv, @Fintype.card_sigma _ _ _ _]
        simp only [Fintype.card_prod, card_spinPath_start]
        have hodd : ∀ k b', parityShift b' k = false →
            (if b' then 2 * ((k + 1) / 2) else 2 * (k / 2) + 1) = k + 1 := by
          intro k; induction k with
          | zero => intro b' h; subst h; rfl
          | succ k ih =>
            intro b' h; cases b'
            · have := ih true h; simp only [ite_true] at this; simp; omega
            · have hih : 2 * (k / 2) + 1 = k + 1 := by simpa using ih false h
              change 2 * ((k + 1 + 1) / 2) = k + 1 + 1
              rw [show k + 1 + 1 = k + 2 from rfl,
                Nat.add_div_right _ (by norm_num : 0 < 2)]; omega
        have he := hodd (n + 1) b hcf
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
            smul_eq_mul, ← pow_add]
          have he' : 2 * ((n + 1) / 2) + 1 = n + 2 := by simpa using he
          have hcf : Fintype.card ((spinGraph G).V false) = Fintype.card G := rfl
          rw [hcf, ← pow_succ',
            show (n + 1) / 2 + (n + 1) / 2 + 1 = 2 * ((n + 1) / 2) + 1 by omega, he']
        · simp only [ite_true, Finset.sum_const, smul_eq_mul, ← pow_add]
          have hc1 : Fintype.card ((spinGraph G).V true) = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨PUnit.unit, fun x => Subsingleton.elim x _⟩
          rw [Finset.card_univ, hc1, one_mul]
          simp only [ite_true] at he
          rw [show (n + 2) / 2 + (n + 2) / 2 = 2 * ((n + 2) / 2) by ring, he]

lemma finrank_invBox_succ (n : ℕ) (b : Bool) :
    Module.finrank ℂ (InvBox G (n + 1) b) = Fintype.card G ^ n := by
  classical
  let _ : Fintype (Quotient (spinLoopSetoid G (n + 1) b)) := Quotient.fintype _
  rw [LinearEquiv.finrank_eq (invBoxEquivQuot G (n + 1) b), Module.finrank_pi (R := ℂ)]
  choose rep hrep using Quotient.exists_rep (s := spinLoopSetoid G (n + 1) b)
  let eqv : Quotient (spinLoopSetoid G (n + 1) b) × G ≃
      GraphLoop (spinGraph G) b (n + 1) :=
    { toFun := fun qg => actLoop qg.2 (rep qg.1)
      invFun := fun l =>
        let q := Quotient.mk (spinLoopSetoid G (n + 1) b) l
        (q, Classical.choose (Quotient.exact (hrep q)))
      left_inv := fun ⟨q, g⟩ => by
        have hq : Quotient.mk (spinLoopSetoid G (n + 1) b) (actLoop g (rep q)) = q :=
          (@Quotient.sound _ (spinLoopSetoid G (n + 1) b) _ _ ⟨g, rfl⟩).symm.trans (hrep q)
        refine Prod.ext hq ?_
        set g' : G := Classical.choose (Quotient.exact
          (hrep (Quotient.mk (spinLoopSetoid G (n + 1) b) (actLoop g (rep q)))))
        have hg : actLoop g' (rep (Quotient.mk (spinLoopSetoid G (n + 1) b) (actLoop g (rep q)))) =
            actLoop g (rep q) := Classical.choose_spec (Quotient.exact
              (hrep (Quotient.mk (spinLoopSetoid G (n + 1) b) (actLoop g (rep q)))))
        have hg2 : actLoop g' (rep q) = actLoop g (rep q) :=
          (congrArg (actLoop g') (congrArg rep hq)).symm.trans hg
        exact (eq_of_inv_mul_eq_one (actLoop_free (l := rep q) (by
          rw [actLoop_mul, hg2, ← actLoop_mul, inv_mul_cancel, actLoop_one]))).symm
      right_inv := fun l =>
        Classical.choose_spec (Quotient.exact (hrep (Quotient.mk _ l))) }
  have hmul : Fintype.card (Quotient (spinLoopSetoid G (n + 1) b)) * Fintype.card G =
      Fintype.card G ^ n * Fintype.card G := by
    rw [← Fintype.card_prod, Fintype.card_congr eqv, card_spinLoop G n b, pow_succ]
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul

lemma invBox_one_eq_smul_one {b : Bool} (x : InvBox G 1 b) :
    ∃ α : ℂ, x = α • (1 : InvBox G 1 b) := by
  have h1 : Module.finrank ℂ (InvBox G 1 b) = 1 := by
    simpa using finrank_invBox_succ G 0 b
  have hne : (1 : InvBox G 1 b) ≠ 0 := fun h => by
    have h0 := congrFun (congrArg GpaBox.val (congrArg Subtype.val h))
      (let p : GraphPath (spinGraph G) b 1 := by
        cases b
        · exact snocPath (nilPath (1 : G)) (1 : G) rfl
        · exact snocPath (nilPath PUnit.unit) (1 : G) rfl
       ⟨p, p, rfl, rfl⟩)
    classical
    change gpaOne _ = (0 : ℂ) at h0
    rw [gpaOne_apply, if_pos rfl] at h0
    exact one_ne_zero h0
  let _ : FiniteDimensional ℂ (InvBox G 1 b) :=
    inferInstanceAs (FiniteDimensional ℂ (spinInvSubalg G 1 b).toSubmodule)
  have hspan : Submodule.span ℂ ({(1 : InvBox G 1 b)} : Set (InvBox G 1 b)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hne).trans h1.symm)
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top (x := x))
  exact ⟨α, hα.symm⟩

lemma invBox_zero_one_ne_zero (b : Bool) : (1 : InvBox G 0 b) ≠ 0 := fun h => by
  have u : (spinGraph G).V b := by cases b; exact (1 : G); exact PUnit.unit
  have h0 := congrFun (congrArg GpaBox.val (congrArg Subtype.val h)) (nilLoop u)
  classical
  change gpaOne (nilLoop u) = (0 : ℂ) at h0
  rw [gpaOne_apply] at h0; simp only [nilLoop, ↓reduceIte] at h0
  exact one_ne_zero h0

lemma groupSubfactor_fullCapR_val (b : Bool) :
    ∀ (n : ℕ) (x : InvBox G n b),
      (fullCapR (groupSubfactorPA G) b n x).1 =
        fullCapR (mkGraphPlanarAlgebra (spinGraph G) (spinDelta G) (spinMu G) (spinPF G))
          b n x.1
  | 0, _ => rfl
  | n + 1, x => groupSubfactor_fullCapR_val b n ((groupSubfactorPA G).capR n b x)

lemma groupSubfactor_fullCapR_pos (n : ℕ) (b : Bool) (x : InvBox G n b) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      fullCapR (groupSubfactorPA G) b n (star x * x) =
        (r : ℂ) • (1 : (groupSubfactorPA G).box 0 b) := by
  classical
  have u : (spinGraph G).V b := by cases b; exact (1 : G); exact PUnit.unit
  have hval := congrFun (congrArg GpaBox.val
    (groupSubfactor_fullCapR_val G b n (star x * x))) (nilLoop u)
  have hval' := hval.trans (gpaFullCapR_apply (spinPF G) b n (star x.1 * x.1) u)
  clear hval; rename' hval' => hval
  let term : GraphPath (spinGraph G) b n × GraphPath (spinGraph G) b n → ℝ := fun pq =>
    if h : pq.1.start = u ∧ pq.2.start = u ∧ pq.1.finish = pq.2.finish then
      (spinMu G (parityShift b n) pq.1.finish / spinMu G b u) *
        Complex.normSq (x.1.val ⟨pq.2, pq.1, h.2.1.trans h.1.symm, h.2.2.symm⟩)
    else 0
  let r : ℝ := ∑ pq : GraphPath (spinGraph G) b n × GraphPath (spinGraph G) b n, term pq
  have hrc : (fullCapR (groupSubfactorPA G) b n (star x * x)).1.val (nilLoop u) = (r : ℂ) := by
    rw [hval]; dsimp only [r, term]
    rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p.start = u
    · rw [if_pos hp]; change _ * gpaMul (gpaStar x.1.val) x.1.val _ = _
      rw [gpaMul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : p.start = q.start ∧ p.finish = q.finish
      · rw [dif_pos hq, dif_pos ⟨hp, hq.1.symm.trans hp, hq.2⟩, Complex.ofReal_mul]
        congr 1; dsimp only [gpaStar]
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      · rw [dif_neg hq, dif_neg (fun h => hq ⟨h.1.trans h.2.1.symm, h.2.2⟩), mul_zero,
          Complex.ofReal_zero]
    · rw [if_neg hp]; symm
      exact Finset.sum_eq_zero fun q _ => by
        rw [dif_neg (fun h => hp h.1), Complex.ofReal_zero]
  have hlt : ∃ l₀ : GraphLoop (spinGraph G) b n, x.1.val l₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx (Subtype.ext (gpaBox_ext hall))
  obtain ⟨l₀, hl₀⟩ := hlt
  obtain ⟨g, hg⟩ : ∃ g : G, (actLoop g l₀).top.start = u := by
    cases b
    · exact ⟨(u : G) * (l₀.top.start : G)⁻¹, inv_mul_cancel_right (u : G) (l₀.top.start : G)⟩
    · exact ⟨1, Subsingleton.elim _ _⟩
  set l₁ := actLoop g l₀
  have hl₁ : x.1.val l₁ ≠ 0 := by dsimp only [l₁]; rw [x.2 g l₀]; exact hl₀
  have hpos : 0 < r := Finset.sum_pos'
    (fun pq _ => by
      dsimp only [term]; split_ifs with h
      · exact mul_nonneg (div_nonneg (le_of_lt ((spinPF G).2.1 _ _))
          (le_of_lt ((spinPF G).2.1 _ _))) (Complex.normSq_nonneg _)
      · exact le_refl 0)
    ⟨(l₁.bot, l₁.top), Finset.mem_univ _, by
      dsimp only [term]
      rw [dif_pos ⟨l₁.start_eq.symm.trans hg, hg, l₁.finish_eq.symm⟩]
      exact mul_pos (div_pos ((spinPF G).2.1 _ _) ((spinPF G).2.1 _ _))
        (Complex.normSq_pos.mpr hl₁)⟩
  refine ⟨r, hpos, ?_⟩
  have heq := invBox_zero_eq_smul_one G (fullCapR (groupSubfactorPA G) b n (star x * x)) u
  rwa [hrc] at heq

/-- `G`-orbit indicator element in `InvBox G n b`. -/
noncomputable def orbElem {n : ℕ} {b : Bool} (l₀ : GraphLoop (spinGraph G) b n) :
    InvBox G n b :=
  ⟨⟨fun l => by classical exact if ∃ g : G, actLoop g l₀ = l then 1 else 0⟩, fun g l => by
    classical
    change (if ∃ h : G, actLoop h l₀ = actLoop g l then (1 : ℂ) else 0) =
      if ∃ h : G, actLoop h l₀ = l then 1 else 0
    refine if_congr ⟨fun ⟨h, hh⟩ => ⟨g⁻¹ * h, ?_⟩,
      fun ⟨h, hh⟩ => ⟨g * h, by rw [actLoop_mul, hh]⟩⟩ rfl rfl
    rw [actLoop_mul, hh, ← actLoop_mul, inv_mul_cancel, actLoop_one]⟩

lemma orbElem_apply {n : ℕ} {b : Bool} (l₀ l : GraphLoop (spinGraph G) b n) :
    (orbElem G l₀).1.val l =
      by classical exact if ∃ g : G, actLoop g l₀ = l then 1 else 0 := rfl

end GroupSubfactor

section GroupSubfactor2

variable (G : Type) [Group G] [Fintype G]

lemma invBox_eq_sum_orb_succ {m : ℕ} {b : Bool} (x : InvBox G (m + 1) b) :
    x = ((Fintype.card G : ℂ)⁻¹) •
      ∑ l₀ : GraphLoop (spinGraph G) b (m + 1), x.1.val l₀ • orbElem G l₀ := by
  classical
  refine Subtype.ext (gpaBox_ext fun l => ?_)
  have hs : ∀ (s : Finset (GraphLoop (spinGraph G) b (m + 1)))
      (F : GraphLoop (spinGraph G) b (m + 1) → InvBox G (m + 1) b),
      (∑ i ∈ s, F i).1.val l = ∑ i ∈ s, (F i).1.val l := fun s F =>
    Finset.induction_on s rfl fun a s ha ih => by
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  change x.1.val l = (Fintype.card G : ℂ)⁻¹ *
    (∑ l₀ : GraphLoop (spinGraph G) b (m + 1), x.1.val l₀ • orbElem G l₀).1.val l
  rw [hs]
  have hterm : ∀ l₀ : GraphLoop (spinGraph G) b (m + 1),
      (x.1.val l₀ • orbElem G l₀).1.val l =
        if ∃ g : G, actLoop g l = l₀ then x.1.val l else 0 := fun l₀ => by
    change x.1.val l₀ * (if ∃ g : G, actLoop g l₀ = l then (1 : ℂ) else 0) = _
    by_cases h : ∃ g : G, actLoop g l₀ = l
    · obtain ⟨g, hg⟩ := h
      rw [if_pos ⟨g, hg⟩,
        if_pos ⟨g⁻¹, by rw [← hg, ← actLoop_mul, inv_mul_cancel, actLoop_one]⟩,
        mul_one, ← hg, x.2 g l₀]
    · rw [if_neg h, mul_zero, if_neg (fun ⟨g, hg⟩ =>
        h ⟨g⁻¹, by rw [← hg, ← actLoop_mul, inv_mul_cancel, actLoop_one]⟩)]
  rw [Finset.sum_congr rfl fun l₀ _ => hterm l₀, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter
      (fun l₀ : GraphLoop (spinGraph G) b (m + 1) => ∃ g : G, actLoop g l = l₀)).card =
      Fintype.card G := by
    rw [← Finset.card_univ]
    refine Finset.card_bij' (fun l₀ hl₀ => Classical.choose (Finset.mem_filter.mp hl₀).2)
      (fun g _ => actLoop g l)
      (fun _ _ => Finset.mem_univ _)
      (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, rfl⟩)
      (fun l₀ hl₀ => Classical.choose_spec (Finset.mem_filter.mp hl₀).2)
      (fun g _ => by
        have hg := Classical.choose_spec
          (show ∃ h : G, actLoop h l = actLoop g l from ⟨g, rfl⟩)
        exact (eq_of_inv_mul_eq_one (actLoop_free (l := l) (by
          rw [actLoop_mul, hg, ← actLoop_mul, inv_mul_cancel, actLoop_one]))).symm)
  rw [hcard, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

omit [Group G] in
lemma spin_edge_eq_of_mid_false {b : Bool} {n : ℕ} (hc : parityShift b (n + 1) = true)
    (p : GraphPath (spinGraph G) b (n + 3)) :
    p.edge (Fin.last (n + 2)) = p.init.edge (Fin.last (n + 1)) := by
  have hc2 : parityShift b (n + 2) = false := by rw [parityShift_succ, hc]; rfl
  exact spin_endpt_false_eq G hc2
    ((p.inc_left (Fin.last (n + 2))).trans (p.init.inc_right (Fin.last (n + 1))).symm)

omit [Group G] in
lemma spin_mu_eq_delta {c : Bool} (hc : c = true) (v : (spinGraph G).V c) :
    spinMu G c v = spinDelta G := by subst hc; rfl

omit [Group G] in
lemma spin_mu_eq_one {c : Bool} (hc : c = false) (v : (spinGraph G).V c) :
    spinMu G c v = 1 := by subst hc; rfl

/-- Depth-2 basic construction generation: `P_{n+3, b}` is generated as a `ℂ`-algebra by
`inclR (P_{n+2, b})` and `jones (n + 1) b`. -/
lemma groupSubfactor_adjoin (n : ℕ) (b : Bool) :
    Algebra.adjoin ℂ
      (Set.range ((groupSubfactorPA G).inclR (n + 2) b) ∪
        {(groupSubfactorPA G).jones (n + 1) b}) = ⊤ := by
  classical
  let P := groupSubfactorPA G
  let S := Algebra.adjoin ℂ (Set.range (P.inclR (n + 2) b) ∪ {P.jones (n + 1) b})
  have hR : ∀ a : InvBox G (n + 2) b, P.inclR (n + 2) b a ∈ S := fun a =>
    Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)
  have hU : P.jones (n + 1) b ∈ S := Algebra.subset_adjoin (Or.inr rfl)
  rw [eq_top_iff]
  intro x _
  rw [invBox_eq_sum_orb_succ G x]
  refine Subalgebra.smul_mem S (sum_mem fun l₀ _ => Subalgebra.smul_mem S ?_ _) _
  have hdel_ne : (spinDelta G : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (spinDelta_pos G))
  by_cases hc : parityShift b (n + 1) = true
  · -- Vertex `n + 1` is `★`, vertex `n + 2` is in `G`, vertex `n + 3` is `★`.
    have hc2 : parityShift b (n + 2) = false := by rw [parityShift_succ, hc]; rfl
    set p₀ := l₀.top.init.init
    set q₀ := l₀.bot.init.init
    set e₁ : G := l₀.top.init.edge (Fin.last (n + 1))
    have hqe₁ : (spinGraph G).endpt (parityShift b (n + 1)) e₁ = q₀.finish :=
      spin_finish_true_eq G hc _ _
    set q₁ := snocPath q₀ e₁ hqe₁
    have hA_s : l₀.top.init.start = q₁.start :=
      l₀.start_eq.trans (snocPath_start q₀ e₁ hqe₁).symm
    have hA_f : l₀.top.init.finish = q₁.finish :=
      (l₀.top.init.inc_right (Fin.last (n + 1))).symm.trans (snocPath_finish q₀ e₁ hqe₁).symm
    let aL : InvBox G (n + 2) b := orbElem G ⟨l₀.top.init, q₁, hA_s, hA_f⟩
    let aR : InvBox G (n + 2) b := orbElem G ⟨l₀.bot.init, l₀.bot.init, rfl, rfl⟩
    suffices heq : orbElem G l₀ =
        (spinDelta G : ℂ) • (P.inclR (n + 2) b aL * P.jones (n + 1) b *
          P.inclR (n + 2) b aR) by
      rw [heq]
      exact Subalgebra.smul_mem S (S.mul_mem (S.mul_mem (hR aL) hU) (hR aR)) _
    refine Subtype.ext (gpaBox_ext fun l => ?_)
    have hAU : ∀ l' : GraphLoop (spinGraph G) b (n + 3),
        gpaMul (gpaInclR aL.1.val) (gpaJones (spinMu G) (n + 1) b) l' =
          if ∃ g : G, actPath g l₀.top = l'.top ∧ actPath g q₀ = l'.bot.init.init then
            ((spinDelta G : ℂ))⁻¹
          else 0 := fun l' => by
      rw [gpaMul_apply]
      have ht_back := spin_edge_eq_of_mid_false G hc l'.top
      have hb_back := spin_edge_eq_of_mid_false G hc l'.bot
      by_cases hex : ∃ g : G, actPath g l₀.top = l'.top ∧ actPath g q₀ = l'.bot.init.init
      · obtain ⟨g, hgt, hgq⟩ := hex
        have he1g : (spinGraph G).endpt (parityShift b (n + 1)) (g * e₁) =
            (actPath g q₀).finish := spin_finish_true_eq G hc _ _
        set m₀ := backPath (actPath g q₀) (g * e₁) he1g
        have hm0i : m₀.init = actPath g q₁ :=
          (backPath_init _ _ _).trans (actPath_snoc g q₀ e₁ hqe₁).symm
        have hm0e : m₀.edge (Fin.last (n + 2)) = l'.top.edge (Fin.last (n + 2)) :=
          (backPath_edges (actPath g q₀) (g * e₁) he1g).1.trans
            ((congrArg (fun x : G => g * x) (spin_edge_eq_of_mid_false G hc l₀.top).symm).trans
              (congrArg (fun r => r.edge (Fin.last (n + 2))) hgt))
        rw [if_pos ⟨g, hgt, hgq⟩, Finset.sum_eq_single m₀]
        · have hms : l'.top.start = m₀.start :=
            (congrArg GraphPath.start hgt.symm).trans
              ((congrArg (spinActV g b) l₀.start_eq).trans
                (backPath_start (actPath g q₀) (g * e₁) he1g).symm)
          have hmf : l'.top.finish = m₀.finish :=
            spin_finish_true_eq G (by rw [parityShift_add_two]; exact hc) _ _
          rw [dif_pos ⟨hms, hmf⟩, gpaInclR_apply, dif_pos hm0e.symm, orbElem_apply,
            if_pos ⟨g, graphLoop_ext (congrArg GraphPath.init hgt) hm0i.symm⟩, one_mul,
            gpaJones_apply, if_pos ⟨(backPath_init_init _ _ _).trans hgq,
              (backPath_edges (actPath g q₀) (g * e₁) he1g).1.trans
                (backPath_edges (actPath g q₀) (g * e₁) he1g).2.symm, hb_back⟩,
            spin_mu_eq_one G hc2, spin_mu_eq_one G hc2, spin_mu_eq_delta G hc]
          simp [one_div]
        · intro m _ hm; split_ifs with hms
          · rw [gpaInclR_apply]; split_ifs with hme
            · rw [orbElem_apply]; split_ifs with horb
              · obtain ⟨g', hg'⟩ := horb
                have hgg : g' = g := eq_of_inv_mul_eq_one (actPath_free (p := l₀.top.init) (by
                  have hgt0 : actPath g l₀.top.init = l'.top.init :=
                    (actPath_init g l₀.top).symm.trans (congrArg GraphPath.init hgt)
                  have htop0 : actPath g' l₀.top.init = l'.top.init := congrArg GraphLoop.top hg'
                  rw [actPath_mul, hgt0, ← htop0, ← actPath_mul, inv_mul_cancel,
                    actPath_one]))
                subst hgg
                exfalso; refine hm (path_init_lastEdge_inj ?_ ?_)
                · exact (congrArg GraphLoop.bot hg').symm.trans hm0i.symm
                · exact hme.symm.trans hm0e.symm
              · exact zero_mul _
            · exact zero_mul _
          · rfl
        · intro ha; exact False.elim (ha (Finset.mem_univ _))
      · rw [if_neg hex]
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hms
        · rw [gpaInclR_apply]; split_ifs with hme
          · rw [orbElem_apply]; split_ifs with horb
            · rw [gpaJones_apply]; split_ifs with hj
              · exfalso; obtain ⟨g, hg⟩ := horb
                refine hex ⟨g, path_init_lastEdge_inj (congrArg GraphLoop.top hg) ?_, ?_⟩
                · rw [ht_back]
                  calc g * l₀.top.edge (Fin.last (n + 2))
                      = g * l₀.top.init.edge (Fin.last (n + 1)) :=
                        congrArg (fun x : G => g * x) (spin_edge_eq_of_mid_false G hc l₀.top)
                    _ = (actPath g l₀.top.init).edge (Fin.last (n + 1)) := rfl
                    _ = l'.top.init.edge (Fin.last (n + 1)) :=
                        congrArg (fun r => r.edge (Fin.last (n + 1)))
                          (congrArg GraphLoop.top hg)
                · calc actPath g q₀ = (actPath g q₁).init :=
                        (congrArg (actPath g) (snocPath_init q₀ e₁ hqe₁)).symm
                    _ = m.init.init := congrArg GraphPath.init (congrArg GraphLoop.bot hg)
                    _ = l'.bot.init.init := hj.1
              · exact mul_zero _
            · exact zero_mul _
          · exact zero_mul _
        · rfl
    change (if ∃ g : G, actLoop g l₀ = l then (1 : ℂ) else 0) =
      (spinDelta G : ℂ) *
        gpaMul (gpaMul (gpaInclR aL.1.val) (gpaJones (spinMu G) (n + 1) b))
          (gpaInclR aR.1.val) l
    rw [gpaMul_apply]
    by_cases h : ∃ g : G, actLoop g l₀ = l
    · obtain ⟨g, hg⟩ := h
      rw [if_pos ⟨g, hg⟩, Finset.sum_eq_single l.bot]
      · rw [dif_pos ⟨l.start_eq, l.finish_eq⟩, hAU,
          if_pos ⟨g, congrArg GraphLoop.top hg,
            congrArg (fun r => r.init.init) (congrArg GraphLoop.bot hg)⟩,
          gpaInclR_apply, dif_pos rfl, orbElem_apply,
          if_pos ⟨g, graphLoop_ext (congrArg (fun r => r.init) (congrArg GraphLoop.bot hg))
            (congrArg (fun r => r.init) (congrArg GraphLoop.bot hg))⟩,
          mul_one, mul_inv_cancel₀ hdel_ne]
      · intro m _ hm; split_ifs with hms
        · rw [gpaInclR_apply]; split_ifs with hme
          · rw [orbElem_apply]; split_ifs with horb
            · obtain ⟨g', hg'⟩ := horb
              exfalso; exact hm (path_init_lastEdge_inj
                ((congrArg GraphLoop.top hg').symm.trans (congrArg GraphLoop.bot hg')) hme)
            · exact mul_zero _
          · exact mul_zero _
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · rw [if_neg h]; symm; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hms
      · rw [hAU]; split_ifs with hex
        · rw [gpaInclR_apply]; split_ifs with hme
          · rw [orbElem_apply]; split_ifs with horb
            · exfalso; obtain ⟨g, hgt, hgq⟩ := hex; obtain ⟨g', hg'⟩ := horb
              have htop : actPath g' q₀ = m.init.init :=
                (actPath_init g' l₀.bot.init).symm.trans
                  (congrArg GraphPath.init (congrArg GraphLoop.top hg'))
              have hgg : g = g' := eq_of_inv_mul_eq_one (actPath_free (p := q₀) (by
                rw [actPath_mul, htop, ← hgq, ← actPath_mul, inv_mul_cancel, actPath_one]))
              cases hgg.symm
              have hbi : actPath g l₀.bot.init = l.bot.init := congrArg GraphLoop.bot hg'
              refine h ⟨g, graphLoop_ext hgt (path_init_lastEdge_inj hbi ?_)⟩
              rw [spin_edge_eq_of_mid_false G hc l.bot]
              calc g * l₀.bot.edge (Fin.last (n + 2))
                  = g * l₀.bot.init.edge (Fin.last (n + 1)) :=
                    congrArg (fun x : G => g * x) (spin_edge_eq_of_mid_false G hc l₀.bot)
                _ = l.bot.init.edge (Fin.last (n + 1)) :=
                    congrArg (fun r => r.edge (Fin.last (n + 1))) hbi
            · exact mul_zero _
          · exact mul_zero _
        · exact zero_mul _
      · rfl
  · -- Vertex `n + 1` is in `G`, vertex `n + 2` is `★`, vertex `n + 3` is `w ∈ G` (shared).
    have hcf : parityShift b (n + 1) = false := Bool.eq_false_iff.mpr hc
    have hc0 : parityShift b n = true := by
      have hs := parityShift_succ b n; rw [hcf] at hs
      cases h : parityShift b n
      · rw [h] at hs; cases hs
      · rfl
    have hc2 : parityShift b (n + 2) = true := by rw [parityShift_succ, hcf]; rfl
    have hc3 : parityShift b (n + 3) = false := by rw [parityShift_add_two]; exact hcf
    set w : G := l₀.top.edge (Fin.last (n + 2))
    have hw_bot : l₀.bot.edge (Fin.last (n + 2)) = w :=
      spin_endpt_false_eq G hc3
        ((l₀.bot.inc_right (Fin.last (n + 2))).trans
          (l₀.finish_eq.symm.trans (l₀.top.inc_right (Fin.last (n + 2))).symm))
    have hpw : (spinGraph G).endpt (parityShift b n) w = l₀.top.init.init.init.finish :=
      spin_finish_true_eq G hc0 _ _
    set r₀ := snocPath l₀.top.init.init.init w hpw
    have hrw : (spinGraph G).endpt (parityShift b (n + 1)) w = r₀.finish :=
      (snocPath_finish l₀.top.init.init.init w hpw).symm
    set r := snocPath r₀ w hrw
    have hrs : l₀.top.init.start = r.start :=
      (snocPath_start r₀ w hrw).trans (snocPath_start _ w hpw) |>.symm
    let aL : InvBox G (n + 2) b :=
      orbElem G ⟨l₀.top.init, r, hrs, spin_finish_true_eq G hc2 _ _⟩
    let aR : InvBox G (n + 2) b :=
      orbElem G ⟨r, l₀.bot.init, hrs.symm.trans l₀.start_eq, spin_finish_true_eq G hc2 _ _⟩
    suffices heq : orbElem G l₀ =
        ((spinDelta G : ℂ)⁻¹) • (P.inclR (n + 2) b aL * P.jones (n + 1) b *
          P.inclR (n + 2) b aR) by
      rw [heq]
      exact Subalgebra.smul_mem S (S.mul_mem (S.mul_mem (hR aL) hU) (hR aR)) _
    refine Subtype.ext (gpaBox_ext fun l => ?_)
    have hAU : ∀ l' : GraphLoop (spinGraph G) b (n + 3),
        gpaMul (gpaInclR aL.1.val) (gpaJones (spinMu G) (n + 1) b) l' =
          if ∃ g : G, actPath g l₀.top = l'.top ∧
              actPath g (backPath r₀ w hrw) = l'.bot then
            (spinDelta G : ℂ)
          else 0 := fun l' => by
      rw [gpaMul_apply]
      by_cases hex : ∃ g : G, actPath g l₀.top = l'.top ∧
          actPath g (backPath r₀ w hrw) = l'.bot
      · obtain ⟨g, hgt, hgb⟩ := hex
        set m₀ := actPath g (backPath r₀ w hrw)
        have hm0i : m₀.init = actPath g r := congrArg (actPath g) (backPath_init r₀ w hrw)
        have hte : l'.top.edge (Fin.last (n + 2)) = g * w :=
          congrArg (fun q => q.edge (Fin.last (n + 2))) hgt.symm
        have hm0e : m₀.edge (Fin.last (n + 2)) = g * w :=
          congrArg (fun x : G => g * x) (backPath_edges r₀ w hrw).1
        have hm0e1 : m₀.init.edge (Fin.last (n + 1)) = g * w :=
          congrArg (fun x : G => g * x) (backPath_edges r₀ w hrw).2
        rw [if_pos ⟨g, hgt, hgb⟩, Finset.sum_eq_single m₀]
        · have hms0 : l'.top.start = m₀.start :=
            l'.start_eq.trans (congrArg GraphPath.start hgb.symm)
          have hmf0 : l'.top.finish = m₀.finish :=
            l'.finish_eq.trans (congrArg GraphPath.finish hgb.symm)
          have hj0 : m₀.init.init = l'.bot.init.init :=
            congrArg (fun p => p.init.init) hgb
          have hje0 : m₀.edge (Fin.last (n + 2)) = m₀.init.edge (Fin.last (n + 1)) :=
            hm0e.trans hm0e1.symm
          have hjeb : l'.bot.edge (Fin.last (n + 2)) = l'.bot.init.edge (Fin.last (n + 1)) := by
            rw [← hgb]; exact hje0
          rw [dif_pos ⟨hms0, hmf0⟩, gpaInclR_apply,
            dif_pos (hte.trans hm0e.symm), orbElem_apply,
            if_pos ⟨g, graphLoop_ext (congrArg GraphPath.init hgt) hm0i.symm⟩, one_mul,
            gpaJones_apply, if_pos ⟨hj0, hje0, hjeb⟩,
            spin_mu_eq_delta G hc2, spin_mu_eq_delta G hc2, spin_mu_eq_one G hcf,
            Real.sqrt_mul_self (le_of_lt (spinDelta_pos G)), div_one]
        · intro m _ hm; split_ifs with hms
          · rw [gpaInclR_apply]; split_ifs with hme
            · rw [orbElem_apply]; split_ifs with horb
              · obtain ⟨g', hg'⟩ := horb
                have hgg : g' = g := eq_of_inv_mul_eq_one (actPath_free (p := l₀.top.init) (by
                  have hgt0 : actPath g l₀.top.init = l'.top.init :=
                    (actPath_init g l₀.top).symm.trans (congrArg GraphPath.init hgt)
                  have htop0 : actPath g' l₀.top.init = l'.top.init := congrArg GraphLoop.top hg'
                  rw [actPath_mul, hgt0, ← htop0, ← actPath_mul, inv_mul_cancel,
                    actPath_one]))
                subst hgg
                exfalso; exact hm (path_init_lastEdge_inj
                  ((congrArg GraphLoop.bot hg').symm.trans hm0i.symm)
                  (hme.symm.trans (hte.trans hm0e.symm)))
              · exact zero_mul _
            · exact zero_mul _
          · rfl
        · intro ha; exact False.elim (ha (Finset.mem_univ _))
      · rw [if_neg hex]
        refine Finset.sum_eq_zero fun m _ => ?_
        split_ifs with hms
        · rw [gpaInclR_apply]; split_ifs with hme
          · rw [orbElem_apply]; split_ifs with horb
            · rw [gpaJones_apply]; split_ifs with hj
              · exfalso; obtain ⟨g, hg⟩ := horb
                have hmi : actPath g r = m.init := congrArg GraphLoop.bot hg
                have hme1 : m.init.edge (Fin.last (n + 1)) = g * w :=
                  (congrArg (fun q => q.edge (Fin.last (n + 1))) hmi.symm).trans
                    (congrArg (fun x : G => g * x) (snocPath_lastEdge r₀ w hrw))
                have hte : l'.top.edge (Fin.last (n + 2)) = g * w :=
                  hme.trans (hj.2.1.trans hme1)
                have htop : actPath g l₀.top = l'.top :=
                  path_init_lastEdge_inj (congrArg GraphLoop.top hg) hte.symm
                have hbii : actPath g r₀ = l'.bot.init.init :=
                  ((congrArg (actPath g) (snocPath_init r₀ w hrw)).symm.trans
                    (congrArg GraphPath.init hmi)).trans hj.1
                have hbe1 : l'.bot.init.edge (Fin.last (n + 1)) = g * w :=
                  spin_endpt_false_eq G hcf
                    ((l'.bot.init.inc_left (Fin.last (n + 1))).trans
                      ((congrArg GraphPath.finish hbii.symm).trans
                        ((congrArg (spinActV g _) hrw.symm).trans (spinAct_endpt g _ w).symm)))
                have hbot : actPath g (backPath r₀ w hrw) = l'.bot :=
                  path_init_lastEdge_inj
                    (path_init_lastEdge_inj
                      ((congrArg (actPath g) (backPath_init_init r₀ w hrw)).trans hbii)
                      ((congrArg (fun x : G => g * x) (backPath_edges r₀ w hrw).2).trans
                        hbe1.symm))
                    ((congrArg (fun x : G => g * x) (backPath_edges r₀ w hrw).1).trans
                      (hj.2.2.trans hbe1).symm)
                exact hex ⟨g, htop, hbot⟩
              · exact mul_zero _
            · exact zero_mul _
          · exact zero_mul _
        · rfl
    change (if ∃ g : G, actLoop g l₀ = l then (1 : ℂ) else 0) =
      (spinDelta G : ℂ)⁻¹ *
        gpaMul (gpaMul (gpaInclR aL.1.val) (gpaJones (spinMu G) (n + 1) b))
          (gpaInclR aR.1.val) l
    rw [gpaMul_apply]
    have hle_eq : l.top.edge (Fin.last (n + 2)) = l.bot.edge (Fin.last (n + 2)) :=
      spin_endpt_false_eq G hc3
        ((l.top.inc_right (Fin.last (n + 2))).trans
          (l.finish_eq.trans (l.bot.inc_right (Fin.last (n + 2))).symm))
    by_cases h : ∃ g : G, actLoop g l₀ = l
    · obtain ⟨g, hg⟩ := h
      set m₀ := actPath g (backPath r₀ w hrw)
      have hm0e : m₀.edge (Fin.last (n + 2)) = l.bot.edge (Fin.last (n + 2)) :=
        (congrArg (fun x : G => g * x) (backPath_edges r₀ w hrw).1).trans
          ((congrArg (fun q => q.edge (Fin.last (n + 2)))
            (congrArg GraphLoop.top hg)).trans hle_eq)
      rw [if_pos ⟨g, hg⟩, Finset.sum_eq_single m₀]
      · have hms : l.top.start = m₀.start :=
          (congrArg GraphPath.start (congrArg GraphLoop.top hg).symm).trans
            (congrArg (spinActV g b)
              (hrs.trans (congrArg GraphPath.start (backPath_init r₀ w hrw)).symm))
        have hmf : l.top.finish = m₀.finish :=
          (l.top.inc_right (Fin.last (n + 2))).symm.trans
            ((congrArg ((spinGraph G).endpt (parityShift b (n + 3)))
              (hle_eq.trans hm0e.symm)).trans (m₀.inc_right (Fin.last (n + 2))))
        rw [dif_pos ⟨hms, hmf⟩, hAU, if_pos ⟨g, congrArg GraphLoop.top hg, rfl⟩,
          gpaInclR_apply, dif_pos hm0e, orbElem_apply,
          if_pos ⟨g, graphLoop_ext (congrArg (actPath g) (backPath_init r₀ w hrw)).symm
            (congrArg GraphPath.init (congrArg GraphLoop.bot hg))⟩,
          mul_one, inv_mul_cancel₀ hdel_ne]
      · intro m _ hm; split_ifs with hms
        · rw [hAU]; split_ifs with hex
          · obtain ⟨g', hgt', hgb'⟩ := hex
            have hgt0 : actPath g l₀.top = l.top := congrArg GraphLoop.top hg
            have hgg : g = g' := eq_of_inv_mul_eq_one (actPath_free (p := l₀.top) (by
              rw [actPath_mul, hgt', ← hgt0, ← actPath_mul,
                inv_mul_cancel, actPath_one]))
            cases hgg.symm; exact False.elim (hm hgb'.symm)
          · exact zero_mul _
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    · rw [if_neg h]; symm; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun m _ => ?_
      split_ifs with hms
      · rw [hAU]; split_ifs with hex
        · rw [gpaInclR_apply]; split_ifs with hme
          · rw [orbElem_apply]; split_ifs with horb
            · exfalso; obtain ⟨g, hgt, hgb⟩ := hex; obtain ⟨g', hg'⟩ := horb
              have htop : actPath g' r = m.init := congrArg GraphLoop.top hg'
              have hgb0 : actPath g r = m.init :=
                (congrArg (actPath g) (backPath_init r₀ w hrw).symm).trans
                  ((actPath_init g (backPath r₀ w hrw)).symm.trans
                    (congrArg GraphPath.init hgb))
              have hgg : g = g' := eq_of_inv_mul_eq_one (actPath_free (p := r) (by
                rw [actPath_mul, htop, ← hgb0, ← actPath_mul, inv_mul_cancel, actPath_one]))
              cases hgg.symm
              refine h ⟨g, graphLoop_ext hgt (path_init_lastEdge_inj
                (congrArg GraphLoop.bot hg') ?_)⟩
              have hgte : g * l₀.top.edge (Fin.last (n + 2)) = l.top.edge (Fin.last (n + 2)) :=
                congrArg (fun p => p.edge (Fin.last (n + 2))) hgt
              change g * l₀.bot.edge (Fin.last (n + 2)) = l.bot.edge (Fin.last (n + 2))
              rw [hw_bot, ← hle_eq, ← hgte]
            · exact mul_zero _
          · exact mul_zero _
        · exact zero_mul _
      · rfl

end GroupSubfactor2

section GroupSubfactor3

variable (G : Type) [Group G] [Fintype G]

omit [Group G] [Fintype G] in
lemma single_counit (g : G) :
    Coalgebra.counit (R := ℂ) (MonoidAlgebra.single g (1 : ℂ)) = 1 := by simp

omit [Group G] [Fintype G] in
lemma single_comul (g : G) :
    Coalgebra.comul (R := ℂ) (MonoidAlgebra.single g (1 : ℂ)) =
      MonoidAlgebra.single g 1 ⊗ₜ[ℂ] MonoidAlgebra.single g 1 := by simp

omit [Fintype G] in
lemma single_antipode (g : G) :
    HopfAlgebra.antipode (R := ℂ) (MonoidAlgebra.single g (1 : ℂ)) =
      MonoidAlgebra.single g⁻¹ 1 := by simp

noncomputable def groupHaar : MonoidAlgebra ℂ G :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, MonoidAlgebra.single g (1 : ℂ)

lemma groupHaar_isNormalized :
    IsNormalizedHaarIntegral (MonoidAlgebra ℂ G) (groupHaar G) := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun a => ?_, fun a => ?_, ?_⟩
  · rw [monoidAlgebra_eq_sum G a, Finset.sum_mul, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Algebra.smul_mul_assoc, map_smul, single_counit, smul_eq_mul, mul_one]
    congr 1
    change MonoidAlgebra.single g (1 : ℂ) *
      ((Fintype.card G : ℂ)⁻¹ • ∑ k : G, MonoidAlgebra.single k (1 : ℂ)) =
      (Fintype.card G : ℂ)⁻¹ • ∑ k : G, MonoidAlgebra.single k (1 : ℂ)
    rw [Algebra.mul_smul_comm, Finset.mul_sum]
    congr 1
    simp only [MonoidAlgebra.single_mul_single, one_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (fun k : G => MonoidAlgebra.single k (1 : ℂ))
  · rw [monoidAlgebra_eq_sum G a, Finset.mul_sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Algebra.mul_smul_comm, map_smul, single_counit, smul_eq_mul, mul_one]
    congr 1
    change ((Fintype.card G : ℂ)⁻¹ • ∑ k : G, MonoidAlgebra.single k (1 : ℂ)) *
      MonoidAlgebra.single g (1 : ℂ) =
      (Fintype.card G : ℂ)⁻¹ • ∑ k : G, MonoidAlgebra.single k (1 : ℂ)
    rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    congr 1
    simp only [MonoidAlgebra.single_mul_single, one_mul]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun k : G => MonoidAlgebra.single k (1 : ℂ))
  · simp [groupHaar, hc]

lemma groupHaarTrace_single (g : G) :
    letI : DecidableEq G := Classical.decEq G
    haarTrace (MonoidAlgebra ℂ G) (MonoidAlgebra.single g (1 : ℂ)) =
      if g = 1 then 1 else 0 := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨b, hb_apply, hb_repr⟩ : ∃ b : Module.Basis G ℂ (MonoidAlgebra ℂ G),
      (∀ k : G, b k = MonoidAlgebra.single k (1 : ℂ)) ∧
      (∀ (a : MonoidAlgebra ℂ G) (k : G), b.repr a k = maCoeff a k) := by
    refine ⟨(Pi.basisFun ℂ G).map (monoidAlgEquivFun G).symm, fun k => ?_, fun a k => rfl⟩
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    change ∑ x : G, MonoidAlgebra.single x (Pi.single k (1 : ℂ) x) = _
    rw [Finset.sum_eq_single k]
    · rw [Pi.single_eq_same]
    · intro x _ hx; rw [Pi.single_eq_of_ne hx, MonoidAlgebra.single_zero]
    · intro ha; exact False.elim (ha (Finset.mem_univ k))
  dsimp only [haarTrace, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [finrank_monoidAlgebra G, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ k : G,
      LinearMap.toMatrix b b ((Algebra.lmul ℂ (MonoidAlgebra ℂ G)).toLinearMap
        (MonoidAlgebra.single g 1)) k k =
        if g = 1 then 1 else 0 := fun k => by
    rw [LinearMap.toMatrix_apply, hb_apply]
    change b.repr (MonoidAlgebra.single g 1 * MonoidAlgebra.single k 1) k = _
    rw [MonoidAlgebra.single_mul_single, one_mul, hb_repr, maCoeff_single]
    exact if_congr ⟨fun h => mul_right_cancel (h.trans (one_mul k).symm),
      fun h => by rw [h, one_mul]⟩ rfl rfl
  change (Fintype.card G : ℂ)⁻¹ *
      (∑ k : G, LinearMap.toMatrix b b
        ((Algebra.lmul ℂ (MonoidAlgebra ℂ G)).toLinearMap (MonoidAlgebra.single g 1)) k k) = _
  rw [Finset.sum_congr rfl fun k _ => hdiag k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hg : g = 1
  · rw [if_pos hg, mul_one, inv_mul_cancel₀ hc]
  · rw [if_neg hg, mul_zero, mul_zero]

def spinPath2Pos (g : G) : GraphPath (spinGraph G) true 2 :=
  backPath (G := spinGraph G) (b := true) (nilPath PUnit.unit) g rfl

omit [Group G] in
lemma eq_spinPath2Pos (p : GraphPath (spinGraph G) true 2) : p = spinPath2Pos G (p.edge 0) := by
  have he : p.edge (Fin.last 1) = p.init.edge (Fin.last 0) :=
    (p.inc_left (Fin.last 1)).trans (p.init.inc_right (Fin.last 0)).symm
  let e0 : G := p.edge 0
  have he0 : p.init.edge (Fin.last 0) = e0 := rfl
  let q1 : GraphPath (spinGraph G) true 1 :=
    snocPath (G := spinGraph G) (b := true) (nilPath PUnit.unit) e0 rfl
  exact path_init_lastEdge_inj
    (path_init_lastEdge_inj
      ((eq_nilPath p.init.init).trans
        ((congrArg (nilPath (G := spinGraph G) (b := true))
          (Subsingleton.elim p.init.init.start _)).trans
          (eq_nilPath (spinPath2Pos G (p.edge 0)).init.init).symm))
      (he0.trans
        (snocPath_lastEdge (G := spinGraph G) (b := true) (nilPath PUnit.unit) e0 rfl).symm))
    (he.trans (he0.trans (snocPath_lastEdge q1 e0 rfl).symm))

def spinPath2Neg (u w : G) : GraphPath (spinGraph G) false 2 :=
  snocPath (snocPath (G := spinGraph G) (b := false) (nilPath u) u rfl) w rfl

omit [Group G] in
lemma eq_spinPath2Neg (p : GraphPath (spinGraph G) false 2) :
    p = spinPath2Neg G p.start p.finish := by
  have he0 : p.init.edge (Fin.last 0) = p.start := p.init.inc_left (Fin.last 0)
  have he1 : p.edge (Fin.last 1) = p.finish := p.inc_right (Fin.last 1)
  let u : G := p.start
  let w : G := p.finish
  let q1 : GraphPath (spinGraph G) false 1 :=
    snocPath (G := spinGraph G) (b := false) (nilPath u) u rfl
  exact path_init_lastEdge_inj
    (path_init_lastEdge_inj
      ((eq_nilPath p.init.init).trans
        (eq_nilPath (spinPath2Neg G p.start p.finish).init.init).symm)
      (he0.trans
        (snocPath_lastEdge (G := spinGraph G) (b := false) (nilPath u) u rfl).symm))
    (he1.trans (snocPath_lastEdge q1 w rfl).symm)

omit [Group G] in
lemma spinLoop2Neg_top_eq_bot (l : GraphLoop (spinGraph G) false 2) : l.top = l.bot :=
  (eq_spinPath2Neg G l.top).trans
    ((congrArg₂ (spinPath2Neg G) l.start_eq l.finish_eq).trans (eq_spinPath2Neg G l.bot).symm)

noncomputable def groupPsiPos :
    StarAlgEquiv ℂ (MonoidAlgebra ℂ G) ((groupSubfactorPA G).box 2 true) where
  toFun a := ⟨⟨fun l => maCoeff a ((l.top.edge 0)⁻¹ * l.bot.edge 0)⟩, fun g l => by
    change maCoeff a ((g * l.top.edge 0)⁻¹ * (g * l.bot.edge 0)) =
      maCoeff a ((l.top.edge 0)⁻¹ * l.bot.edge 0)
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]⟩
  invFun x := ∑ g : G,
    MonoidAlgebra.single g (x.1.val ⟨spinPath2Pos G 1, spinPath2Pos G g, rfl, rfl⟩)
  left_inv a := by
    classical
    refine monoidAlg_ext fun g => ?_
    have he1 : (spinPath2Pos G 1).edge 0 = (1 : G) := rfl
    have heg : (spinPath2Pos G g).edge 0 = g := rfl
    simp only [maCoeff_sum, maCoeff_single, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, he1, heg, inv_one, one_mul]
  right_inv x := Subtype.ext (gpaBox_ext fun l => by
    classical
    set e₁ : G := l.top.edge 0
    set e₂ : G := l.bot.edge 0
    have hl : actLoop e₁ ⟨spinPath2Pos G 1, spinPath2Pos G (e₁⁻¹ * e₂), rfl, rfl⟩ = l :=
      graphLoop_ext
        ((eq_spinPath2Pos G _).trans ((congrArg (spinPath2Pos G) (mul_one e₁)).trans
          (eq_spinPath2Pos G l.top).symm))
        ((eq_spinPath2Pos G _).trans ((congrArg (spinPath2Pos G) (mul_inv_cancel_left e₁ e₂)).trans
          (eq_spinPath2Pos G l.bot).symm))
    change maCoeff (∑ g : G, MonoidAlgebra.single g
      (x.1.val ⟨spinPath2Pos G 1, spinPath2Pos G g, rfl, rfl⟩)) (e₁⁻¹ * e₂) = x.1.val l
    simp only [maCoeff_sum, maCoeff_single, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact (x.2 e₁ _).symm.trans (congrArg x.1.val hl))
  map_mul' a b := Subtype.ext (gpaBox_ext fun l => by
    classical
    change maCoeff (a * b) ((l.top.edge 0)⁻¹ * l.bot.edge 0) =
      gpaMul (fun l' => maCoeff a ((l'.top.edge 0)⁻¹ * l'.bot.edge 0))
        (fun l' => maCoeff b ((l'.top.edge 0)⁻¹ * l'.bot.edge 0)) l
    rw [gpaMul_apply]
    set e₁ : G := l.top.edge 0
    set e₂ : G := l.bot.edge 0
    have heqv : (∑ m : GraphPath (spinGraph G) true 2,
        if h : l.top.start = m.start ∧ l.top.finish = m.finish then
          maCoeff a (e₁⁻¹ * m.edge 0) * maCoeff b ((m.edge 0)⁻¹ * e₂) else 0) =
        ∑ g : G, maCoeff a g * maCoeff b (g⁻¹ * (e₁⁻¹ * e₂)) := by
      refine Fintype.sum_equiv
        { toFun := fun m => e₁⁻¹ * m.edge 0
          invFun := fun g => spinPath2Pos G (e₁ * g)
          left_inv := fun m => ((congrArg (spinPath2Pos G) (mul_inv_cancel_left e₁ _)).trans
            (eq_spinPath2Pos G m).symm)
          right_inv := fun g => inv_mul_cancel_left e₁ g }
        _ _ fun m => by
          dsimp only
          rw [dif_pos ⟨rfl, rfl⟩]; congr 2
          change (m.edge 0)⁻¹ * e₂ = (e₁⁻¹ * m.edge 0)⁻¹ * (e₁⁻¹ * e₂)
          group
    symm
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (heqv.trans ?_)
    · by_cases hm : l.top.start = m.start ∧ l.top.finish = m.finish
      · rw [dif_pos hm, dif_pos hm]
      · rw [dif_neg hm, dif_neg hm]
    symm
    change maCoeff (a * b) (e₁⁻¹ * e₂) = _
    conv_lhs => rw [monoidAlgebra_eq_sum G a, monoidAlgebra_eq_sum G b]
    rw [Finset.sum_mul, maCoeff_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, maCoeff_sum, Finset.sum_eq_single (g⁻¹ * (e₁⁻¹ * e₂))]
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single,
        one_mul, mul_inv_cancel_left, maCoeff_smul, maCoeff_smul, maCoeff_single,
        if_pos rfl, mul_one]
    · intro k _ hk
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single,
        one_mul, maCoeff_smul, maCoeff_smul, maCoeff_single,
        if_neg (fun h => hk (by rw [← h, inv_mul_cancel_left])), mul_zero, mul_zero]
    · intro ha; exact False.elim (ha (Finset.mem_univ _)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' a := Subtype.ext (gpaBox_ext fun l => by
    change maCoeff (star a) ((l.top.edge 0)⁻¹ * l.bot.edge 0) =
      star (maCoeff a ((l.bot.edge 0)⁻¹ * l.top.edge 0))
    rw [maCoeff_star, mul_inv_rev, inv_inv])

noncomputable def groupPsiNeg :
    (MonoidAlgebra ℂ G →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (groupSubfactorPA G).box 2 false where
  toFun φ :=
    ⟨⟨fun l => φ (MonoidAlgebra.single ((l.top.start : G)⁻¹ * (show G from l.top.finish)) 1)⟩,
    fun g l => by
      change φ (MonoidAlgebra.single
        ((g * (l.top.start : G))⁻¹ * (g * (show G from l.top.finish))) 1) = _
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]⟩
  invFun x :=
    { toFun := fun a => ∑ g : G,
        maCoeff a g * x.1.val ⟨spinPath2Neg G 1 g, spinPath2Neg G 1 g, rfl, rfl⟩
      map_add' := fun a b => by simp only [maCoeff_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [maCoeff_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  left_inv φ := LinearMap.ext fun a => by
    classical
    conv_rhs => rw [monoidAlgebra_eq_sum G a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    change maCoeff a g * φ (MonoidAlgebra.single ((1 : G)⁻¹ * g) 1) =
      φ (maCoeff a g • MonoidAlgebra.single g 1)
    rw [map_smul, smul_eq_mul, inv_one, one_mul]
  right_inv x := Subtype.ext (gpaBox_ext fun l => by
    classical
    set u : G := l.top.start
    set w : G := l.top.finish
    have hl : actLoop u
        ⟨spinPath2Neg G 1 (u⁻¹ * w), spinPath2Neg G 1 (u⁻¹ * w), rfl, rfl⟩ = l := by
      have hp : actPath u (spinPath2Neg G 1 (u⁻¹ * w)) = l.top :=
        (eq_spinPath2Neg G _).trans (by
          have hs : (actPath u (spinPath2Neg G 1 (u⁻¹ * w))).start = u := mul_one u
          have hf : (actPath u (spinPath2Neg G 1 (u⁻¹ * w))).finish = w := mul_inv_cancel_left u w
          rw [hs, hf]; exact (eq_spinPath2Neg G l.top).symm)
      exact graphLoop_ext hp (hp.trans (spinLoop2Neg_top_eq_bot G l))
    change ∑ g : G, maCoeff (MonoidAlgebra.single (u⁻¹ * w) (1 : ℂ)) g *
      x.1.val ⟨spinPath2Neg G 1 g, spinPath2Neg G 1 g, rfl, rfl⟩ = x.1.val l
    simp only [maCoeff_single, one_mul, zero_mul, ite_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    exact (x.2 u _).symm.trans (congrArg x.1.val hl))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isKacSubfactorPA_group :
    IsKacSubfactorPlanarAlgebra (MonoidAlgebra ℂ G) (groupSubfactorPA G) := by
  classical
  let P := groupSubfactorPA G
  have hdel_ne : (spinDelta G : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (spinDelta_pos G))
  have hdel_sq_c : (spinDelta G : ℂ) * (spinDelta G : ℂ) = (Fintype.card G : ℂ) := by
    rw [← Complex.ofReal_mul, spinDelta_sq, Complex.ofReal_natCast]
  have hc_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨by change spinDelta G = _; rw [finrank_monoidAlgebra]; rfl,
    finrank_invBox_zero G,
    fun b => (finrank_invBox_succ G 0 b).trans (pow_zero _),
    fun n b => by rw [finrank_monoidAlgebra]; exact finrank_invBox_succ G n b,
    ?_, ?_,
    fun n b x y => Subtype.ext (
      (groupSubfactor_fullCapR_val G b n (x * y)).trans
        ((gpaFullCapR_trace (spinPF G) b n x.1 y.1).trans
          (groupSubfactor_fullCapR_val G b n (y * x)).symm)),
    groupSubfactor_fullCapR_pos G,
    groupSubfactor_adjoin G,
    groupHaar G, groupPsiPos G, groupPsiNeg G, groupHaar_isNormalized G,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Sphericality (true)
    intro c x hx
    obtain ⟨α, hαx⟩ := invBox_one_eq_smul_one G x
    have hx' : α • P.capR 0 true 1 = c • 1 :=
      ((P.capR 0 true).map_smul α 1).symm.trans (hαx ▸ hx)
    rw [P.capR_one, smul_smul] at hx'
    have hα : α * (P.modulus : ℂ) = c :=
      smul_left_injective ℂ (invBox_zero_one_ne_zero G true) hx'
    calc P.capL 0 false x = α • P.capL 0 false 1 := by rw [hαx]; exact map_smul _ _ _
      _ = c • 1 := by rw [P.capL_one, smul_smul, hα]
  · -- Sphericality (false)
    intro c x hx
    obtain ⟨α, hαx⟩ := invBox_one_eq_smul_one G x
    have hx' : α • P.capR 0 false 1 = c • 1 :=
      ((P.capR 0 false).map_smul α 1).symm.trans (hαx ▸ hx)
    rw [P.capR_one, smul_smul] at hx'
    have hα : α * (P.modulus : ℂ) = c :=
      smul_left_injective ℂ (invBox_zero_one_ne_zero G false) hx'
    calc P.capL 0 true x = α • P.capL 0 true 1 := by rw [hαx]; exact map_smul _ _ _
      _ = c • 1 := by rw [P.capL_one, smul_smul, hα]
  · -- `ψNeg (dualMul φ ψ) = ψNeg φ * ψNeg ψ`
    intro φ ψ; refine Subtype.ext (gpaBox_ext fun l => ?_)
    change dualMul φ ψ (MonoidAlgebra.single ((l.top.start : G)⁻¹ * (show G from l.top.finish)) 1) =
      gpaMul (groupPsiNeg G φ).1.val (groupPsiNeg G ψ).1.val l
    rw [gpaMul_apply, Finset.sum_eq_single l.top]
    · rw [dif_pos ⟨rfl, rfl⟩]
      dsimp only [dualMul, LinearMap.comp_apply, pairEval]
      rw [single_comul,
        TensorProduct.lift.tmul]; rfl
    · intro m _ hm; split_ifs with hs
      · exact False.elim (hm ((eq_spinPath2Neg G m).trans
          ((congrArg₂ (spinPath2Neg G) hs.1.symm hs.2.symm).trans
            (eq_spinPath2Neg G l.top).symm)))
      · rfl
    · intro ha; exact False.elim (ha (Finset.mem_univ _))
  · -- `ψNeg counit = 1`
    refine Subtype.ext (gpaBox_ext fun l => ?_)
    change Coalgebra.counit (R := ℂ) (MonoidAlgebra.single _ (1 : ℂ)) = gpaOne l
    rw [single_counit,
      gpaOne_apply, if_pos (spinLoop2Neg_top_eq_bot G l)]
  · -- `ψNeg (dualStar φ) = star (ψNeg φ)`
    intro φ; refine Subtype.ext (gpaBox_ext fun l => ?_)
    change star (φ (HopfAlgebra.antipode (R := ℂ)
      (star (MonoidAlgebra.single ((l.top.start : G)⁻¹ * (show G from l.top.finish)) (1 : ℂ))))) =
      star (φ (MonoidAlgebra.single ((l.bot.start : G)⁻¹ * (show G from l.bot.finish)) (1 : ℂ)))
    rw [groupAlg_star_single, star_one, single_antipode,
      inv_inv, l.start_eq, l.finish_eq]
  · -- `ψPos (δ • h) = jones 0 true`
    refine Subtype.ext (gpaBox_ext fun l => ?_)
    change maCoeff ((spinDelta G : ℂ) • groupHaar G) ((l.top.edge 0)⁻¹ * l.bot.edge 0) =
      gpaJones (spinMu G) 0 true l
    have ht : l.top.edge (Fin.last 1) = l.top.init.edge (Fin.last 0) :=
      (l.top.inc_left (Fin.last 1)).trans (l.top.init.inc_right (Fin.last 0)).symm
    have hb : l.bot.edge (Fin.last 1) = l.bot.init.edge (Fin.last 0) :=
      (l.bot.inc_left (Fin.last 1)).trans (l.bot.init.inc_right (Fin.last 0)).symm
    rw [gpaJones_apply, if_pos ⟨(eq_nilPath l.top.init.init).trans
      ((congrArg (nilPath (G := spinGraph G) (b := true))
        (Subsingleton.elim _ _)).trans (eq_nilPath l.bot.init.init).symm), ht, hb⟩]
    dsimp only [groupHaar, parityShift, spinMu]
    simp only [maCoeff_smul, maCoeff_sum,
      maCoeff_single, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one,
      Real.sqrt_one, Complex.ofReal_div, Complex.ofReal_one]
    rw [← hdel_sq_c]; field_simp [hdel_ne]
  · -- `ψNeg (δ • haarTrace) = jones 0 false`
    refine Subtype.ext (gpaBox_ext fun l => ?_)
    change (spinDelta G : ℂ) *
      haarTrace (MonoidAlgebra ℂ G)
        (MonoidAlgebra.single ((l.top.start : G)⁻¹ * (show G from l.top.finish)) 1) =
      gpaJones (spinMu G) 0 false l
    rw [groupHaarTrace_single, gpaJones_apply]
    have hbot := spinLoop2Neg_top_eq_bot G l
    have he0 : l.top.init.edge (Fin.last 0) = l.top.start := l.top.init.inc_left (Fin.last 0)
    have he1 : l.top.edge (Fin.last 1) = l.top.finish := l.top.inc_right (Fin.last 1)
    by_cases huv : l.top.start = l.top.finish
    · rw [if_pos (inv_mul_eq_one.mpr huv), mul_one,
        if_pos ⟨congrArg (fun p => p.init.init) hbot,
          he1.trans (huv.symm.trans he0.symm),
          hbot ▸ he1.trans (huv.symm.trans he0.symm)⟩]
      dsimp only [parityShift, spinMu]
      rw [Real.sqrt_mul_self (le_of_lt (spinDelta_pos G)), div_one]
    · rw [if_neg (fun h => huv (eq_of_inv_mul_eq_one h)), mul_zero,
        if_neg (fun h => huv (he0.symm.trans (h.2.1.symm.trans he1)))]
  · -- `capR 1 true (ψPos a) = (δ * haarTrace a) • 1`
    intro a; rw [monoidAlgebra_eq_sum G a, map_sum, map_sum, map_sum, Finset.mul_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, map_smul, map_smul, smul_eq_mul]
    set t : ℂ := haarTrace (MonoidAlgebra ℂ G) (MonoidAlgebra.single g 1)
    change maCoeff a g • P.capR 1 true (groupPsiPos G (MonoidAlgebra.single g 1)) =
      ((spinDelta G : ℂ) * (maCoeff a g * t)) • (1 : P.box 1 true)
    rw [← mul_assoc, mul_comm ((spinDelta G : ℂ)) (maCoeff a g), mul_assoc, mul_smul]
    refine congrArg (maCoeff a g • ·) (Subtype.ext (gpaBox_ext fun l => ?_))
    change gpaCapR (spinMu G) (groupPsiPos G (MonoidAlgebra.single g 1)).1.val l =
      (spinDelta G : ℂ) * haarTrace (MonoidAlgebra ℂ G) (MonoidAlgebra.single g 1) * gpaOne l
    have hle : l.top.edge 0 = l.bot.edge 0 :=
      (l.top.inc_right 0).trans (l.finish_eq.trans (l.bot.inc_right 0).symm)
    have htb : l.top = l.bot :=
      path_init_lastEdge_inj ((eq_nilPath l.top.init).trans
        ((congrArg (nilPath (G := spinGraph G) (b := true)) (Subsingleton.elim _ _)).trans
          (eq_nilPath l.bot.init).symm)) hle
    rw [gpaCapR_apply, gpaOne_apply, if_pos htb, mul_one, groupHaarTrace_single,
      Finset.sum_eq_single (l.top.edge 0)]
    · have he : (spinGraph G).endpt (parityShift true 1) (l.top.edge 0) = l.top.finish :=
        l.top.inc_right 0
      rw [dif_pos he]
      change ((spinDelta G / 1 : ℝ) : ℂ) *
        maCoeff (MonoidAlgebra.single g (1 : ℂ)) ((l.top.edge 0)⁻¹ * l.bot.edge 0) = _
      rw [div_one, hle, inv_mul_cancel, maCoeff_single]
    · intro e _ he; exact dif_neg fun h => he (h.trans (l.top.inc_right 0).symm)
    · intro ha; exact False.elim (ha (Finset.mem_univ _))
  · -- `capL 1 false (ψPos a) = (δ * haarTrace a) • 1`
    intro a; rw [monoidAlgebra_eq_sum G a, map_sum, map_sum, map_sum, Finset.mul_sum,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, map_smul, map_smul, smul_eq_mul]
    set t : ℂ := haarTrace (MonoidAlgebra ℂ G) (MonoidAlgebra.single g 1)
    change maCoeff a g • P.capL 1 false (groupPsiPos G (MonoidAlgebra.single g 1)) =
      ((spinDelta G : ℂ) * (maCoeff a g * t)) • (1 : P.box 1 false)
    rw [← mul_assoc, mul_comm ((spinDelta G : ℂ)) (maCoeff a g), mul_assoc, mul_smul]
    refine congrArg (maCoeff a g • ·) (Subtype.ext (gpaBox_ext fun l => ?_))
    change gpaCapL (spinMu G) (groupPsiPos G (MonoidAlgebra.single g 1)).1.val l =
      (spinDelta G : ℂ) * haarTrace (MonoidAlgebra ℂ G) (MonoidAlgebra.single g 1) * gpaOne l
    have hle : l.top.edge 0 = l.bot.edge 0 :=
      (l.top.inc_left 0).trans (l.start_eq.trans (l.bot.inc_left 0).symm)
    have htb : l.top = l.bot :=
      path_init_lastEdge_inj ((eq_nilPath l.top.init).trans
        ((congrArg (nilPath (G := spinGraph G) (b := false)) l.start_eq).trans
          (eq_nilPath l.bot.init).symm)) hle
    rw [gpaCapL_apply, gpaOne_apply, if_pos htb, mul_one, groupHaarTrace_single,
      Finset.sum_eq_single l.top.start]
    · have he : (spinGraph G).endpt false l.top.start = l.top.start := rfl
      rw [dif_pos he]
      change ((spinDelta G / 1 : ℝ) : ℂ) *
        maCoeff (MonoidAlgebra.single g (1 : ℂ)) (l.top.start⁻¹ * l.top.start) = _
      rw [div_one, inv_mul_cancel, maCoeff_single]
    · intro e _ he; exact dif_neg he
    · intro ha; exact False.elim (ha (Finset.mem_univ _))
  · -- `capR 1 false (ψNeg φ) = (δ * φ h) • 1`
    intro φ; refine Subtype.ext (gpaBox_ext fun l => ?_)
    change gpaCapR (spinMu G) (groupPsiNeg G φ).1.val l =
      (spinDelta G : ℂ) * φ (groupHaar G) * gpaOne l
    have hle : l.top.edge 0 = l.bot.edge 0 :=
      (l.top.inc_left 0).trans (l.start_eq.trans (l.bot.inc_left 0).symm)
    have htb : l.top = l.bot :=
      path_init_lastEdge_inj ((eq_nilPath l.top.init).trans
        ((congrArg (nilPath (G := spinGraph G) (b := false)) l.start_eq).trans
          (eq_nilPath l.bot.init).symm)) hle
    rw [gpaCapR_apply, gpaOne_apply, if_pos htb, mul_one]
    have hterm : ∀ e : G,
        (if he : (spinGraph G).endpt true e = l.top.finish then
          ((spinMu G false e / spinMu G true l.top.finish : ℝ) : ℂ) *
            φ (MonoidAlgebra.single ((l.top.start : G)⁻¹ * e) 1)
        else 0) = ((spinDelta G : ℂ))⁻¹ * φ (MonoidAlgebra.single ((l.top.start : G)⁻¹ * e) 1) :=
      fun e => by
        have hsub : (spinGraph G).endpt true e = l.top.finish := Subsingleton.elim _ _
        rw [dif_pos hsub]; dsimp only [spinMu]
        rw [Complex.ofReal_div, Complex.ofReal_one, one_div]
    refine (Finset.sum_congr rfl fun e _ => hterm e).trans ?_
    rw [← Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft l.top.start)]
    have hcan : ∀ e : G, (l.top.start : G)⁻¹ * ((Equiv.mulLeft (l.top.start : G)) e) = e :=
      fun e => inv_mul_cancel_left _ e
    simp only [hcan]
    dsimp only [groupHaar]; rw [map_smul, map_sum, smul_eq_mul, ← hdel_sq_c]
    field_simp [hdel_ne]
  · -- `capL 1 true (ψNeg φ) = (δ * φ h) • 1`
    intro φ; refine Subtype.ext (gpaBox_ext fun l => ?_)
    change gpaCapL (spinMu G) (groupPsiNeg G φ).1.val l =
      (spinDelta G : ℂ) * φ (groupHaar G) * gpaOne l
    have hle : l.top.edge 0 = l.bot.edge 0 :=
      (l.top.inc_right 0).trans (l.finish_eq.trans (l.bot.inc_right 0).symm)
    have htb : l.top = l.bot :=
      path_init_lastEdge_inj ((eq_nilPath l.top.init).trans
        ((congrArg (nilPath (G := spinGraph G) (b := true)) (Subsingleton.elim _ _)).trans
          (eq_nilPath l.bot.init).symm)) hle
    rw [gpaCapL_apply, gpaOne_apply, if_pos htb, mul_one]
    refine (Finset.sum_congr rfl (show ∀ e ∈ (Finset.univ : Finset G),
        _ = (spinDelta G : ℂ)⁻¹ *
          φ (MonoidAlgebra.single (e⁻¹ * (show G from l.top.finish)) 1) from fun e _ => by
      have hsub : (spinGraph G).endpt true e = l.top.start := Subsingleton.elim _ _
      rw [dif_pos hsub]
      change ((1 / spinDelta G : ℝ) : ℂ) *
        φ (MonoidAlgebra.single (e⁻¹ * (show G from l.top.finish)) 1) = _
      rw [Complex.ofReal_div, Complex.ofReal_one, one_div])).trans ?_
    let wf : G := l.top.finish
    let eqv : G ≃ G :=
      { toFun := fun k => wf * k⁻¹
        invFun := fun e => e⁻¹ * wf
        left_inv := fun k => by dsimp only; group
        right_inv := fun e => by dsimp only; group }
    rw [← Finset.mul_sum, ← Equiv.sum_comp eqv]
    have hsimp : ∀ k : G, (eqv k)⁻¹ * wf = k := fun k => by dsimp [eqv]; group
    rw [Finset.sum_congr rfl fun k _ => by rw [hsimp k]]
    change (spinDelta G : ℂ)⁻¹ * (∑ k : G, φ (MonoidAlgebra.single k 1)) =
      (spinDelta G : ℂ) *
        φ ((Fintype.card G : ℂ)⁻¹ • ∑ k : G, MonoidAlgebra.single k 1)
    rw [map_smul, map_sum, smul_eq_mul, ← hdel_sq_c]
    field_simp [hdel_ne]
  · -- Smash-product exchange relation in `P.box 3 true`
    intro a φ
    let bL (ψ : MonoidAlgebra ℂ G →ₗ[ℂ] ℂ) : InvBox G 3 true :=
      P.inclL 2 false (groupPsiNeg G ψ)
    let bR : MonoidAlgebra ℂ G →ₗ[ℂ] InvBox G 3 true :=
      (P.inclR 2 true).toAlgHom.toLinearMap.comp (groupPsiPos G).toAlgEquiv.toLinearMap
    let mapL : MonoidAlgebra ℂ G →ₗ[ℂ] InvBox G 3 true :=
      (P.inclL 2 false).toAlgHom.toLinearMap.comp
        ((groupPsiNeg G).toLinearMap.comp (dualLeftAct φ))
    change bR a * bL φ =
      TensorProduct.lift ((LinearMap.mul ℂ (InvBox G 3 true)).compl₁₂ mapL bR)
        (Coalgebra.comul (R := ℂ) a)
    rw [monoidAlgebra_eq_sum G a, map_sum, Finset.sum_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [bR.map_smul, Algebra.smul_mul_assoc, LinearMap.map_smul, LinearMap.map_smul,
      single_comul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    refine congrArg (maCoeff a g • ·) (Subtype.ext (gpaBox_ext fun l => ?_))
    let xPos : GpaBox (spinGraph G) 2 true := (groupPsiPos G (MonoidAlgebra.single g 1)).1
    let xNeg : GpaBox (spinGraph G) 2 false := (groupPsiNeg G φ).1
    let xAct : GpaBox (spinGraph G) 2 false :=
      (groupPsiNeg G (dualLeftAct φ (MonoidAlgebra.single g 1))).1
    classical
    change gpaMul (gpaInclR xPos.val) (gpaInclL xNeg.val) l =
      gpaMul (gpaInclL xAct.val) (gpaInclR xPos.val) l
    have hL : gpaMul (gpaInclR xPos.val) (gpaInclL xNeg.val) l =
        gpaInclR xPos.val l * gpaInclL xNeg.val ⟨l.bot, l.bot, rfl, rfl⟩ := by
      rw [gpaMul_apply, Finset.sum_eq_single l.bot]
      · exact dif_pos ⟨l.start_eq, l.finish_eq⟩
      · intro m _ hm; split_ifs with hms
        · rw [gpaInclL_apply]; split_ifs with hme
          · exfalso
            have hme2 : m.edge (Fin.last 2) = l.bot.edge (Fin.last 2) :=
              (m.inc_right (Fin.last 2)).trans
                ((hms.2.symm.trans l.finish_eq).trans (l.bot.inc_right (Fin.last 2)).symm)
            exact hm (path_init_lastEdge_inj
              ((eq_spinPath2Pos G m.init).trans ((congrArg (spinPath2Pos G) hme).trans
                (eq_spinPath2Pos G l.bot.init).symm)) hme2)
          · exact mul_zero _
        · rfl
      · intro ha; exact False.elim (ha (Finset.mem_univ _))
    have hR : gpaMul (G := spinGraph G) (n := 3) (b := true)
          (gpaInclL xAct.val) (gpaInclR xPos.val) l =
        gpaInclL xAct.val ⟨l.top, l.top, rfl, rfl⟩ * gpaInclR xPos.val l := by
      rw [gpaMul_apply]
      refine (Finset.sum_eq_single l.top (fun m _ hm => ?_)
        (fun ha => False.elim (ha (Finset.mem_univ _)))).trans (dif_pos ⟨rfl, rfl⟩)
      split_ifs with hms
      · rw [gpaInclL_apply]; split_ifs with hme
        · exfalso
          have hme2 : m.edge (Fin.last 2) = l.top.edge (Fin.last 2) :=
            (m.inc_right (Fin.last 2)).trans
              (hms.2.symm.trans (l.top.inc_right (Fin.last 2)).symm)
          exact hm (path_init_lastEdge_inj
            ((eq_spinPath2Pos G m.init).trans ((congrArg (spinPath2Pos G) hme.symm).trans
              (eq_spinPath2Pos G l.top.init).symm)) hme2)
        · exact zero_mul _
      · rfl
    rw [hL, hR]
    have hle : l.top.edge (Fin.last 2) = l.bot.edge (Fin.last 2) :=
      (l.top.inc_right (Fin.last 2)).trans
        (l.finish_eq.trans (l.bot.inc_right (Fin.last 2)).symm)
    have heb : l.bot.edge 0 = l.bot.edge 0 := rfl
    have het : l.top.edge 0 = l.top.edge 0 := rfl
    rw [gpaInclR_apply, dif_pos hle, gpaInclL_apply, dif_pos heb, gpaInclL_apply, dif_pos het]
    let ts : G := (GraphPath.tail (G := spinGraph G) (b := false) l.top).start
    let bs : G := (GraphPath.tail (G := spinGraph G) (b := false) l.bot).start
    let tf : G := l.top.finish
    let bf : G := l.bot.finish
    have ht0 : ts = l.top.edge 0 := (l.top.inc_right 0).symm
    have hb0 : bs = l.bot.edge 0 := (l.bot.inc_right 0).symm
    have hbf : bf = tf := l.finish_eq.symm
    change maCoeff (MonoidAlgebra.single g (1 : ℂ)) ((l.top.edge 0)⁻¹ * l.bot.edge 0) *
        φ (MonoidAlgebra.single (bs⁻¹ * bf) 1) =
      φ (HopfAlgebra.antipode (R := ℂ) (MonoidAlgebra.single g 1) *
        MonoidAlgebra.single (ts⁻¹ * tf) 1) *
        maCoeff (MonoidAlgebra.single g (1 : ℂ)) ((l.top.edge 0)⁻¹ * l.bot.edge 0)
    rw [ht0, hb0, hbf, single_antipode,
      MonoidAlgebra.single_mul_single, one_mul, maCoeff_single]
    by_cases hg : g = (l.top.edge 0)⁻¹ * l.bot.edge 0
    · rw [if_pos hg, one_mul, mul_one, hg]; congr 2; group
    · rw [if_neg hg, zero_mul, mul_zero]

end GroupSubfactor3

/-! ## Section 3: The Kac algebra `ℂ[S_3]`, its irreps, and its fusion graph planar algebra -/

lemma isKacAlgebra_monoidAlg (G : Type) [Group G] [Fintype G] :
    IsKacAlgebra (MonoidAlgebra ℂ G) where
  nontrivial := inferInstance
  cstar_pos a ha := by
    classical
    have h1 : maCoeff (star a * a) 1 = 0 := congrArg (fun x => maCoeff x 1) ha
    have hexp : maCoeff (star a * a) 1 = ∑ g : G, (Complex.normSq (maCoeff a g) : ℂ) := by
      conv_lhs => rw [monoidAlgebra_eq_sum G a]
      rw [star_sum, Finset.sum_mul]
      simp only [star_smul, Finset.mul_sum, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        groupAlg_star_single, star_one, MonoidAlgebra.single_mul_single,
        one_mul, maCoeff_sum, maCoeff_smul,
        maCoeff_single]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_eq_single g]
      · rw [if_pos (inv_mul_cancel g), mul_one, Complex.star_def, Complex.mul_conj]
      · intro k _ hk
        rw [if_neg (fun h => hk (eq_of_inv_mul_eq_one h).symm), mul_zero, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ g))
    rw [hexp, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h1
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun g _ =>
      Complex.normSq_nonneg (maCoeff a g)).mp h1
    refine monoidAlg_ext fun g => Complex.normSq_eq_zero.mp (hall g (Finset.mem_univ g))
  comul_star a φ ψ := by
    rw [monoidAlgebra_eq_sum G a, star_sum, map_sum, map_sum, map_sum, map_sum, star_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hL : pairEval φ ψ
        (Coalgebra.comul (R := ℂ) (star (maCoeff a g • MonoidAlgebra.single g (1 : ℂ)))) =
        star (maCoeff a g) *
          (φ (MonoidAlgebra.single g⁻¹ 1) * ψ (MonoidAlgebra.single g⁻¹ 1)) := by
      rw [star_smul, LinearMap.map_smul, LinearMap.map_smul, groupAlg_star_single, star_one,
        single_comul]
      rfl
    have hR : star (pairEval (dualConj φ) (dualConj ψ)
        (Coalgebra.comul (R := ℂ) (maCoeff a g • MonoidAlgebra.single g (1 : ℂ)))) =
        star (maCoeff a g) *
          (φ (MonoidAlgebra.single g⁻¹ 1) * ψ (MonoidAlgebra.single g⁻¹ 1)) := by
      rw [LinearMap.map_smul, LinearMap.map_smul, single_comul, smul_eq_mul, star_mul']
      refine congrArg (star (maCoeff a g) * ·) ?_
      have hgs : star (MonoidAlgebra.single g (1 : ℂ)) = MonoidAlgebra.single g⁻¹ 1 := by
        rw [groupAlg_star_single, star_one]
      change star (star (φ (star (MonoidAlgebra.single g (1 : ℂ)))) *
        star (ψ (star (MonoidAlgebra.single g (1 : ℂ))))) = _
      rw [hgs, star_mul', star_star, star_star, mul_comm]
    exact hL.trans hR.symm
  counit_star a := by
    rw [monoidAlgebra_eq_sum G a, star_sum, map_sum, map_sum, star_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [star_smul, LinearMap.map_smul, LinearMap.map_smul, groupAlg_star_single, star_one,
      single_counit, single_counit,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  antipode_star_antipode a := by
    rw [monoidAlgebra_eq_sum G a, star_sum, map_sum, star_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [star_smul, LinearMap.map_smul, star_smul, LinearMap.map_smul, star_star,
      groupAlg_star_single, star_one, single_antipode,
      groupAlg_star_single, star_one, single_antipode, inv_inv, inv_inv]
  antipode_sq a := by
    rw [monoidAlgebra_eq_sum G a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [MonoidAlgebra.antipode_single]

abbrev S3 : Type := Equiv.Perm (Fin 3)
abbrev AS3 : Type := MonoidAlgebra ℂ S3

lemma card_S3 : Fintype.card S3 = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

lemma sign_val_c (σ : S3) :
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma sign_ne_neg_of_swap :
    (((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤˣ) : ℤ) : ℂ) = -1 := by
  have hne : (0 : Fin 3) ≠ 1 := by norm_num
  simp [Equiv.Perm.sign_swap hne]

/-- Standard `2`-dimensional representation space of `S_3` via zero-sum vectors in `Fin 3 → ℂ`. -/
def stdEmb : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v := ![v 0, v 1 - v 0, -v 1]
  map_add' u v := by funext k; fin_cases k <;> (simp; try ring)
  map_smul' c v := by funext k; fin_cases k <;> (simp; try ring)

def stdProj : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun w := ![w 0, -w 2]
  map_add' u v := by funext k; fin_cases k <;> (simp; try ring)
  map_smul' c v := by funext k; fin_cases k <;> simp

lemma stdEmb_sum (v : Fin 2 → ℂ) : (∑ k : Fin 3, stdEmb v k) = 0 := by
  rw [Fin.sum_univ_three]; simp [stdEmb]

lemma stdProj_stdEmb (v : Fin 2 → ℂ) : stdProj (stdEmb v) = v := by
  funext k; fin_cases k <;> simp [stdProj, stdEmb]

lemma stdEmb_stdProj {w : Fin 3 → ℂ} (hw : (∑ k : Fin 3, w k) = 0) :
    stdEmb (stdProj w) = w := by
  rw [Fin.sum_univ_three] at hw
  funext k; fin_cases k <;> simp [stdEmb, stdProj]
  linear_combination -hw

def permAct (σ : S3) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun w k := w (σ⁻¹ k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma permAct_sum (σ : S3) (w : Fin 3 → ℂ) :
    (∑ k : Fin 3, permAct σ w k) = ∑ k : Fin 3, w k :=
  Equiv.sum_comp σ⁻¹ w

def stdRep : S3 →* Module.End ℂ (Fin 2 → ℂ) where
  toFun σ := stdProj.comp ((permAct σ).comp stdEmb)
  map_one' := LinearMap.ext fun v => by
    change stdProj (stdEmb v) = v; exact stdProj_stdEmb v
  map_mul' σ τ := LinearMap.ext fun v => by
    change stdProj (permAct (σ * τ) (stdEmb v)) =
      stdProj (permAct σ (stdEmb (stdProj (permAct τ (stdEmb v)))))
    rw [stdEmb_stdProj ((permAct_sum τ _).trans (stdEmb_sum v))]
    exact congrArg stdProj (funext fun k => by simp [permAct, mul_inv_rev])

lemma stdEmb_stdRep (σ : S3) (v : Fin 2 → ℂ) :
    stdEmb (stdRep σ v) = permAct σ (stdEmb v) :=
  stdEmb_stdProj ((permAct_sum σ _).trans (stdEmb_sum v))

/-- Complete ordered family of irreps of `ℂ[S_3]`: `0 ↦ 1`, `1 ↦ sgn`, `2 ↦ std`. -/
def irrepS3 : Fin 3 → Type
  | ⟨0, _⟩ => ℂ
  | ⟨1, _⟩ => ℂ
  | ⟨2, _⟩ => Fin 2 → ℂ

instance instIrrepACG : (i : Fin 3) → AddCommGroup (irrepS3 i)
  | ⟨0, _⟩ => inferInstanceAs (AddCommGroup ℂ)
  | ⟨1, _⟩ => inferInstanceAs (AddCommGroup ℂ)
  | ⟨2, _⟩ => inferInstanceAs (AddCommGroup (Fin 2 → ℂ))

noncomputable instance instIrrepModC : (i : Fin 3) → Module ℂ (irrepS3 i)
  | ⟨0, _⟩ => inferInstanceAs (Module ℂ ℂ)
  | ⟨1, _⟩ => inferInstanceAs (Module ℂ ℂ)
  | ⟨2, _⟩ => inferInstanceAs (Module ℂ (Fin 2 → ℂ))

noncomputable instance instIrrepFinDim : (i : Fin 3) → FiniteDimensional ℂ (irrepS3 i)
  | ⟨0, _⟩ => inferInstanceAs (FiniteDimensional ℂ ℂ)
  | ⟨1, _⟩ => inferInstanceAs (FiniteDimensional ℂ ℂ)
  | ⟨2, _⟩ => inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))

noncomputable def irrepGroupHom : (i : Fin 3) → S3 →* Module.End ℂ (irrepS3 i)
  | ⟨0, _⟩ =>
    { toFun := fun _ => LinearMap.id
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  | ⟨1, _⟩ =>
    { toFun := fun σ => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • LinearMap.id
      map_one' := by simp; rfl
      map_mul' := fun σ τ => LinearMap.ext fun (z : ℂ) => by
        change (((Equiv.Perm.sign (σ * τ) : ℤˣ) : ℤ) : ℂ) * z =
          (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ((((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ) * z)
        rw [map_mul, Units.val_mul, Int.cast_mul, mul_assoc] }
  | ⟨2, _⟩ => stdRep

noncomputable def irrepAlgHom (i : Fin 3) : AS3 →ₐ[ℂ] Module.End ℂ (irrepS3 i) :=
  MonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ (Module.End ℂ (irrepS3 i)))
    (irrepGroupHom i) (fun c x => Algebra.commute_algebraMap_left c (irrepGroupHom i x))

noncomputable instance instIrrepModA (i : Fin 3) : Module AS3 (irrepS3 i) :=
  Module.compHom (irrepS3 i) (irrepAlgHom i).toRingHom

instance instIrrepTower (i : Fin 3) : IsScalarTower ℂ AS3 (irrepS3 i) :=
  ⟨fun c a v => by
    change irrepAlgHom i (c • a) v = c • irrepAlgHom i a v
    rw [map_smul]; rfl⟩

lemma irrep_single_smul (i : Fin 3) (σ : S3) (v : irrepS3 i) :
    (MonoidAlgebra.single σ (1 : ℂ) : AS3) • v = irrepGroupHom i σ v := by
  change irrepAlgHom i (MonoidAlgebra.single σ 1) v = _
  simp [irrepAlgHom, MonoidAlgebra.liftNCAlgHom]

lemma irrep_finrank (i : Fin 3) :
    Module.finrank ℂ (irrepS3 i) = ![1, 1, 2] i := by
  fin_cases i
  · exact Module.finrank_self ℂ
  · exact Module.finrank_self ℂ
  · exact Module.finrank_fin_fun ℂ

lemma as3_linear_to_c {M N : Type} [AddCommGroup M] [Module ℂ M] [Module AS3 M]
    [IsScalarTower ℂ AS3 M] [AddCommGroup N] [Module ℂ N] [Module AS3 N]
    [IsScalarTower ℂ AS3 N] (f : M →ₗ[AS3] N) (c : ℂ) (m : M) :
    f (c • m) = c • f m := by
  rw [← smul_one_smul AS3 c m, f.map_smul, smul_one_smul]

lemma simple_of_finrank_one {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [Module AS3 M] [IsScalarTower ℂ AS3 M] (h1 : Module.finrank ℂ M = 1) :
    IsSimpleModule AS3 M := by
  have hnt : Nontrivial (Submodule AS3 M) := by
    obtain ⟨x, hx⟩ := @exists_ne M (Module.nontrivial_of_finrank_eq_succ h1) 0
    exact ⟨⟨⊥, ⊤, fun h => hx ((Submodule.mem_bot (R := AS3)).mp (h.symm ▸ Submodule.mem_top))⟩⟩
  refine { exists_pair_ne := hnt.1, eq_bot_or_eq_top := fun N => ?_ }
  let Nc : Submodule ℂ M := N.restrictScalars ℂ
  by_cases h0 : Nc = ⊥
  · left; ext x; exact Iff.intro
      (fun hx => (Submodule.mem_bot (R := ℂ)).mp (h0 ▸ hx))
      (fun hx => ((Submodule.mem_bot (R := ℂ)).mp hx).symm ▸ N.zero_mem)
  · right
    obtain ⟨v, hv, hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hsp : Submodule.span ℂ ({v} : Set M) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hvn).trans h1.symm)
    have htop : Nc = ⊤ := top_unique (hsp ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
    ext x; exact ⟨fun _ => Submodule.mem_top, fun _ =>
      show x ∈ Nc from htop.symm ▸ Submodule.mem_top⟩

lemma stdRep_s12 (v : Fin 2 → ℂ) :
    stdRep (Equiv.swap 0 1) v = ![v 1 - v 0, v 1] := by
  have hs2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (fun h => by cases h) (fun h => by cases h)
  funext i; fin_cases i <;> simp [stdRep, stdProj, permAct, stdEmb, hs2]

lemma stdRep_s23 (v : Fin 2 → ℂ) :
    stdRep (Equiv.swap 1 2) v = ![v 0, v 0 - v 1] := by
  have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (fun h => by cases h) (fun h => by cases h)
  funext i; fin_cases i <;> simp [stdRep, stdProj, permAct, stdEmb, hs0]

lemma irrep_simple (i : Fin 3) : IsSimpleModule AS3 (irrepS3 i) := by
  fin_cases i
  · exact simple_of_finrank_one (irrep_finrank 0)
  · exact simple_of_finrank_one (irrep_finrank 1)
  · refine
      { exists_pair_ne := ⟨⊥, ⊤, fun h => by
          have hm : (show irrepS3 2 from ![1, 0]) ∈ (⊥ : Submodule AS3 (irrepS3 2)) :=
            h.symm ▸ Submodule.mem_top
          have hz : (show irrepS3 2 from ![1, 0]) = 0 := (Submodule.mem_bot (R := AS3)).mp hm
          exact (one_ne_zero : (1 : ℂ) ≠ 0) (congrFun (show (![1, 0] : Fin 2 → ℂ) = 0 from hz) 0)⟩
        eq_bot_or_eq_top := fun N => ?_ }
    by_cases h0 : N = ⊥
    · exact Or.inl h0
    · right
      obtain ⟨v, hv, hvn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      have hc : ∀ (c : ℂ) {w : irrepS3 2}, w ∈ N → c • w ∈ N := fun c {_} hw => by
        rw [← smul_one_smul AS3 c]; exact N.smul_mem _ hw
      have hs12 : ∀ {w : irrepS3 2}, w ∈ N →
          (show irrepS3 2 from stdRep (Equiv.swap 0 1) w) ∈ N := fun {w} hw => by
        have hm := N.smul_mem (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℂ)) hw
        rwa [irrep_single_smul 2] at hm
      have hs23 : ∀ {w : irrepS3 2}, w ∈ N →
          (show irrepS3 2 from stdRep (Equiv.swap 1 2) w) ∈ N := fun {w} hw => by
        have hm := N.smul_mem (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℂ)) hw
        rwa [irrep_single_smul 2] at hm
      rw [eq_top_iff]; intro u _
      let vf : Fin 2 → ℂ := v
      let uf : Fin 2 → ℂ := u
      by_cases hv1 : vf 1 = 0
      · have hv0 : vf 0 ≠ 0 := fun h => hvn (funext fun k => by fin_cases k; exact h; exact hv1)
        have he0 : (show irrepS3 2 from ![1, 0]) ∈ N := by
          have hq : (show irrepS3 2 from ![1, 0]) = (vf 0)⁻¹ • v :=
            funext fun k => by
              fin_cases k <;>
                (change _ = (vf 0)⁻¹ * vf _; simp [hv1, inv_mul_cancel₀ hv0])
          rw [hq]; exact hc (vf 0)⁻¹ hv
        have he1 : (show irrepS3 2 from ![1, 1]) ∈ N := by
          have hq : (show irrepS3 2 from ![1, 1]) =
              (show irrepS3 2 from stdRep (Equiv.swap 1 2) (![1, 0] : Fin 2 → ℂ)) := by
            change (![1, 1] : Fin 2 → ℂ) = stdRep (Equiv.swap 1 2) ![1, 0]
            rw [stdRep_s23]; funext k; fin_cases k <;> norm_num
          rw [hq]; exact hs23 he0
        have hu : u = (uf 0 - uf 1) • (show irrepS3 2 from ![1, 0]) +
            uf 1 • (show irrepS3 2 from ![1, 1]) :=
          funext fun k => by
            fin_cases k <;>
              (change uf _ = (uf 0 - uf 1) * (![1, 0] : Fin 2 → ℂ) _ +
                uf 1 * (![1, 1] : Fin 2 → ℂ) _; simp)
        rw [hu]; exact N.add_mem (hc _ he0) (hc _ he1)
      · have hvp : (show irrepS3 2 from ![1, 2]) ∈ N := by
          have hv2 : (show irrepS3 2 from vf) ∈ N := hv
          have hsum : (show irrepS3 2 from vf + stdRep (Equiv.swap 0 1) vf) ∈ N :=
            N.add_mem hv2 (hs12 hv2)
          have hq : (show irrepS3 2 from ![1, 2]) =
              (vf 1)⁻¹ • (show irrepS3 2 from vf + stdRep (Equiv.swap 0 1) vf) := by
            change (![1, 2] : Fin 2 → ℂ) = (vf 1)⁻¹ • (vf + stdRep (Equiv.swap 0 1) vf)
            rw [stdRep_s12]; funext k; fin_cases k
            · change (1 : ℂ) = (vf 1)⁻¹ * (vf 0 + (vf 1 - vf 0))
              field_simp [hv1]; ring
            · change (2 : ℂ) = (vf 1)⁻¹ * (vf 1 + vf 1)
              field_simp [hv1]; ring
          rw [hq]; exact hc (vf 1)⁻¹ hsum
        have hvm : (show irrepS3 2 from ![1, -1]) ∈ N := by
          have hq : (show irrepS3 2 from ![1, -1]) =
              (show irrepS3 2 from stdRep (Equiv.swap 1 2) (![1, 2] : Fin 2 → ℂ)) := by
            change (![1, -1] : Fin 2 → ℂ) = stdRep (Equiv.swap 1 2) ![1, 2]
            rw [stdRep_s23]; funext k; fin_cases k <;> norm_num
          rw [hq]; exact hs23 hvp
        have hu : u = ((uf 0 + uf 1) / 3) • (show irrepS3 2 from ![1, 2]) +
            ((2 * uf 0 - uf 1) / 3) • (show irrepS3 2 from ![1, -1]) :=
          funext fun k => by
            fin_cases k <;>
              (change uf _ = ((uf 0 + uf 1) / 3) * (![1, 2] : Fin 2 → ℂ) _ +
                ((2 * uf 0 - uf 1) / 3) * (![1, -1] : Fin 2 → ℂ) _; simp; ring)
        rw [hu]; exact N.add_mem (hc _ hvp) (hc _ hvm)

instance instIrrepSimple (i : Fin 3) : IsSimpleModule AS3 (irrepS3 i) :=
  irrep_simple i

lemma irrep_noniso (i j : Fin 3) (h : Nonempty (irrepS3 i ≃ₗ[AS3] irrepS3 j)) : i = j := by
  obtain ⟨f⟩ := h
  let fc : irrepS3 i ≃ₗ[ℂ] irrepS3 j :=
    { toFun := f
      invFun := f.symm
      left_inv := f.left_inv
      right_inv := f.right_inv
      map_add' := f.map_add'
      map_smul' := as3_linear_to_c f.toLinearMap }
  have hd := (irrep_finrank i).symm.trans ((LinearEquiv.finrank_eq fc).trans (irrep_finrank j))
  have h01 : ∀ g : irrepS3 0 ≃ₗ[AS3] irrepS3 1, False := fun g => by
    have hs := g.map_smul (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 : AS3)
      (show irrepS3 0 from (1 : ℂ))
    rw [irrep_single_smul 0, irrep_single_smul 1] at hs
    let z1 : ℂ := g (show irrepS3 0 from (1 : ℂ))
    replace hs : z1 = (((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤˣ) : ℤ) : ℂ) * z1 := hs
    rw [sign_ne_neg_of_swap, neg_one_mul] at hs
    have h0 : z1 = 0 := by
      have : (2 : ℂ) * z1 = 0 := by linear_combination hs
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (g.injective (h0.trans g.map_zero.symm))
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (h01 f)
  · norm_num at hd
  · exact False.elim (h01 f.symm)
  · rfl
  · norm_num at hd
  · norm_num at hd
  · norm_num at hd
  · rfl

lemma iso_of_nonzero_hom {M N : Type} [AddCommGroup M] [Module AS3 M] [IsSimpleModule AS3 M]
    [AddCommGroup N] [Module AS3 N] [IsSimpleModule AS3 N]
    (f : M →ₗ[AS3] N) (hf : f ≠ 0) : Nonempty (M ≃ₗ[AS3] N) := by
  have hker : LinearMap.ker f = ⊥ :=
    (eq_bot_or_eq_top (LinearMap.ker f)).resolve_right fun ht =>
      hf (LinearMap.ext fun x => LinearMap.mem_ker.mp (ht.symm ▸ trivial))
  have hran : LinearMap.range f = ⊤ :=
    (eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun hb =>
      hf (LinearMap.ext fun x => (Submodule.mem_bot (R := AS3)).mp
        (hb ▸ LinearMap.mem_range_self f x))
  exact ⟨LinearEquiv.ofBijective f
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩⟩

noncomputable def stdEmbedAS3 (j : Fin 3) : irrepS3 2 →ₗ[AS3] AS3 where
  toFun (v : Fin 2 → ℂ) := ((3 : ℂ)⁻¹) • ∑ σ : S3, stdEmb v (σ j) • MonoidAlgebra.single σ (1 : ℂ)
  map_add' (u : Fin 2 → ℂ) (v : Fin 2 → ℂ) := by
    change ((3 : ℂ)⁻¹) • (∑ σ : S3, stdEmb (u + v) (σ j) • MonoidAlgebra.single σ (1 : ℂ)) = _
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' a (v : irrepS3 2) := by
    have hsingle : ∀ τ : S3,
        ((3 : ℂ)⁻¹) • (∑ σ : S3,
          stdEmb (show Fin 2 → ℂ from (MonoidAlgebra.single τ (1 : ℂ) : AS3) • v) (σ j) •
            MonoidAlgebra.single σ (1 : ℂ)) =
        MonoidAlgebra.single τ (1 : ℂ) *
          (((3 : ℂ)⁻¹) • ∑ σ : S3, stdEmb v (σ j) • MonoidAlgebra.single σ (1 : ℂ)) := fun τ => by
      have hirr : (show Fin 2 → ℂ from (MonoidAlgebra.single τ (1 : ℂ) : AS3) • v) =
          stdRep τ (show Fin 2 → ℂ from v) := irrep_single_smul 2 τ v
      rw [hirr, stdEmb_stdRep, Algebra.mul_smul_comm]; congr 1
      rw [Finset.mul_sum]
      simp only [Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, permAct,
        LinearMap.coe_mk, AddHom.coe_mk]
      refine (Equiv.sum_comp (Equiv.mulLeft τ)
        (fun ρ : S3 => stdEmb v ((τ⁻¹ * ρ) j) • MonoidAlgebra.single ρ (1 : ℂ))).symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ => ?_
      change stdEmb v ((τ⁻¹ * (τ * σ)) j) • MonoidAlgebra.single (τ * σ) (1 : ℂ) = _
      rw [inv_mul_cancel_left]
    have hsm : ∀ (c : ℂ) (w : irrepS3 2),
        stdEmb (show Fin 2 → ℂ from c • w) = c • stdEmb (show Fin 2 → ℂ from w) :=
      fun c w => stdEmb.map_smul c w
    have hsum : ∀ (s : Finset S3) (F : S3 → irrepS3 2) (k : Fin 3),
        stdEmb (show Fin 2 → ℂ from ∑ τ ∈ s, F τ) k =
          ∑ τ ∈ s, stdEmb (show Fin 2 → ℂ from F τ) k := fun s F k => by
      induction s using Finset.induction_on with
      | empty => exact congrFun stdEmb.map_zero k
      | insert x s hx ih =>
        have hadd : (show Fin 2 → ℂ from ∑ τ ∈ insert x s, F τ) =
            (show Fin 2 → ℂ from F x) + (show Fin 2 → ℂ from ∑ τ ∈ s, F τ) :=
          Finset.sum_insert hx
        rw [hadd, map_add, Pi.add_apply, Finset.sum_insert hx, ih]
    change ((3 : ℂ)⁻¹) • (∑ σ : S3, stdEmb (show Fin 2 → ℂ from a • v) (σ j) •
        MonoidAlgebra.single σ (1 : ℂ)) =
      a * (((3 : ℂ)⁻¹) • ∑ σ : S3, stdEmb v (σ j) • MonoidAlgebra.single σ (1 : ℂ))
    conv_lhs => rw [monoidAlgebra_eq_sum S3 a]
    conv_rhs => rw [monoidAlgebra_eq_sum S3 a]
    rw [Finset.sum_smul, Finset.sum_mul]
    have hlhs : ((3 : ℂ)⁻¹) • (∑ σ : S3,
        stdEmb (show Fin 2 → ℂ from
          ∑ τ : S3, (maCoeff a τ • (MonoidAlgebra.single τ (1 : ℂ) : AS3)) • v) (σ j) •
          MonoidAlgebra.single σ (1 : ℂ)) =
        ∑ τ : S3, maCoeff a τ • (((3 : ℂ)⁻¹) • ∑ σ : S3,
          stdEmb (show Fin 2 → ℂ from (MonoidAlgebra.single τ (1 : ℂ) : AS3) • v) (σ j) •
            MonoidAlgebra.single σ (1 : ℂ)) := by
      simp_rw [hsum Finset.univ, Finset.sum_smul]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [smul_comm (maCoeff a τ) ((3 : ℂ)⁻¹)]
      refine congrArg (fun z : AS3 => (3 : ℂ)⁻¹ • z) ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [smul_assoc (maCoeff a τ), hsm, Pi.smul_apply, smul_eq_mul, mul_smul]
    refine hlhs.trans (Finset.sum_congr rfl fun τ _ => ?_)
    rw [hsingle τ, Algebra.smul_mul_assoc]

lemma s3_fix_formula (σ : S3) :
    ((6 : ℂ)⁻¹) + ((6 : ℂ)⁻¹) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) +
      ((3 : ℂ)⁻¹) * (∑ j : Fin 3, if σ j = j then (2 / 3 : ℂ) else (-1 / 3 : ℂ)) =
      if σ = 1 then 1 else 0 := by
  by_cases h1 : σ = 1
  · subst h1
    simp only [Equiv.Perm.coe_one, id_eq, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one, Equiv.Perm.sign_one,
      Units.val_one, Int.cast_one]
    norm_num
  · rw [if_neg h1]
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by norm_num)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
    have hfix : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → σ a = a → σ b = b → False := by
      intro a b c hab hac hbc ha hb
      have huniv : ∀ x : Fin 3, x = a ∨ x = b ∨ x = c := fun x => by
        have hcard : ({a, b, c} : Finset (Fin 3)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
        have hmem : x ∈ ({a, b, c} : Finset (Fin 3)) := by
          rw [Finset.eq_univ_of_card _ (hcard.trans (Fintype.card_fin 3).symm)]
          exact Finset.mem_univ x
        simpa using hmem
      have hca : σ c ≠ a := fun h => hac.symm (σ.injective (h.trans ha.symm))
      have hcb : σ c ≠ b := fun h => hbc.symm (σ.injective (h.trans hb.symm))
      have hc : σ c = c := ((huniv (σ c)).resolve_left hca).resolve_left hcb
      exact h1 (Equiv.ext fun x => by rcases huniv x with rfl | rfl | rfl <;> assumption)
    have hswap : ∀ a b : Fin 3, σ a = b → σ b = a →
        (∀ x, x ≠ a → x ≠ b → σ x = x) → σ = Equiv.swap a b := fun a b ha hb ho =>
      Equiv.ext fun x => by
        by_cases hxa : x = a
        · rw [hxa, ha, Equiv.swap_apply_left]
        · by_cases hxb : x = b
          · rw [hxb, hb, Equiv.swap_apply_right]
          · rw [ho x hxa hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    have h3 : ∀ x : Fin 3, x ≠ 0 → x ≠ 1 → x = 2 := fun x h0 h1' => by
      fin_cases x
      · exact False.elim (h0 rfl)
      · exact False.elim (h1' rfl)
      · rfl
    have h31 : ∀ x : Fin 3, x ≠ 0 → x ≠ 2 → x = 1 := fun x h0 h2 => by
      fin_cases x
      · exact False.elim (h0 rfl)
      · rfl
      · exact False.elim (h2 rfl)
    have h30 : ∀ x : Fin 3, x ≠ 1 → x ≠ 2 → x = 0 := fun x h1' h2 => by
      fin_cases x
      · rfl
      · exact False.elim (h1' rfl)
      · exact False.elim (h2 rfl)
    rw [Fin.sum_univ_three]
    by_cases f0 : σ 0 = 0
    · have f1 : σ 1 ≠ 1 := fun h => hfix 0 1 2 h01 h02 h12 f0 h
      have f2 : σ 2 ≠ 2 := fun h => hfix 0 2 1 h02 h01 h12.symm f0 h
      have hs1 : σ 1 = 2 := h3 (σ 1) (fun h => h01.symm (σ.injective (h.trans f0.symm))) f1
      have hs2 : σ 2 = 1 := h31 (σ 2) (fun h => h02.symm (σ.injective (h.trans f0.symm))) f2
      have heq : σ = Equiv.swap 1 2 :=
        hswap 1 2 hs1 hs2 fun x hx1 hx2 => (h30 x hx1 hx2).symm ▸ f0
      rw [if_pos f0, if_neg f1, if_neg f2, heq, Equiv.Perm.sign_swap h12]; norm_num
    · by_cases f1 : σ 1 = 1
      · have f2 : σ 2 ≠ 2 := fun h => hfix 1 2 0 h12 h01.symm h02.symm f1 h
        have hs0 : σ 0 = 2 := h3 (σ 0) f0 (fun h => h01 (σ.injective (h.trans f1.symm)))
        have hs2 : σ 2 = 0 := h30 (σ 2) (fun h => h12.symm (σ.injective (h.trans f1.symm))) f2
        have heq : σ = Equiv.swap 0 2 :=
          hswap 0 2 hs0 hs2 fun x hx0 hx2 => (h31 x hx0 hx2).symm ▸ f1
        rw [if_neg f0, if_pos f1, if_neg f2, heq, Equiv.Perm.sign_swap h02]; norm_num
      · by_cases f2 : σ 2 = 2
        · have hs0 : σ 0 = 1 := h31 (σ 0) f0 (fun h => h02 (σ.injective (h.trans f2.symm)))
          have hs1 : σ 1 = 0 := h30 (σ 1) f1 (fun h => h12 (σ.injective (h.trans f2.symm)))
          have heq : σ = Equiv.swap 0 1 :=
            hswap 0 1 hs0 hs1 fun x hx0 hx1 => (h3 x hx0 hx1).symm ▸ f2
          rw [if_neg f0, if_neg f1, if_pos f2, heq, Equiv.Perm.sign_swap h01]; norm_num
        · have hsign : Equiv.Perm.sign σ = 1 := by
            by_cases hs0 : σ 0 = 1
            · have hs1 : σ 1 = 2 := h3 (σ 1)
                (fun h => f2 (h3 (σ 2) (fun k => h12 (σ.injective (h.trans k.symm)))
                  (fun k => h02 (σ.injective (hs0.trans k.symm))))) f1
              have hs2 : σ 2 = 0 :=
                h30 (σ 2) (fun k => h02 (σ.injective (hs0.trans k.symm))) f2
              have heq : σ = Equiv.swap 0 2 * Equiv.swap 0 1 := Equiv.ext fun x => by
                fin_cases x
                · exact hs0.trans (by
                    change (1 : Fin 3) = Equiv.swap 0 2 (Equiv.swap 0 1 0)
                    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01.symm h12])
                · exact hs1.trans (by
                    change (2 : Fin 3) = Equiv.swap 0 2 (Equiv.swap 0 1 1)
                    rw [Equiv.swap_apply_right, Equiv.swap_apply_left])
                · exact hs2.trans (by
                    change (0 : Fin 3) = Equiv.swap 0 2 (Equiv.swap 0 1 2)
                    rw [Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right])
              rw [heq, map_mul, Equiv.Perm.sign_swap h02, Equiv.Perm.sign_swap h01]; norm_num
            · have hs02 : σ 0 = 2 := h3 (σ 0) f0 hs0
              have hs2 : σ 2 = 1 := h31 (σ 2)
                (fun h => f1 (h31 (σ 1) (fun k => h12 (σ.injective (k.trans h.symm)))
                  (fun k => h01 (σ.injective (hs02.trans k.symm))))) f2
              have hs1 : σ 1 = 0 :=
                h30 (σ 1) f1 (fun k => h01 (σ.injective (hs02.trans k.symm)))
              have heq : σ = Equiv.swap 0 1 * Equiv.swap 0 2 := Equiv.ext fun x => by
                fin_cases x
                · exact hs02.trans (by
                    change (2 : Fin 3) = Equiv.swap 0 1 (Equiv.swap 0 2 0)
                    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm])
                · exact hs1.trans (by
                    change (0 : Fin 3) = Equiv.swap 0 1 (Equiv.swap 0 2 1)
                    rw [Equiv.swap_apply_of_ne_of_ne h01.symm h12, Equiv.swap_apply_right])
                · exact hs2.trans (by
                    change (1 : Fin 3) = Equiv.swap 0 1 (Equiv.swap 0 2 2)
                    rw [Equiv.swap_apply_right, Equiv.swap_apply_left])
              rw [heq, map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h02]; norm_num
          rw [if_neg f0, if_neg f1, if_neg f2, hsign]; norm_num

lemma as3_one_decomp :
    (1 : AS3) =
      ((6 : ℂ)⁻¹) • (∑ σ : S3, MonoidAlgebra.single σ (1 : ℂ)) +
      ((6 : ℂ)⁻¹) • (∑ σ : S3,
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ)) +
      (stdEmbedAS3 0 ![2 / 3, 1 / 3] + stdEmbedAS3 1 ![-1 / 3, 1 / 3] +
        stdEmbedAS3 2 ![-1 / 3, -2 / 3]) := by
  refine monoidAlg_ext fun σ => ?_
  have hb : ∀ j k : Fin 3,
      stdEmb (![![2 / 3, 1 / 3], ![-1 / 3, 1 / 3], ![-1 / 3, -2 / 3]] j) k =
        if k = j then (2 / 3 : ℂ) else (-1 / 3 : ℂ) := fun j k => by
    fin_cases j <;> fin_cases k <;> simp [stdEmb] <;> norm_num
  symm
  have hse : ∀ (j : Fin 3) (v : Fin 2 → ℂ), stdEmbedAS3 j (show irrepS3 2 from v) =
      (3 : ℂ)⁻¹ • ∑ τ : S3, stdEmb v (τ j) • MonoidAlgebra.single τ (1 : ℂ) := fun _ _ => rfl
  rw [hse 0 ![2 / 3, 1 / 3], hse 1 ![-1 / 3, 1 / 3], hse 2 ![-1 / 3, -2 / 3]]
  simp only [maCoeff_add, maCoeff_smul, maCoeff_sum,
    maCoeff_single, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, MonoidAlgebra.one_def]
  have h1 : stdEmb (![2 / 3, 1 / 3] : Fin 2 → ℂ) (σ 0) =
      if σ 0 = 0 then (2 / 3 : ℂ) else (-1 / 3 : ℂ) := hb 0 (σ 0)
  have h2 : stdEmb (![-1 / 3, 1 / 3] : Fin 2 → ℂ) (σ 1) =
      if σ 1 = 1 then (2 / 3 : ℂ) else (-1 / 3 : ℂ) := hb 1 (σ 1)
  have h3 : stdEmb (![-1 / 3, -2 / 3] : Fin 2 → ℂ) (σ 2) =
      if σ 2 = 2 then (2 / 3 : ℂ) else (-1 / 3 : ℂ) := hb 2 (σ 2)
  rw [h1, h2, h3]
  have hsf := s3_fix_formula σ
  rw [Fin.sum_univ_three] at hsf
  refine Eq.trans (by ring) (hsf.trans ?_)
  by_cases h1 : σ = 1 <;> simp [h1, eq_comm]

lemma isCompleteIrrep_S3 : IsCompleteOrderedIrrepFamily AS3 3 irrepS3 where
  simple := irrep_simple
  pairwise_noniso := irrep_noniso
  complete := fun M _ _ _ _ _ hM => by
    obtain ⟨m, hm⟩ : ∃ m : M, m ≠ 0 := by
      by_contra hall; push Not at hall
      exact IsSimpleOrder.bot_ne_top (α := Submodule AS3 M)
        (eq_top_iff.mpr fun y _ => (hall y).symm ▸ Submodule.zero_mem ⊥)
    set u₀ : AS3 := ((6 : ℂ)⁻¹) • ∑ σ : S3, MonoidAlgebra.single σ (1 : ℂ)
    set u₁ : AS3 := ((6 : ℂ)⁻¹) • ∑ σ : S3,
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ)
    by_cases h0 : u₀ • m ≠ 0
    · let f : irrepS3 0 →ₗ[AS3] M :=
        { toFun := fun (c : ℂ) => (c • u₀) • m
          map_add' := fun (c : ℂ) (d : ℂ) => by
            change ((c + d) • u₀) • m = (c • u₀) • m + (d • u₀) • m
            rw [add_smul, add_smul]
          map_smul' := fun a (c : irrepS3 0) => by
            have hsu : ∀ (s : Finset S3) (F : S3 → irrepS3 0),
                ((show ℂ from ∑ g ∈ s, F g) • u₀) • m =
                  ∑ g ∈ s, ((show ℂ from F g) • u₀) • m := fun s F =>
              Finset.induction_on s (by change ((0 : ℂ) • u₀) • m = 0; simp) fun x s hx ih => by
                have ha : (show ℂ from ∑ g ∈ insert x s, F g) =
                    (show ℂ from F x) + (show ℂ from ∑ g ∈ s, F g) := Finset.sum_insert hx
                rw [ha, add_smul, add_smul, Finset.sum_insert hx, ih]
            change ((show ℂ from a • c) • u₀) • m = a • (((show ℂ from c) • u₀) • m)
            conv_lhs => rw [monoidAlgebra_eq_sum S3 a]
            conv_rhs => rw [monoidAlgebra_eq_sum S3 a]
            rw [Finset.sum_smul, Finset.sum_smul]
            refine (hsu Finset.univ fun τ =>
              (maCoeff a τ • MonoidAlgebra.single τ 1 : AS3) • c).trans ?_
            refine Finset.sum_congr rfl fun τ _ => ?_
            have hτ : MonoidAlgebra.single τ (1 : ℂ) * u₀ = u₀ := by
              dsimp only [u₀]; rw [Algebra.mul_smul_comm, Finset.mul_sum]; congr 1
              simp only [MonoidAlgebra.single_mul_single, one_mul]
              exact Equiv.sum_comp (Equiv.mulLeft τ)
                (fun k : S3 => MonoidAlgebra.single k (1 : ℂ))
            let cf : ℂ := c
            have hact : (show ℂ from (maCoeff a τ • MonoidAlgebra.single τ (1 : ℂ) : AS3) • c) =
                maCoeff a τ * cf := by
              rw [smul_assoc (maCoeff a τ), irrep_single_smul 0]; rfl
            rw [hact]
            calc ((maCoeff a τ * cf) • u₀) • m
                = maCoeff a τ • ((cf • u₀) • m) := by
                    rw [mul_smul, smul_assoc (maCoeff a τ) (cf • u₀) m]
              _ = maCoeff a τ • ((MonoidAlgebra.single τ (1 : ℂ) : AS3) • ((cf • u₀) • m)) := by
                    have hmu : (MonoidAlgebra.single τ (1 : ℂ) : AS3) * (cf • u₀) = cf • u₀ := by
                      rw [Algebra.mul_smul_comm, hτ]
                    rw [← mul_smul (MonoidAlgebra.single τ (1 : ℂ)) (cf • u₀) m, hmu]
              _ = (maCoeff a τ • MonoidAlgebra.single τ (1 : ℂ) : AS3) • ((cf • u₀) • m) :=
                    (smul_assoc (maCoeff a τ) _ _).symm }
      have hne : f ≠ 0 := fun hf => h0 (by
        have h1 := LinearMap.congr_fun hf (show irrepS3 0 from (1 : ℂ))
        change ((1 : ℂ) • u₀) • m = 0 at h1; rwa [one_smul] at h1)
      obtain ⟨e⟩ := iso_of_nonzero_hom f hne
      exact ⟨0, ⟨e.symm⟩⟩
    · push Not at h0
      by_cases h1 : u₁ • m ≠ 0
      · let f : irrepS3 1 →ₗ[AS3] M :=
          { toFun := fun (c : ℂ) => (c • u₁) • m
            map_add' := fun (c : ℂ) (d : ℂ) => by
              change ((c + d) • u₁) • m = (c • u₁) • m + (d • u₁) • m
              rw [add_smul, add_smul]
            map_smul' := fun a (c : irrepS3 1) => by
              have hsu : ∀ (s : Finset S3) (F : S3 → irrepS3 1),
                  ((show ℂ from ∑ g ∈ s, F g) • u₁) • m =
                    ∑ g ∈ s, ((show ℂ from F g) • u₁) • m := fun s F =>
                Finset.induction_on s (by change ((0 : ℂ) • u₁) • m = 0; simp) fun x s hx ih => by
                  have ha : (show ℂ from ∑ g ∈ insert x s, F g) =
                      (show ℂ from F x) + (show ℂ from ∑ g ∈ s, F g) := Finset.sum_insert hx
                  rw [ha, add_smul, add_smul, Finset.sum_insert hx, ih]
              change ((show ℂ from a • c) • u₁) • m = a • (((show ℂ from c) • u₁) • m)
              conv_lhs => rw [monoidAlgebra_eq_sum S3 a]
              conv_rhs => rw [monoidAlgebra_eq_sum S3 a]
              rw [Finset.sum_smul, Finset.sum_smul]
              refine (hsu Finset.univ fun τ =>
                (maCoeff a τ • MonoidAlgebra.single τ 1 : AS3) • c).trans ?_
              refine Finset.sum_congr rfl fun τ _ => ?_
              let sτ : ℂ := (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℂ)
              have hsτ2 : sτ * sτ = 1 := by
                dsimp only [sτ]
                rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;> norm_num
              have hτ : MonoidAlgebra.single τ (1 : ℂ) * u₁ = sτ • u₁ := by
                dsimp only [u₁]
                rw [Algebra.mul_smul_comm, smul_comm sτ (6 : ℂ)⁻¹]
                refine congrArg (fun z : AS3 => (6 : ℂ)⁻¹ • z) ?_
                rw [Finset.mul_sum, Finset.smul_sum]
                symm
                refine (Equiv.sum_comp (Equiv.mulLeft τ)
                  (fun ρ : S3 => sτ • ((((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) •
                    MonoidAlgebra.single ρ (1 : ℂ)))).symm.trans ?_
                refine Finset.sum_congr rfl fun σ _ => ?_
                change sτ • ((((Equiv.Perm.sign (τ * σ) : ℤˣ) : ℤ) : ℂ) •
                  MonoidAlgebra.single (τ * σ) (1 : ℂ)) = _
                rw [map_mul, Units.val_mul, Int.cast_mul, smul_smul, ← mul_assoc, hsτ2, one_mul,
                  Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]
              let cf : ℂ := c
              have hact :
                  (show ℂ from (maCoeff a τ • MonoidAlgebra.single τ (1 : ℂ) : AS3) • c) =
                    maCoeff a τ * (sτ * cf) := by
                rw [smul_assoc (maCoeff a τ), irrep_single_smul 1]; rfl
              rw [hact]
              calc ((maCoeff a τ * (sτ * cf)) • u₁) • m
                  = maCoeff a τ • (((cf * sτ) • u₁) • m) := by
                      rw [mul_comm sτ cf, mul_smul, smul_assoc (maCoeff a τ) _ m]
                _ = maCoeff a τ • ((MonoidAlgebra.single τ (1 : ℂ) : AS3) • ((cf • u₁) • m)) := by
                      have hmu : (MonoidAlgebra.single τ (1 : ℂ) : AS3) * (cf • u₁) =
                          (cf * sτ) • u₁ := by
                        rw [Algebra.mul_smul_comm, hτ, smul_smul]
                      rw [← mul_smul (MonoidAlgebra.single τ (1 : ℂ)) (cf • u₁) m, hmu]
                _ = (maCoeff a τ • MonoidAlgebra.single τ (1 : ℂ) : AS3) • ((cf • u₁) • m) :=
                      (smul_assoc (maCoeff a τ) _ _).symm }
        have hne : f ≠ 0 := fun hf => h1 (by
          have h1' := LinearMap.congr_fun hf (show irrepS3 1 from (1 : ℂ))
          change ((1 : ℂ) • u₁) • m = 0 at h1'; rwa [one_smul] at h1')
        obtain ⟨e⟩ := iso_of_nonzero_hom f hne
        exact ⟨1, ⟨e.symm⟩⟩
      · push Not at h1
        have h2 : ∃ j : Fin 3, ∃ v : irrepS3 2, (stdEmbedAS3 j v) • m ≠ 0 := by
          by_contra hall; push Not at hall
          have hone := congrArg (· • m) as3_one_decomp
          rw [one_smul, add_smul, add_smul, add_smul, add_smul, h0, h1,
            hall 0 ![2 / 3, 1 / 3], hall 1 ![-1 / 3, 1 / 3], hall 2 ![-1 / 3, -2 / 3]] at hone
          simp at hone; exact hm hone
        obtain ⟨j, v, hv⟩ := h2
        let f : irrepS3 2 →ₗ[AS3] M :=
          { toFun := fun w => (stdEmbedAS3 j w) • m
            map_add' := fun w₁ w₂ => by rw [map_add, add_smul]
            map_smul' := fun a w => by
              change (stdEmbedAS3 j (a • w)) • m = a • ((stdEmbedAS3 j w) • m)
              rw [(stdEmbedAS3 j).map_smul, smul_eq_mul, mul_smul] }
        have hne : f ≠ 0 := fun hf => hv (LinearMap.congr_fun hf v)
        obtain ⟨e⟩ := iso_of_nonzero_hom f hne
        exact ⟨2, ⟨e.symm⟩⟩
  dim_mono := fun i j hij => by
    change Module.finrank ℂ (irrepS3 i) ≤ Module.finrank ℂ (irrepS3 j)
    rw [irrep_finrank, irrep_finrank]
    fin_cases i <;> fin_cases j <;> simp_all
  has_unit_dim := ⟨0, rfl, irrep_finrank 0⟩

/-! ### Exact computation of all 27 fusion multiplicities `fusionMult AS3 irrepS3 i j k` -/

def as3HomSub (M N : Type) [AddCommGroup M] [Module ℂ M] [Module AS3 M]
    [IsScalarTower ℂ AS3 M] [AddCommGroup N] [Module ℂ N] [Module AS3 N]
    [IsScalarTower ℂ AS3 N] : Submodule ℂ (M →ₗ[ℂ] N) where
  carrier := { f | ∀ (σ : S3) (m : M),
    f ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • m) =
      (MonoidAlgebra.single σ (1 : ℂ) : AS3) • f m }
  zero_mem' σ m := by simp
  add_mem' {f g} hf hg σ m := by simp [hf σ m, hg σ m, smul_add]
  smul_mem' c {f} hf σ m := by
    simp only [LinearMap.smul_apply, hf σ m]
    rw [← smul_one_smul AS3 c, ← smul_one_smul AS3 c (f m),
      smul_smul, smul_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul, mul_one]

lemma mem_comulHom_iff {M N K : Type} [AddCommGroup M] [Module ℂ M] [Module AS3 M]
    [IsScalarTower ℂ AS3 M] [AddCommGroup N] [Module ℂ N] [Module AS3 N] [IsScalarTower ℂ AS3 N]
    [AddCommGroup K] [Module ℂ K] [Module AS3 K] [IsScalarTower ℂ AS3 K]
    (f : M ⊗[ℂ] N →ₗ[ℂ] K) :
    f ∈ comulHomSubmodule AS3 M N K ↔
      ∀ (σ : S3) (m : M) (n : N),
        f (((MonoidAlgebra.single σ (1 : ℂ) : AS3) • m) ⊗ₜ[ℂ]
          ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • n)) =
          (MonoidAlgebra.single σ (1 : ℂ) : AS3) • f (m ⊗ₜ[ℂ] n) := by
  simp only [comulHomSubmodule, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    sub_eq_zero]
  have hsingle : ∀ (σ : S3) (m : M) (n : N),
      comulAction AS3 M N (MonoidAlgebra.single σ 1) (m ⊗ₜ[ℂ] n) =
        ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • m) ⊗ₜ[ℂ]
          ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • n) := fun σ m n => by
    dsimp only [comulAction]
    rw [single_comul]; rfl
  refine ⟨fun h σ m n => ?_, fun h a => LinearMap.ext fun z => ?_⟩
  · have := LinearMap.congr_fun (h (MonoidAlgebra.single σ 1)) (m ⊗ₜ n)
    change (MonoidAlgebra.single σ (1 : ℂ) : AS3) • f (m ⊗ₜ n) =
      f (comulAction AS3 M N (MonoidAlgebra.single σ 1) (m ⊗ₜ n)) at this
    rw [hsingle] at this; exact this.symm
  · refine TensorProduct.induction_on z (by simp) (fun m n => ?_) (fun x y hx hy => by
      change a • f (x + y) = f (comulAction AS3 M N a (x + y))
      rw [map_add, smul_add, map_add, map_add]; exact congrArg₂ (· + ·) hx hy)
    change a • f (m ⊗ₜ n) = f (comulAction AS3 M N a (m ⊗ₜ n))
    rw [monoidAlgebra_eq_sum S3 a, Finset.sum_smul]
    have hca : comulAction AS3 M N (∑ σ : S3, maCoeff a σ • MonoidAlgebra.single σ (1 : ℂ))
        (m ⊗ₜ n) = ∑ σ : S3, maCoeff a σ •
          comulAction AS3 M N (MonoidAlgebra.single σ 1) (m ⊗ₜ n) := by
      dsimp only [comulAction]; rw [map_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun σ _ => by rw [map_smul, map_smul]; rfl
    rw [hca, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_assoc (maCoeff a σ), ← h σ m n, ← LinearMap.map_smul, ← hsingle, ← LinearMap.map_smul]

lemma finrank_as3HomSub_irrep (i k : Fin 3) :
    Module.finrank ℂ (as3HomSub (irrepS3 i) (irrepS3 k)) = if i = k then 1 else 0 := by
  by_cases hik : i = k
  · subst hik; rw [if_pos rfl]
    have hid : (LinearMap.id : irrepS3 i →ₗ[ℂ] irrepS3 i) ∈ as3HomSub (irrepS3 i) (irrepS3 i) :=
      fun _ _ => rfl
    have hne : (⟨LinearMap.id, hid⟩ : as3HomSub (irrepS3 i) (irrepS3 i)) ≠ 0 := fun h => by
      have h0 := congrArg Subtype.val h
      fin_cases i
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (LinearMap.congr_fun h0 (show irrepS3 0 from (1 : ℂ)))
      · exact (one_ne_zero : (1 : ℂ) ≠ 0) (LinearMap.congr_fun h0 (show irrepS3 1 from (1 : ℂ)))
      · exact one_ne_zero (congrFun (LinearMap.congr_fun h0 ![1, 0]) 0)
    have hsp : Submodule.span ℂ
        ({(⟨LinearMap.id, hid⟩ : as3HomSub (irrepS3 i) (irrepS3 i))} : Set _) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨f, hf⟩ _
      rw [Submodule.mem_span_singleton]
      fin_cases i
      · refine ⟨f (1 : ℂ), Subtype.ext (LinearMap.ext fun z => ?_)⟩
        let u0 : irrepS3 0 := (1 : ℂ)
        let f0 : ℂ := f u0
        let zc : ℂ := z
        have hz : (f (zc • u0) : ℂ) = zc * f0 := f.map_smul zc u0
        have hzu : z = zc • u0 := (mul_one zc).symm
        exact ((congrArg (fun w : irrepS3 0 => (f w : ℂ)) hzu).trans
          (hz.trans (mul_comm zc f0))).symm
      · refine ⟨f (1 : ℂ), Subtype.ext (LinearMap.ext fun z => ?_)⟩
        let u1 : irrepS3 1 := (1 : ℂ)
        let f1 : ℂ := f u1
        let zc : ℂ := z
        have hz : (f (zc • u1) : ℂ) = zc * f1 := f.map_smul zc u1
        have hzu : z = zc • u1 := (mul_one zc).symm
        exact ((congrArg (fun w : irrepS3 1 => (f w : ℂ)) hzu).trans
          (hz.trans (mul_comm zc f1))).symm
      · have hs12 := hf (Equiv.swap 0 1) ![1, 0]
        replace hs12 : f ((MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 : AS3) •
            (show irrepS3 2 from ![1, 0])) =
          (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 : AS3) •
            f (show irrepS3 2 from ![1, 0]) := hs12
        rw [irrep_single_smul 2, irrep_single_smul 2] at hs12
        change f (stdRep (Equiv.swap 0 1) ![1, 0]) = stdRep (Equiv.swap 0 1) (f ![1, 0]) at hs12
        have he0 : stdRep (Equiv.swap 0 1) ![1, 0] = -(![1, 0] : Fin 2 → ℂ) := by
          rw [stdRep_s12]; funext r; fin_cases r <;> simp
        have hneg : f (show irrepS3 2 from -![1, 0]) = -f (show irrepS3 2 from ![1, 0]) :=
          f.map_neg (show irrepS3 2 from ![1, 0])
        replace hs12 : f (show irrepS3 2 from stdRep (Equiv.swap 0 1) ![1, 0]) =
          stdRep (Equiv.swap 0 1) (f (show irrepS3 2 from ![1, 0])) := hs12
        rw [he0, hneg] at hs12
        let w0 : Fin 2 → ℂ := f (show irrepS3 2 from ![1, 0])
        replace hs12 : -w0 = stdRep (Equiv.swap 0 1) w0 := hs12
        rw [stdRep_s12] at hs12
        have hf1 : w0 1 = 0 := by
          have h1 : -w0 1 = w0 1 := congrFun hs12 1
          exact (mul_eq_zero.mp
            (show (2 : ℂ) * w0 1 = 0 by linear_combination -h1)).resolve_left two_ne_zero
        set α : ℂ := w0 0
        have hfe0 : f ![1, 0] = α • (![1, 0] : Fin 2 → ℂ) := by
          change w0 = α • (![1, 0] : Fin 2 → ℂ)
          funext r; fin_cases r
          · simp [α]
          · change w0 1 = α * 0
            rw [hf1, mul_zero]
        have hfe1 : f ![1, 1] = α • (![1, 1] : Fin 2 → ℂ) := by
          have hs23 := hf (Equiv.swap 1 2) ![1, 0]
          replace hs23 : f ((MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1 : AS3) •
              (show irrepS3 2 from ![1, 0])) =
            (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1 : AS3) •
              f (show irrepS3 2 from ![1, 0]) := hs23
          rw [irrep_single_smul 2, irrep_single_smul 2] at hs23
          change f (stdRep (Equiv.swap 1 2) ![1, 0]) = stdRep (Equiv.swap 1 2) (f ![1, 0]) at hs23
          have : stdRep (Equiv.swap 1 2) ![1, 0] = ![1, 1] := by
            rw [stdRep_s23]; funext r; fin_cases r <;> simp
          rw [this, hfe0, map_smul, this] at hs23; exact hs23
        refine ⟨α, Subtype.ext (LinearMap.ext fun u => ?_)⟩
        let uf : Fin 2 → ℂ := u
        change α • uf = f u
        have hu : u = (uf 0 - uf 1) • (show irrepS3 2 from ![1, 0]) +
            uf 1 • (show irrepS3 2 from ![1, 1]) :=
          funext fun r => by
            fin_cases r <;>
              (change uf _ = (uf 0 - uf 1) * (![1, 0] : Fin 2 → ℂ) _ +
                uf 1 * (![1, 1] : Fin 2 → ℂ) _; simp)
        conv_rhs => rw [hu]
        rw [f.map_add, f.map_smul, f.map_smul]
        change α • uf = (uf 0 - uf 1) • f (show irrepS3 2 from ![1, 0]) +
          uf 1 • f (show irrepS3 2 from ![1, 1])
        have he0' : f (show irrepS3 2 from ![1, 0]) = α • (show irrepS3 2 from ![1, 0]) := hfe0
        have he1' : f (show irrepS3 2 from ![1, 1]) = α • (show irrepS3 2 from ![1, 1]) := hfe1
        rw [he0', he1', smul_comm (uf 0 - uf 1) α, smul_comm (uf 1) α, ← smul_add, ← hu]; rfl
    rw [← finrank_top, ← hsp, finrank_span_singleton hne]
  · rw [if_neg hik]
    have hsub : Subsingleton (as3HomSub (irrepS3 i) (irrepS3 k)) := ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ => by
      by_contra hne
      have hfg : f - g ≠ 0 := fun h => hne (Subtype.ext (sub_eq_zero.mp h))
      let φ : irrepS3 i →ₗ[AS3] irrepS3 k :=
        { toFun := f - g
          map_add' := (f - g).map_add'
          map_smul' := fun a v => by
            change (f - g) (a • v) = a • ((f - g) v)
            rw [monoidAlgebra_eq_sum S3 a, Finset.sum_smul, map_sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [smul_assoc (maCoeff a σ), (f - g).map_smul,
              LinearMap.sub_apply, hf σ v, hg σ v, ← smul_sub, ← LinearMap.sub_apply,
              ← smul_assoc (maCoeff a σ)] }
      have hφ : φ ≠ 0 := fun h => hfg (LinearMap.ext fun v => LinearMap.congr_fun h v)
      have := irrep_simple i; have := irrep_simple k
      exact hik (irrep_noniso i k (iso_of_nonzero_hom φ hφ))⟩
    exact Module.finrank_zero_of_subsingleton

lemma fusionMult_of_equiv {i j m k : Fin 3} (e : (irrepS3 i ⊗[ℂ] irrepS3 j) ≃ₗ[ℂ] irrepS3 m)
    (he : ∀ (σ : S3) (x : irrepS3 i) (y : irrepS3 j),
      e (((MonoidAlgebra.single σ (1 : ℂ) : AS3) • x) ⊗ₜ[ℂ]
        ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • y)) =
        (MonoidAlgebra.single σ (1 : ℂ) : AS3) • e (x ⊗ₜ[ℂ] y)) :
    fusionMult AS3 irrepS3 i j k = if m = k then 1 else 0 := by
  let eqv : comulHomSubmodule AS3 (irrepS3 i) (irrepS3 j) (irrepS3 k) ≃ₗ[ℂ]
      as3HomSub (irrepS3 m) (irrepS3 k) :=
    { toFun := fun f => ⟨f.1.comp e.symm.toLinearMap, fun σ w => by
        have hw : ∀ z, f.1.comp e.symm.toLinearMap
            ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • e z) =
            (MonoidAlgebra.single σ (1 : ℂ) : AS3) • f.1.comp e.symm.toLinearMap (e z) :=
          fun z => TensorProduct.induction_on z (by simp)
            (fun x y => by
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← he σ x y,
                LinearEquiv.symm_apply_apply]
              exact (mem_comulHom_iff f.1).mp f.2 σ x y)
            (fun z₁ z₂ h₁ h₂ => by simp only [map_add, smul_add, h₁, h₂])
        simpa using hw (e.symm w)⟩
      invFun := fun g => ⟨g.1.comp e.toLinearMap, (mem_comulHom_iff _).mpr fun σ x y => by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he σ x y, g.2 σ]⟩
      left_inv := fun f => Subtype.ext (LinearMap.ext fun z => by simp)
      right_inv := fun g => Subtype.ext (LinearMap.ext fun w => by simp)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => by rfl }
  exact (LinearEquiv.finrank_eq eqv).trans (finrank_as3HomSub_irrep m k)

def vecTwist : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun w := ![w 1 - w 2, w 2 - w 0, w 0 - w 1]
  map_add' u v := by funext k; fin_cases k <;> simp <;> try ring
  map_smul' c v := by funext k; fin_cases k <;> simp <;> try ring

lemma vecTwist_sum (w : Fin 3 → ℂ) : (∑ k : Fin 3, vecTwist w k) = 0 := by
  rw [Fin.sum_univ_three]; simp [vecTwist]

lemma vecTwist_permAct (σ : S3) (w : Fin 3 → ℂ) :
    vecTwist (permAct σ w) = (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • permAct σ (vecTwist w) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [permAct]
  | swap_mul τ a b hab ih =>
    have hmul : ∀ (ρ₁ ρ₂ : S3) (u : Fin 3 → ℂ), permAct (ρ₁ * ρ₂) u = permAct ρ₁ (permAct ρ₂ u) :=
      fun ρ₁ ρ₂ u => funext fun k => by simp [permAct, mul_inv_rev]
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by norm_num)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by norm_num)
    have hs01 : Equiv.swap (0 : Fin 3) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm
    have hs02 : Equiv.swap (0 : Fin 3) 2 1 = 1 := Equiv.swap_apply_of_ne_of_ne h01.symm h12
    have hs12 : Equiv.swap (1 : Fin 3) 2 0 = 0 := Equiv.swap_apply_of_ne_of_ne h01 h02
    have hsw : ∀ u : Fin 3 → ℂ, vecTwist (permAct (Equiv.swap a b) u) =
        -permAct (Equiv.swap a b) (vecTwist u) := fun u => by
      funext k
      fin_cases a <;> fin_cases b
      · exact False.elim (hab rfl)
      · fin_cases k <;> (simp [vecTwist, permAct, hs01]; try ring)
      · fin_cases k <;> (simp [vecTwist, permAct, hs02]; try ring)
      · change vecTwist (permAct (Equiv.swap (1 : Fin 3) 0) u) k =
          (-(permAct (Equiv.swap (1 : Fin 3) 0) (vecTwist u))) k
        rw [Equiv.swap_comm (1 : Fin 3) 0]
        fin_cases k <;> (simp [vecTwist, permAct, hs01]; try ring)
      · exact False.elim (hab rfl)
      · fin_cases k <;> (simp [vecTwist, permAct, hs12]; try ring)
      · change vecTwist (permAct (Equiv.swap (2 : Fin 3) 0) u) k =
          (-(permAct (Equiv.swap (2 : Fin 3) 0) (vecTwist u))) k
        rw [Equiv.swap_comm (2 : Fin 3) 0]
        fin_cases k <;> (simp [vecTwist, permAct, hs02]; try ring)
      · change vecTwist (permAct (Equiv.swap (2 : Fin 3) 1) u) k =
          (-(permAct (Equiv.swap (2 : Fin 3) 1) (vecTwist u))) k
        rw [Equiv.swap_comm (2 : Fin 3) 1]
        fin_cases k <;> (simp [vecTwist, permAct, hs12]; try ring)
      · exact False.elim (hab rfl)
    change vecTwist (permAct (Equiv.swap a b * τ) w) = _
    rw [hmul, hsw, ih, LinearMap.map_smul, hmul, map_mul, Equiv.Perm.sign_swap hab]
    simp [neg_smul]

noncomputable def stdTwist : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  stdProj.comp (vecTwist.comp stdEmb)

noncomputable def stdTwistEquiv : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun := stdTwist
  invFun := (-(3 : ℂ)⁻¹) • stdTwist
  left_inv v := by
    funext k; fin_cases k <;> simp [stdTwist, stdProj, vecTwist, stdEmb] <;> try ring
  right_inv v := by
    funext k; fin_cases k <;> simp [stdTwist, stdProj, vecTwist, stdEmb] <;> try ring
  map_add' := stdTwist.map_add'
  map_smul' := stdTwist.map_smul'

lemma stdTwist_stdRep (σ : S3) (v : Fin 2 → ℂ) :
    stdTwist (stdRep σ v) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • stdRep σ (stdTwist v) := by
  change stdProj (vecTwist (stdEmb (stdRep σ v))) =
    _ • stdProj (permAct σ (stdEmb (stdProj (vecTwist (stdEmb v)))))
  rw [stdEmb_stdRep, vecTwist_permAct, map_smul, stdEmb_stdProj (vecTwist_sum _)]

/-- Explicit `S_3`-equivariant isomorphism `Std ⊗ Std ≃ 1 × sgn × Std`. -/
noncomputable def stdTensorMap : (irrepS3 2 ⊗[ℂ] irrepS3 2) →ₗ[ℂ]
    (irrepS3 0 × irrepS3 1 × irrepS3 2) :=
  TensorProduct.lift
    { toFun := fun (u : Fin 2 → ℂ) =>
        { toFun := fun (v : Fin 2 → ℂ) =>
            (show irrepS3 0 from ∑ r : Fin 3, stdEmb u r * stdEmb v r,
             show irrepS3 1 from ∑ r : Fin 3, stdEmb u r * vecTwist (stdEmb v) r,
             show irrepS3 2 from stdProj fun r =>
               3 * (stdEmb u r * stdEmb v r) - ∑ s : Fin 3, stdEmb u s * stdEmb v s)
          map_add' := fun (v₁ : Fin 2 → ℂ) (v₂ : Fin 2 → ℂ) => by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · change (∑ r, stdEmb u r * stdEmb (v₁ + v₂) r) =
                (∑ r, stdEmb u r * stdEmb v₁ r) + ∑ r, stdEmb u r * stdEmb v₂ r
              simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            · change (∑ r, stdEmb u r * vecTwist (stdEmb (v₁ + v₂)) r) =
                (∑ r, stdEmb u r * vecTwist (stdEmb v₁) r) +
                  ∑ r, stdEmb u r * vecTwist (stdEmb v₂) r
              simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            · change stdProj _ = stdProj _ + stdProj _
              rw [← map_add]; refine congrArg stdProj (funext fun r => ?_)
              change 3 * (stdEmb u r * stdEmb (v₁ + v₂) r) -
                  (∑ s, stdEmb u s * stdEmb (v₁ + v₂) s) =
                (3 * (stdEmb u r * stdEmb v₁ r) - ∑ s, stdEmb u s * stdEmb v₁ s) +
                (3 * (stdEmb u r * stdEmb v₂ r) - ∑ s, stdEmb u s * stdEmb v₂ s)
              simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          map_smul' := fun c (v : Fin 2 → ℂ) => by
            refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · change (∑ r, stdEmb u r * stdEmb (c • v) r) = c * ∑ r, stdEmb u r * stdEmb v r
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
              simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
            · change (∑ r, stdEmb u r * vecTwist (stdEmb (c • v)) r) =
                c * ∑ r, stdEmb u r * vecTwist (stdEmb v) r
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
              simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
            · dsimp only [RingHom.id_apply]
              change stdProj _ = c • stdProj _
              rw [← map_smul]; refine congrArg stdProj (funext fun r => ?_)
              rw [Pi.smul_apply, smul_eq_mul]
              change 3 * (stdEmb u r * stdEmb (c • v) r) -
                  (∑ s, stdEmb u s * stdEmb (c • v) s) =
                c * (3 * (stdEmb u r * stdEmb v r) - ∑ s, stdEmb u s * stdEmb v s)
              simp only [map_smul, Pi.smul_apply, smul_eq_mul]
              have hsc : (∑ s : Fin 3, stdEmb u s * (c * stdEmb v s)) =
                  c * ∑ s : Fin 3, stdEmb u s * stdEmb v s := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
              rw [hsc]; ring }
      map_add' := fun (u₁ : Fin 2 → ℂ) (u₂ : Fin 2 → ℂ) => LinearMap.ext fun (v : Fin 2 → ℂ) => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change (∑ r, stdEmb (u₁ + u₂) r * stdEmb v r) =
            (∑ r, stdEmb u₁ r * stdEmb v r) + ∑ r, stdEmb u₂ r * stdEmb v r
          simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        · change (∑ r, stdEmb (u₁ + u₂) r * vecTwist (stdEmb v) r) =
            (∑ r, stdEmb u₁ r * vecTwist (stdEmb v) r) +
              ∑ r, stdEmb u₂ r * vecTwist (stdEmb v) r
          simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        · change stdProj _ = stdProj _ + stdProj _
          rw [← map_add]; refine congrArg stdProj (funext fun r => ?_)
          change 3 * (stdEmb (u₁ + u₂) r * stdEmb v r) -
              (∑ s, stdEmb (u₁ + u₂) s * stdEmb v s) =
            (3 * (stdEmb u₁ r * stdEmb v r) - ∑ s, stdEmb u₁ s * stdEmb v s) +
            (3 * (stdEmb u₂ r * stdEmb v r) - ∑ s, stdEmb u₂ s * stdEmb v s)
          simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun c (u : Fin 2 → ℂ) => LinearMap.ext fun (v : Fin 2 → ℂ) => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change (∑ r, stdEmb (c • u) r * stdEmb v r) = c * ∑ r, stdEmb u r * stdEmb v r
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
        · change (∑ r, stdEmb (c • u) r * vecTwist (stdEmb v) r) =
            c * ∑ r, stdEmb u r * vecTwist (stdEmb v) r
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
        · dsimp only [RingHom.id_apply]
          change stdProj _ = c • stdProj _
          rw [← map_smul]; refine congrArg stdProj (funext fun r => ?_)
          rw [Pi.smul_apply, smul_eq_mul]
          change 3 * (stdEmb (c • u) r * stdEmb v r) -
              (∑ s, stdEmb (c • u) s * stdEmb v s) =
            c * (3 * (stdEmb u r * stdEmb v r) - ∑ s, stdEmb u s * stdEmb v s)
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]
          have hsc : (∑ s : Fin 3, c * stdEmb u s * stdEmb v s) =
              c * ∑ s : Fin 3, stdEmb u s * stdEmb v s := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
          rw [hsc]; ring }

lemma stdTensorMap_equivariant (σ : S3) (u v : irrepS3 2) :
    stdTensorMap (((MonoidAlgebra.single σ (1 : ℂ) : AS3) • u) ⊗ₜ[ℂ]
      ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • v)) =
      ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • (stdTensorMap (u ⊗ₜ v)).1,
       (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (stdTensorMap (u ⊗ₜ v)).2.1,
       (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (stdTensorMap (u ⊗ₜ v)).2.2) := by
  rw [irrep_single_smul 2, irrep_single_smul 2, irrep_single_smul 0, irrep_single_smul 1,
    irrep_single_smul 2]
  let uf : Fin 2 → ℂ := u
  let vf : Fin 2 → ℂ := v
  have hdot : (∑ r : Fin 3, permAct σ (stdEmb uf) r * permAct σ (stdEmb vf) r) =
      ∑ r : Fin 3, stdEmb uf r * stdEmb vf r :=
    Equiv.sum_comp σ⁻¹ fun r => stdEmb uf r * stdEmb vf r
  have hdet : (∑ r : Fin 3, permAct σ (stdEmb uf) r * vecTwist (permAct σ (stdEmb vf)) r) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∑ r : Fin 3, stdEmb uf r * vecTwist (stdEmb vf) r := by
    rw [vecTwist_permAct]
    refine (Finset.sum_congr rfl fun r _ =>
      mul_left_comm (permAct σ (stdEmb uf) r)
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) (permAct σ (vecTwist (stdEmb vf)) r)).trans ?_
    rw [← Finset.mul_sum]
    exact congrArg (_ * ·) (Equiv.sum_comp σ⁻¹ fun r => stdEmb uf r * vecTwist (stdEmb vf) r)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change (∑ r : Fin 3, stdEmb (stdRep σ uf) r * stdEmb (stdRep σ vf) r) =
      ∑ r : Fin 3, stdEmb uf r * stdEmb vf r
    rw [stdEmb_stdRep, stdEmb_stdRep]; exact hdot
  · change (∑ r : Fin 3, stdEmb (stdRep σ uf) r * vecTwist (stdEmb (stdRep σ vf)) r) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * ∑ r : Fin 3, stdEmb uf r * vecTwist (stdEmb vf) r
    rw [stdEmb_stdRep, stdEmb_stdRep]; exact hdet
  · change stdProj (fun r => 3 * (stdEmb (stdRep σ uf) r * stdEmb (stdRep σ vf) r) -
        ∑ s : Fin 3, stdEmb (stdRep σ uf) s * stdEmb (stdRep σ vf) s) =
      stdProj (permAct σ (stdEmb (stdProj (fun r =>
        3 * (stdEmb uf r * stdEmb vf r) - ∑ s : Fin 3, stdEmb uf s * stdEmb vf s))))
    rw [stdEmb_stdRep, stdEmb_stdRep, hdot]
    set d : ℂ := ∑ s : Fin 3, stdEmb uf s * stdEmb vf s
    have hz : (∑ r : Fin 3, (3 * (stdEmb uf r * stdEmb vf r) - d)) = 0 := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; dsimp only [d]; ring
    rw [stdEmb_stdProj hz]; rfl

noncomputable def stdTensorEquiv :
    (irrepS3 2 ⊗[ℂ] irrepS3 2) ≃ₗ[ℂ] irrepS3 0 × irrepS3 1 × irrepS3 2 := by
  refine LinearEquiv.ofBijective stdTensorMap ?_
  have hfr : Module.finrank ℂ (irrepS3 2 ⊗[ℂ] irrepS3 2) =
      Module.finrank ℂ (irrepS3 0 × irrepS3 1 × irrepS3 2) := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_prod,
      irrep_finrank 0, irrep_finrank 1, irrep_finrank 2]; simp
  have hsurj : Function.Surjective stdTensorMap := by
    let e₀f : Fin 2 → ℂ := ![1, 0]
    let e₁f : Fin 2 → ℂ := ![0, 1]
    let e₀ : irrepS3 2 := e₀f
    let e₁ : irrepS3 2 := e₁f
    have htm_eval : ∀ (a b : Fin 2 → ℂ) (x y : ℂ) (z : Fin 2 → ℂ),
        (∑ r : Fin 3, stdEmb a r * stdEmb b r) = x →
        (∑ r : Fin 3, stdEmb a r * vecTwist (stdEmb b) r) = y →
        (∀ k : Fin 2, stdProj (fun r =>
          3 * (stdEmb a r * stdEmb b r) - ∑ s : Fin 3, stdEmb a s * stdEmb b s) k = z k) →
        stdTensorMap ((show irrepS3 2 from a) ⊗ₜ (show irrepS3 2 from b)) =
          (show irrepS3 0 from x, show irrepS3 1 from y, show irrepS3 2 from z) :=
      fun _ _ _ _ _ hx hy hz => Prod.ext hx (Prod.ext hy (funext hz))
    have hv00 : stdTensorMap (e₀ ⊗ₜ e₀) =
        (show irrepS3 0 from (2 : ℂ), show irrepS3 1 from (0 : ℂ),
         show irrepS3 2 from (![(1 : ℂ), (2 : ℂ)] : Fin 2 → ℂ)) :=
      htm_eval e₀f e₀f (2 : ℂ) (0 : ℂ) ![(1 : ℂ), (2 : ℂ)]
        (by simp [Fin.sum_univ_three, e₀f, stdEmb]; try norm_num)
        (by simp [Fin.sum_univ_three, e₀f, stdEmb, vecTwist]; try norm_num)
        (fun k => by
          fin_cases k <;> (simp [Fin.sum_univ_three, e₀f, stdEmb, stdProj]; try norm_num))
    have hv11 : stdTensorMap (e₁ ⊗ₜ e₁) =
        (show irrepS3 0 from (2 : ℂ), show irrepS3 1 from (0 : ℂ),
         show irrepS3 2 from (![(-2 : ℂ), (-1 : ℂ)] : Fin 2 → ℂ)) :=
      htm_eval e₁f e₁f (2 : ℂ) (0 : ℂ) ![(-2 : ℂ), (-1 : ℂ)]
        (by simp [Fin.sum_univ_three, e₁f, stdEmb]; try norm_num)
        (by simp [Fin.sum_univ_three, e₁f, stdEmb, vecTwist]; try norm_num)
        (fun k => by
          fin_cases k <;> (simp [Fin.sum_univ_three, e₁f, stdEmb, stdProj]; try norm_num))
    have hv01 : stdTensorMap (e₀ ⊗ₜ e₁) =
        (show irrepS3 0 from (-1 : ℂ), show irrepS3 1 from (3 : ℂ),
         show irrepS3 2 from (![(1 : ℂ), (-1 : ℂ)] : Fin 2 → ℂ)) :=
      htm_eval e₀f e₁f (-1 : ℂ) (3 : ℂ) ![(1 : ℂ), (-1 : ℂ)]
        (by simp [Fin.sum_univ_three, e₀f, e₁f, stdEmb]; try norm_num)
        (by simp [Fin.sum_univ_three, e₀f, e₁f, stdEmb, vecTwist]; try norm_num)
        (fun k => by
          fin_cases k <;> (simp [Fin.sum_univ_three, e₀f, e₁f, stdEmb, stdProj]; try norm_num))
    have hv10 : stdTensorMap (e₁ ⊗ₜ e₀) =
        (show irrepS3 0 from (-1 : ℂ), show irrepS3 1 from (-3 : ℂ),
         show irrepS3 2 from (![(1 : ℂ), (-1 : ℂ)] : Fin 2 → ℂ)) :=
      htm_eval e₁f e₀f (-1 : ℂ) (-3 : ℂ) ![(1 : ℂ), (-1 : ℂ)]
        (by simp [Fin.sum_univ_three, e₀f, e₁f, stdEmb]; try norm_num)
        (by simp [Fin.sum_univ_three, e₀f, e₁f, stdEmb, vecTwist]; try norm_num)
        (fun k => by
          fin_cases k <;> (simp [Fin.sum_univ_three, e₀f, e₁f, stdEmb, stdProj]; try norm_num))
    let f0 : irrepS3 0 × irrepS3 1 × irrepS3 2 →ₗ[ℂ] ℂ :=
      { toFun := fun p => p.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let f1 : irrepS3 0 × irrepS3 1 × irrepS3 2 →ₗ[ℂ] ℂ :=
      { toFun := fun p => p.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let f2 (k : Fin 2) : irrepS3 0 × irrepS3 1 × irrepS3 2 →ₗ[ℂ] ℂ :=
      { toFun := fun p => (show Fin 2 → ℂ from p.2.2) k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let zT := (1 / 3 : ℂ) • (e₀ ⊗ₜ[ℂ] e₀) + (1 / 3 : ℂ) • (e₁ ⊗ₜ[ℂ] e₁) +
      (1 / 6 : ℂ) • (e₀ ⊗ₜ[ℂ] e₁) + (1 / 6 : ℂ) • (e₁ ⊗ₜ[ℂ] e₀)
    let zS := (1 / 6 : ℂ) • (e₀ ⊗ₜ[ℂ] e₁) + (-1 / 6 : ℂ) • (e₁ ⊗ₜ[ℂ] e₀)
    let z0 := (1 / 3 : ℂ) • (e₀ ⊗ₜ[ℂ] e₀) +
      (1 / 3 : ℂ) • (e₀ ⊗ₜ[ℂ] e₁) + (1 / 3 : ℂ) • (e₁ ⊗ₜ[ℂ] e₀)
    let z1 := (-1 / 3 : ℂ) • (e₁ ⊗ₜ[ℂ] e₁) +
      (-1 / 3 : ℂ) • (e₀ ⊗ₜ[ℂ] e₁) + (-1 / 3 : ℂ) • (e₁ ⊗ₜ[ℂ] e₀)
    rintro ⟨c₀, c₁, w⟩
    let c₀' : ℂ := c₀; let c₁' : ℂ := c₁; let w' : Fin 2 → ℂ := w
    set z := c₀' • zT + c₁' • zS + w' 0 • z0 + w' 1 • z1
    have hf0 : ∀ (a : ℂ) (b : ℂ) (c : Fin 2 → ℂ),
        f0 (show irrepS3 0 from a, show irrepS3 1 from b, show irrepS3 2 from c) = a :=
      fun _ _ _ => rfl
    have hf1 : ∀ (a : ℂ) (b : ℂ) (c : Fin 2 → ℂ),
        f1 (show irrepS3 0 from a, show irrepS3 1 from b, show irrepS3 2 from c) = b :=
      fun _ _ _ => rfl
    have hf2 : ∀ (k : Fin 2) (a : ℂ) (b : ℂ) (c : Fin 2 → ℂ),
        f2 k (show irrepS3 0 from a, show irrepS3 1 from b, show irrepS3 2 from c) = c k :=
      fun _ _ _ _ => rfl
    refine ⟨z, Prod.ext ?_ (Prod.ext ?_ (funext fun k => ?_))⟩
    · change f0 (stdTensorMap z) = c₀'
      simp only [z, zT, zS, z0, z1, map_add, map_smul, hv00, hv11, hv01, hv10, hf0, smul_eq_mul]
      ring
    · change f1 (stdTensorMap z) = c₁'
      simp only [z, zT, zS, z0, z1, map_add, map_smul, hv00, hv11, hv01, hv10, hf1, smul_eq_mul]
      ring
    · change f2 k (stdTensorMap z) = w' k
      simp only [z, zT, zS, z0, z1, map_add, map_smul, hv00, hv11, hv01, hv10, hf2, smul_eq_mul]
      fin_cases k <;> (simp; ring)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr hsurj, hsurj⟩

lemma fusionMult_22 (k : Fin 3) : fusionMult AS3 irrepS3 2 2 k = 1 := by
  let e := stdTensorEquiv
  let eqv : comulHomSubmodule AS3 (irrepS3 2) (irrepS3 2) (irrepS3 k) ≃ₗ[ℂ]
      as3HomSub (irrepS3 0) (irrepS3 k) ×
      as3HomSub (irrepS3 1) (irrepS3 k) ×
      as3HomSub (irrepS3 2) (irrepS3 k) :=
    { toFun := fun f =>
        let g := f.1.comp e.symm.toLinearMap
        have hg : ∀ (σ : S3) (t : irrepS3 0 × irrepS3 1 × irrepS3 2),
            g (((MonoidAlgebra.single σ (1 : ℂ) : AS3) • t.1,
                (MonoidAlgebra.single σ (1 : ℂ) : AS3) • t.2.1,
                (MonoidAlgebra.single σ (1 : ℂ) : AS3) • t.2.2)) =
              (MonoidAlgebra.single σ (1 : ℂ) : AS3) • g t := fun σ t => by
          have hz : ∀ z, g (((MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z).1,
              (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z).2.1,
              (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z).2.2)) =
              (MonoidAlgebra.single σ (1 : ℂ) : AS3) • g (e z) := fun z =>
            TensorProduct.induction_on z
              (by
                have hz0 : e 0 = (0, 0, 0) := map_zero e
                have hg0 : g (0, 0, 0) = 0 := map_zero g
                rw [hz0, smul_zero, smul_zero, smul_zero, hg0, smul_zero])
              (fun u v => by
                have hmv : ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e (u ⊗ₜ[ℂ] v)).1,
                    (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e (u ⊗ₜ[ℂ] v)).2.1,
                    (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e (u ⊗ₜ[ℂ] v)).2.2) =
                    e (((MonoidAlgebra.single σ (1 : ℂ) : AS3) • u) ⊗ₜ[ℂ]
                      ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • v)) :=
                  (stdTensorMap_equivariant σ u v).symm
                rw [hmv]
                simpa [g, e] using (mem_comulHom_iff f.1).mp f.2 σ u v)
              (fun z₁ z₂ h₁ h₂ => by
                have hadd : e (z₁ + z₂) = e z₁ + e z₂ := map_add e z₁ z₂
                rw [hadd, Prod.fst_add, Prod.snd_add, Prod.fst_add, Prod.snd_add,
                  smul_add, smul_add, smul_add]
                have hp : ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₁).1 +
                      (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₂).1,
                    (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₁).2.1 +
                      (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₂).2.1,
                    (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₁).2.2 +
                      (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₂).2.2) =
                  ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₁).1,
                    (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₁).2.1,
                    (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₁).2.2) +
                  ((MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₂).1,
                    (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₂).2.1,
                    (MonoidAlgebra.single σ (1 : ℂ) : AS3) • (e z₂).2.2) := rfl
                rw [hp, map_add, h₁, h₂, map_add, smul_add])
          simpa using hz (e.symm t)
        (⟨{ toFun := fun x => g (x, 0, 0)
            map_add' := fun x y => by rw [← map_add]; congr 1; simp
            map_smul' := fun c x => by rw [← map_smul]; congr 1; simp },
          fun σ x => by simpa using hg σ (x, 0, 0)⟩,
         ⟨{ toFun := fun x => g (0, x, 0)
            map_add' := fun x y => by rw [← map_add]; congr 1; simp
            map_smul' := fun c x => by rw [← map_smul]; congr 1; simp },
          fun σ x => by simpa using hg σ (0, x, 0)⟩,
         ⟨{ toFun := fun x => g (0, 0, x)
            map_add' := fun x y => by rw [← map_add]; congr 1; simp
            map_smul' := fun c x => by rw [← map_smul]; congr 1; simp },
          fun σ x => by simpa using hg σ (0, 0, x)⟩)
      invFun := fun p =>
        let g : (irrepS3 0 × irrepS3 1 × irrepS3 2) →ₗ[ℂ] irrepS3 k :=
          { toFun := fun t => p.1.1 t.1 + p.2.1.1 t.2.1 + p.2.2.1 t.2.2
            map_add' := fun s t => by simp; abel
            map_smul' := fun c t => by simp [smul_add] }
        ⟨g.comp e.toLinearMap, (mem_comulHom_iff _).mpr fun σ u v => by
          change g (stdTensorMap _) = (MonoidAlgebra.single σ (1 : ℂ) : AS3) • g (stdTensorMap _)
          rw [stdTensorMap_equivariant]
          simp only [g, LinearMap.coe_mk, AddHom.coe_mk, p.1.2 σ, p.2.1.2 σ, p.2.2.2 σ,
            smul_add]⟩
      left_inv := fun f => Subtype.ext (LinearMap.ext fun z => by
        change f.1 (e.symm ((e z).1, 0, 0)) + f.1 (e.symm (0, (e z).2.1, 0)) +
          f.1 (e.symm (0, 0, (e z).2.2)) = f.1 z
        rw [← map_add, ← map_add, ← map_add, ← map_add]
        have : ((e z).1, (0 : irrepS3 1), (0 : irrepS3 2)) + (0, (e z).2.1, 0) +
            (0, 0, (e z).2.2) = e z := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
        rw [this, e.symm_apply_apply])
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext (LinearMap.ext fun x => ?_))
          (Prod.ext (Subtype.ext (LinearMap.ext fun x => ?_))
            (Subtype.ext (LinearMap.ext fun x => ?_))) <;> simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => by rfl }
  rw [fusionMult, LinearEquiv.finrank_eq eqv, Module.finrank_prod, Module.finrank_prod,
    finrank_as3HomSub_irrep, finrank_as3HomSub_irrep, finrank_as3HomSub_irrep]
  fin_cases k <;> simp

def s3MultTable (i j k : Fin 3) : ℕ :=
  match i.1, j.1, k.1 with
  | 0, b, c => if b = c then 1 else 0
  | a, 0, c => if a = c then 1 else 0
  | 1, 1, c => if 0 = c then 1 else 0
  | 1, 2, c => if 2 = c then 1 else 0
  | 2, 1, c => if 2 = c then 1 else 0
  | _, _, _ => 1

lemma s3_sign_sq (σ : S3) :
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num

lemma fusionMult_12 (k : Fin 3) :
    fusionMult AS3 irrepS3 1 2 k = if (2 : Fin 3) = k then 1 else 0 := by
  let e12 : (irrepS3 1 ⊗[ℂ] irrepS3 2) ≃ₗ[ℂ] irrepS3 2 :=
    (TensorProduct.lid ℂ (Fin 2 → ℂ)).trans stdTwistEquiv
  refine fusionMult_of_equiv (i := 1) (j := 2) (m := 2) (k := k) e12 fun σ x y => ?_
  rw [irrep_single_smul 1, irrep_single_smul 2, irrep_single_smul 2]
  let s : ℂ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)
  let xc : ℂ := x; let yv : Fin 2 → ℂ := y
  change stdTwist ((s * xc) • stdRep σ yv) = stdRep σ (stdTwist (xc • yv))
  rw [map_smul, map_smul, (stdRep σ).map_smul, stdTwist_stdRep, smul_smul,
    mul_comm s xc, mul_assoc, s3_sign_sq σ, mul_one]

lemma fusionMult_21 (k : Fin 3) :
    fusionMult AS3 irrepS3 2 1 k = if (2 : Fin 3) = k then 1 else 0 := by
  let e21 : (irrepS3 2 ⊗[ℂ] irrepS3 1) ≃ₗ[ℂ] irrepS3 2 :=
    (TensorProduct.rid ℂ (Fin 2 → ℂ)).trans stdTwistEquiv
  refine fusionMult_of_equiv (i := 2) (j := 1) (m := 2) (k := k) e21 fun σ x y => ?_
  rw [irrep_single_smul 2, irrep_single_smul 1, irrep_single_smul 2]
  let s : ℂ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)
  let xv : Fin 2 → ℂ := x; let yc : ℂ := y
  change stdTwist ((s * yc) • stdRep σ xv) = stdRep σ (stdTwist (yc • xv))
  rw [map_smul, map_smul, (stdRep σ).map_smul, stdTwist_stdRep, smul_smul,
    mul_comm s yc, mul_assoc, s3_sign_sq σ, mul_one]

lemma fusionMult_11 (k : Fin 3) :
    fusionMult AS3 irrepS3 1 1 k = if (0 : Fin 3) = k then 1 else 0 := by
  let e11 : (irrepS3 1 ⊗[ℂ] irrepS3 1) ≃ₗ[ℂ] irrepS3 0 := TensorProduct.lid ℂ ℂ
  refine fusionMult_of_equiv (i := 1) (j := 1) (m := 0) (k := k) e11 fun σ x y => ?_
  rw [irrep_single_smul 1, irrep_single_smul 1, irrep_single_smul 0]
  let s : ℂ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)
  let xc : ℂ := x; let yc : ℂ := y
  change (s * xc) * (s * yc) = xc * yc
  calc (s * xc) * (s * yc) = (s * s) * (xc * yc) := by ring
    _ = xc * yc := by rw [s3_sign_sq σ, one_mul]

lemma fusionMult_0j (j k : Fin 3) :
    fusionMult AS3 irrepS3 0 j k = if j = k then 1 else 0 := by
  refine fusionMult_of_equiv (i := 0) (j := j) (m := j) (k := k)
    (TensorProduct.lid ℂ (irrepS3 j)) fun σ x y => ?_
  fin_cases j
  · rw [irrep_single_smul 0, irrep_single_smul 0, irrep_single_smul 0]; rfl
  · rw [irrep_single_smul 0, irrep_single_smul 1, irrep_single_smul 1]
    exact smul_comm (show ℂ from x) (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) y
  · rw [irrep_single_smul 0, irrep_single_smul 2, irrep_single_smul 2]
    exact ((stdRep σ).map_smul (show ℂ from x) (show Fin 2 → ℂ from y)).symm

lemma fusionMult_i0 (i k : Fin 3) :
    fusionMult AS3 irrepS3 i 0 k = if i = k then 1 else 0 := by
  refine fusionMult_of_equiv (i := i) (j := 0) (m := i) (k := k)
    (TensorProduct.rid ℂ (irrepS3 i)) fun σ x y => ?_
  fin_cases i
  · rw [irrep_single_smul 0, irrep_single_smul 0, irrep_single_smul 0]; rfl
  · rw [irrep_single_smul 1, irrep_single_smul 0, irrep_single_smul 1]
    exact smul_comm (show ℂ from y) (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) x
  · rw [irrep_single_smul 2, irrep_single_smul 0, irrep_single_smul 2]
    exact ((stdRep σ).map_smul (show ℂ from y) (show Fin 2 → ℂ from x)).symm

lemma fusionMult_S3 (i j k : Fin 3) :
    fusionMult AS3 irrepS3 i j k = s3MultTable i j k := by
  fin_cases i <;> fin_cases j
  · exact (fusionMult_0j 0 k).trans (by fin_cases k <;> rfl)
  · exact (fusionMult_0j 1 k).trans (by fin_cases k <;> rfl)
  · exact (fusionMult_0j 2 k).trans (by fin_cases k <;> rfl)
  · exact (fusionMult_i0 1 k).trans (by fin_cases k <;> rfl)
  · exact (fusionMult_11 k).trans (by fin_cases k <;> rfl)
  · exact (fusionMult_12 k).trans (by fin_cases k <;> rfl)
  · exact (fusionMult_i0 2 k).trans (by fin_cases k <;> rfl)
  · exact (fusionMult_21 k).trans (by fin_cases k <;> rfl)
  · exact (fusionMult_22 k).trans (by fin_cases k <;> rfl)

noncomputable abbrev s3FusionGraph : BipartiteMultigraph :=
  fusionBipartiteGraph AS3 3 irrepS3

noncomputable def s3FusionMu : ∀ b, s3FusionGraph.V b → ℝ
  | true => fun ij => ((![1, 1, 2] ij.1 : ℝ) * (![1, 1, 2] ij.2 : ℝ)) / Real.sqrt 6
  | false => fun k => (![1, 1, 2] k : ℝ)

lemma s3FusionPF : IsPerronFrobenius s3FusionGraph (Real.sqrt 6) s3FusionMu := by
  have hs6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_ne : Real.sqrt 6 ≠ 0 := ne_of_gt hs6_pos
  have hs6_sq : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  refine ⟨hs6_pos, fun b => ?_, fun u => ?_, fun w => ?_⟩
  · cases b
    · intro k; fin_cases k <;> simp [s3FusionMu]
    · intro ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
        (dsimp only [s3FusionMu]; exact div_pos (by simp) hs6_pos)
  · classical
    let _ : Fintype s3FusionGraph.E := s3FusionGraph.finE
    rw [finsum_eq_sum_of_fintype]
    have hsum : (∑ e : Sigma fun ij : Fin 3 × Fin 3 =>
        Sigma fun k : Fin 3 => Fin (fusionMult AS3 irrepS3 ij.1 ij.2 k),
        ∑ᶠ _ : e.1 = u, s3FusionMu false e.2.1) =
        ∑ k : Fin 3, (s3MultTable u.1 u.2 k : ℝ) * (![1, 1, 2] k : ℝ) := by
      rw [Fintype.sum_sigma]
      simp_rw [Fintype.sum_sigma, finsum_prop]
      let u' : Fin 3 × Fin 3 := u
      rw [Finset.sum_eq_single u']
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hpos : u' = u := rfl
        refine (Finset.sum_congr rfl fun _ _ => dif_pos hpos).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, fusionMult_S3, nsmul_eq_mul]
        rfl
      · intro ij _ hij
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun _ _ => dif_neg hij
      · intro ha; exact False.elim (ha (Finset.mem_univ u))
    refine hsum.trans ?_
    rcases u with ⟨i, j⟩
    dsimp only [s3FusionMu]
    rw [mul_div_cancel₀ _ hs6_ne]
    fin_cases i <;> fin_cases j <;>
      (simp [Fin.sum_univ_three, s3MultTable]; try norm_num)
  · classical
    let _ : Fintype s3FusionGraph.E := s3FusionGraph.finE
    rw [finsum_eq_sum_of_fintype]
    have hsum : (∑ e : Sigma fun ij : Fin 3 × Fin 3 =>
        Sigma fun k : Fin 3 => Fin (fusionMult AS3 irrepS3 ij.1 ij.2 k),
        ∑ᶠ _ : e.2.1 = w, s3FusionMu true e.1) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (s3MultTable i j w : ℝ) *
            (((![1, 1, 2] i : ℝ) * (![1, 1, 2] j : ℝ)) / Real.sqrt 6) := by
      rw [Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      let w' : Fin 3 := w
      rw [Fintype.sum_sigma, Finset.sum_eq_single w']
      · have hpos : w' = w := rfl
        refine (Finset.sum_congr rfl fun _ _ => (finsum_prop _ _).trans (dif_pos hpos)).trans ?_
        change (∑ _ : Fin (fusionMult AS3 irrepS3 i j w'), s3FusionMu true (i, j)) = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, fusionMult_S3, nsmul_eq_mul]
        rfl
      · intro k _ hkw
        refine Finset.sum_eq_zero fun _ _ => ?_
        rw [finsum_prop, dif_neg hkw]
      · intro ha; exact False.elim (ha (Finset.mem_univ w))
    refine hsum.trans ?_
    dsimp only [s3FusionMu]
    have h6 : (∑ i : Fin 3, ∑ j : Fin 3,
        (s3MultTable i j w : ℝ) * ((![1, 1, 2] i : ℝ) * (![1, 1, 2] j : ℝ))) =
        6 * (![1, 1, 2] w : ℝ) := by
      fin_cases w <;> (simp [Fin.sum_univ_three, s3MultTable]; try norm_num)
    have hpull : (∑ i : Fin 3, ∑ j : Fin 3,
        (s3MultTable i j w : ℝ) *
          (((![1, 1, 2] i : ℝ) * (![1, 1, 2] j : ℝ)) / Real.sqrt 6)) =
        (∑ i : Fin 3, ∑ j : Fin 3,
          (s3MultTable i j w : ℝ) * ((![1, 1, 2] i : ℝ) * (![1, 1, 2] j : ℝ))) /
          Real.sqrt 6 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => (mul_div_assoc _ _ _).symm
    rw [hpull, h6, div_eq_iff hs6_ne]
    calc 6 * (![1, 1, 2] w : ℝ)
        = (Real.sqrt 6 * Real.sqrt 6) * (![1, 1, 2] w : ℝ) := by rw [hs6_sq]
      _ = Real.sqrt 6 * (![1, 1, 2] w : ℝ) * Real.sqrt 6 := by ring

lemma trace_idempotent_eq_nat {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : M * M = M) :
    ∃ r : ℕ, M.trace = (r : ℂ) := by
  let f : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := Matrix.toLin' M
  have hff : ∀ v : ι → ℂ, f (f v) = f v := fun v => by
    change Matrix.toLin' M (Matrix.toLin' M v) = Matrix.toLin' M v
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hM]
  let R := LinearMap.range f
  let K := LinearMap.ker f
  let e : (R × K) ≃ₗ[ℂ] (ι → ℂ) :=
    LinearEquiv.ofBijective
      { toFun := fun p => p.1.1 + p.2.1
        map_add' := fun p q => by simp; abel
        map_smul' := fun c p => by simp [smul_add] }
      ⟨fun p q hpq => by
        have hsub : p.1.1 - q.1.1 = q.2.1 - p.2.1 := by
          have := congrArg (· - (q.1.1 + p.2.1)) hpq
          calc p.1.1 - q.1.1 = (p.1.1 + p.2.1) - (q.1.1 + p.2.1) := by abel
            _ = (q.1.1 + q.2.1) - (q.1.1 + p.2.1) := this
            _ = q.2.1 - p.2.1 := by abel
        obtain ⟨u, hu⟩ := (R.sub_mem p.1.2 q.1.2)
        have hzero : p.1.1 - q.1.1 = 0 := by
          calc p.1.1 - q.1.1 = f u := hu.symm
            _ = f (f u) := (hff u).symm
            _ = f (q.2.1 - p.2.1) := by rw [hu, hsub]
            _ = 0 := LinearMap.mem_ker.mp (K.sub_mem q.2.2 p.2.2)
        have h1 : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp hzero)
        have h2 : p.2 = q.2 := Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hzero)).symm
        exact Prod.ext h1 h2,
       fun v => ⟨(⟨f v, LinearMap.mem_range_self f v⟩,
         ⟨v - f v, by rw [LinearMap.mem_ker, map_sub, hff, sub_self]⟩),
         add_sub_cancel (f v) v⟩⟩
  have hconj : LinearMap.trace ℂ _ (e.symm.toLinearMap ∘ₗ (f ∘ₗ e.toLinearMap)) =
      LinearMap.trace ℂ _ f := by
    rw [← LinearMap.comp_assoc]; exact LinearMap.trace_conj' f e.symm
  have hsim : e.symm.toLinearMap ∘ₗ (f ∘ₗ e.toLinearMap) =
      (LinearMap.inl ℂ ↥R ↥K).comp (LinearMap.fst ℂ ↥R ↥K) := by
    refine LinearMap.ext fun p => e.injective ?_
    change e (e.symm (f (e p))) = e ((LinearMap.inl ℂ ↥R ↥K) p.1)
    rw [e.apply_symm_apply]
    change f (p.1.1 + p.2.1) = p.1.1 + 0
    rcases p.1 with ⟨_, u, rfl⟩
    rw [map_add, hff u, LinearMap.mem_ker.mp p.2.2]
  have hpm : LinearMap.trace ℂ (↥R × ↥K)
      ((LinearMap.inl ℂ ↥R ↥K).comp (LinearMap.fst ℂ ↥R ↥K)) =
      (Module.finrank ℂ ↥R : ℂ) := by
    refine (LinearMap.trace_comp_comm'
      (LinearMap.inl ℂ ↥R ↥K) (LinearMap.fst ℂ ↥R ↥K)).symm.trans ?_
    have hid : (LinearMap.fst ℂ ↥R ↥K).comp (LinearMap.inl ℂ ↥R ↥K) = LinearMap.id :=
      LinearMap.ext fun _ => rfl
    rw [hid, LinearMap.trace_id]
  have htr : M.trace = LinearMap.trace ℂ (ι → ℂ) f := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι) f]
    exact congrArg Matrix.trace (LinearMap.toMatrix'_toLin' M).symm
  refine ⟨Module.finrank ℂ ↥R, ?_⟩
  exact htr.trans (hconj.symm.trans ((congrArg _ hsim).trans hpm))

abbrev FusionPath2 (u w : Fin 3 × Fin 3) : Type :=
  { p : GraphPath s3FusionGraph true 2 // p.start = u ∧ p.finish = w }

noncomputable instance instFintypeFusionPath2 (u w : Fin 3 × Fin 3) :
    Fintype (FusionPath2 u w) := by
  classical exact Subtype.fintype _

noncomputable def fusionBlock (u w : Fin 3 × Fin 3)
    (E : GpaBox s3FusionGraph 2 true) :
    Matrix (FusionPath2 u w) (FusionPath2 u w) ℂ :=
  fun p q => E.val ⟨p.1, q.1, p.2.1.trans q.2.1.symm, p.2.2.trans q.2.2.symm⟩

lemma fusionBlock_mul (u w : Fin 3 × Fin 3)
    (E F : GpaBox s3FusionGraph 2 true) :
    fusionBlock u w (E * F) = fusionBlock u w E * fusionBlock u w F := by
  classical
  ext p q
  change gpaMul E.val F.val _ = ∑ m : FusionPath2 u w,
    fusionBlock u w E p m * fusionBlock u w F m q
  rw [gpaMul_apply]
  have hcond : ∀ m : GraphPath s3FusionGraph true 2,
      (p.1.start = m.start ∧ p.1.finish = m.finish) ↔ (m.start = u ∧ m.finish = w) :=
    fun m => ⟨fun h => ⟨h.1.symm.trans p.2.1, h.2.symm.trans p.2.2⟩,
      fun h => ⟨p.2.1.trans h.1.symm, p.2.2.trans h.2.symm⟩⟩
  have hrew : (∑ m : GraphPath s3FusionGraph true 2,
      if h : p.1.start = m.start ∧ p.1.finish = m.finish then
        E.val ⟨p.1, m, h.1, h.2⟩ *
          F.val ⟨m, q.1, h.1.symm.trans (p.2.1.trans q.2.1.symm),
            h.2.symm.trans (p.2.2.trans q.2.2.symm)⟩
      else 0) =
      ∑ m : GraphPath s3FusionGraph true 2,
        if hm : m.start = u ∧ m.finish = w then
          E.val ⟨p.1, m, ((hcond m).mpr hm).1, ((hcond m).mpr hm).2⟩ *
            F.val ⟨m, q.1, hm.1.trans q.2.1.symm, hm.2.trans q.2.2.symm⟩
        else 0 := Finset.sum_congr rfl fun m _ => by
    by_cases hm : m.start = u ∧ m.finish = w
    · rw [dif_pos ((hcond m).mpr hm), dif_pos hm]
    · rw [dif_neg (mt (hcond m).mp hm), dif_neg hm]
  rw [hrew, sum_dite_subtype]; rfl

lemma fusionBlock_one_trace (u w : Fin 3 × Fin 3) :
    (fusionBlock u w 1).trace = (Fintype.card (FusionPath2 u w) : ℂ) := by
  change (∑ p : FusionPath2 u w,
    (1 : GpaBox s3FusionGraph 2 true).val ⟨p.1, p.1, rfl, rfl⟩) = _
  have hd : ∀ p : FusionPath2 u w,
      (1 : GpaBox s3FusionGraph 2 true).val ⟨p.1, p.1, rfl, rfl⟩ = 1 := fun p => by
    classical
    change gpaOne _ = 1; rw [gpaOne_apply, if_pos rfl]
  simp [hd]

/-- The four minimal projections of `ℂ[S_3] ≅ ℂ ⊕ ℂ ⊕ M_2(ℂ)` decomposing `1`:
`e₀` (trivial), `e₁` (sign), and `e₂, e₃ = ((1 ± (0 1)) / 2)(1 - e₀ - e₁)` (standard). -/
noncomputable def s3MinProj : Fin 4 → AS3 :=
  let e₀ : AS3 := (6 : ℂ)⁻¹ • ∑ σ : S3, MonoidAlgebra.single σ (1 : ℂ)
  let e₁ : AS3 := (6 : ℂ)⁻¹ • ∑ σ : S3,
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ)
  let s : AS3 := MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℂ)
  ![e₀, e₁, (2 : ℂ)⁻¹ • ((1 + s) * (1 - e₀ - e₁)), (2 : ℂ)⁻¹ • ((1 - s) * (1 - e₀ - e₁))]

lemma s3MinProj_props :
    (∀ t : Fin 4, s3MinProj t * s3MinProj t = s3MinProj t) ∧
    (∑ t : Fin 4, s3MinProj t) = 1 ∧
    (∀ t : Fin 4,
      haarTrace AS3 (s3MinProj t) = ![(6 : ℂ)⁻¹, (6 : ℂ)⁻¹, (3 : ℂ)⁻¹, (3 : ℂ)⁻¹] t) := by
  let e₀ : AS3 := (6 : ℂ)⁻¹ • ∑ σ : S3, MonoidAlgebra.single σ (1 : ℂ)
  let e₁ : AS3 := (6 : ℂ)⁻¹ • ∑ σ : S3,
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • MonoidAlgebra.single σ (1 : ℂ)
  let τ₀ : S3 := Equiv.swap (0 : Fin 3) 1
  let s : AS3 := MonoidAlgebra.single τ₀ (1 : ℂ)
  have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by norm_num)
  have hsgn_τ : (((Equiv.Perm.sign τ₀ : ℤˣ) : ℤ) : ℂ) = -1 := by
    rw [Equiv.Perm.sign_swap h01]; norm_num
  have hsgn_sq : ∀ σ : S3,
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) = 1 :=
    fun σ => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> norm_num
  have hmul_e₀_l : ∀ σ : S3, MonoidAlgebra.single σ (1 : ℂ) * e₀ = e₀ := fun σ => by
    dsimp only [e₀]; rw [Algebra.mul_smul_comm, Finset.mul_sum]
    congr 1; simp only [MonoidAlgebra.single_mul_single, one_mul]
    exact Equiv.sum_comp (Equiv.mulLeft σ) (fun ρ : S3 => MonoidAlgebra.single ρ (1 : ℂ))
  have hmul_e₀_r : ∀ σ : S3, e₀ * MonoidAlgebra.single σ (1 : ℂ) = e₀ := fun σ => by
    dsimp only [e₀]; rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    congr 1; simp only [MonoidAlgebra.single_mul_single, one_mul]
    exact Equiv.sum_comp (Equiv.mulRight σ) (fun ρ : S3 => MonoidAlgebra.single ρ (1 : ℂ))
  have hmul_e₁_l : ∀ σ : S3, MonoidAlgebra.single σ (1 : ℂ) * e₁ =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • e₁ := fun σ => by
    set sσ : ℂ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)
    dsimp only [e₁]
    rw [Algebra.mul_smul_comm, smul_comm sσ (6 : ℂ)⁻¹]
    refine congrArg (fun z : AS3 => (6 : ℂ)⁻¹ • z) ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    symm
    refine (Equiv.sum_comp (Equiv.mulLeft σ)
      (fun ρ : S3 => sσ • ((((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) •
        MonoidAlgebra.single ρ (1 : ℂ)))).symm.trans ?_
    refine Finset.sum_congr rfl fun ρ _ => ?_
    change sσ • ((((Equiv.Perm.sign (σ * ρ) : ℤˣ) : ℤ) : ℂ) •
      MonoidAlgebra.single (σ * ρ) (1 : ℂ)) = _
    rw [map_mul, Units.val_mul, Int.cast_mul, smul_smul, ← mul_assoc, s3_sign_sq σ, one_mul,
      Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]
  have hmul_e₁_r : ∀ σ : S3, e₁ * MonoidAlgebra.single σ (1 : ℂ) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) • e₁ := fun σ => by
    set sσ : ℂ := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)
    dsimp only [e₁]
    rw [Algebra.smul_mul_assoc, smul_comm sσ (6 : ℂ)⁻¹]
    refine congrArg (fun z : AS3 => (6 : ℂ)⁻¹ • z) ?_
    rw [Finset.sum_mul, Finset.smul_sum]
    symm
    refine (Equiv.sum_comp (Equiv.mulRight σ)
      (fun ρ : S3 => sσ • ((((Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) •
        MonoidAlgebra.single ρ (1 : ℂ)))).symm.trans ?_
    refine Finset.sum_congr rfl fun ρ _ => ?_
    change sσ • ((((Equiv.Perm.sign (ρ * σ) : ℤˣ) : ℤ) : ℂ) •
      MonoidAlgebra.single (ρ * σ) (1 : ℂ)) = _
    rw [map_mul, Units.val_mul, Int.cast_mul, smul_smul, mul_comm _ sσ, ← mul_assoc,
      s3_sign_sq σ, one_mul, Algebra.smul_mul_assoc, MonoidAlgebra.single_mul_single, one_mul]
  have hsgn_sum : (∑ σ : S3, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)) = 0 := by
    have hneg : (∑ σ : S3, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)) =
        -(∑ σ : S3, (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ₀)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change (((Equiv.Perm.sign (τ₀ * σ) : ℤˣ) : ℤ) : ℂ) = _
      rw [map_mul, Units.val_mul, Int.cast_mul, hsgn_τ, neg_one_mul]
    linear_combination (1 / 2 : ℂ) * hneg
  have he₀_sq : e₀ * e₀ = e₀ := by
    conv_lhs => arg 1; dsimp only [e₀]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    simp only [hmul_e₀_l, Finset.sum_const, Finset.card_univ, card_S3]
    rw [show (6 : ℕ) • e₀ = (6 : ℂ) • e₀ from by norm_cast, smul_smul]; norm_num
  have he₁_sq : e₁ * e₁ = e₁ := by
    conv_lhs => arg 1; dsimp only [e₁]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    simp only [Algebra.smul_mul_assoc, hmul_e₁_l, smul_smul, hsgn_sq, one_smul,
      Finset.sum_const, Finset.card_univ, card_S3]
    rw [show (6 : ℕ) • e₁ = (6 : ℂ) • e₁ from by norm_cast, smul_smul]; norm_num
  have he₀₁ : e₀ * e₁ = 0 := by
    conv_lhs => arg 2; dsimp only [e₁]
    rw [Algebra.mul_smul_comm, Finset.mul_sum]
    simp only [Algebra.mul_smul_comm, hmul_e₀_r, ← Finset.sum_smul, hsgn_sum, zero_smul, smul_zero]
  have he₁₀ : e₁ * e₀ = 0 := by
    conv_lhs => arg 1; dsimp only [e₁]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    simp only [Algebra.smul_mul_assoc, hmul_e₀_l, ← Finset.sum_smul, hsgn_sum, zero_smul, smul_zero]
  let ec : AS3 := 1 - e₀ - e₁
  have hec_sq : ec * ec = ec := by
    dsimp only [ec]
    simp only [sub_mul, mul_sub, one_mul, mul_one, he₀_sq, he₁_sq, he₀₁, he₁₀, sub_zero]
    abel
  have hs_sq : s * s = 1 := by
    dsimp only [s]; rw [MonoidAlgebra.single_mul_single, one_mul, Equiv.swap_mul_self]; rfl
  have hs_ec : s * ec = ec * s := by
    dsimp only [ec]
    dsimp only [s]
    rw [mul_sub, mul_sub, sub_mul, sub_mul, mul_one, one_mul,
      hmul_e₀_l τ₀, hmul_e₀_r τ₀, hmul_e₁_l τ₀, hmul_e₁_r τ₀]
  have htr_e₀ : haarTrace AS3 e₀ = (6 : ℂ)⁻¹ := by
    classical
    dsimp only [e₀]; rw [map_smul, map_sum, Finset.sum_eq_single (1 : S3)]
    · rw [groupHaarTrace_single, if_pos rfl, smul_eq_mul, mul_one]
    · intro σ _ hσ; rw [groupHaarTrace_single, if_neg hσ]
    · intro ha; exact False.elim (ha (Finset.mem_univ _))
  have htr_e₁ : haarTrace AS3 e₁ = (6 : ℂ)⁻¹ := by
    classical
    dsimp only [e₁]; rw [map_smul, map_sum, Finset.sum_eq_single (1 : S3)]
    · rw [map_smul, groupHaarTrace_single, if_pos rfl, Equiv.Perm.sign_one,
        Units.val_one, Int.cast_one, one_smul, smul_eq_mul, mul_one]
    · intro σ _ hσ; rw [map_smul, groupHaarTrace_single, if_neg hσ, smul_zero]
    · intro ha; exact False.elim (ha (Finset.mem_univ _))
  have htr_1 : haarTrace AS3 1 = 1 := by
    classical
    have h1 : (1 : AS3) = MonoidAlgebra.single (1 : S3) (1 : ℂ) := rfl
    rw [h1, groupHaarTrace_single, if_pos rfl]
  have htr_s : haarTrace AS3 s = 0 := by
    classical
    have hne : τ₀ ≠ 1 := fun h => h01 (by simpa [τ₀] using Equiv.congr_fun h 0)
    dsimp only [s]; rw [groupHaarTrace_single, if_neg hne]
  have htr_sec : haarTrace AS3 (s * ec) = 0 := by
    dsimp only [ec]
    rw [mul_sub, mul_sub, mul_one, hmul_e₀_l τ₀, hmul_e₁_l τ₀, hsgn_τ, neg_one_smul,
      sub_neg_eq_add, map_add, map_sub, htr_s, htr_e₀, htr_e₁]
    ring
  have htr_ec : haarTrace AS3 ec = 2 / 3 := by
    dsimp only [ec]; rw [map_sub, map_sub, htr_1, htr_e₀, htr_e₁]; norm_num
  refine ⟨fun t => ?_, ?_, fun t => ?_⟩
  · fin_cases t
    · exact he₀_sq
    · exact he₁_sq
    · change ((2 : ℂ)⁻¹ • ((1 + s) * ec)) * ((2 : ℂ)⁻¹ • ((1 + s) * ec)) =
        (2 : ℂ)⁻¹ • ((1 + s) * ec)
      have hcomm : ((1 + s) * ec) * ((1 + s) * ec) = ((1 + s) * (1 + s)) * (ec * ec) := by
        have hc : ec * (1 + s) = (1 + s) * ec := by
          rw [mul_add, add_mul, mul_one, one_mul, hs_ec.symm]
        rw [mul_assoc, ← mul_assoc ec, hc, mul_assoc, ← mul_assoc (1 + s)]
      have hqs : (1 + s) * (1 + s) = (2 : ℂ) • (1 + s) := by
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hs_sq, two_smul]; abel
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hcomm, hqs, hec_sq,
        Algebra.smul_mul_assoc, smul_smul]; norm_num
    · change ((2 : ℂ)⁻¹ • ((1 - s) * ec)) * ((2 : ℂ)⁻¹ • ((1 - s) * ec)) =
        (2 : ℂ)⁻¹ • ((1 - s) * ec)
      have hcomm : ((1 - s) * ec) * ((1 - s) * ec) = ((1 - s) * (1 - s)) * (ec * ec) := by
        have hc : ec * (1 - s) = (1 - s) * ec := by
          calc ec * (1 - s) = ec * 1 - ec * s := mul_sub ec 1 s
            _ = 1 * ec - s * ec := by rw [mul_one, one_mul, hs_ec]
            _ = (1 - s) * ec := (sub_mul 1 s ec).symm
        rw [mul_assoc, ← mul_assoc ec, hc, mul_assoc, ← mul_assoc (1 - s)]
      have hqs : (1 - s) * (1 - s) = (2 : ℂ) • (1 - s) := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hs_sq, two_smul]; abel
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hcomm, hqs, hec_sq,
        Algebra.smul_mul_assoc, smul_smul]; norm_num
  · rw [Fin.sum_univ_four]
    change e₀ + e₁ + (2 : ℂ)⁻¹ • ((1 + s) * ec) + (2 : ℂ)⁻¹ • ((1 - s) * ec) = 1
    have hq : (2 : ℂ)⁻¹ • ((1 + s) * ec) + (2 : ℂ)⁻¹ • ((1 - s) * ec) = ec := by
      rw [← smul_add, ← add_mul,
        show (1 : AS3) + s + (1 - s) = (2 : ℂ) • 1 by rw [two_smul]; abel,
        Algebra.smul_mul_assoc, one_mul, smul_smul]; norm_num
    rw [add_assoc (e₀ + e₁), hq]; dsimp only [ec]; abel
  · fin_cases t
    · exact htr_e₀
    · exact htr_e₁
    · change haarTrace AS3 ((2 : ℂ)⁻¹ • ((1 + s) * ec)) = (3 : ℂ)⁻¹
      rw [map_smul, add_mul, one_mul, map_add, htr_ec, htr_sec, smul_eq_mul]; norm_num
    · change haarTrace AS3 ((2 : ℂ)⁻¹ • ((1 - s) * ec)) = (3 : ℂ)⁻¹
      rw [map_smul, sub_mul, one_mul, map_sub, htr_ec, htr_sec, smul_eq_mul]; norm_num

lemma not_main :
    ¬ (∀ (A : Type) [Ring A] [HopfAlgebra ℂ A] [FiniteDimensional ℂ A]
        [StarRing A] [StarModule ℂ A],
        IsKacAlgebra A →
      ∀ (r : ℕ) (H : Fin r → Type)
        [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
        [∀ i, Module A (H i)] [∀ i, IsScalarTower ℂ A (H i)],
        IsCompleteOrderedIrrepFamily A r H →
      ∀ (P Q : ShadedPlanarStarAlgebra),
        IsKacSubfactorPlanarAlgebra A P →
        IsFusionRingPlanarAlgebra A r H Q →
        Nonempty (PlanarStarAlgebraEmbedding P Q)) := by
  intro hmain
  let P : ShadedPlanarStarAlgebra := groupSubfactorPA S3
  let Q : ShadedPlanarStarAlgebra :=
    mkGraphPlanarAlgebra s3FusionGraph (Real.sqrt 6) s3FusionMu s3FusionPF
  have hQ : IsFusionRingPlanarAlgebra AS3 3 irrepS3 Q :=
    ⟨Real.sqrt 6, s3FusionMu, s3FusionPF,
      isGraphPlanarAlgebra_mk s3FusionGraph (Real.sqrt 6) s3FusionMu s3FusionPF⟩
  obtain ⟨Φ⟩ := hmain AS3 (isKacAlgebra_monoidAlg S3) 3 irrepS3 isCompleteIrrep_S3 P Q
    (isKacSubfactorPA_group S3) hQ
  obtain ⟨he_idem, he_sum, he_tr⟩ := s3MinProj_props
  let pElem (t : Fin 4) : P.box 2 true := groupPsiPos S3 (s3MinProj t)
  let E (t : Fin 4) : GpaBox s3FusionGraph 2 true := Φ.hom 2 true (pElem t)
  have hE_idem : ∀ t : Fin 4, E t * E t = E t := fun t => by
    have hp : pElem t * pElem t = pElem t :=
      ((groupPsiPos S3).map_mul _ _).symm.trans (congrArg (groupPsiPos S3) (he_idem t))
    exact ((Φ.hom 2 true).map_mul (pElem t) (pElem t)).symm.trans (congrArg (Φ.hom 2 true) hp)
  have hE_sum : (∑ t : Fin 4, E t) = 1 := by
    have hp : (∑ t : Fin 4, pElem t) = 1 :=
      (map_sum (groupPsiPos S3) s3MinProj Finset.univ).symm.trans
        ((congrArg (groupPsiPos S3) he_sum).trans (groupPsiPos S3).map_one)
    exact (map_sum (Φ.hom 2 true) pElem Finset.univ).symm.trans
      ((congrArg (Φ.hom 2 true) hp).trans (Φ.hom 2 true).map_one)
  let capVal : Fin 4 → ℝ := ![1, 1, 2, 2]
  have hE_cap : ∀ t : Fin 4, fullCapR Q true 2 (E t) = ((capVal t : ℂ)) • 1 := fun t => by
    have hdel : (spinDelta S3 : ℂ) * (spinDelta S3 : ℂ) = 6 := by
      rw [← Complex.ofReal_mul, spinDelta_sq, card_S3]; norm_num
    have hcap1 : P.capR 1 true (pElem t) =
        ((spinDelta S3 : ℂ) * haarTrace AS3 (s3MinProj t)) • 1 := by
      classical
      have hsingle : ∀ g : S3,
          P.capR 1 true (groupPsiPos S3 (MonoidAlgebra.single g 1)) =
            ((spinDelta S3 : ℂ) * haarTrace AS3 (MonoidAlgebra.single g 1)) • 1 := fun g => by
        refine Subtype.ext (gpaBox_ext fun l => ?_)
        change gpaCapR (spinMu S3) (groupPsiPos S3 (MonoidAlgebra.single g 1)).1.val l =
          (spinDelta S3 : ℂ) * haarTrace AS3 (MonoidAlgebra.single g 1) * gpaOne l
        have hle : l.top.edge 0 = l.bot.edge 0 :=
          (l.top.inc_right 0).trans (l.finish_eq.trans (l.bot.inc_right 0).symm)
        have htb : l.top = l.bot := path_init_lastEdge_inj
          ((eq_nilPath l.top.init).trans
            ((congrArg (nilPath (G := spinGraph S3) (b := true)) (Subsingleton.elim _ _)).trans
              (eq_nilPath l.bot.init).symm)) hle
        rw [groupHaarTrace_single, gpaOne_apply, if_pos htb, mul_one, gpaCapR_apply,
          Finset.sum_eq_single (l.top.edge 0)]
        · have he : (spinGraph S3).endpt (parityShift true 1) (l.top.edge 0) = l.top.finish :=
            l.top.inc_right 0
          rw [dif_pos he]; dsimp only [spinMu]
          change ((spinDelta S3 / 1 : ℝ) : ℂ) *
            maCoeff (MonoidAlgebra.single g 1) ((l.top.edge 0)⁻¹ * l.bot.edge 0) = _
          rw [div_one, hle, inv_mul_cancel, maCoeff_single]
          by_cases hg : g = 1 <;> simp [hg]
        · intro e _ he; exact dif_neg fun h => he (h.trans (l.top.inc_right 0).symm)
        · intro ha; exact False.elim (ha (Finset.mem_univ _))
      dsimp only [pElem]
      conv_lhs => rw [monoidAlgebra_eq_sum S3 (s3MinProj t)]
      conv_rhs => rw [monoidAlgebra_eq_sum S3 (s3MinProj t)]
      rw [map_sum, map_sum, map_sum, Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_smul, map_smul, hsingle g, map_smul, smul_eq_mul, smul_smul,
        ← mul_assoc, mul_comm (maCoeff _ g) (spinDelta S3 : ℂ), mul_assoc]
    have hcap2 : P.capR 0 true (P.capR 1 true (pElem t)) = ((capVal t : ℂ)) • 1 := by
      have hsc : (spinDelta S3 : ℂ) * haarTrace AS3 (s3MinProj t) * (spinDelta S3 : ℂ) =
          (capVal t : ℂ) := by
        calc (spinDelta S3 : ℂ) * haarTrace AS3 (s3MinProj t) * (spinDelta S3 : ℂ)
            = ((spinDelta S3 : ℂ) * (spinDelta S3 : ℂ)) * haarTrace AS3 (s3MinProj t) := by ring
          _ = 6 * haarTrace AS3 (s3MinProj t) := by rw [hdel]
          _ = (capVal t : ℂ) := by rw [he_tr t]; fin_cases t <;> simp [capVal] <;> norm_num
      have hpm : P.capR 0 true (((spinDelta S3 : ℂ) * haarTrace AS3 (s3MinProj t)) • 1) =
          ((spinDelta S3 : ℂ) * haarTrace AS3 (s3MinProj t)) • P.capR 0 true 1 :=
        map_smul _ _ _
      rw [hcap1, hpm, P.capR_one, smul_smul]
      exact congrArg (· • (1 : P.box 0 true)) hsc
    change Q.capR 0 true (Q.capR 1 true (Φ.hom 2 true (pElem t))) = ((capVal t : ℂ)) • 1
    have hmap : Φ.hom 0 true ((capVal t : ℂ) • 1) = (capVal t : ℂ) • Φ.hom 0 true 1 :=
      map_smul (Φ.hom 0 true) _ _
    have hm1 : Φ.hom 0 true 1 = 1 := map_one (Φ.hom 0 true)
    rw [← Φ.map_capR, ← Φ.map_capR, hcap2, hmap, hm1]
  -- Rank-trace obstruction on the endpoint block `((0, 0), (2, 2))` in `Q_{2, +}`:
  let u₀ : Fin 3 × Fin 3 := (0, 0)
  let w₀ : Fin 3 × Fin 3 := (2, 2)
  have htr_zero : ∀ t : Fin 4, (fusionBlock u₀ w₀ (E t)).trace = 0 := fun t => by
    classical
    have hrank : ∀ w : Fin 3 × Fin 3,
        ∃ r : ℕ, (fusionBlock u₀ w (E t)).trace = (r : ℂ) := fun w =>
      trace_idempotent_eq_nat (fusionBlock u₀ w (E t))
        ((fusionBlock_mul u₀ w (E t) (E t)).symm.trans (congrArg (fusionBlock u₀ w) (hE_idem t)))
    choose r hr using hrank
    let l₀ : GraphLoop s3FusionGraph true 0 := nilLoop (G := s3FusionGraph) (b := true) u₀
    have heval := congrFun (congrArg (fun z : GpaBox s3FusionGraph 0 true => z.val)
      (hE_cap t)) l₀
    have hone : (((capVal t : ℂ)) • (1 : GpaBox s3FusionGraph 0 true)).val l₀ =
        (capVal t : ℂ) := by
      change (capVal t : ℂ) * gpaOne l₀ = _
      have htb : l₀.top = l₀.bot := rfl
      rw [gpaOne_apply, if_pos htb, mul_one]
    replace heval := (gpaFullCapR_apply s3FusionPF true 2 (E t) u₀).symm.trans (heval.trans hone)
    have hpart : (∑ p : GraphPath s3FusionGraph true 2,
        if p.start = u₀ then
          ((s3FusionMu (parityShift true 2) p.finish / s3FusionMu true u₀ : ℝ) : ℂ) *
            (E t).val ⟨p, p, rfl, rfl⟩
        else 0) =
        ∑ w : Fin 3 × Fin 3,
          ((s3FusionMu true w / s3FusionMu true u₀ : ℝ) : ℂ) * (r w : ℂ) := by
      have h1 : ∀ w : Fin 3 × Fin 3,
          ((s3FusionMu true w / s3FusionMu true u₀ : ℝ) : ℂ) * (r w : ℂ) =
            ∑ p : GraphPath s3FusionGraph true 2,
              if p.start = u₀ ∧ (show Fin 3 × Fin 3 from p.finish) = w then
                ((s3FusionMu (parityShift true 2) p.finish / s3FusionMu true u₀ : ℝ) : ℂ) *
                  (E t).val ⟨p, p, rfl, rfl⟩
              else 0 := fun w => by
        rw [← hr w]
        change _ * (∑ p : FusionPath2 u₀ w, (E t).val ⟨p.1, p.1, rfl, rfl⟩) = _
        rw [Finset.mul_sum]
        refine (sum_dite_subtype (fun p : GraphPath s3FusionGraph true 2 =>
            p.start = u₀ ∧ p.finish = w)
          (fun p _ => ((s3FusionMu true w / s3FusionMu true u₀ : ℝ) : ℂ) *
            (E t).val ⟨p, p, rfl, rfl⟩)).symm.trans ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        let pf : Fin 3 × Fin 3 := p.finish
        by_cases hp : p.start = u₀ ∧ pf = w
        · have hp' : p.start = u₀ ∧ p.finish = w := hp
          rw [dif_pos hp', if_pos hp]
          have hmu : s3FusionMu true w = s3FusionMu (parityShift true 2) p.finish :=
            congrArg (s3FusionMu true) hp.2.symm
          rw [hmu]
        · have hp' : ¬(p.start = u₀ ∧ p.finish = w) := hp
          rw [dif_neg hp', if_neg hp]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      let pf : Fin 3 × Fin 3 := p.finish
      by_cases hs : p.start = u₀
      · rw [if_pos hs, Finset.sum_eq_single pf]
        · have hok : p.start = u₀ ∧ pf = pf := ⟨hs, rfl⟩
          rw [if_pos hok]
        · intro w _ hw; exact if_neg fun h => hw h.2.symm
        · intro ha; exact False.elim (ha (Finset.mem_univ _))
      · rw [if_neg hs]; symm
        exact Finset.sum_eq_zero fun w _ => if_neg fun h => hs h.1
    replace heval := hpart.symm.trans heval
    have hre : (∑ w : Fin 3 × Fin 3,
        (s3FusionMu true w / s3FusionMu true u₀) * (r w : ℝ)) = capVal t := by
      have hcast : (((∑ w : Fin 3 × Fin 3,
          (s3FusionMu true w / s3FusionMu true u₀) * (r w : ℝ) : ℝ) : ℂ)) = (capVal t : ℂ) := by
        simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using heval
      exact Complex.ofReal_injective hcast
    have hcap_le : capVal t ≤ 2 := by fin_cases t <;> simp [capVal]
    have hnonneg : ∀ w : Fin 3 × Fin 3,
        0 ≤ (s3FusionMu true w / s3FusionMu true u₀) * (r w : ℝ) := fun w =>
      mul_nonneg (div_nonneg (le_of_lt (s3FusionPF.2.1 true w))
        (le_of_lt (s3FusionPF.2.1 true u₀))) (Nat.cast_nonneg _)
    have hle : (s3FusionMu true w₀ / s3FusionMu true u₀) * (r w₀ : ℝ) ≤ 2 :=
      (Finset.single_le_sum (fun w _ => hnonneg w) (Finset.mem_univ w₀)).trans
        (hre.le.trans hcap_le)
    have hratio : s3FusionMu true w₀ / s3FusionMu true u₀ = 4 := by
      have hs6 : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      dsimp only [s3FusionMu, u₀, w₀]
      rw [div_div_div_cancel_right₀ hs6]
      simp; norm_num
    rw [hratio] at hle
    have hr0 : r w₀ = 0 := by
      by_contra hnz
      have h1 : (1 : ℝ) ≤ (r w₀ : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hnz)
      linarith
    rw [hr w₀, hr0, Nat.cast_zero]
  have hsum_tr : (fusionBlock u₀ w₀ 1).trace = 0 := by
    have hfb : fusionBlock u₀ w₀ (∑ t : Fin 4, E t) = ∑ t : Fin 4, fusionBlock u₀ w₀ (E t) := by
      ext p q
      simp only [fusionBlock, Matrix.sum_apply]
      have hs : ∀ s : Finset (Fin 4),
          (∑ t ∈ s, E t).val ⟨p.1, q.1, p.2.1.trans q.2.1.symm, p.2.2.trans q.2.2.symm⟩ =
            ∑ t ∈ s, (E t).val ⟨p.1, q.1, p.2.1.trans q.2.1.symm, p.2.2.trans q.2.2.symm⟩ :=
        fun s => Finset.induction_on s rfl fun a s ha ih => by
          classical rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      exact hs Finset.univ
    rw [← hE_sum, hfb, Matrix.trace_sum]
    exact Finset.sum_eq_zero fun t _ => htr_zero t
  rw [fusionBlock_one_trace] at hsum_tr
  have hcard0 : Fintype.card (FusionPath2 u₀ w₀) = 0 := Nat.cast_eq_zero.mp hsum_tr
  -- Yet `(0, 0) — 0 — (2, 2)` is a length-2 path in `G(Λ)` (`n_{0,0}^0 = n_{2,2}^0 = 1`).
  have hm00 : 0 < fusionMult AS3 irrepS3 0 0 0 := by rw [fusionMult_S3]; simp [s3MultTable]
  have hm22 : 0 < fusionMult AS3 irrepS3 2 2 0 := by rw [fusionMult_S3]; simp [s3MultTable]
  let e₁ : s3FusionGraph.E := ⟨u₀, ⟨0, ⟨0, hm00⟩⟩⟩
  let e₂ : s3FusionGraph.E := ⟨w₀, ⟨0, ⟨0, hm22⟩⟩⟩
  let pw : GraphPath s3FusionGraph true 2 :=
    snocPath (snocPath (nilPath (G := s3FusionGraph) (b := true) u₀) e₁ rfl) e₂ rfl
  have _ : Nonempty (FusionPath2 u₀ w₀) := ⟨⟨pw, rfl, rfl⟩⟩
  exact Fintype.card_ne_zero (α := FusionPath2 u₀ w₀) hcard0

end MO141955Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141955.main) :=
  MO141955Proof.not_main
