import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Balanced extension of a small partial homomorphism, in six parts:
`GuestSplit` (decomposition of the guest), `Few` (few linking vertices), `Three` and `Pairs`
(probability bounds for common neighborhoods), `Many` (many linking vertices), and the assembly.
-/

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3

/-- Decomposition of the guest: an independent set `I` with exactly `k` vertices (about a quarter)
and a small set `Q` such that the rest of the graph falls into pieces of bounded size (the label `b`
is constant on each piece). The graph outside `I` has a proper coloring `c` with 4 colors, and the
last color occurs only in `Q`. -/
def GuestSplit : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℕ, ∀ (n k : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    F.maxDegree ≤ 3 → (1 - η) * (n : ℝ) ≤ 4 * (k : ℝ) → 4 * k ≤ n + 1 →
    ∃ (I Q : Finset (Fin n)) (c : Fin n → Fin 4) (b : Fin n → Fin n),
      I.card = k ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧ (Q.card : ℝ) ≤ η * n ∧
      (∀ u v, u ∉ I → v ∉ I → F.Adj u v → c u ≠ c v) ∧
      (∀ v, v ∉ I → v ∉ Q → c v ≠ 3) ∧
      (∀ u v, u ∉ I → v ∉ I → u ∉ Q → v ∉ Q → F.Adj u v → b u = b v) ∧
      ∀ t, (Finset.univ.filter fun v => v ∉ I ∧ v ∉ Q ∧ b v = t).card ≤ C

/-- Many linking vertices. Outside `U ∪ X ∪ J` the guest is a union of groups `g` of bounded size
with a proper coloring `p` by 4 colors. The set `J` is independent, has positive proportion, and
each of its vertices has neighbors with different labels. Then the partial homomorphism on `U`
extends to a homomorphism with exactly equal classes. -/
def Many : Prop :=
  ∀ γ c₁ : ℝ, 0 < γ → γ ≤ 1 / 8 → 0 < c₁ → ∃ a : ℝ, 0 < a ∧ ∀ r₀ C : ℕ, ∃ m₁ : ℕ,
    ∀ n N r m : ℕ, n = N * m → N = 4 * r → N ≤ r₀ → m₁ ≤ m → ∀ (F : SimpleGraph (Fin n))
      (R : SimpleGraph (Fin N)) (U X J : Finset (Fin n)) (φ₀ : Fin n → Fin N) (p : Fin n → Fin 4)
      (g : Fin n → Fin n), (∀ u, {v | F.Adj u v}.ncard ≤ 3) →
      (∀ i, (3 - γ ^ 3 / 10 ^ 6) * r ≤ {j | R.Adj i j}.ncard) →
      (∀ S : Finset (Fin N), (1 - γ / 2) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j) →
      (∀ u ∈ U, ∀ v ∈ U, F.Adj u v → R.Adj (φ₀ u) (φ₀ v)) →
      (∀ i, {u | u ∈ U ∧ φ₀ u = i}.ncard ≤ a * m) → X.card ≤ a * n →
      (∀ u ∉ U ∪ X ∪ J, ∀ v ∉ U ∪ X ∪ J, F.Adj u v → p u ≠ p v ∧ g u = g v) →
      (∀ t, {v | v ∉ U ∪ X ∪ J ∧ g v = t}.ncard ≤ C) → (∀ u ∈ J, ∀ v ∈ J, ¬ F.Adj u v) →
      (∀ v ∈ J, ∃ x y, F.Adj v x ∧ F.Adj v y ∧ g x ≠ g y) → c₁ * n ≤ J.card →
      ∃ φ : Fin n → Fin N, (∀ u ∈ U, φ u = φ₀ u) ∧ (∀ u v, F.Adj u v → R.Adj (φ u) (φ v)) ∧
        ∀ i, {u | φ u = i}.ncard = m

/-- Few linking vertices. Outside `U` and a set `X` of small proportion the guest is a union of
groups `g` of bounded size with a proper coloring `p` by 4 colors. Then the partial homomorphism
on `U` extends to a homomorphism with exactly equal classes. The proportion does not depend on the
bound for the groups. -/
def Few : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ a : ℝ, 0 < a ∧ ∀ r₀ C : ℕ, ∃ m₁ : ℕ,
    ∀ n N r m : ℕ, n = N * m → N = 4 * r → N ≤ r₀ → m₁ ≤ m → ∀ (F : SimpleGraph (Fin n))
      (R : SimpleGraph (Fin N)) (U X : Finset (Fin n)) (φ₀ : Fin n → Fin N) (p : Fin n → Fin 4)
      (g : Fin n → Fin n), (∀ u, {v | F.Adj u v}.ncard ≤ 3) →
      (∀ i, (3 - γ ^ 3 / 10 ^ 6) * r ≤ {j | R.Adj i j}.ncard) →
      (∀ S : Finset (Fin N), (1 - γ / 2) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j) →
      (∀ u ∈ U, ∀ v ∈ U, F.Adj u v → R.Adj (φ₀ u) (φ₀ v)) →
      (∀ i, {u | u ∈ U ∧ φ₀ u = i}.ncard ≤ a * m) → X.card ≤ a * n →
      (∀ u ∉ U ∪ X, ∀ v ∉ U ∪ X, F.Adj u v → p u ≠ p v ∧ g u = g v) →
      (∀ t, {v | v ∉ U ∪ X ∧ g v = t}.ncard ≤ C) →
      ∃ φ : Fin n → Fin N, (∀ u ∈ U, φ u = φ₀ u) ∧ (∀ u v, F.Adj u v → R.Adj (φ u) (φ v)) ∧
        ∀ i, {u | φ u = i}.ncard = m

/-- Three independent uniform vertices of the cluster graph. The common neighborhood is inside a
proper subset `W` with probability at most `1 - c` times the density of `W`. -/
def Three : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ c : ℝ, 0 < c ∧ ∀ N r : ℕ, 0 < r → N = 4 * r →
    ∀ R : SimpleGraph (Fin N), (∀ i, (3 - γ ^ 3 / 10 ^ 6) * r ≤ {j | R.Adj i j}.ncard) →
      (∀ S : Finset (Fin N), (1 - γ / 2) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j) →
      ∀ W : Finset (Fin N), W ≠ Finset.univ →
        ({q : Fin N × Fin N × Fin N | ∀ x, R.Adj q.1 x → R.Adj q.2.1 x → R.Adj q.2.2 x →
          x ∈ W}.ncard : ℝ) ≤ (1 - c) * W.card * (N : ℝ) ^ 2

/-- There is a probability weight on the cliques of order four with uniform marginals such that, for
two colors of one random clique and one color of a second independent random clique, the common
neighborhood is inside a proper subset `W` with probability at most `1 - c` times the density
of `W`. -/
def Pairs : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ c : ℝ, 0 < c ∧ ∀ N r : ℕ, 0 < r → N = 4 * r →
    ∀ R : SimpleGraph (Fin N), (∀ i, (3 - γ ^ 3 / 10 ^ 6) * r ≤ {j | R.Adj i j}.ncard) →
      (∀ S : Finset (Fin N), (1 - γ / 2) * r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j) →
      ∃ w : (Fin 4 → Fin N) → ℝ, (∀ k, 0 ≤ w k) ∧
        (∀ k, w k ≠ 0 → ∀ s t, s ≠ t → R.Adj (k s) (k t)) ∧
        (∀ s i, ∑ k ∈ Finset.univ.filter fun k : Fin 4 → Fin N => k s = i, w k = 1 / N) ∧
        ∀ W : Finset (Fin N), W ≠ Finset.univ → ∀ s t u : Fin 4,
          ∑ q : (Fin 4 → Fin N) × (Fin 4 → Fin N),
            Set.indicator {q | ∀ x, R.Adj (q.1 s) x → R.Adj (q.1 t) x → R.Adj (q.2 u) x → x ∈ W}
              (fun q => w q.1 * w q.2) q ≤ (1 - c) * W.card / N

namespace PartA
/-- The graph without the vertices of `J`. -/
def del {V : Type} (F : SimpleGraph V) (J : Finset V) : SimpleGraph V where
  Adj u v := F.Adj u v ∧ u ∉ J ∧ v ∉ J
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `J` is an independent set of vertices with three neighbors, and every other vertex of a large
component is connected to the root of the component outside `J`. -/
def Good {V : Type} (F : SimpleGraph V) (rep : V → V) (Lg : V → Prop) (J : Finset V) : Prop :=
  (∀ j ∈ J, Lg j ∧ rep j ≠ j) ∧
  (∀ j ∈ J, ∃ s : Finset V, s.card = 3 ∧ ∀ u ∈ s, F.Adj j u) ∧
  (∀ i ∈ J, ∀ j ∈ J, ¬ F.Adj i j) ∧
  ∀ v, v ∉ J → Lg v → (del F J).Reachable v (rep v)

/-- `v` is a descendant of `t`. -/
def D {V : Type} (par : V → V) (t v : V) : Prop := ∃ i : ℕ, par^[i] v = t

/-- A rooted spanning forest of the graph without `J`. -/
structure Forest {V : Type} (F : SimpleGraph V) (rep : V → V) (Lg : V → Prop) (J : Finset V)
    (lev : V → ℕ) (par : V → V) : Prop where
  p1 : ∀ v, v ∉ J → Lg v → rep v ≠ v → F.Adj v (par v) ∧ par v ∉ J ∧ lev v = lev (par v) + 1
  p2 : ∀ v, ¬ (v ∉ J ∧ Lg v ∧ rep v ≠ v) → par v = v
  p3 : ∀ v, rep v = v → lev v = 0
  p4 : ∀ u v, F.Adj u v → u ∉ J → v ∉ J → Lg u → lev u ≤ lev v + 1

theorem reach_rep {V : Type} {F : SimpleGraph V} {rep : V → V}
    (h1 : ∀ u v, F.Adj u v → rep u = rep v) {J : Finset V} {u v : V}
    (h : (del F J).Reachable u v) : rep u = rep v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hab _ ih => exact (h1 _ _ hab.1).trans ih

theorem forest {V : Type} {F : SimpleGraph V} {rep : V → V} {Lg : V → Prop}
    (h1 : ∀ u v, F.Adj u v → rep u = rep v) (hL : ∀ u v, F.Adj u v → Lg u → Lg v)
    {J : Finset V} (hJ : Good F rep Lg J) : ∃ lev par, Forest F rep Lg J lev par := by
  classical
  have key : ∀ v, ∃ u, (v ∉ J ∧ Lg v ∧ rep v ≠ v) → (del F J).Adj v u ∧
      (del F J).dist v (rep v) = (del F J).dist u (rep u) + 1 := by
    intro v
    by_cases hv : v ∉ J ∧ Lg v ∧ rep v ≠ v
    · have hr := hJ.2.2.2 v hv.1 hv.2.1
      have e0 : ∀ u, F.Adj v u → rep u = rep v := fun u h => (h1 _ _ h).symm
      have hv3 := hv.2.2
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      clear hv hr
      generalize rep v = r at *
      cases p with
      | nil => exact absurd rfl hv3
      | @cons _ u _ hu q =>
        refine ⟨u, fun _ => ⟨hu, ?_⟩⟩
        rw [e0 u hu.1, ← hp]
        have a1 : (del F J).dist u r ≤ q.length := SimpleGraph.dist_le q
        obtain ⟨q', hq'⟩ := (show (del F J).Reachable u r from ⟨q⟩).exists_walk_length_eq_dist
        have a2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons hu q')
        rw [← hp] at a2
        simp only [SimpleGraph.Walk.length_cons] at a2 ⊢
        omega
    · exact ⟨v, fun h => absurd h hv⟩
  choose f hf using key
  refine ⟨fun v => (del F J).dist v (rep v),
    fun v => if v ∉ J ∧ Lg v ∧ rep v ≠ v then f v else v, ?_, ?_, ?_, ?_⟩
  · intro v a b c
    have h := hf v ⟨a, b, c⟩
    simp only [if_pos (show v ∉ J ∧ Lg v ∧ rep v ≠ v from ⟨a, b, c⟩)]
    exact ⟨h.1.1, h.1.2.2, h.2⟩
  · intro v hv
    simp only [if_neg hv]
  · intro v hv
    simp [hv]
  · intro u v huv hu hv hLu
    have e : rep u = rep v := h1 _ _ huv
    obtain ⟨q, hq⟩ := (hJ.2.2.2 v hv (hL _ _ huv hLu)).exists_walk_length_eq_dist
    have hadj : (del F J).Adj u v := ⟨huv, hu, hv⟩
    have a := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj q)
    simp only [SimpleGraph.Walk.length_cons] at a
    show (del F J).dist u (rep u) ≤ (del F J).dist v (rep v) + 1
    rw [e]
    omega

section
variable {V : Type} {F : SimpleGraph V} {rep : V → V} {Lg : V → Prop} {J : Finset V}
  {lev : V → ℕ} {par : V → V}

theorem D_refl (t : V) : D par t t := ⟨0, rfl⟩

theorem D_eq {t v : V} (h : v = t) : D par t v := ⟨0, h⟩

theorem D_up {t v : V} (h : D par t (par v)) : D par t v := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by simpa [Function.iterate_succ_apply] using hi⟩

theorem D_trans {s t v : V} (h : D par s t) (h' : D par t v) : D par s v := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  exact ⟨i + j, by rw [Function.iterate_add_apply, hj, hi]⟩

theorem Forest.lev_le (hf : Forest F rep Lg J lev par) (v : V) : lev (par v) ≤ lev v := by
  by_cases h : v ∉ J ∧ Lg v ∧ rep v ≠ v
  · have := (hf.p1 v h.1 h.2.1 h.2.2).2.2
    omega
  · rw [hf.p2 v h]

theorem Forest.lev_D (hf : Forest F rep Lg J lev par) {t v : V} (h : D par t v) :
    lev t ≤ lev v := by
  obtain ⟨i, rfl⟩ := h
  induction i generalizing v with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih.trans (hf.lev_le v)

theorem Forest.keep (hf : Forest F rep Lg J lev par) (hL : ∀ u v, F.Adj u v → Lg u → Lg v)
    {v : V} (h1 : v ∉ J) (h2 : Lg v) : par v ∉ J ∧ Lg (par v) := by
  by_cases h : rep v ≠ v
  · have := hf.p1 v h1 h2 h
    exact ⟨this.2.1, hL _ _ this.1 h2⟩
  · rw [hf.p2 v (fun h' => h h'.2.2)]
    exact ⟨h1, h2⟩

theorem Forest.keepi (hf : Forest F rep Lg J lev par) (hL : ∀ u v, F.Adj u v → Lg u → Lg v)
    {v : V} (h1 : v ∉ J) (h2 : Lg v) (i : ℕ) : par^[i] v ∉ J ∧ Lg (par^[i] v) := by
  induction i generalizing v with
  | zero => exact ⟨h1, h2⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have := hf.keep hL h1 h2
    exact ih this.1 this.2

theorem Forest.back (hf : Forest F rep Lg J lev par) {t v : V} (h1 : t ∉ J) (h2 : Lg t)
    (h : D par t v) : v ∉ J ∧ Lg v := by
  by_cases hv : v ∉ J ∧ Lg v ∧ rep v ≠ v
  · exact ⟨hv.1, hv.2.1⟩
  · obtain ⟨i, hi⟩ := h
    have : par^[i] v = v := Function.iterate_fixed (hf.p2 v hv) i
    rw [this] at hi
    exact hi ▸ ⟨h1, h2⟩

/-- A nonroot vertex can be added to `J` when each child has an exit. -/
theorem key [DecidableEq V] (h1 : ∀ u v, F.Adj u v → rep u = rep v)
    (hL : ∀ u v, F.Adj u v → Lg u → Lg v) (hrr : ∀ v, rep (rep v) = rep v)
    (hJ : Good F rep Lg J) (hf : Forest F rep Lg J lev par) {w : V} (hw : w ∉ J) (hwL : Lg w)
    (hwr : rep w ≠ w) (hdeg : ∃ s : Finset V, s.card = 3 ∧ ∀ u ∈ s, F.Adj w u)
    (hwJ : ∀ u, F.Adj w u → u ∉ J)
    (hex : ∀ c, c ∉ J → Lg c → rep c ≠ c → par c = w →
      ∃ x y, D par c x ∧ y ∉ J ∧ F.Adj x y ∧ ¬ D par w y) : Good F rep Lg (insert w J) := by
  have ni : ∀ v, v ∉ J → v ≠ w → v ∉ insert w J := fun v a b h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact b h
    · exact a h
  have A : ∀ k v, lev v = k → v ∉ J → Lg v → ¬ D par w v →
      (del F (insert w J)).Reachable v (rep v) := by
    intro k
    induction k with
    | zero =>
      intro v hk a b c
      by_cases hr : rep v = v
      · rw [hr]
      · have := (hf.p1 v a b hr).2.2
        omega
    | succ k ih =>
      intro v hk a b c
      by_cases hr : rep v = v
      · rw [hr]
      · obtain ⟨q1, q2, q3⟩ := hf.p1 v a b hr
        have c' : ¬ D par w (par v) := fun h => c (D_up h)
        have r := ih (par v) (by omega) q2 (hL _ _ q1 b) c'
        rw [← h1 _ _ q1] at r
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨q1, ?_, ?_⟩) r
        · exact ni v a fun h => c (D_eq h)
        · exact ni _ q2 fun h => c' (D_eq h)
  have B : ∀ c, lev c = lev w + 1 → ∀ i v, par^[i] v = c → v ∉ J → Lg v →
      (del F (insert w J)).Reachable v c := by
    intro c hc i
    have nw : ∀ v, D par c v → v ≠ w := by
      rintro v hv rfl
      have := hf.lev_D hv
      omega
    induction i with
    | zero =>
      intro v hv _ _
      rw [← hv]
      exact SimpleGraph.Reachable.refl _
    | succ i ih =>
      intro v hv a b
      rw [Function.iterate_succ_apply] at hv
      by_cases hr : rep v = v
      · rw [hf.p2 v (fun h => h.2.2 hr)] at hv
        exact ih v hv a b
      · obtain ⟨q1, q2, q3⟩ := hf.p1 v a b hr
        refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨q1, ?_, ?_⟩)
          (ih (par v) hv q2 (hL _ _ q1 b))
        · exact ni v a (nw v (D_up ⟨i, hv⟩))
        · exact ni _ q2 (nw _ ⟨i, hv⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ⟨hwL, hwr⟩
    · exact hJ.1 j hj
  · intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hdeg
    · exact hJ.2.1 j hj
  · intro i hi j hj hij
    rcases Finset.mem_insert.1 hi with hi' | hi' <;>
      rcases Finset.mem_insert.1 hj with hj' | hj'
    · exact hij.ne (hi'.trans hj'.symm)
    · exact hwJ _ (hi' ▸ hij) hj'
    · exact hwJ _ (hj' ▸ hij.symm) hi'
    · exact hJ.2.2.1 i hi' j hj' hij
  · intro v hv hvL
    have a : v ∉ J := fun h => hv (Finset.mem_insert_of_mem h)
    have b : v ≠ w := fun h => hv (h ▸ Finset.mem_insert_self _ _)
    by_cases hD : D par w v
    · classical
      have h3 := Nat.find_spec hD
      have h4 := fun m => @Nat.find_min _ _ hD m
      generalize Nat.find hD = i at h3 h4
      cases i with
      | zero => exact absurd h3 b
      | succ i =>
        rw [Function.iterate_succ_apply'] at h3
        have h5 := h4 i (Nat.lt_succ_self i)
        obtain ⟨k1, k2⟩ := hf.keepi hL a hvL i
        have k3 : rep (par^[i] v) ≠ par^[i] v := by
          intro h
          rw [hf.p2 _ (fun h' => h'.2.2 h)] at h3
          exact h5 h3
        have k4 := (hf.p1 _ k1 k2 k3).2.2
        rw [h3] at k4
        obtain ⟨x, y, e1, e2, e3, e4⟩ := hex _ k1 k2 k3 h3
        obtain ⟨m1, m2⟩ := hf.back k1 k2 e1
        have r1 := B _ k4 i v rfl a hvL
        obtain ⟨i', hi'⟩ := e1
        have r2 := B _ k4 i' x hi' m1 m2
        have r3 := A _ y rfl e2 (hL _ _ e3 m2) e4
        have xw : x ≠ w := by
          rintro rfl
          have := hf.lev_D ⟨i', hi'⟩
          omega
        have yw : y ≠ w := fun h => e4 (D_eq h)
        have r4 : (del F (insert w J)).Reachable x y :=
          SimpleGraph.Adj.reachable ⟨e3, ni _ m1 xw, ni _ e2 yw⟩
        have r5 := (r1.trans r2.symm).trans (r4.trans r3)
        have := reach_rep h1 r5
        rw [hrr] at this
        rw [this]
        exact r5
    · exact A _ v rfl a hvL hD

/-- The edges that leave the descendants of `t`, without the edge to the parent of `t`. -/
def Out (F : SimpleGraph V) (J : Finset V) (par : V → V) (t x y : V) : Prop :=
  D par t x ∧ ¬ D par t y ∧ y ∉ J ∧ F.Adj x y ∧ ¬ (x = t ∧ y = par t)

/-- At most one edge leaves the descendants of `t`. -/
theorem out_unique [DecidableEq V] (hF : ∀ v (s : Finset V), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3)
    (h1 : ∀ u v, F.Adj u v → rep u = rep v)
    (hL : ∀ u v, F.Adj u v → Lg u → Lg v) (hrr : ∀ v, rep (rep v) = rep v)
    (hJ : Good F rep Lg J) (hmax : ∀ w ∉ J, ¬ Good F rep Lg (insert w J))
    (hf : Forest F rep Lg J lev par) (B : ℕ) (hB : ∀ v, lev v ≤ B) :
    ∀ k t, B - lev t = k → t ∉ J → Lg t → rep t ≠ t → ∀ x1 y1 x2 y2,
      Out F J par t x1 y1 → Out F J par t x2 y2 → x1 = x2 ∧ y1 = y2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t hk ht htL htr x1 y1 x2 y2 o1 o2
  by_contra hne
  obtain ⟨q1, q2, q3⟩ := hf.p1 t ht htL htr
  have ex : ∀ x y, Out F J par t x y → ∃ a, F.Adj t a ∧ a ∉ J ∧ a ≠ par t ∧
      ((x = t ∧ a = y) ∨ (par a = t ∧ rep a ≠ a ∧ D par a x)) := by
    rintro x y ⟨o1, o2, o3, o4, o5⟩
    by_cases hx : x = t
    · subst hx
      exact ⟨y, o4, o3, fun h => o5 ⟨rfl, h⟩, Or.inl ⟨rfl, rfl⟩⟩
    · classical
      obtain ⟨m1, m2⟩ := hf.back ht htL o1
      have h3 := Nat.find_spec o1
      have h4 := fun m => @Nat.find_min _ _ o1 m
      generalize Nat.find o1 = i at h3 h4
      cases i with
      | zero => exact absurd h3 hx
      | succ i =>
        rw [Function.iterate_succ_apply'] at h3
        have h5 := h4 i (Nat.lt_succ_self i)
        obtain ⟨k1, k2⟩ := hf.keepi hL m1 m2 i
        have k3 : rep (par^[i] x) ≠ par^[i] x := by
          intro h
          rw [hf.p2 _ (fun h' => h'.2.2 h)] at h3
          exact h5 h3
        obtain ⟨k4, k5, k6⟩ := hf.p1 _ k1 k2 k3
        rw [h3] at k4 k6
        refine ⟨par^[i] x, k4.symm, k1, ?_, Or.inr ⟨h3, k3, i, rfl⟩⟩
        intro h
        rw [h] at k6
        omega
  obtain ⟨a1, b1, b2, b3, b4⟩ := ex _ _ o1
  obtain ⟨a2, c1, c2, c3, c4⟩ := ex _ _ o2
  have hDc : ∀ a, par a = t → D par t a := fun a h => ⟨1, h⟩
  have ha : a1 ≠ a2 := by
    rintro rfl
    rcases b4 with ⟨rfl, rfl⟩ | ⟨b5, b6, b7⟩ <;> rcases c4 with ⟨rfl, c5⟩ | ⟨c5, c6, c7⟩
    · exact hne ⟨rfl, c5⟩
    · exact o1.2.1 (hDc _ c5)
    · subst c5
      exact o2.2.1 (hDc _ b5)
    · have hlev := (hf.p1 a1 b2 (hL _ _ b1 htL) b6).2.2
      rw [b5] at hlev
      have hBa := hB a1
      have oc : ∀ x y, Out F J par t x y → D par a1 x → Out F J par a1 x y := by
        rintro x y ⟨_, p2, p3, p4, _⟩ hx
        refine ⟨hx, fun h => p2 (D_trans (hDc _ b5) h), p3, p4, ?_⟩
        rintro ⟨_, h⟩
        rw [b5] at h
        exact p2 (D_eq h)
      exact hne (ih _ (by omega) a1 rfl b2 (hL _ _ b1 htL) b6 x1 y1 x2 y2
        (oc _ _ o1 b7) (oc _ _ o2 c7))
  have hs : ({par t, a1, a2} : Finset V).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨_, _, _, Ne.symm b3, Ne.symm c3, ha, rfl⟩
  have hsa : ∀ u ∈ ({par t, a1, a2} : Finset V), F.Adj t u ∧ u ∉ J := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨q1, q2⟩
    · exact ⟨b1, b2⟩
    · exact ⟨c1, c2⟩
  have hall : ∀ u, F.Adj t u → u ∈ ({par t, a1, a2} : Finset V) := by
    intro u hu
    by_contra hn
    have := hF t (insert u {par t, a1, a2}) (by
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact hu
      · exact (hsa v hv).1)
    rw [Finset.card_insert_of_notMem hn, hs] at this
    omega
  refine hmax t ht (key h1 hL hrr hJ hf ht htL htr ⟨_, hs, fun u hu => (hsa u hu).1⟩
    (fun u hu => (hsa u (hall u hu)).2) ?_)
  intro c hc hcL hcr hct
  obtain ⟨d1, d2, d3⟩ := hf.p1 c hc hcL hcr
  rw [hct] at d1 d3
  have := hall c d1.symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h
  · rw [h] at d3
    omega
  · subst h
    rcases b4 with ⟨_, h⟩ | ⟨_, _, h⟩
    · exact absurd (hDc _ hct) (h ▸ o1.2.1)
    · exact ⟨x1, y1, h, o1.2.2.1, o1.2.2.2.1, o1.2.1⟩
  · subst h
    rcases c4 with ⟨_, h⟩ | ⟨_, _, h⟩
    · exact absurd (hDc _ hct) (h ▸ o2.2.1)
    · exact ⟨x2, y2, h, o2.2.2.1, o2.2.2.2.1, o2.2.1⟩

/-- Every large component whose vertices all have three neighbors meets `J`. -/
theorem meets [Fintype V] [DecidableEq V]
    (h1 : ∀ u v, F.Adj u v → rep u = rep v)
    (hL : ∀ u v, F.Adj u v → Lg u → Lg v) (hrr : ∀ v, rep (rep v) = rep v)
    (hJ : Good F rep Lg J) (hmax : ∀ w ∉ J, ¬ Good F rep Lg (insert w J))
    (hf : Forest F rep Lg J lev par) (S : Finset V) (hne : S.Nonempty)
    (hc : ∀ v ∈ S, ∀ u, F.Adj v u → u ∈ S) (hSJ : ∀ v ∈ S, v ∉ J ∧ Lg v)
    (h3 : ∀ v ∈ S, ∃ s : Finset V, s.card = 3 ∧ ∀ u ∈ s, F.Adj v u) : False := by
  obtain ⟨v, hv, hvm⟩ := S.exists_max_image lev hne
  have hvr : rep v ≠ v := by
    intro hr
    obtain ⟨s, hs, hs'⟩ := h3 v hv
    obtain ⟨u, hu⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    have hu := hs' u hu
    have huS := hc v hv u hu
    have e := h1 _ _ hu
    have : rep u ≠ u := by
      rw [← e, hr]
      exact hu.ne
    have a := (hf.p1 u (hSJ u huS).1 (hSJ u huS).2 this).2.2
    have b := hvm u huS
    have c := hf.p3 v hr
    omega
  refine hmax v (hSJ v hv).1 (key h1 hL hrr hJ hf (hSJ v hv).1 (hSJ v hv).2 hvr (h3 v hv)
    (fun u hu => (hSJ u (hc v hv u hu)).1) ?_)
  intro c hcJ hcL hcr hct
  obtain ⟨d1, d2, d3⟩ := hf.p1 c hcJ hcL hcr
  rw [hct] at d1 d3
  have := hvm c (hc v hv c d1.symm)
  omega
end

/-- The number of vertices in `J`. -/
theorem count {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} {rep : V → V}
    {Lg : V → Prop} {J : Finset V} {lev : V → ℕ} {par : V → V}
    (hF : ∀ v (s : Finset V), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3)
    (hL : ∀ u v, F.Adj u v → Lg u → Lg v)
    (hJ : Good F rep Lg J) (hf : Forest F rep Lg J lev par) (N R : Finset V)
    (hN : ∀ v, v ∈ N ↔ Lg v) (hR : ∀ v, v ∈ R ↔ Lg v ∧ rep v = v) :
    4 * J.card ≤ N.card + 2 * R.card := by
  classical
  have hJN : J ⊆ N := fun j hj => (hN j).2 (hJ.1 j hj).1
  have hRK : R ⊆ N \ J := by
    intro v hv
    have := (hR v).1 hv
    exact Finset.mem_sdiff.2 ⟨(hN v).2 this.1, fun h => (hJ.1 v h).2 this.2⟩
  let E : Finset (V × V) := Finset.univ.filter fun p => p.1 ∈ N \ J ∧ F.Adj p.1 p.2
  have hE : E.card ≤ 3 * (N \ J).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.fst) ?_ 3 ?_
    · intro p hp
      exact (Finset.mem_filter.1 hp).2.1
    · intro b _
      have : ((E.filter fun a => a.1 = b).image Prod.snd).card = (E.filter fun a => a.1 = b).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        have hx := (Finset.mem_filter.1 hx).2
        have hy := (Finset.mem_filter.1 hy).2
        exact Prod.ext (hx.trans hy.symm) hxy
      rw [← this]
      apply hF b
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      rw [← hp2]
      exact (Finset.mem_filter.1 hp1).2.2
  let A1 : Finset (V × V) := E.filter fun p => p.2 ∈ J
  have hA1 : 3 * J.card ≤ A1.card := by
    refine Finset.mul_card_image_le_card_of_maps_to (f := Prod.snd) ?_ 3 ?_
    · intro p hp
      exact (Finset.mem_filter.1 hp).2
    · intro j hj
      obtain ⟨s, hs, hs'⟩ := hJ.2.1 j hj
      rw [← hs, ← Finset.card_image_of_injective s (f := fun u => (u, j))
        (fun a b h => (Prod.ext_iff.1 h).1)]
      apply Finset.card_le_card
      intro p hp
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
      have hu := hs' u hu
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Finset.mem_sdiff.2 ⟨(hN u).2 (hL _ _ hu (hJ.1 j hj).1), ?_⟩, hu.symm⟩, hj⟩, rfl⟩
      exact fun h => hJ.2.2.1 j hj u h hu
  have hM : ∀ v ∈ (N \ J) \ R, F.Adj v (par v) ∧ par v ∉ J ∧ lev v = lev (par v) + 1 ∧
      v ∈ N \ J ∧ par v ∈ N \ J := by
    intro v hv
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 a
    have hLv := (hN v).1 a1
    have := hf.p1 v a2 hLv fun h => b ((hR v).2 ⟨hLv, h⟩)
    exact ⟨this.1, this.2.1, this.2.2, a,
      Finset.mem_sdiff.2 ⟨(hN _).2 (hL _ _ this.1 hLv), this.2.1⟩⟩
  let A2 : Finset (V × V) := ((N \ J) \ R).image fun v => (v, par v)
  let A3 : Finset (V × V) := ((N \ J) \ R).image fun v => (par v, v)
  have hA2 : A2.card = ((N \ J) \ R).card :=
    Finset.card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).1
  have hA3 : A3.card = ((N \ J) \ R).card :=
    Finset.card_image_of_injective _ fun a b h => (Prod.ext_iff.1 h).2
  have d23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨w, hw, h⟩ := Finset.mem_image.1 hq
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    simp only at e1 e2
    have a := (hM v hv).2.2.1
    have b := (hM w hw).2.2.1
    rw [e1] at b
    rw [← e2] at a
    omega
  have d1 : Disjoint A1 (A2 ∪ A3) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have hp2 := (Finset.mem_filter.1 hp).2
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
      exact (hM v hv).2.1 hp2
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hq
      exact (Finset.mem_sdiff.1 (hM v hv).2.2.2.1).2 hp2
  have hsub : A1 ∪ (A2 ∪ A3) ⊆ E := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact (Finset.mem_filter.1 hp).1
    · rcases Finset.mem_union.1 hp with hp | hp
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hM v hv).2.2.2.1, (hM v hv).1⟩
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hM v hv).2.2.2.2, (hM v hv).1.symm⟩
  have h5 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d1, Finset.card_union_of_disjoint d23, hA2, hA3] at h5
  have h6 := Finset.card_sdiff_add_card_eq_card hRK
  have h7 := Finset.card_sdiff_add_card_eq_card hJN
  omega

/-- The number of vertices that reach `t` in exactly `i` parent steps. -/
theorem fib {V : Type} [Fintype V] [DecidableEq V] (par : V → V)
    (h : ∀ t, (Finset.univ.filter fun v => par v = t).card ≤ 4) (i : ℕ) :
    ∀ t, (Finset.univ.filter fun v => par^[i] v = t).card ≤ 4 ^ i := by
  induction i with
  | zero =>
    intro t
    rw [pow_zero]
    refine Finset.card_le_one.2 fun x hx y hy => ?_
    have a : x = t := (Finset.mem_filter.1 hx).2
    have b : y = t := (Finset.mem_filter.1 hy).2
    exact a.trans b.symm
  | succ i ih =>
    intro t
    have := Finset.card_le_mul_card_image_of_maps_to (f := par)
      (s := Finset.univ.filter fun v => par^[i + 1] v = t)
      (t := Finset.univ.filter fun v => par^[i] v = t) (by
        intro v hv
        have := (Finset.mem_filter.1 hv).2
        rw [Function.iterate_succ_apply] at this
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩) 4 (by
        intro b _
        refine le_trans (Finset.card_le_card ?_) (h b)
        intro v hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩)
    calc _ ≤ _ := this
      _ ≤ 4 * 4 ^ i := Nat.mul_le_mul_left _ (ih t)
      _ = 4 ^ (i + 1) := by ring

theorem fib2 {V : Type} [Fintype V] [DecidableEq V] (par : V → V)
    (h : ∀ t, (Finset.univ.filter fun v => par v = t).card ≤ 4) (l : ℕ) (t : V) :
    (Finset.univ.filter fun v => ∃ i < l, par^[i] v = t).card ≤ l * 4 ^ l := by
  have h1 : (Finset.univ.filter fun v => ∃ i < l, par^[i] v = t) ⊆
      (Finset.range l).biUnion fun i => Finset.univ.filter fun v => par^[i] v = t := by
    intro v hv
    obtain ⟨i, hi, h⟩ := (Finset.mem_filter.1 hv).2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  refine (Finset.card_le_card h1).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ (4 ^ l) ?_).trans (by simp)
  intro i hi
  exact (fib par h i t).trans (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.1 hi).le)

theorem band {l m m' : ℕ} (hl : 0 < l) (h : m ≤ m' + 1) (h' : m' ≤ m + 1)
    (a : m % l ≠ l - 1) (b : m' % l ≠ l - 1) : m / l = m' / l := by
  have key : ∀ x, x % l ≠ l - 1 → (x + 1) / l = x / l := by
    intro x hx
    have h1 := Nat.mod_lt x hl
    have h2 := Nat.div_add_mod x l
    rw [Nat.div_eq_iff hl]
    have h3 : x / l * l = l * (x / l) := Nat.mul_comm _ _
    constructor
    · omega
    · omega
  rcases (by omega : m = m' ∨ m = m' + 1 ∨ m' = m + 1) with rfl | rfl | rfl
  · rfl
  · exact key _ b
  · exact (key _ a).symm

/-- The large components fall into bounded pieces after the removal of few vertices. -/
theorem pieces {V : Type} [Fintype V] [LinearOrder V] {F : SimpleGraph V} {rep : V → V}
    {Lg : V → Prop} {J : Finset V} {lev : V → ℕ} {par : V → V}
    (hF : ∀ v (s : Finset V), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3)
    (h1 : ∀ u v, F.Adj u v → rep u = rep v)
    (hL : ∀ u v, F.Adj u v → Lg u → Lg v)
    (hf : Forest F rep Lg J lev par)
    (hout : ∀ t, t ∉ J → Lg t → rep t ≠ t → ∀ x1 y1 x2 y2,
      Out F J par t x1 y1 → Out F J par t x2 y2 → x1 = x2 ∧ y1 = y2)
    (l : ℕ) (hl : 0 < l) (R : Finset V) (hR : ∀ v, v ∈ R ↔ Lg v ∧ rep v = v) :
    ∃ (Q : Finset V) (lab : V → V), l * Q.card ≤ Fintype.card V + l * (R.card * (l * 4 ^ l)) ∧
      (∀ u v, Lg u → u ∉ J → v ∉ J → u ∉ Q → v ∉ Q → F.Adj u v → lab u = lab v) ∧
      ∀ (t : V) (S : Finset V), (∀ v ∈ S, (Lg v ∧ v ∉ J ∧ v ∉ Q) ∧ lab v = t) →
        S.card ≤ 2 * (l * 4 ^ l) := by
  classical
  have hch : ∀ t, (Finset.univ.filter fun v => par v = t).card ≤ 4 := by
    intro t
    have h2 : (Finset.univ.filter fun v => par v = t) ⊆
        insert t (Finset.univ.filter fun v => F.Adj t v) := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      by_cases h : v ∉ J ∧ Lg v ∧ rep v ≠ v
      · have := (hf.p1 v h.1 h.2.1 h.2.2).1
        rw [hv] at this
        exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, this.symm⟩)
      · rw [hf.p2 v h] at hv
        exact hv ▸ Finset.mem_insert_self _ _
    have h3 := hF t (Finset.univ.filter fun v => F.Adj t v) fun u hu => (Finset.mem_filter.1 hu).2
    have h4 := Finset.card_le_card h2
    have h5 := Finset.card_insert_le t (Finset.univ.filter fun v => F.Adj t v)
    omega
  have hlv : ∀ i v, v ∉ J → Lg v → i ≤ lev v → lev (par^[i] v) = lev v - i ∧
      (par^[i] v) ∉ J ∧ Lg (par^[i] v) ∧ rep (par^[i] v) = rep v := by
    intro i
    induction i with
    | zero => intro v a b _; exact ⟨rfl, a, b, rfl⟩
    | succ i ih =>
      intro v a b hi
      have hr : rep v ≠ v := fun h => by
        have := hf.p3 v h
        omega
      obtain ⟨q1, q2, q3⟩ := hf.p1 v a b hr
      rw [Function.iterate_succ_apply]
      obtain ⟨r1, r2, r3, r4⟩ := ih (par v) q2 (hL _ _ q1 b) (by omega)
      exact ⟨by omega, r2, r3, r4.trans (h1 _ _ q1).symm⟩
  have hroot : ∀ v, v ∉ J → Lg v → lev v = 0 → rep v = v := by
    intro v a b c
    by_contra h
    have := (hf.p1 v a b h).2.2
    omega
  -- the level class
  obtain ⟨a, ha, hac⟩ : ∃ a < l, l * (Finset.univ.filter fun v => lev v % l = a).card ≤
      Fintype.card V := by
    by_contra hcon
    push Not at hcon
    have h2 : Fintype.card V = ∑ a ∈ Finset.range l,
        (Finset.univ.filter fun v => lev v % l = a).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun v _ => Finset.mem_coe.2
        (Finset.mem_range.2 (Nat.mod_lt _ hl))
    have h3 : ∑ a ∈ Finset.range l, Fintype.card V < ∑ a ∈ Finset.range l,
        l * (Finset.univ.filter fun v => lev v % l = a).card :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hl⟩
        fun a ha => hcon a (Finset.mem_range.1 ha)
    rw [← Finset.mul_sum, ← h2] at h3
    simp at h3
  let Q1 := Finset.univ.filter fun v => lev v % l = a
  let Q2 := Finset.univ.filter fun v => v ∉ J ∧ Lg v ∧ lev v ≤ a
  have hQ2 : Q2.card ≤ R.card * (l * 4 ^ l) := by
    rw [Nat.mul_comm]
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun v => par^[lev v] v) ?_ _ ?_
    · intro v hv
      obtain ⟨_, b1, b2, b3⟩ := Finset.mem_filter.1 hv
      obtain ⟨r1, r2, r3, r4⟩ := hlv (lev v) v b1 b2 le_rfl
      exact (hR _).2 ⟨r3, hroot _ r2 r3 (by omega)⟩
    · intro t _
      refine (Finset.card_le_card ?_).trans (fib2 par hch l t)
      intro v hv
      obtain ⟨hv, e⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lev v,
        lt_of_le_of_lt (Finset.mem_filter.1 hv).2.2.2 ha, e⟩
  let i : V → ℕ := fun v => (lev v - (a + 1)) % l
  let top : V → V := fun v => par^[i v] v
  let W : V → Prop := fun v => Lg v ∧ v ∉ J ∧ v ∉ Q1 ∪ Q2
  have hW : ∀ v, W v → a + 1 ≤ lev v ∧ (lev v - (a + 1)) % l ≠ l - 1 ∧ i v ≤ lev v - (a + 1) := by
    rintro v ⟨b1, b2, b3⟩
    rw [Finset.mem_union, not_or] at b3
    have c1 : ¬ lev v ≤ a := fun h => b3.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, b2, b1, h⟩)
    have c2 : lev v % l ≠ a := fun h => b3.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    refine ⟨by omega, fun h => c2 ?_, Nat.mod_le _ _⟩
    have e1 := Nat.div_add_mod (lev v - (a + 1)) l
    rw [h] at e1
    have e2 : lev v = a + l * ((lev v - (a + 1)) / l + 1) := by
      rw [Nat.mul_add]
      omega
    rw [e2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have htop : ∀ v, W v → lev (top v) = (a + 1) + l * ((lev v - (a + 1)) / l) ∧ top v ∉ J ∧
      Lg (top v) ∧ rep (top v) ≠ top v := by
    intro v hv
    obtain ⟨b1, b2, b3⟩ := hW v hv
    obtain ⟨r1, r2, r3, r4⟩ := hlv (i v) v hv.2.1 hv.1 (by omega)
    have e1 := Nat.div_add_mod (lev v - (a + 1)) l
    have e2 : i v = (lev v - (a + 1)) % l := rfl
    have e3 : lev (top v) = (a + 1) + l * ((lev v - (a + 1)) / l) := by
      show lev (par^[i v] v) = _
      omega
    refine ⟨e3, r2, r3, fun h => ?_⟩
    have := hf.p3 _ h
    omega
  have hbd : ∀ x y, W x → W y → F.Adj x y → lev (top x) = lev (top y) := by
    intro x y hx hy hxy
    have p1 := hf.p4 x y hxy hx.2.1 hy.2.1 hx.1
    have p2 := hf.p4 y x hxy.symm hy.2.1 hx.2.1 hy.1
    rw [(htop x hx).1, (htop y hy).1, band hl (m := lev x - (a + 1)) (m' := lev y - (a + 1))
      (by omega) (by omega) (hW x hx).2.1 (hW y hy).2.1]
  have hO : ∀ x y, W x → W y → F.Adj x y → top x ≠ top y → Out F J par (top x) x y := by
    intro x y hx hy hxy hne
    refine ⟨⟨i x, rfl⟩, ?_, hy.2.1, hxy, ?_⟩
    · rintro ⟨j, hj⟩
      have e := hbd x y hx hy hxy
      obtain ⟨b1, b2, b3⟩ := hW y hy
      have hj' : j ≤ lev y := by
        by_contra hcon
        obtain ⟨m, rfl⟩ : ∃ m, j = m + lev y := ⟨j - lev y, by omega⟩
        obtain ⟨r1, r2, r3, r4⟩ := hlv (lev y) y hy.2.1 hy.1 le_rfl
        have r5 := hroot _ r2 r3 (by omega)
        rw [Function.iterate_add_apply,
          Function.iterate_fixed (hf.p2 _ fun h => h.2.2 r5) m] at hj
        exact (htop x hx).2.2.2 (hj ▸ r5)
      have r := (hlv j y hy.2.1 hy.1 hj').1
      have r' := (hlv (i y) y hy.2.1 hy.1 (by omega)).1
      rw [hj] at r
      have r'' : lev (top y) = lev y - i y := r'
      have : j = i y := by omega
      subst this
      exact hne hj.symm
    · rintro ⟨_, h⟩
      obtain ⟨c1, c2, c3, c4⟩ := htop x hx
      have r := (hf.p1 _ c2 c3 c4).2.2
      have e := hbd x y hx hy hxy
      have p2 := hf.p4 x y hxy hx.2.1 hy.2.1 hx.1
      obtain ⟨b1, b2, b3⟩ := hW y hy
      have r' := (hlv (i y) y hy.2.1 hy.1 (by omega)).1
      have r'' : lev (top y) = lev y - i y := r'
      rw [← h] at r
      have hx' : lev (top x) ≤ lev x := by
        have r' := (hlv (i x) x hx.2.1 hx.1 (by have := (hW x hx).2.2; omega)).1
        have r'' : lev (top x) = lev x - i x := r'
        omega
      omega
  have huq : ∀ x1 y1 x2 y2, W x1 → W y1 → W x2 → W y2 → F.Adj x1 y1 → F.Adj x2 y2 →
      top x1 ≠ top y1 → top x2 ≠ top y2 → top x1 = top x2 → top y1 = top y2 := by
    intro x1 y1 x2 y2 a1 a2 a3 a4 a5 a6 a7 a8 a9
    obtain ⟨c1, c2, c3, c4⟩ := htop x1 a1
    have o1 := hO x1 y1 a1 a2 a5 a7
    have o2 := hO x2 y2 a3 a4 a6 a8
    rw [← a9] at o2
    rw [(hout _ c2 c3 c4 _ _ _ _ o1 o2).2]
  let K : V → V → Prop := fun s t => ∃ x y, W x ∧ W y ∧ F.Adj x y ∧ top x = s ∧ top y = t ∧ s ≠ t
  have hKu : ∀ s t t', K s t → K s t' → t = t' := by
    rintro s t t' ⟨x, y, b1, b2, b3, rfl, rfl, b4⟩ ⟨x', y', c1, c2, c3, c4, rfl, c5⟩
    exact huq x y x' y' b1 b2 c1 c2 b3 c3 b4 (c4 ▸ c5) c4.symm
  have hKs : ∀ s t, K s t → K t s := by
    rintro s t ⟨x, y, b1, b2, b3, b4, b5, b6⟩
    exact ⟨y, x, b2, b1, b3.symm, b5, b4, b6.symm⟩
  let p : V → V := fun s => if h : ∃ t, K s t then h.choose else s
  have hp1 : ∀ s t, K s t → p s = t := by
    intro s t h
    have h' : ∃ t, K s t := ⟨t, h⟩
    simp only [p, dif_pos h']
    exact hKu _ _ _ h'.choose_spec h
  have hp2 : ∀ s, p s = s ∨ p (p s) = s := by
    intro s
    by_cases h : ∃ t, K s t
    · obtain ⟨t, h⟩ := h
      right
      rw [hp1 _ _ h]
      exact hp1 _ _ (hKs _ _ h)
    · left
      simp only [p, dif_neg h]
  refine ⟨Q1 ∪ Q2, fun v => min (top v) (p (top v)), ?_, ?_, ?_⟩
  · have := Finset.card_union_le Q1 Q2
    calc l * (Q1 ∪ Q2).card ≤ l * (Q1.card + Q2.card) := Nat.mul_le_mul_left _ this
      _ = l * Q1.card + l * Q2.card := Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add hac (Nat.mul_le_mul_left _ hQ2)
  · intro u v b1 b2 b3 b4 b5 huv
    have hu : W u := ⟨b1, b2, b4⟩
    have hv : W v := ⟨hL _ _ huv b1, b3, b5⟩
    by_cases h : top u = top v
    · simp only [h]
    · have k1 : K (top u) (top v) := ⟨u, v, hu, hv, huv, rfl, rfl, h⟩
      simp only [hp1 _ _ k1, hp1 _ _ (hKs _ _ k1)]
      exact min_comm _ _
  · intro t S hS
    have hsub : S ⊆
        (Finset.univ.filter fun v => ∃ i < l, par^[i] v = t) ∪
        (Finset.univ.filter fun v => ∃ i < l, par^[i] v = p t) := by
      intro v hv
      have hv : min (top v) (p (top v)) = t := (hS v hv).2
      have hi : i v < l := Nat.mod_lt _ hl
      have : top v = t ∨ top v = p t := by
        rcases min_choice (top v) (p (top v)) with h | h
        · exact Or.inl (h.symm.trans hv)
        · rw [h] at hv
          rcases hp2 (top v) with h' | h'
          · exact Or.inl (h'.symm.trans hv)
          · right
            rw [← hv, h']
      rcases this with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, i v, hi, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, i v, hi, h⟩)
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_union_le (Finset.univ.filter fun v => ∃ i < l, par^[i] v = t)
      (Finset.univ.filter fun v => ∃ i < l, par^[i] v = p t)
    have h4 := fib2 par hch l t
    have h5 := fib2 par hch l (p t)
    omega

theorem col3 {V : Type} [DecidableEq V] {F : SimpleGraph V} (k : ℕ) :
    ∀ S : Finset V, S.card = k → (∀ S' ⊆ S, S'.Nonempty → ∃ v ∈ S', ∀ s ⊆ S',
      (∀ u ∈ s, F.Adj v u) → s.card ≤ 2) →
    ∃ c : V → Fin 3, ∀ u ∈ S, ∀ v ∈ S, F.Adj u v → c u ≠ c v := by
  classical
  induction k with
  | zero =>
    intro S hS _
    rw [Finset.card_eq_zero] at hS
    subst hS
    exact ⟨fun _ => 0, by simp⟩
  | succ k ih =>
    intro S hS h
    obtain ⟨v, hv, hv2⟩ := h S subset_rfl (Finset.card_pos.1 (by omega))
    obtain ⟨c, hc⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
      fun S' hS' => h S' (hS'.trans (Finset.erase_subset _ _))
    obtain ⟨x, hx⟩ : ∃ x : Fin 3, x ∉ (S.filter fun u => F.Adj v u).image c := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun x _ => hcon x :
        (Finset.univ : Finset (Fin 3)) ⊆ (S.filter fun u => F.Adj v u).image c)
      have h2 := hv2 (S.filter fun u => F.Adj v u) (Finset.filter_subset _ _)
        fun u hu => (Finset.mem_filter.1 hu).2
      have h3 := Finset.card_image_le (s := S.filter fun u => F.Adj v u) (f := c)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      omega
    have hx' : ∀ u ∈ S, F.Adj v u → c u ≠ x := fun u hu hvu e =>
      hx (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, hvu⟩, e⟩)
    refine ⟨fun u => if u = v then x else c u, ?_⟩
    intro u hu w hw huw
    by_cases e1 : u = v <;> by_cases e2 : w = v
    · exact absurd (e1.trans e2.symm) huw.ne
    · simp only [e1, e2, if_true, if_false]
      exact (hx' w hw (e1 ▸ huw)).symm
    · simp only [e1, e2, if_true, if_false]
      exact hx' u hu (e2 ▸ huw.symm)
    · simp only [e1, e2, if_false]
      exact hc u (Finset.mem_erase.2 ⟨e1, hu⟩) w (Finset.mem_erase.2 ⟨e2, hw⟩) huw

/-- An independent set extends to an independent set of any size up to a quarter. -/
theorem extend {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    (hF : ∀ v (s : Finset V), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3) (J : Finset V)
    (hJ : ∀ u ∈ J, ∀ v ∈ J, ¬ F.Adj u v) (k : ℕ) (h1 : J.card ≤ k)
    (h2 : 4 * k ≤ Fintype.card V + 1) :
    ∃ I : Finset V, J ⊆ I ∧ I.card = k ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v := by
  classical
  obtain ⟨M, hM, hMm⟩ := (Finset.univ.filter fun M : Finset V => J ⊆ M ∧
    ∀ u ∈ M, ∀ v ∈ M, ¬ F.Adj u v).exists_max_image Finset.card
    ⟨J, Finset.mem_filter.2 ⟨Finset.mem_univ _, subset_rfl, hJ⟩⟩
  obtain ⟨_, hJM, hMi⟩ := Finset.mem_filter.1 hM
  have hdom : (Finset.univ : Finset V) ⊆
      M.biUnion fun v => insert v (Finset.univ.filter fun u => F.Adj v u) := by
    intro u _
    by_contra hu
    have h3 : u ∉ M := fun h => hu (Finset.mem_biUnion.2 ⟨u, h, Finset.mem_insert_self _ _⟩)
    have h4 : ∀ v ∈ M, ¬ F.Adj v u := fun v hv h => hu (Finset.mem_biUnion.2
      ⟨v, hv, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩)
    have h5 := hMm (insert u M) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hJM.trans (Finset.subset_insert _ _), by
        intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with ha' | ha' <;>
          rcases Finset.mem_insert.1 hb with hb' | hb'
        · exact hab.ne (ha'.trans hb'.symm)
        · exact h4 b hb' (ha' ▸ hab.symm)
        · exact h4 a ha' (hb' ▸ hab)
        · exact hMi a ha' b hb' hab⟩)
    rw [Finset.card_insert_of_notMem h3] at h5
    omega
  have h3 := (Finset.card_le_card hdom).trans (Finset.card_biUnion_le_card_mul _ _ 4 (by
    intro v _
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (hF v _ ?_))
    exact fun u hu => (Finset.mem_filter.1 hu).2))
  rw [Finset.card_univ] at h3
  obtain ⟨I, a, b, c⟩ := Finset.exists_subsuperset_card_eq hJM h1 (by omega : k ≤ M.card)
  exact ⟨I, a, c, fun u hu v hv => hMi u (b hu) v (b hv)⟩

/-- Combinatorial form of the decomposition. -/
theorem decomp {V : Type} [Fintype V] [LinearOrder V] {F : SimpleGraph V}
    (hF : ∀ v (s : Finset V), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3) (l N₀ k : ℕ) (hl : 0 < l)
    (hk : 4 * k ≤ Fintype.card V + 1) :
    ∃ (I Q Q' : Finset V) (r : ℕ) (c : V → Fin 4) (b : V → V), I.card = k ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧ N₀ * r ≤ Fintype.card V ∧
      l * Q.card ≤ Fintype.card V + l * (r * (l * 4 ^ l)) ∧
      4 * Q'.card ≤ Fintype.card V + 2 * r - 4 * k ∧
      (∀ u v, u ∉ I → v ∉ I → F.Adj u v → c u ≠ c v) ∧
      (∀ v, v ∉ I → v ∉ Q ∪ Q' → c v ≠ 3) ∧
      (∀ u v, u ∉ I → v ∉ I → u ∉ Q ∪ Q' → v ∉ Q ∪ Q' → F.Adj u v → b u = b v) ∧
      ∀ (t : V) (S : Finset V), (∀ v ∈ S, v ∉ I ∧ v ∉ Q ∪ Q' ∧ b v = t) →
        S.card ≤ N₀ + 2 * (l * 4 ^ l) := by
  classical
  let rep : V → V := fun v => (F.connectedComponentMk v).out
  have hrc : ∀ v, F.connectedComponentMk (rep v) = F.connectedComponentMk v :=
    fun v => Quot.out_eq _
  have h0 : ∀ u v, F.Reachable u v → rep u = rep v := fun u v h =>
    congrArg Quot.out (SimpleGraph.ConnectedComponent.sound h)
  have h1 : ∀ u v, F.Adj u v → rep u = rep v := fun u v h => h0 _ _ h.reachable
  have h2 : ∀ v, F.Reachable v (rep v) := fun v =>
    (SimpleGraph.ConnectedComponent.exact (hrc v)).symm
  have hrr : ∀ v, rep (rep v) = rep v := fun v => (h0 _ _ (h2 v)).symm
  let sz : V → ℕ := fun v => (Finset.univ.filter fun u => rep u = rep v).card
  have hsz : ∀ u v, rep u = rep v → sz u = sz v := fun u v h => by simp only [sz, h]
  let Lg : V → Prop := fun v => N₀ < sz v
  have hL : ∀ u v, F.Adj u v → Lg u → Lg v := fun u v h h' => by
    show N₀ < sz v
    rw [← hsz _ _ (h1 _ _ h)]
    exact h'
  have hE : Good F rep Lg ∅ := by
    refine ⟨by simp, by simp, by simp, fun v _ _ => ?_⟩
    refine (h2 v).mono ?_
    intro a b hab
    exact ⟨hab, by simp, by simp⟩
  obtain ⟨J, hJ, hJm⟩ := (Finset.univ.filter fun J : Finset V => Good F rep Lg J).exists_max_image
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hE⟩⟩
  have hJ := (Finset.mem_filter.1 hJ).2
  have hmax : ∀ w ∉ J, ¬ Good F rep Lg (insert w J) := by
    intro w hw h
    have := hJm _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [Finset.card_insert_of_notMem hw] at this
    omega
  obtain ⟨lev, par, hf⟩ := forest h1 hL hJ
  have hout := fun t => out_unique hF h1 hL hrr hJ hmax hf (Finset.univ.sup lev)
    (fun v => Finset.le_sup (Finset.mem_univ v)) _ t rfl
  let N := Finset.univ.filter fun v => Lg v
  let R := Finset.univ.filter fun v => Lg v ∧ rep v = v
  let RS := Finset.univ.filter fun v => (¬ Lg v ∧ 4 ≤ sz v) ∧ rep v = v
  have hR : ∀ v, v ∈ R ↔ Lg v ∧ rep v = v := fun v => by simp [R]
  have hN : ∀ v, v ∈ N ↔ Lg v := fun v => by simp [N]
  have c1 := count hF hL hJ hf N R hN hR
  have c2 : N₀ * R.card ≤ N.card := by
    refine Finset.mul_card_image_le_card_of_maps_to (f := rep) ?_ N₀ ?_
    · intro v hv
      refine (hR _).2 ⟨?_, hrr v⟩
      show N₀ < sz (rep v)
      rw [hsz _ _ (hrr v)]
      exact (hN v).1 hv
    · intro t ht
      obtain ⟨a, b⟩ := (hR t).1 ht
      refine le_trans (Nat.le_of_lt a) (Finset.card_le_card ?_)
      intro u hu
      have hu := (Finset.mem_filter.1 hu).2
      refine Finset.mem_filter.2 ⟨(hN u).2 ?_, hu.trans b⟩
      show N₀ < sz u
      rw [hsz _ _ hu]
      exact a
  have c3 : 4 * RS.card ≤ (Finset.univ \ N).card := by
    refine Finset.mul_card_image_le_card_of_maps_to
      (s := (Finset.univ \ N).filter fun v => 4 ≤ sz v) (f := rep) ?_ 4 ?_ |>.trans
      (Finset.card_le_card (Finset.filter_subset _ _))
    · intro v hv
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hv
      have a := (Finset.mem_sdiff.1 a).2
      rw [hN] at a
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨?_, ?_⟩, hrr v⟩
      · show ¬ N₀ < sz (rep v)
        rw [hsz _ _ (hrr v)]
        exact a
      · rw [hsz _ _ (hrr v)]
        exact b
    · intro t ht
      obtain ⟨⟨a, b⟩, d⟩ := (Finset.mem_filter.1 ht).2
      refine le_trans b (Finset.card_le_card ?_)
      intro u hu
      have hu := (Finset.mem_filter.1 hu).2
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, ?_⟩,
        ?_⟩, hu.trans d⟩
      · rw [hN]
        show ¬ N₀ < sz u
        rw [hsz _ _ hu]
        exact a
      · rw [hsz _ _ hu]
        exact b
  have c4 : (Finset.univ \ N).card + N.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hRS : ∀ v, v ∈ RS ↔ (¬ Lg v ∧ 4 ≤ sz v) ∧ rep v = v := fun v => by simp [RS]
  -- the independent set
  have hJi : ∀ u ∈ J ∪ RS, ∀ v ∈ J ∪ RS, ¬ F.Adj u v := by
    intro u hu v hv huv
    rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
    · exact hJ.2.2.1 u hu v hv huv
    · exact ((hRS v).1 hv).1.1 (hL _ _ huv (hJ.1 u hu).1)
    · exact ((hRS u).1 hu).1.1 (hL _ _ huv.symm (hJ.1 v hv).1)
    · have := h1 _ _ huv
      rw [((hRS u).1 hu).2, ((hRS v).1 hv).2] at this
      exact huv.ne this
  have c5 := Finset.card_union_le J RS
  obtain ⟨J', hJ', hJ'c⟩ := Finset.exists_subset_card_eq (min_le_left (J ∪ RS).card k)
  obtain ⟨I, hI1, hI2, hI3⟩ := extend hF J' (fun u hu v hv => hJi u (hJ' hu) v (hJ' hv)) k
    (hJ'c ▸ min_le_right _ _) hk
  obtain ⟨Q, lab, d1, d2, d3⟩ := pieces hF h1 hL hf hout l hl R hR
  -- the coloring
  have hcl : ∀ S' : Finset V, S' ⊆ Finset.univ \ (J ∪ RS) → S'.Nonempty → ∃ v ∈ S', ∀ s ⊆ S',
      (∀ u ∈ s, F.Adj v u) → s.card ≤ 2 := by
    intro S' hS' hne
    by_contra hcon
    push Not at hcon
    have e1 : ∀ v ∈ S', ∃ s : Finset V, s.card = 3 ∧ (∀ u ∈ s, F.Adj v u) ∧ s ⊆ S' := by
      intro v hv
      obtain ⟨s, a, b, c⟩ := hcon v hv
      have := hF v s b
      exact ⟨s, by omega, b, a⟩
    have e2 : ∀ v ∈ S', ∀ u, F.Adj v u → u ∈ S' := by
      intro v hv u hu
      obtain ⟨s, a, b, c⟩ := e1 v hv
      by_contra hn
      have := hF v (insert u s) (by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact hu
        · exact b w hw)
      rw [Finset.card_insert_of_notMem fun h => hn (c h)] at this
      omega
    have e3 : ∀ u v, F.Reachable u v → u ∈ S' → v ∈ S' := by
      rintro u v ⟨p⟩
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hu => ih (e2 _ hu _ h)
    have e4 : ∀ v ∈ S', Lg v := by
      intro v hv
      by_contra hLv
      obtain ⟨s, a, b, c⟩ := e1 v hv
      have e5 : 4 ≤ sz v := by
        have : (insert v s).card = 4 := by
          rw [Finset.card_insert_of_notMem fun h => (b v h).ne rfl, a]
        rw [← this]
        apply Finset.card_le_card
        intro u hu
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.1 hu with rfl | hu
        · rfl
        · exact (h1 _ _ (b u hu)).symm
      have e6 := e3 _ _ (h2 v) hv
      refine (Finset.mem_sdiff.1 (hS' e6)).2 (Finset.mem_union_right _ ((hRS _).2 ⟨⟨?_, ?_⟩, hrr v⟩))
      · show ¬ N₀ < sz (rep v)
        rw [hsz _ _ (hrr v)]
        exact hLv
      · rw [hsz _ _ (hrr v)]
        exact e5
    exact meets h1 hL hrr hJ hmax hf S' hne e2
      (fun v hv => ⟨fun h => (Finset.mem_sdiff.1 (hS' hv)).2 (Finset.mem_union_left _ h), e4 v hv⟩)
      (fun v hv => by
        obtain ⟨s, a, b, _⟩ := e1 v hv
        exact ⟨s, a, b⟩)
  obtain ⟨c0, hc0⟩ := col3 _ _ rfl hcl
  have hout : ∀ v, v ∉ I → v ∉ Q ∪ ((J ∪ RS) \ J') → v ∉ Q ∧ v ∉ J ∪ RS := by
    intro v hv hv'
    rw [Finset.mem_union, not_or, Finset.mem_sdiff, not_and, not_not] at hv'
    exact ⟨hv'.1, fun h => hv (hI1 (hv'.2 h))⟩
  refine ⟨I, Q, (J ∪ RS) \ J', R.card, fun v => if v ∈ J ∪ RS then 3 else (c0 v).castSucc,
    fun v => if Lg v then lab v else rep v, hI2, hI3, by omega, d1, ?_, ?_, ?_, ?_, ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hJ'
    rw [hJ'c] at this
    omega
  · intro u v hu hv huv
    have hlt : ∀ x : Fin 3, x.castSucc ≠ (3 : Fin 4) := by decide
    by_cases e1 : u ∈ J ∪ RS <;> by_cases e2 : v ∈ J ∪ RS
    · exact absurd huv (hJi u e1 v e2)
    · simp only [if_pos e1, if_neg e2]
      exact (hlt _).symm
    · simp only [if_neg e1, if_pos e2]
      exact hlt _
    · simp only [if_neg e1, if_neg e2]
      intro h
      exact hc0 u (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, e1⟩) v
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, e2⟩) huv (Fin.castSucc_injective _ h)
  · intro v hv hv'
    have hlt : ∀ x : Fin 3, x.castSucc ≠ (3 : Fin 4) := by decide
    simp only [if_neg (hout v hv hv').2]
    exact hlt _
  · intro u v hu hv hu' hv' huv
    obtain ⟨a1, a2⟩ := hout u hu hu'
    obtain ⟨b1, b2⟩ := hout v hv hv'
    by_cases h : Lg u
    · simp only [if_pos h, if_pos (hL _ _ huv h)]
      exact d2 u v h (fun h => a2 (Finset.mem_union_left _ h))
        (fun h => b2 (Finset.mem_union_left _ h)) a1 b1 huv
    · simp only [if_neg h, if_neg (fun h' => h (hL _ _ huv.symm h'))]
      exact h1 _ _ huv
  · intro t S hS
    have g1 := d3 t (S.filter fun v => Lg v) (by
      intro v hv
      obtain ⟨hv, hLv⟩ := Finset.mem_filter.1 hv
      obtain ⟨a, b, e⟩ := hS v hv
      obtain ⟨a1, a2⟩ := hout v a b
      simp only [if_pos hLv] at e
      exact ⟨⟨hLv, fun h => a2 (Finset.mem_union_left _ h), a1⟩, e⟩)
    have g2 : (S.filter fun v => ¬ Lg v).card ≤ N₀ := by
      rcases (S.filter fun v => ¬ Lg v).eq_empty_or_nonempty with h | ⟨w, hw⟩
      · rw [h]
        simp
      · have hr : ∀ v ∈ S.filter fun v => ¬ Lg v, rep v = t := by
          intro v hv
          obtain ⟨hv, hLv⟩ := Finset.mem_filter.1 hv
          have e := (hS v hv).2.2
          simpa only [if_neg hLv] using e
        have hw2 : sz w ≤ N₀ := not_lt.1 (Finset.mem_filter.1 hw).2
        refine le_trans (Finset.card_le_card ?_) hw2
        intro v hv
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hr v hv).trans (hr w hw).symm⟩
    have g3 := Finset.card_filter_add_card_filter_not (s := S) (fun v => Lg v)
    omega

theorem guest (η : ℝ) (hη : 0 < η) : ∃ C : ℕ, ∀ (n k : ℕ) (F : SimpleGraph (Fin n))
    [DecidableRel F.Adj], F.maxDegree ≤ 3 → (1 - η) * (n : ℝ) ≤ 4 * (k : ℝ) → 4 * k ≤ n + 1 →
    ∃ (I Q : Finset (Fin n)) (c : Fin n → Fin 4) (b : Fin n → Fin n),
      I.card = k ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧ (Q.card : ℝ) ≤ η * n ∧
      (∀ u v, u ∉ I → v ∉ I → F.Adj u v → c u ≠ c v) ∧
      (∀ v, v ∉ I → v ∉ Q → c v ≠ 3) ∧
      (∀ u v, u ∉ I → v ∉ I → u ∉ Q → v ∉ Q → F.Adj u v → b u = b v) ∧
      ∀ t, (Finset.univ.filter fun v => v ∉ I ∧ v ∉ Q ∧ b v = t).card ≤ C := by
  obtain ⟨l, hl⟩ := exists_nat_gt (4 / η)
  have hl0 : (0 : ℝ) < l := lt_trans (by positivity) hl
  have hl1 : 0 < l := by exact_mod_cast hl0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * ((l * 4 ^ l : ℕ) + 1 : ℝ) / η)
  refine ⟨N₀ + 2 * (l * 4 ^ l), ?_⟩
  intro n k F _ hF hk1 hk2
  have hF' : ∀ v (s : Finset (Fin n)), (∀ u ∈ s, F.Adj v u) → s.card ≤ 3 := by
    intro v s hs
    refine le_trans (Finset.card_le_card ?_) ((F.degree_le_maxDegree v).trans hF)
    intro u hu
    exact (F.mem_neighborFinset v u).2 (hs u hu)
  obtain ⟨I, Q, Q', r, c, b, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ :=
    decomp hF' l N₀ k hl1 (by simpa using hk2)
  rw [Fintype.card_fin] at a3 a4 a5
  refine ⟨I, Q ∪ Q', c, b, a1, a2, ?_, a6, a7, a8, ?_⟩
  · have b1 : ((Q ∪ Q').card : ℝ) ≤ Q.card + Q'.card := by
      exact_mod_cast Finset.card_union_le Q Q'
    generalize l * 4 ^ l = M at *
    have b2 : (l : ℝ) * Q.card ≤ n + l * (r * M) := by exact_mod_cast a4
    have b3 : (N₀ : ℝ) * r ≤ n := by exact_mod_cast a3
    have b4 : 4 * (Q'.card : ℝ) ≤ η * n + 2 * r := by
      by_cases h : 4 * k ≤ n + 2 * r
      · have : 4 * Q'.card + 4 * k ≤ n + 2 * r := by omega
        have : 4 * (Q'.card : ℝ) + 4 * k ≤ n + 2 * r := by exact_mod_cast this
        linarith
      · have : Q'.card = 0 := by omega
        rw [this]
        have : (0 : ℝ) ≤ η * n := by positivity
        have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        simp
        linarith
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rw [div_lt_iff₀ hη] at hl hN₀
    have b5 : 8 * ((M : ℝ) + 1) * r ≤ η * n := by
      calc 8 * ((M : ℝ) + 1) * r ≤ N₀ * η * r := mul_le_mul_of_nonneg_right hN₀.le hr
        _ = η * (N₀ * r) := by ring
        _ ≤ η * n := mul_le_mul_of_nonneg_left b3 hη.le
    have b6 : (Q.card : ℝ) ≤ η * n / 4 + r * M := by
      have e : (l : ℝ) * Q.card ≤ l * (η * n / 4 + r * M) := by
        have : (4 : ℝ) * n ≤ l * η * n := mul_le_mul_of_nonneg_right hl.le hn
        nlinarith
      exact le_of_mul_le_mul_left e hl0
    nlinarith
  · intro t
    exact a9 t _ fun v hv => (Finset.mem_filter.1 hv).2

end PartA

namespace PartB
theorem ncF {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- Greedy extension of a homomorphism with capacities. -/
theorem gext {n N : ℕ} (F : SimpleGraph (Fin n)) (R : SimpleGraph (Fin N)) [DecidableRel F.Adj]
    [DecidableRel R.Adj] (A : Fin n → Finset (Fin N)) (cap k : ℕ) (E U : Finset (Fin n))
    (φ₀ : Fin n → Fin N) (hU : ∀ u ∈ U, ∀ v ∈ U, F.Adj u v → R.Adj (φ₀ u) (φ₀ v))
    (hEU : Disjoint E U)
    (hk : ∀ u ∈ E, ((U ∪ E).filter fun v => F.Adj u v).card ≤ k)
    (hA : ∀ u ∈ E, ∀ S : Finset (Fin N), S.card ≤ k →
      E.card < cap * ((A u).filter fun i => ∀ j ∈ S, R.Adj j i).card) :
    ∃ φ : Fin n → Fin N, (∀ u, u ∉ E → φ u = φ₀ u) ∧
      (∀ u ∈ U ∪ E, ∀ v ∈ U ∪ E, F.Adj u v → R.Adj (φ u) (φ v)) ∧ (∀ u ∈ E, φ u ∈ A u) ∧
      ∀ i, (E.filter fun u => φ u = i).card ≤ cap := by
  classical
  have key : ∀ S : Finset (Fin n), S ⊆ E → ∃ φ : Fin n → Fin N, (∀ u, u ∉ S → φ u = φ₀ u) ∧
      (∀ u ∈ U ∪ S, ∀ v ∈ U ∪ S, F.Adj u v → R.Adj (φ u) (φ v)) ∧ (∀ u ∈ S, φ u ∈ A u) ∧
      ∀ i, (S.filter fun u => φ u = i).card ≤ cap := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨φ₀, fun _ _ => rfl, by simpa using hU, by simp, by simp⟩
    | @insert a S ha ih =>
      intro hS
      obtain ⟨f, f0, f1, f2, f3⟩ := ih ((Finset.subset_insert _ _).trans hS)
      have haE := hS (Finset.mem_insert_self _ _)
      have haU : a ∉ U := Finset.disjoint_left.1 hEU haE
      let D := ((U ∪ S).filter fun v => F.Adj a v).image f
      have hD : D.card ≤ k := by
        refine Finset.card_image_le.trans ((Finset.card_le_card ?_).trans (hk a haE))
        exact Finset.filter_subset_filter _
          (Finset.union_subset_union_right ((Finset.subset_insert _ _).trans hS))
      let G := (A a).filter fun i => ∀ j ∈ D, R.Adj j i
      have hG : E.card < cap * G.card := hA a haE D hD
      have : ∃ i ∈ G, (S.filter fun e => f e = i).card < cap := by
        by_contra hc
        push Not at hc
        have h1 : G.card * cap ≤ ∑ i ∈ G, (S.filter fun e => f e = i).card := by
          rw [← smul_eq_mul]
          exact Finset.card_nsmul_le_sum _ _ _ hc
        have h2 : ∑ i ∈ G, (S.filter fun e => f e = i).card ≤ S.card := by
          rw [← Finset.card_biUnion]
          · refine Finset.card_le_card fun x hx => ?_
            obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
            exact (Finset.mem_filter.1 hi).1
          · intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_left]
            intro x hx hx'
            exact hij ((Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hx').2)
        have h4 := Finset.card_le_card ((Finset.subset_insert a S).trans hS)
        rw [mul_comm] at hG
        omega
      obtain ⟨i, hi, hi'⟩ := this
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      have hne : ∀ e ∈ U ∪ S, e ≠ a := by
        intro e he h
        subst h
        rcases Finset.mem_union.1 he with h | h
        · exact haU h
        · exact ha h
      have hmem : ∀ e, e ∈ U ∪ insert a S → e = a ∨ e ∈ U ∪ S := by
        intro e he
        rcases Finset.mem_union.1 he with h | h
        · exact Or.inr (Finset.mem_union_left _ h)
        · rcases Finset.mem_insert.1 h with h | h
          · exact Or.inl h
          · exact Or.inr (Finset.mem_union_right _ h)
      refine ⟨Function.update f a i, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rw [Finset.mem_insert, not_or] at hu
        rw [Function.update_of_ne hu.1]
        exact f0 u hu.2
      · intro u hu v hv huv
        rcases hmem u hu with h1 | h1 <;> rcases hmem v hv with h2 | h2
        · exact absurd (h1.trans h2.symm) huv.ne
        · subst h1
          rw [Function.update_self, Function.update_of_ne (hne v h2)]
          exact (hi2 _ (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨h2, huv⟩, rfl⟩)).symm
        · subst h2
          rw [Function.update_self, Function.update_of_ne (hne u h1)]
          exact hi2 _ (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨h1, huv.symm⟩, rfl⟩)
        · rw [Function.update_of_ne (hne u h1), Function.update_of_ne (hne v h2)]
          exact f1 u h1 v h2 huv
      · intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (hne e (Finset.mem_union_right _ he))]
          exact f2 e he
      · intro j
        have e1 : (S.filter fun e => Function.update f a i e = j) = S.filter fun e => f e = j :=
          Finset.filter_congr fun e he => by
            rw [Function.update_of_ne (hne e (Finset.mem_union_right _ he))]
        rw [Finset.filter_insert, Function.update_self, e1]
        split_ifs with hij
        · rw [← hij]
          exact (Finset.card_insert_le _ _).trans hi'
        · exact f3 j
  exact key E subset_rfl


/-- Lower bound for a sum from lower bounds on parts. -/
theorem sum_lb {ι : Type} [DecidableEq ι] (y : ι → ℝ) (S A : Finset ι) (hA : A ⊆ S) (p q : ℝ)
    (h1 : ∀ i ∈ A, p ≤ y i) (h2 : ∀ i ∈ S, i ∉ A → q ≤ y i) :
    p * A.card + q * (S.card - A.card : ℝ) ≤ ∑ i ∈ S, y i := by
  rw [← Finset.sum_sdiff hA]
  have a := Finset.card_nsmul_le_sum A y p h1
  have b := Finset.card_nsmul_le_sum (S \ A) y q fun i hi =>
    h2 i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2
  have c : ((S \ A).card : ℝ) + A.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hA
  rw [nsmul_eq_mul] at a b
  have d : ((S \ A).card : ℝ) = S.card - A.card := by linarith
  rw [d] at b
  linarith

set_option maxHeartbeats 1000000 in
/-- Dual form of the fractional triangle factor, scaled so that the minimum is `-1`. -/
theorem dual1 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 3000)
    (hd : ∀ i, (2 / 3 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 3 - 100 * a) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (hy : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj i k → 0 ≤ y i + y j + y k)
    (x : ι) (hx1 : y x = -1) (hmin : ∀ i, -1 ≤ y i) : 0 ≤ ∑ i, y i := by
  classical
  by_contra hneg
  push Not at hneg
  have hK1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have huniv : ((Finset.univ : Finset ι).card : ℝ) = Fintype.card ι := by rw [Finset.card_univ]
  generalize hKdef : (Fintype.card ι : ℝ) = K at *
  have haK : 0 < a * K := by positivity
  have haK' : a * K ≤ 1 / 3000 * K := mul_le_mul_of_nonneg_right ha' hK1.le
  let nb : ι → Finset ι := fun i => Finset.univ.filter fun j => R.Adj i j
  have mnb : ∀ i j, j ∈ nb i ↔ R.Adj i j := fun i j => by simp [nb]
  have hd' : ∀ i, (2 / 3 - a) * K ≤ (nb i).card := hd
  -- intersection with a neighborhood
  have hint : ∀ (S : Finset ι) (i : ι),
      (S.card : ℝ) + (nb i).card - K ≤ (S.filter fun j => R.Adj i j).card := by
    intro S i
    have h1 := Finset.card_union_add_card_inter S (nb i)
    have h2 : (S ∪ nb i).card ≤ (Finset.univ : Finset ι).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have h3 : S ∩ nb i = S.filter fun j => R.Adj i j := by
      ext j
      simp [nb]
    rw [h3] at h1
    have h1' : ((S ∪ nb i).card : ℝ) + (S.filter fun j => R.Adj i j).card = S.card + (nb i).card := by
      exact_mod_cast h1
    have h2' : ((S ∪ nb i).card : ℝ) ≤ K := by
      rw [← huniv]
      exact_mod_cast h2
    linarith
  let N := nb x
  let W := Finset.univ \ N
  have hWN : (W.card : ℝ) + N.card = K := by
    rw [← huniv]
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
  have hN := hd' x
  have hNne : N.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (nb x).card := lt_of_lt_of_le (by linarith) hN
    exact_mod_cast this
  obtain ⟨v, hv, hvm⟩ := N.exists_min_image y hNne
  let E := N.filter fun j => R.Adj v j
  have hE1 : ∀ j ∈ E, 1 - y v ≤ y j := by
    intro j hj
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    have := hy x v j ((mnb _ _).1 hv) j2 ((mnb _ _).1 j1)
    rw [hx1] at this
    linarith
  have hEc : (N.card : ℝ) - (1 / 3 + a) * K ≤ E.card := by
    have := hint N v
    have := hd' v
    show _ ≤ ((N.filter fun j => R.Adj v j).card : ℝ)
    linarith
  have hEN : E ⊆ N := Finset.filter_subset _ _
  have hENc : (E.card : ℝ) ≤ N.card := by exact_mod_cast Finset.card_le_card hEN
  have hsplit : ∑ i ∈ W, y i + ∑ i ∈ N, y i = ∑ i, y i :=
    Finset.sum_sdiff (Finset.subset_univ N)
  -- exceptional vertices in `W` and in `N \ E`
  let W1 := W.filter fun i => -(7 / 8 : ℝ) < y i
  have hW1 := sum_lb y W W1 (Finset.filter_subset _ _) (-(7 / 8)) (-1)
    (fun i hi => (Finset.mem_filter.1 hi).2.le) (fun i _ _ => hmin i)
  let N1 := (N \ E).filter fun i => y v + 1 / 4 < y i
  have hN1 := sum_lb y (N \ E) N1 (Finset.filter_subset _ _) (y v + 1 / 4) (y v)
    (fun i hi => (Finset.mem_filter.1 hi).2.le) (fun i hi _ => hvm i (Finset.mem_sdiff.1 hi).1)
  have hNE : ((N \ E).card : ℝ) + E.card = N.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hEN
  have hEs := Finset.card_nsmul_le_sum E y (1 - y v) hE1
  rw [nsmul_eq_mul] at hEs
  have hNs : ∑ i ∈ N \ E, y i + ∑ i ∈ E, y i = ∑ i ∈ N, y i := Finset.sum_sdiff hEN
  have hyv := hmin v
  have hN1' : (0 : ℝ) ≤ N1.card := Nat.cast_nonneg _
  have hW1' : (0 : ℝ) ≤ W1.card := Nat.cast_nonneg _
  have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  -- main inequality
  have main : (1 / 2 - y v) * (2 * E.card - N.card) + 3 / 2 * N.card - K + 1 / 8 * W1.card +
      1 / 4 * N1.card < 0 := by
    have e1 : ((N \ E).card : ℝ) = N.card - E.card := by linarith
    have e2 : (W.card : ℝ) = K - N.card := by linarith
    rw [e1] at hN1
    rw [e2] at hW1
    linarith
  have hyv2 : y v < 1 / 2 := by
    by_contra h
    push Not at h
    have : (N.card : ℝ) * (1 / 2) ≤ ∑ i ∈ N, y i := by
      have := Finset.card_nsmul_le_sum N y (1 / 2) fun i hi => h.trans (hvm i hi)
      rwa [nsmul_eq_mul] at this
    have e2 : (W.card : ℝ) = K - N.card := by linarith
    rw [e2] at hW1
    -- here a direct bound is enough after the use of an edge
    have hWl : (1 / 3 - 100 * a) * K ≤ (W \ W1).card ∨ (W \ W1).card < (1 / 3 - 100 * a) * K :=
      le_or_gt _ _
    have e3 : ((W \ W1).card : ℝ) + W1.card = W.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W)
    rcases hWl with hWl | hWl
    · obtain ⟨i, hi, j, hj, hij⟩ := hx _ hWl
      have low : ∀ i ∈ W \ W1, y i ≤ -(7 / 8) := by
        intro i hi
        obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
        by_contra h
        exact i2 (Finset.mem_filter.2 ⟨i1, not_le.1 h⟩)
      -- the common neighborhood has large values
      let Y := (nb i).filter fun k => R.Adj j k
      have hY : (1 / 3 - 2 * a) * K ≤ Y.card := by
        have := hint (nb i) j
        have := hd' i
        have := hd' j
        show _ ≤ (((nb i).filter fun k => R.Adj j k).card : ℝ)
        linarith
      have hYs := sum_lb y Finset.univ Y (Finset.subset_univ _) (7 / 4) (-1) (by
        intro k hk
        obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
        have := hy i j k hij k2 ((mnb _ _).1 k1)
        have := low i hi
        have := low j hj
        linarith) (fun k _ _ => hmin k)
      -- vertices of `Y` lie in `N` up to few
      have hYW : (Y ∩ N).card + (Y ∩ W1).card ≥ Y.card := by
        rw [ge_iff_le]
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro k hk
        by_cases hkN : k ∈ N
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hk, hkN⟩)
        · refine Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hk, Finset.mem_filter.2
            ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hkN⟩, ?_⟩⟩)
          obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
          have := hy i j k hij k2 ((mnb _ _).1 k1)
          have := low i hi
          have := low j hj
          linarith
      have hYW' : (Y.card : ℝ) ≤ (Y ∩ N).card + W1.card := by
        have h1 : (Y ∩ W1).card ≤ W1.card := Finset.card_le_card Finset.inter_subset_right
        have : Y.card ≤ (Y ∩ N).card + W1.card := by omega
        exact_mod_cast this
      have hYN := sum_lb y N (Y ∩ N) Finset.inter_subset_right (7 / 4) (1 / 2) (by
        intro k hk
        obtain ⟨k1, k2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 hk).1
        have := hy i j k hij k2 ((mnb _ _).1 k1)
        have := low i hi
        have := low j hj
        linarith) (fun k hk _ => h.trans (hvm k hk))
      linarith
    · linarith
  -- the count of exceptions
  have hD : -(9 / 2) * a * K ≤ (1 / 2 - y v) * (2 * E.card - N.card) := by
    have h1 : -(3 * a * K) ≤ 2 * E.card - N.card := by linarith
    have h2 : 0 < 1 / 2 - y v := by linarith
    have h3 : 1 / 2 - y v ≤ 3 / 2 := by linarith
    nlinarith [mul_nonneg h2.le (by linarith : 0 ≤ 2 * (E.card : ℝ) - N.card + 3 * a * K),
      mul_nonneg (by linarith : 0 ≤ 3 / 2 - (1 / 2 - y v)) (by positivity : 0 ≤ 3 * a * K)]
  have hNle : (N.card : ℝ) ≤ (2 / 3 + 3 * a) * K := by linarith
  have hexc : 1 / 8 * (W1.card : ℝ) + 1 / 4 * N1.card ≤ 6 * a * K := by linarith
  have low : ∀ i ∈ W \ W1, y i ≤ -(7 / 8) := by
    intro i hi
    obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
    by_contra h
    exact i2 (Finset.mem_filter.2 ⟨i1, not_le.1 h⟩)
  have e3 : ((W \ W1).card : ℝ) + W1.card = W.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W)
  obtain ⟨i, hi, j, hj, hij⟩ := hx (W \ W1) (by linarith)
  let Y := (nb i).filter fun k => R.Adj j k
  have hY : (1 / 3 - 2 * a) * K ≤ Y.card := by
    have := hint (nb i) j
    have := hd' i
    have := hd' j
    show _ ≤ (((nb i).filter fun k => R.Adj j k).card : ℝ)
    linarith
  have hYv : ∀ k ∈ Y, 7 / 4 ≤ y k := by
    intro k hk
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
    have := hy i j k hij k2 ((mnb _ _).1 k1)
    have := low i hi
    have := low j hj
    linarith
  have hYW : Y.card ≤ (Y ∩ N).card + W1.card := by
    refine le_trans (Finset.card_le_card (t := (Y ∩ N) ∪ W1) ?_) (Finset.card_union_le _ _)
    intro k hk
    by_cases hkN : k ∈ N
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hk, hkN⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hkN⟩, ?_⟩)
      linarith [hYv k hk]
  have hYW' : (Y.card : ℝ) ≤ (Y ∩ N).card + W1.card := by exact_mod_cast hYW
  have hYN := sum_lb y N (Y ∩ N) Finset.inter_subset_right (7 / 4) (y v)
    (fun k hk => hYv k (Finset.mem_inter.1 hk).1) (fun k hk _ => hvm k hk)
  have hWs : -(W.card : ℝ) ≤ ∑ i ∈ W, y i := by linarith
  have hm0 : y v ≤ -(1 / 2) := by
    by_contra h
    push Not at h
    have h1 : (1 / 3 - 50 * a) * K ≤ (Y ∩ N).card := by linarith
    have h2 : ((Y ∩ N).card : ℝ) ≤ N.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h3 : -(1 / 2) * ((N.card : ℝ) - (Y ∩ N).card) ≤ y v * ((N.card : ℝ) - (Y ∩ N).card) :=
      mul_le_mul_of_nonneg_right h.le (by linarith)
    have h4 : a * K ≤ 1 / 3000 * K := mul_le_mul_of_nonneg_right ha' hK1.le
    linarith
  have hEle : 2 * (E.card : ℝ) - N.card ≤ 3 / 2 * a * K := by
    by_contra h
    push Not at h
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 / 2 - y v)
      (by linarith : 0 ≤ 2 * (E.card : ℝ) - N.card)
    linarith
  -- the low set
  let Lw := (W \ W1) ∪ ((N \ E) \ N1)
  have hLw : ∀ i ∈ Lw, y i < 0 := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · linarith [low i hi]
    · obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
      by_contra h
      exact i2 (Finset.mem_filter.2 ⟨i1, by linarith⟩)
  have hLc : (2 / 3 - 60 * a) * K ≤ Lw.card := by
    have hdis : Disjoint (W \ W1) ((N \ E) \ N1) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi).1).2
        (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi').1).1
    have h1 : (Lw.card : ℝ) = (W \ W1).card + ((N \ E) \ N1).card := by
      exact_mod_cast Finset.card_union_of_disjoint hdis
    have h2 : (((N \ E) \ N1).card : ℝ) + N1.card = (N \ E).card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (N \ E))
    have h3 : 0 ≤ a * K := by positivity
    linarith
  have hLne : Lw.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < Lw.card := lt_of_lt_of_le (by linarith) hLc
    exact_mod_cast this
  obtain ⟨z, hz⟩ := hLne
  obtain ⟨p, hp, q, hq, hpq⟩ := hx (Lw.filter fun j => R.Adj z j) (by
    have := hint Lw z
    have := hd' z
    linarith)
  obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
  obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
  linarith [hy z p q p2 hpq q2, hLw z hz, hLw p p1, hLw q q1]

/-- Dual form of the fractional triangle factor. -/
theorem dual2 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 3000)
    (hd : ∀ i, (2 / 3 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 3 - 100 * a) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (hy : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj i k → 0 ≤ y i + y j + y k) :
    0 ≤ ∑ i, y i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨x, _, hx1⟩ := Finset.univ.exists_min_image y Finset.univ_nonempty
  by_cases h0 : 0 ≤ y x
  · exact Finset.sum_nonneg fun i _ => h0.trans (hx1 i (Finset.mem_univ i))
  push Not at h0
  have h2 := dual1 R a ha ha' hd hx (fun i => y i / (-y x)) (by
    intro i j k h1 h2 h3
    have := hy i j k h1 h2 h3
    show 0 ≤ y i / (-y x) + y j / (-y x) + y k / (-y x)
    rw [← add_div, ← add_div]
    exact div_nonneg this (by linarith)) x (by
      show y x / (-y x) = -1
      rw [div_neg, div_self h0.ne]) (by
      intro i
      show -1 ≤ y i / (-y x)
      rw [le_div_iff₀ (by linarith)]
      linarith [hx1 i (Finset.mem_univ i)])
  rw [← Finset.sum_div] at h2
  by_contra h3
  push Not at h3
  exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos h3 (by linarith)))

/-- Size of a neighborhood inside a set. -/
theorem cap {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a : ℝ)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (S : Finset ι) (i : ι) :
    (S.card : ℝ) - (1 / 4 + a) * Fintype.card ι ≤ (S.filter fun j => R.Adj i j).card := by
  have h1 := Finset.card_union_add_card_inter S (Finset.univ.filter fun j => R.Adj i j)
  have h2 : (S ∪ Finset.univ.filter fun j => R.Adj i j).card ≤ Fintype.card ι :=
    Finset.card_le_univ _
  have h3 : S ∩ (Finset.univ.filter fun j => R.Adj i j) = S.filter fun j => R.Adj i j := by
    ext j
    simp
  rw [h3] at h1
  have h1' : ((S ∪ Finset.univ.filter fun j => R.Adj i j).card : ℝ) +
      (S.filter fun j => R.Adj i j).card = S.card + (Finset.univ.filter fun j => R.Adj i j).card := by
    exact_mod_cast h1
  have h2' : ((S ∪ Finset.univ.filter fun j => R.Adj i j).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast h2
  linarith [hd i]

/-- If the sum over `S` is small, then most values on `S` are close to `-1`. -/
theorem low {ι : Type} [DecidableEq ι] (y : ι → ℝ) (hmin : ∀ i, -1 ≤ y i) (S : Finset ι) (c s : ℝ)
    (hs : ∑ i ∈ S, y i ≤ s) : ∃ L ⊆ S, (∀ i ∈ L, y i ≤ -(1 - c)) ∧
      c * ((S.card : ℝ) - L.card) ≤ S.card + s := by
  let B := S.filter fun i => -(1 - c) < y i
  have h1 := sum_lb y S B (Finset.filter_subset _ _) (-(1 - c)) (-1)
    (fun i hi => (Finset.mem_filter.1 hi).2.le) (fun i _ _ => hmin i)
  have h2 : ((S \ B).card : ℝ) + B.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
  refine ⟨S \ B, Finset.sdiff_subset, ?_, ?_⟩
  · intro i hi
    obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
    by_contra h
    exact i2 (Finset.mem_filter.2 ⟨i1, not_le.1 h⟩)
  · have h3 : (S.card : ℝ) - (S \ B).card = B.card := by linarith
    rw [h3]
    linarith

/-- The sum over a neighborhood, from the triangle case. -/
theorem nbsum {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1 / 30) (hab : a ≤ b / 1000)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 4 - b) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (x : ι) (hy : ∀ i j k, R.Adj x i → R.Adj x j → R.Adj x k →
      R.Adj i j → R.Adj j k → R.Adj i k → 1 ≤ y i + y j + y k) :
    1 / 3 * ((Finset.univ.filter fun j => R.Adj x j).card : ℝ) ≤
      ∑ i ∈ Finset.univ.filter fun j => R.Adj x j, y i := by
  classical
  have hN := hd x
  have hK0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  set N := Finset.univ.filter fun j => R.Adj x j with hNd
  have mN : ∀ i, i ∈ N ↔ R.Adj x i := fun i => by simp [hNd]
  have hbN : 0 ≤ b * (Fintype.card ι : ℝ) := by positivity
  have habK : a * (Fintype.card ι : ℝ) ≤ b / 1000 * Fintype.card ι :=
    mul_le_mul_of_nonneg_right hab hK0
  have hcN : Fintype.card N = N.card := Fintype.card_coe N
  have key := dual2 (R.comap (Subtype.val : N → ι)) (b / 100) (by positivity) (by linarith) (by
    intro i
    have e1 : (Finset.univ.filter fun j : N => (R.comap (Subtype.val : N → ι)).Adj i j).card =
        (N.filter fun j => R.Adj i j).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.2 ⟨j.2, (Finset.mem_filter.1 hj).2⟩
      · intro j _ j' _ h
        exact Subtype.ext h
      · intro j hj
        obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
        exact ⟨⟨j, j1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j2⟩, rfl⟩
    rw [e1, hcN]
    refine le_trans ?_ (cap R a hd N i)
    have e2 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 1 / 3 + b / 100 by linarith)
    have e3 : b * (a * (Fintype.card ι : ℝ)) ≤ 1 * (a * (Fintype.card ι : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith) (by
    intro S hS
    rw [hcN] at hS
    obtain ⟨i, hi, j, hj, hij⟩ := hx (S.map (Function.Embedding.subtype _)) (by
      rw [Finset.card_map]
      refine le_trans ?_ hS
      have e2 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 1 / 3 - 100 * (b / 100) by linarith)
      have e3 : 0 ≤ b * (a * (Fintype.card ι : ℝ)) := by positivity
      linarith)
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.1 hj
    exact ⟨i', hi', j', hj', hij⟩) (fun i => y i.1 - 1 / 3) (by
    intro i j k h1 h2 h3
    have := hy i.1 j.1 k.1 ((mN _).1 i.2) ((mN _).1 j.2) ((mN _).1 k.2) h1 h2 h3
    show 0 ≤ (y i.1 - 1 / 3) + (y j.1 - 1 / 3) + (y k.1 - 1 / 3)
    linarith)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcN, nsmul_eq_mul,
    Finset.sum_coe_sort N y] at key
  linarith

/-- The sum over a set where every edge has a large sum. -/
theorem edgesum {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (y : ι → ℝ) (hmin : ∀ i, -1 ≤ y i) (Y : Finset ι)
    (hY : (1 / 2 - 2 * a) * (Fintype.card ι : ℝ) ≤ Y.card)
    (hy : ∀ i ∈ Y, ∀ j ∈ Y, R.Adj i j → 2 * (1 - c) ≤ y i + y j) :
    (1 - c) * (Y.card : ℝ) - 8 * a * Fintype.card ι ≤ ∑ i ∈ Y, y i := by
  classical
  have haK : 0 ≤ a * (Fintype.card ι : ℝ) := by positivity
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp
    linarith
  obtain ⟨v, hv, hvm⟩ := Y.exists_min_image y hne
  rcases le_or_gt (1 - c) (y v) with h | h
  · have := Finset.card_nsmul_le_sum Y y (1 - c) fun i hi => h.trans (hvm i hi)
    rw [nsmul_eq_mul] at this
    linarith
  · have h1 := cap R a hd Y v
    set A := Y.filter fun j => R.Adj v j with hA
    have h2 := sum_lb y Y A (Finset.filter_subset _ _) (2 * (1 - c) - y v) (y v) (by
      intro i hi
      obtain ⟨i1, i2⟩ := Finset.mem_filter.1 hi
      linarith [hy v hv i i1 i2]) (fun i hi _ => hvm i hi)
    have h3 := hmin v
    have h4 : 0 ≤ (1 - c - y v) * (2 * A.card - Y.card + 4 * a * Fintype.card ι) :=
      mul_nonneg (by linarith) (by linarith)
    have h5 : (1 - c - y v) * (4 * (a * (Fintype.card ι : ℝ))) ≤ 2 * (4 * (a * (Fintype.card ι : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

set_option maxHeartbeats 1000000 in
/-- Dual form of the fractional factor by cliques of order four; the minimum is `-1`. -/
theorem dual3 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1 / 30) (hab : a ≤ b ^ 3 / 100)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 4 - b) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (hy : ∀ i j k l, R.Adj i j → R.Adj i k → R.Adj i l → R.Adj j k → R.Adj j l →
      R.Adj k l → 0 ≤ y i + y j + y k + y l)
    (x : ι) (hx1 : y x = -1) (hmin : ∀ i, -1 ≤ y i) : 0 ≤ ∑ i, y i := by
  classical
  by_contra hneg
  push Not at hneg
  have hK1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hcap := cap R a hd
  have b2 : b ^ 2 ≤ b / 30 := by
    have := mul_le_mul_of_nonneg_left hb1 hb.le
    linarith
  have b3 : b ^ 3 ≤ b ^ 2 / 30 := by
    have := mul_le_mul_of_nonneg_left hb1 (sq_nonneg b)
    linarith
  have hsp : ∀ S : Finset ι, ∑ i ∈ Finset.univ \ S, y i + ∑ i ∈ S, y i = ∑ i, y i := fun S =>
    Finset.sum_sdiff (Finset.subset_univ S)
  have hcs : ∀ S : Finset ι, ((Finset.univ \ S).card : ℝ) + S.card = Fintype.card ι := by
    intro S
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at this
    exact_mod_cast this
  have hns := nbsum R a b ha hb hb1 (by linarith) hd hx y x (by
    intro i j k h1 h2 h3 h4 h5 h6
    have := hy x i j k h1 h2 h3 h4 h6 h5
    linarith)
  have hN := hd x
  have hcY : ∀ i j, (1 / 2 - 2 * a) * (Fintype.card ι : ℝ) ≤
      ((Finset.univ.filter fun k => R.Adj i k).filter fun k => R.Adj j k).card := by
    intro i j
    linarith [hcap (Finset.univ.filter fun k => R.Adj i k) j, hd i]
  have hes := fun c h0 h1 Y h2 h3 => edgesum R a c ha h0 h1 hd y hmin Y h2 h3
  generalize (Fintype.card ι : ℝ) = K at *
  have aK : 0 < a * K := by positivity
  have aK3 : a * K ≤ b ^ 3 / 100 * K := mul_le_mul_of_nonneg_right hab hK1.le
  have bK3 : b ^ 3 * K ≤ b ^ 2 / 30 * K := mul_le_mul_of_nonneg_right b3 hK1.le
  have bK2 : b ^ 2 * K ≤ b / 30 * K := mul_le_mul_of_nonneg_right b2 hK1.le
  have bK : 0 < b * K := by positivity
  have bK2' : 0 < b ^ 2 * K := by positivity
  have bK3' : 0 < b ^ 3 * K := by positivity
  -- first stage: an edge with low values
  set N := Finset.univ.filter fun j => R.Adj x j with hNd
  obtain ⟨L, hL1, hL2, hL3⟩ := low y hmin (Finset.univ \ N) (b ^ 2 / 4) (-(1 / 3 * (N.card : ℝ)))
    (by linarith [hsp N])
  have hWl : 1 / 3 * (N.card : ℝ) ≤ (Finset.univ \ N).card := by
    have := Finset.card_nsmul_le_sum (Finset.univ \ N) y (-1) fun i _ => hmin i
    rw [nsmul_eq_mul] at this
    linarith [hsp N]
  have hLc : ((Finset.univ \ N).card : ℝ) - L.card ≤ b / 10 * K := by
    refine le_of_mul_le_mul_left (a := b ^ 2 / 4) ?_ (by positivity)
    linarith [hcs N]
  obtain ⟨i, hi, j, hj, hij⟩ := hx L (by linarith)
  -- second stage: a triangle with low values
  have hY := hcY i j
  set Y := (Finset.univ.filter fun k => R.Adj i k).filter fun k => R.Adj j k with hYd
  have mY : ∀ k ∈ Y, R.Adj i k ∧ R.Adj j k := fun k hk => by
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
    exact ⟨(Finset.mem_filter.1 k1).2, k2⟩
  have hYs := hes (b ^ 2 / 4) (by positivity) (by linarith) Y hY (by
    intro k hk l hl hkl
    have := hy i j k l hij (mY k hk).1 (mY l hl).1 (mY k hk).2 (mY l hl).2 hkl
    linarith [hL2 i hi, hL2 j hj])
  have hYK : (Y.card : ℝ) ≤ K := by linarith [hcs Y, Nat.cast_nonneg (α := ℝ) (Finset.univ \ Y).card]
  have hYb : b ^ 2 / 4 * (Y.card : ℝ) ≤ b ^ 2 / 4 * ((1 / 2 + b) * K) ∨
      (1 / 2 + b) * K < Y.card := by
    rcases le_or_gt (Y.card : ℝ) ((1 / 2 + b) * K) with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left h (by positivity))
    · exact Or.inr h
  have hYb' : b ^ 2 / 4 * (Y.card : ℝ) ≤ b ^ 2 / 4 * K := mul_le_mul_of_nonneg_left hYK (by positivity)
  have hZl : (1 - b ^ 2 / 4) * (Y.card : ℝ) - 8 * a * K ≤ (Finset.univ \ Y).card := by
    have := Finset.card_nsmul_le_sum (Finset.univ \ Y) y (-1) fun i _ => hmin i
    rw [nsmul_eq_mul] at this
    linarith [hsp Y]
  have hYb2 : b ^ 2 / 4 * (Y.card : ℝ) ≤ b ^ 2 / 4 * ((1 / 2 + b) * K) := by
    rcases hYb with h | h
    · exact h
    · exfalso
      linarith [hcs Y]
  obtain ⟨L', hM1, hM2, hM3⟩ := low y hmin (Finset.univ \ Y) (b / 4)
    (-((1 - b ^ 2 / 4) * (Y.card : ℝ) - 8 * a * K)) (by linarith [hsp Y])
  have hMc : ((Finset.univ \ Y).card : ℝ) - L'.card ≤ 7 / 10 * b * K := by
    refine le_of_mul_le_mul_left (a := b / 4) ?_ (by positivity)
    linarith [hcs Y]
  have hMc2 : (1 / 2 - 9 / 10 * b) * K ≤ L'.card := by linarith
  have hMne : L'.Nonempty := by
    rw [← Finset.card_pos]
    have h0 : b * K ≤ 1 / 30 * K := mul_le_mul_of_nonneg_right hb1 hK1.le
    have : (0 : ℝ) < L'.card := by linarith
    exact_mod_cast this
  obtain ⟨z, hz⟩ := hMne
  obtain ⟨p, hp, q, hq, hpq⟩ := hx (L'.filter fun j => R.Adj z j) (by linarith [hcap L' z])
  obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
  obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
  -- third stage: a clique of order four with low values
  have hU := hcap ((Finset.univ.filter fun k => R.Adj z k).filter fun k => R.Adj p k) q
  have hU2 := hcY z p
  set U := ((Finset.univ.filter fun k => R.Adj z k).filter fun k => R.Adj p k).filter
    fun k => R.Adj q k with hUd
  have hUs := Finset.card_nsmul_le_sum U y (3 * (1 - b / 4)) (by
    intro k hk
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
    obtain ⟨k3, k4⟩ := Finset.mem_filter.1 k1
    have := hy z p q k p2 q2 (Finset.mem_filter.1 k3).2 hpq k4 k2
    linarith [hM2 z hz, hM2 p p1, hM2 q q1])
  rw [nsmul_eq_mul] at hUs
  have hUc : (1 / 4 - 3 * a) * K ≤ U.card := by linarith
  have hU3 := mul_le_mul_of_nonneg_left hUc (show 0 ≤ 3 * (1 - b / 4) by linarith)
  have hU4 : 0 ≤ b * (a * K) := by positivity
  have hU5 : 3 * (1 / 4 - 3 * a - b / 16) * K ≤ ∑ i ∈ U, y i := by linarith
  have hVl : 3 * (1 / 4 - 3 * a - b / 16) * K ≤ (Finset.univ \ U).card := by
    have := Finset.card_nsmul_le_sum (Finset.univ \ U) y (-1) fun i _ => hmin i
    rw [nsmul_eq_mul] at this
    linarith [hsp U]
  obtain ⟨M, hP1, hP2, hP3⟩ := low y hmin (Finset.univ \ U) (1 / 2)
    (-(3 * (1 / 4 - 3 * a - b / 16) * K)) (by linarith [hsp U])
  have hPc : (3 / 4 - 7 / 10 * b) * K ≤ M.card := by linarith [hcs U]
  have hbK : b * K ≤ 1 / 30 * K := mul_le_mul_of_nonneg_right hb1 hK1.le
  obtain ⟨s, hs⟩ : M.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < M.card := by linarith
    exact_mod_cast this
  have hM' := hcap M s
  obtain ⟨t, ht⟩ : (M.filter fun j => R.Adj s j).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (M.filter fun j => R.Adj s j).card := by linarith
    exact_mod_cast this
  obtain ⟨u, hu, v, hv, huv⟩ := hx ((M.filter fun j => R.Adj s j).filter fun j => R.Adj t j) (by
    linarith [hcap (M.filter fun j => R.Adj s j) t])
  obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
  obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
  obtain ⟨u3, u4⟩ := Finset.mem_filter.1 u1
  obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
  obtain ⟨v3, v4⟩ := Finset.mem_filter.1 v1
  linarith [hy s t u v t2 u4 v4 u2 v2 huv, hP2 s hs, hP2 t t1, hP2 u u3, hP2 v v3]

/-- Dual form of the fractional factor by cliques of order four. -/
theorem dual4 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1 / 30) (hab : a ≤ b ^ 3 / 100)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 4 - b) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (hy : ∀ i j k l, R.Adj i j → R.Adj i k → R.Adj i l → R.Adj j k → R.Adj j l →
      R.Adj k l → 0 ≤ y i + y j + y k + y l) : 0 ≤ ∑ i, y i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨x, _, hx1⟩ := Finset.univ.exists_min_image y Finset.univ_nonempty
  by_cases h0 : 0 ≤ y x
  · exact Finset.sum_nonneg fun i _ => h0.trans (hx1 i (Finset.mem_univ i))
  push Not at h0
  have h2 := dual3 R a b ha hb hb1 hab hd hx (fun i => y i / (-y x)) (by
    intro i j k l h1 h2 h3 h4 h5 h6
    have := hy i j k l h1 h2 h3 h4 h5 h6
    show 0 ≤ y i / (-y x) + y j / (-y x) + y k / (-y x) + y l / (-y x)
    rw [← add_div, ← add_div, ← add_div]
    exact div_nonneg this (by linarith)) x (by
      show y x / (-y x) = -1
      rw [div_neg, div_self h0.ne]) (by
      intro i
      show -1 ≤ y i / (-y x)
      rw [le_div_iff₀ (by linarith)]
      linarith [hx1 i (Finset.mem_univ i)])
  rw [← Finset.sum_div] at h2
  by_contra h3
  push Not at h3
  exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos h3 (by linarith)))


/-- Strong form of the dual inequality: extra copies of a vertex with minimum value. -/
theorem strong {N : ℕ} (R : SimpleGraph (Fin N)) [DecidableRel R.Adj] (a b : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hb1 : b ≤ 1 / 30) (hab : 2 * a ≤ b ^ 3 / 100)
    (hd : ∀ i, (3 / 4 - a) * (N : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset (Fin N), (1 / 4 - b - a) * (N : ℝ) ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : Fin N → ℝ) (hy : ∀ i j k l, R.Adj i j → R.Adj i k → R.Adj i l → R.Adj j k → R.Adj j l →
      R.Adj k l → 0 ≤ y i + y j + y k + y l) (x : Fin N) (hx0 : y x ≤ 0) :
    a / 2 * N * (-y x) ≤ ∑ i, y i := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast (Fin.pos x)
  obtain ⟨q, hq⟩ := exists_nat_ge (2 / (a * N))
  have hq1 : 2 ≤ a * N * q := by
    rw [div_le_iff₀ (by positivity)] at hq
    linarith
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq
  have ha1 : a ≤ 1 / 100 := by
    have : b ^ 3 ≤ (1 / 30) ^ 3 := pow_le_pow_left₀ hb.le hb1 3
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌊a * N * q⌋₊ := ⟨_, rfl⟩
  have ht1 : (t : ℝ) ≤ a * N * q := by rw [ht]; exact Nat.floor_le (by positivity)
  have ht2 : a * N * q / 2 ≤ t := by
    have := Nat.lt_floor_add_one (a * N * q)
    rw [← ht] at this
    linarith
  let o : (Fin N × Fin q) ⊕ Fin t → Fin N := Sum.elim (fun p => p.1) (fun _ => x)
  have hc : (Fintype.card ((Fin N × Fin q) ⊕ Fin t) : ℝ) = N * q + t := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hP : 0 < (N : ℝ) * q := by positivity
  have h := dual4 (R.comap o) (2 * a) b (by positivity) hb hb1 hab (by
    intro i
    have k1 : ((Finset.univ.filter fun j => R.Adj (o i) j) ×ˢ (Finset.univ : Finset (Fin q))).map
        ⟨Sum.inl, Sum.inl_injective⟩ ⊆ Finset.univ.filter fun j => (R.comap o).Adj i j := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_product.1 hw).1).2⟩
    have k2 := Finset.card_le_card k1
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin] at k2
    have k3 : ((Finset.univ.filter fun j => R.Adj (o i) j).card : ℝ) * q ≤
      (Finset.univ.filter fun j => (R.comap o).Adj i j).card := by exact_mod_cast k2
    have k4 := mul_le_mul_of_nonneg_right (hd (o i)) hq0.le
    have k5 : a * t ≤ a * (a * N * q) := mul_le_mul_of_nonneg_left ht1 ha.le
    have k6 : (3 / 4 - 2 * a) * t ≤ (3 / 4 - 2 * a) * (a * N * q) :=
      mul_le_mul_of_nonneg_left ht1 (by linarith)
    have k7 : 0 ≤ a * (a * N * q) := by positivity
    have k8 : 0 < a * (N * q) := by positivity
    rw [hc]
    linarith) (by
    intro S hS
    let S' : Finset (Fin N) := Finset.univ.filter fun i => ∃ k, Sum.inl (i, k) ∈ S
    have k1 : S ⊆ ((S' ×ˢ (Finset.univ : Finset (Fin q))).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        (Finset.univ : Finset (Fin t)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      rintro (⟨i, k⟩ | k) hz
      · refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨(i, k), Finset.mem_product.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, k, hz⟩, Finset.mem_univ _⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.2 ⟨k, Finset.mem_univ _, rfl⟩)
    have k2 := (Finset.card_le_card k1).trans (Finset.card_union_le _ _)
    rw [Finset.card_map, Finset.card_map, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin] at k2
    have k3 : (S.card : ℝ) ≤ S'.card * q + t := by exact_mod_cast k2
    rw [hc] at hS
    have k4 : (1 / 4 - b - a) * (N : ℝ) * q ≤ S'.card * q := by
      have : 0 ≤ (1 / 4 - b) * (t : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    obtain ⟨i, hi, j, hj, hij⟩ := hx S' (le_of_mul_le_mul_right k4 hq0)
    obtain ⟨-, k, hk⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, l, hl⟩ := Finset.mem_filter.1 hj
    exact ⟨_, hk, _, hl, hij⟩) (fun i => y (o i))
    (fun i j k l h1 h2 h3 h4 h5 h6 => hy _ _ _ _ h1 h2 h3 h4 h5 h6)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  simp only [o, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  have h2 := mul_le_mul_of_nonneg_right ht2 (show 0 ≤ -y x by linarith)
  refine le_of_mul_le_mul_left (a := (q : ℝ)) ?_ hq0
  linarith

/-- A clique of order four with low sum. -/
theorem lowK {N : ℕ} (R : SimpleGraph (Fin N)) [DecidableRel R.Adj] (a b : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hb1 : b ≤ 1 / 30) (hab : 2 * a ≤ b ^ 3 / 100) (hN : 0 < N)
    (hd : ∀ i, (3 / 4 - a) * (N : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset (Fin N), (1 / 4 - b - a) * (N : ℝ) ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (hK : ∃ k : Fin 4 → Fin N, ∀ i j, i ≠ j → R.Adj (k i) (k j))
    (y : Fin N → ℝ) (hy : ∑ i, y i = 0) : ∃ k : Fin 4 → Fin N, (∀ i j, i ≠ j → R.Adj (k i) (k j)) ∧
      ∑ j, y (k j) ≤ -(a / 4 * (∑ i, |y i|) / N) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have ha1 : a ≤ 1 / 100 := by
    have : b ^ 3 ≤ (1 / 30) ^ 3 := pow_le_pow_left₀ hb.le hb1 3
    linarith
  set S := ∑ i, |y i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  rcases hS0.eq_or_lt with h0 | h0
  · obtain ⟨k, hk⟩ := hK
    refine ⟨k, hk, ?_⟩
    have : ∀ i, y i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (y i)).1 h0.symm i (Finset.mem_univ i)
      exact abs_eq_zero.1 this
    simp [this, ← h0]
  by_contra hc
  push Not at hc
  obtain ⟨s, hs⟩ : ∃ s, s = a / 4 * S / N := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsN : s * N = a / 4 * S := by rw [hs]; field_simp
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨x, -, hx1⟩ := Finset.univ.exists_min_image y Finset.univ_nonempty
  have hK4 : ∀ i j k l, R.Adj i j → R.Adj i k → R.Adj i l → R.Adj j k → R.Adj j l →
      R.Adj k l → 0 ≤ (y i + s / 4) + (y j + s / 4) + (y k + s / 4) + (y l + s / 4) := by
    intro i j k l h1 h2 h3 h4 h5 h6
    have := hc ![i, j, k, l] (by
      intro u v huv
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | assumption | (apply SimpleGraph.Adj.symm; assumption))
    rw [Fin.sum_univ_four, ← hs] at this
    have this : -s < y i + y j + y k + y l := this
    linarith
  have hlow : -(s / a) ≤ y x := by
    by_contra hh
    push Not at hh
    have hsa : s ≤ s / a := by
      rw [le_div_iff₀ ha]
      exact mul_le_of_le_one_right hs0.le (by linarith)
    have h1 := strong R a b ha hb hb1 hab hd hx (fun i => y i + s / 4) hK4 x (by
      show y x + s / 4 ≤ 0
      linarith)
    rw [Finset.sum_add_distrib, hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have h2 : 3 / 4 * (s / a) ≤ -(y x + s / 4) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ a / 2 * (N : ℝ) by positivity)
    have h4 : a / 2 * (N : ℝ) * (3 / 4 * (s / a)) = 3 / 8 * (N * s) := by field_simp; ring
    have h5 : 0 < (N : ℝ) * s := by positivity
    linarith
  have h1 : S ≤ ∑ i, (y i + 2 * (s / a)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := hx1 i (Finset.mem_univ i)
    have h0 : 0 < s / a := by positivity
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib, hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h1
  have h2 : (N : ℝ) * (2 * (s / a)) = S / 2 := by
    have : (N : ℝ) * (2 * (s / a)) = 2 * (s * N) / a := by ring
    rw [this, hsN]
    field_simp
    ring
  linarith

/-- Change of the energy when few vertices move. -/
theorem energy {n N : ℕ} (φ φ' : Fin n → Fin N) (D : Finset (Fin n)) (m : ℝ)
    (hD : ∀ u, u ∉ D → φ' u = φ u) (y : Fin N → ℝ)
    (hy : ∀ i, y i = ((Finset.univ.filter fun u => φ u = i).card : ℝ) - m)
    (hE : ∑ i, (((Finset.univ.filter fun u => φ u = i).card : ℝ) - m) ^ 2 ≤
      ∑ i, (((Finset.univ.filter fun u => φ' u = i).card : ℝ) - m) ^ 2) :
    ∑ u ∈ D, y (φ u) ≤ ∑ u ∈ D, y (φ' u) + (D.card : ℝ) ^ 2 := by
  classical
  have cnt : ∀ (f : Fin n → Fin N) i, ((Finset.univ.filter fun u => f u = i).card : ℝ) =
      ((D.filter fun u => f u = i).card : ℝ) + ((Dᶜ.filter fun u => f u = i).card : ℝ) := by
    intro f i
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint]
    · congr 2
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
      tauto
    · rw [Finset.disjoint_left]
      intro u h1 h2
      exact (Finset.mem_compl.1 (Finset.mem_filter.1 h2).1) (Finset.mem_filter.1 h1).1
  have hc : ∀ i, (Dᶜ.filter fun u => φ' u = i) = Dᶜ.filter fun u => φ u = i := fun i =>
    Finset.filter_congr fun u hu => by rw [hD u (Finset.mem_compl.1 hu)]
  let p : Fin N → ℝ := fun i => ((D.filter fun u => φ u = i).card : ℝ)
  let q : Fin N → ℝ := fun i => ((D.filter fun u => φ' u = i).card : ℝ)
  have hS : ∀ (f : Fin n → Fin N) (z : Fin N → ℝ),
      ∑ i, z i * ((D.filter fun u => f u = i).card : ℝ) = ∑ u ∈ D, z (f u) := by
    intro f z
    rw [← Finset.sum_fiberwise_of_maps_to (s := D) (t := Finset.univ) (g := f) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.1 hu).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hp1 : ∑ i, p i = D.card := by
    have := hS φ fun _ => 1
    simpa using this
  have hq1 : ∑ i, q i = D.card := by
    have := hS φ' fun _ => 1
    simpa using this
  have hp0 : ∀ i, 0 ≤ p i := fun i => Nat.cast_nonneg _
  have hq0 : ∀ i, 0 ≤ q i := fun i => Nat.cast_nonneg _
  have hpD : ∀ i, p i ≤ D.card := fun i => Nat.cast_le.2 (Finset.card_filter_le D fun u => φ u = i)
  have hqD : ∀ i, q i ≤ D.card := fun i => Nat.cast_le.2 (Finset.card_filter_le D fun u => φ' u = i)
  have e1 : ∀ i, (((Finset.univ.filter fun u => φ' u = i).card : ℝ) - m) = y i + (q i - p i) := by
    intro i
    rw [hy, cnt φ' i, cnt φ i, hc]
    show _ = _
    ring
  have e2 : ∑ i, (((Finset.univ.filter fun u => φ' u = i).card : ℝ) - m) ^ 2 ≤
      ∑ i, ((y i) ^ 2 + 2 * (y i * q i - y i * p i) + D.card * (q i + p i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [e1]
    have h1 : (q i - p i) ^ 2 ≤ D.card * (q i + p i) := by
      have g1 := mul_le_mul_of_nonneg_right (hqD i) (hq0 i)
      have g2 := mul_le_mul_of_nonneg_right (hpD i) (hp0 i)
      have g3 := mul_nonneg (hq0 i) (hp0 i)
      nlinarith
    nlinarith
  have e3 : ∑ i, (((Finset.univ.filter fun u => φ u = i).card : ℝ) - m) ^ 2 = ∑ i, (y i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [hy]
  rw [e3] at hE
  have e4 := hE.trans e2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hp1, hq1] at e4
  have e5 := hS φ y
  have e6 := hS φ' y
  have e7 : ∑ i, y i * p i = ∑ u ∈ D, y (φ u) := e5
  have e8 : ∑ i, y i * q i = ∑ u ∈ D, y (φ' u) := e6
  rw [e7, e8] at e4
  nlinarith

/-- Exact balance with spare vertices, one layer for each step. -/
theorem finish {n N m : ℕ} (F : SimpleGraph (Fin n)) (R : SimpleGraph (Fin N))
    (hn : n = N * m) (Fx : Finset (Fin n)) (sp : Fin N → Fin N → ℕ → Fin n)
    (hsU : ∀ i j l, sp i j l ∉ Fx)
    (d : ℕ) : ∀ (φ : Fin n → Fin N), (∀ u v, F.Adj u v → R.Adj (φ u) (φ v)) →
    (∀ i j l i' j' l', l < d → l' < d → F.Adj (sp i j l) (sp i' j' l') → False) →
    (∀ i j l i' j' l', l < d → l' < d → sp i j l = sp i' j' l' → l = l') →
    (∀ i j l, l < d → φ (sp i j l) = i ∧ ∀ u, F.Adj (sp i j l) u → R.Adj (φ u) j) →
    (∑ i, |((Finset.univ.filter fun u => φ u = i).card : ℤ) - m| ≤ 2 * d) →
    ∃ φ' : Fin n → Fin N, (∀ u ∈ Fx, φ' u = φ u) ∧ (∀ u v, F.Adj u v → R.Adj (φ' u) (φ' v)) ∧
      ∀ i, (Finset.univ.filter fun u => φ' u = i).card = m := by
  classical
  induction d with
  | zero =>
    intro φ h1 _ _ _ h4
    refine ⟨φ, fun _ _ => rfl, h1, fun i => ?_⟩
    have h5 : |((Finset.univ.filter fun u => φ u = i).card : ℤ) - m| ≤ 0 :=
      (Finset.single_le_sum (f := fun i => |((Finset.univ.filter fun u => φ u = i).card : ℤ) - m|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (by simpa using h4)
    have := abs_nonpos_iff.1 h5
    omega
  | succ d ih =>
    intro φ h1 h2 h2' h3 h4
    by_cases hall : ∀ i, (Finset.univ.filter fun u => φ u = i).card = m
    · exact ⟨φ, fun _ _ => rfl, h1, hall⟩
    have hsum : ∑ i, (Finset.univ.filter fun u => φ u = i).card = N * m := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := Finset.univ) (f := φ) fun _ _ => Finset.mem_univ _
      rw [Finset.card_univ, Fintype.card_fin] at this
      rw [← this, hn]
    have hsm : ∑ _i : Fin N, m = N * m := by simp
    obtain ⟨i, hi⟩ : ∃ i, m < (Finset.univ.filter fun u => φ u = i).card := by
      by_contra hc
      push Not at hc
      refine hall fun i => ?_
      exact (Finset.sum_eq_sum_iff_of_le fun i _ => hc i).1 (hsum.trans hsm.symm) i (Finset.mem_univ i)
    obtain ⟨j, hj⟩ : ∃ j, (Finset.univ.filter fun u => φ u = j).card < m := by
      by_contra hc
      push Not at hc
      refine hall fun i => ?_
      exact ((Finset.sum_eq_sum_iff_of_le fun i _ => hc i).1 (hsm.trans hsum.symm) i (Finset.mem_univ i)).symm
    have hij : i ≠ j := by
      rintro rfl
      omega
    set s := sp i j d with hs
    obtain ⟨g1, g2⟩ := h3 i j d (Nat.lt_succ_self d)
    have k0 : ∀ u, u ≠ s → Function.update φ s j u = φ u := fun u hu => Function.update_of_ne hu _ _
    have ks : Function.update φ s j s = j := Function.update_self _ _ _
    have c1 : (Finset.univ.filter fun u => Function.update φ s j u = i) =
        (Finset.univ.filter fun u => φ u = i).erase s := by
      ext u
      by_cases hu : u = s
      · subst hu
        simp [hij.symm]
      · simp [k0 u hu, hu]
    have c2 : (Finset.univ.filter fun u => Function.update φ s j u = j) =
        insert s (Finset.univ.filter fun u => φ u = j) := by
      ext u
      by_cases hu : u = s
      · subst hu
        simp
      · simp [k0 u hu, hu]
    have c3 : ∀ l, l ≠ i → l ≠ j → (Finset.univ.filter fun u => Function.update φ s j u = l) =
        (Finset.univ.filter fun u => φ u = l) := by
      intro l hl1 hl2
      ext u
      by_cases hu : u = s
      · subst hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ks]
        rw [show φ s = i from g1]
        exact ⟨fun h => absurd h.symm hl2, fun h => absurd h.symm hl1⟩
      · simp [k0 u hu]
    have c1' : (Finset.univ.filter fun u => Function.update φ s j u = i).card + 1 =
        (Finset.univ.filter fun u => φ u = i).card := by
      rw [c1]
      exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨Finset.mem_univ _, g1⟩)
    have c2' : (Finset.univ.filter fun u => Function.update φ s j u = j).card =
        (Finset.univ.filter fun u => φ u = j).card + 1 := by
      rw [c2]
      refine Finset.card_insert_of_notMem fun h => hij ?_
      rw [← show φ s = i from g1]
      exact (Finset.mem_filter.1 h).2
    obtain ⟨φ', f1, f2, f3⟩ := ih (Function.update φ s j) (by
        intro u v huv
        by_cases hu : u = s
        · have hv : v ≠ s := fun h => huv.ne (hu.trans h.symm)
          rw [hu, ks, k0 v hv]
          rw [hu] at huv
          exact (g2 v huv).symm
        · by_cases hv : v = s
          · rw [hv, ks, k0 u hu]
            rw [hv] at huv
            exact g2 u huv.symm
          · rw [k0 u hu, k0 v hv]
            exact h1 u v huv)
      (fun i j l i' j' l' hl hl' => h2 i j l i' j' l' (by omega) (by omega))
      (fun i j l i' j' l' hl hl' => h2' i j l i' j' l' (by omega) (by omega)) (by
        intro i' j' l hl
        have hne : sp i' j' l ≠ s := fun h => by
          have := h2' i' j' l i j d (by omega) (by omega) h
          omega
        obtain ⟨q1, q2⟩ := h3 i' j' l (by omega)
        refine ⟨by rw [k0 _ hne]; exact q1, fun u hu => ?_⟩
        have hus : u ≠ s := fun h => h2 i' j' l i j d (by omega) (by omega) (by rw [← hs, ← h]; exact hu)
        rw [k0 u hus]
        exact q2 u hu) (by
        have e : ∀ f : Fin N → ℤ, ∑ l, f l = f i + (f j + ∑ l ∈ (Finset.univ.erase i).erase j, f l) := by
          intro f
          rw [Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
            Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [e] at h4 ⊢
        have e2 : ∑ l ∈ (Finset.univ.erase i).erase j,
            |((Finset.univ.filter fun u => Function.update φ s j u = l).card : ℤ) - m| =
            ∑ l ∈ (Finset.univ.erase i).erase j, |((Finset.univ.filter fun u => φ u = l).card : ℤ) - m| := by
          refine Finset.sum_congr rfl fun l hl => ?_
          obtain ⟨l1, l2⟩ := Finset.mem_erase.1 hl
          rw [c3 l (Finset.mem_erase.1 l2).1 l1]
        rw [e2]
        have a1 : |((Finset.univ.filter fun u => φ u = i).card : ℤ) - m| =
          ((Finset.univ.filter fun u => φ u = i).card : ℤ) - m := abs_of_nonneg (by omega)
        have a2 : |((Finset.univ.filter fun u => φ u = j).card : ℤ) - m| =
          -(((Finset.univ.filter fun u => φ u = j).card : ℤ) - m) := abs_of_nonpos (by omega)
        have a3 : |((Finset.univ.filter fun u => Function.update φ s j u = i).card : ℤ) - m| =
          ((Finset.univ.filter fun u => Function.update φ s j u = i).card : ℤ) - m := abs_of_nonneg (by omega)
        have a4 : |((Finset.univ.filter fun u => Function.update φ s j u = j).card : ℤ) - m| =
          -(((Finset.univ.filter fun u => Function.update φ s j u = j).card : ℤ) - m) := abs_of_nonpos (by omega)
        rw [a1, a2] at h4
        rw [a3, a4]
        push_cast at h4 ⊢
        omega)
    refine ⟨φ', fun u hu => ?_, f2, f3⟩
    rw [f1 u hu, k0 u fun h => hsU i j d (by rw [← hs, ← h]; exact hu)]

/-- A homomorphism of minimum energy is balanced up to a constant. -/
theorem core {n N m C cap : ℕ} (F : SimpleGraph (Fin n)) (R : SimpleGraph (Fin N))
    [DecidableRel F.Adj] [DecidableRel R.Adj] (p : Fin n → Fin 4) (g : Fin n → Fin n)
    (Fx X M : Finset (Fin n)) (φ₀ : Fin n → Fin N) (δ e₁ : ℝ) (hδ : 0 < δ) (hn : n = N * m)
    (hN : 0 < N) (hm : 0 < m) (h1 : ∀ v, v ∈ Fx ∨ v ∈ X ∨ v ∈ M) (d1 : Disjoint Fx X)
    (d2 : Disjoint Fx M) (d3 : Disjoint X M)
    (hM : ∀ u ∈ M, ∀ v, F.Adj u v → v ∈ X ∨ (v ∈ M ∧ p u ≠ p v ∧ g u = g v))
    (hgC : ∀ t, (M.filter fun u => g u = t).card ≤ C)
    (hF : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3)
    (hφ₀ : ∀ u v, F.Adj u v → R.Adj (φ₀ u) (φ₀ v))
    (hφX : ∀ i, (X.filter fun u => φ₀ u = i).card ≤ cap)
    (hFx : ∀ i, ((Fx.filter fun u => φ₀ u = i).card : ℝ) ≤ e₁)
    (hcn : ∀ S : Finset (Fin N), S.card ≤ 3 →
      24 / 100 * (N : ℝ) ≤ (Finset.univ.filter fun i => ∀ j ∈ S, R.Adj j i).card)
    (hlow : ∀ y : Fin N → ℝ, ∑ i, y i = 0 → ∃ k : Fin 4 → Fin N,
      (∀ i j, i ≠ j → R.Adj (k i) (k j)) ∧ ∑ j, y (k j) ≤ -(δ * (∑ i, |y i|) / N))
    (b0 : 3 * C < cap) (b1 : 50 * (X.card : ℝ) ≤ N * ((cap : ℝ) - 3 * C))
    (b2 : 4 * e₁ + 16 * cap ≤ δ * m / 8) (b3 : 600 * (X.card : ℝ) ≤ N * (δ * m / 8))
    (b4 : (n : ℝ) ≤ 2 * M.card) :
    ∃ φ : Fin n → Fin N, (∀ u ∈ Fx, φ u = φ₀ u) ∧ (∀ u v, F.Adj u v → R.Adj (φ u) (φ v)) ∧
      ∑ i, |((Finset.univ.filter fun u => φ u = i).card : ℝ) - m| ≤ 256 * (C : ℝ) ^ 2 * N / δ := by
  classical
  let Cfg : Finset (Fin n → Fin N) := Finset.univ.filter fun φ => (∀ u ∈ Fx, φ u = φ₀ u) ∧
    (∀ u v, F.Adj u v → R.Adj (φ u) (φ v)) ∧ ∀ i, (X.filter fun u => φ u = i).card ≤ cap
  obtain ⟨φ, hφ, hmin⟩ := Cfg.exists_min_image
    (fun φ => ∑ i, (((Finset.univ.filter fun u => φ u = i).card : ℝ) - m) ^ 2)
    ⟨φ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ => rfl, hφ₀, hφX⟩⟩
  obtain ⟨-, f1, f2, f3⟩ := Finset.mem_filter.1 hφ
  refine ⟨φ, f1, f2, ?_⟩
  let y : Fin N → ℝ := fun i => ((Finset.univ.filter fun u => φ u = i).card : ℝ) - m
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hnr : (n : ℝ) = N * m := by exact_mod_cast hn
  -- sums over vertices
  have hS : ∀ (D : Finset (Fin n)) (z : Fin N → ℝ),
      ∑ i, z i * ((D.filter fun u => φ u = i).card : ℝ) = ∑ u ∈ D, z (φ u) := by
    intro D z
    rw [← Finset.sum_fiberwise_of_maps_to (s := D) (t := Finset.univ) (g := φ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.1 hu).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  have hS1 : ∀ D : Finset (Fin n), ∑ i, ((D.filter fun u => φ u = i).card : ℝ) = D.card := by
    intro D
    have := hS D fun _ => 1
    simpa using this
  have hy0 : ∑ i, y i = 0 := by
    show ∑ i, (((Finset.univ.filter fun u => φ u = i).card : ℝ) - m) = 0
    rw [Finset.sum_sub_distrib, hS1]
    simp [hnr]
  obtain ⟨S, hSd⟩ : ∃ S, S = ∑ i, |y i| := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hSd]; exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have habs : ∀ (D : Finset (Fin n)) (e : ℝ), (∀ i, ((D.filter fun u => φ u = i).card : ℝ) ≤ e) →
      ∑ u ∈ D, |y (φ u)| ≤ e * S := by
    intro D e he
    rw [← hS D fun i => |y i|, hSd, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (he i) (abs_nonneg _)
  obtain ⟨k, hk, hks⟩ := hlow y hy0
  rw [← hSd] at hks
  let Mt : Fin n → Finset (Fin n) := fun t => M.filter fun u => g u = t
  let Yt : Fin n → Finset (Fin n) := fun t => X.filter fun x => ∃ u ∈ Mt t, F.Adj u x
  have hYc : ∀ t, (Yt t).card ≤ 3 * C := by
    intro t
    have : Yt t ⊆ (Mt t).biUnion fun u => Finset.univ.filter fun v => F.Adj u v := by
      intro x hx
      obtain ⟨-, u, hu, hux⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, hux⟩⟩
    refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ 3 fun u _ => hF u).trans ?_)
    have := hgC t
    show (Mt t).card * 3 ≤ _
    have h' : (Mt t).card ≤ C := this
    omega
  have hYX : ∀ t, Yt t ⊆ X := fun t => Finset.filter_subset _ _
  have hMM : ∀ t, Mt t ⊆ M := fun t => Finset.filter_subset _ _
  have hdis : ∀ t, Disjoint (Mt t) (Yt t) := fun t =>
    Finset.disjoint_of_subset_left (hMM t) (Finset.disjoint_of_subset_right (hYX t) d3.symm)
  -- clusters with room and low value
  let A : Finset (Fin N) := Finset.univ.filter fun i =>
    (X.filter fun u => φ u = i).card + 3 * C ≤ cap ∧ y i ≤ 50 * S / N
  have hAc : ∀ T : Finset (Fin N), T.card ≤ 3 → 0 < (A.filter fun i => ∀ j ∈ T, R.Adj j i).card := by
    intro T hT
    let B1 : Finset (Fin N) := Finset.univ.filter fun i => ¬ (X.filter fun u => φ u = i).card + 3 * C ≤ cap
    let B2 : Finset (Fin N) := Finset.univ.filter fun i => ¬ y i ≤ 50 * S / N
    have k1 : (Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i) ⊆
        (A.filter fun i => ∀ j ∈ T, R.Adj j i) ∪ (B1 ∪ B2) := by
      intro i hi
      by_cases i1 : (X.filter fun u => φ u = i).card + 3 * C ≤ cap
      · by_cases i2 : y i ≤ 50 * S / N
        · exact Finset.mem_union_left _ (Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, i1, i2⟩, (Finset.mem_filter.1 hi).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, i2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, i1⟩))
    have k2 : (((Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i)).card : ℝ) ≤
        (A.filter fun i => ∀ j ∈ T, R.Adj j i).card + (B1.card + B2.card) := by
      exact_mod_cast (Finset.card_le_card k1).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have hc3 : (0 : ℝ) < (cap : ℝ) - 3 * C := by
      have : ((3 * C : ℕ) : ℝ) < cap := by exact_mod_cast b0
      push_cast at this
      linarith
    have k3 : (B1.card : ℝ) ≤ N / 50 := by
      have g1 := Finset.card_nsmul_le_sum B1 (fun i => ((X.filter fun u => φ u = i).card : ℝ))
        ((cap : ℝ) - 3 * C) (by
          intro i hi
          have := (Finset.mem_filter.1 hi).2
          push Not at this
          have : (cap : ℝ) < (X.filter fun u => φ u = i).card + 3 * C := by exact_mod_cast this
          show _ ≤ ((X.filter fun u => φ u = i).card : ℝ)
          linarith)
      rw [nsmul_eq_mul] at g1
      have g2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B1)
        (f := fun i => ((X.filter fun u => φ u = i).card : ℝ)) fun i _ _ => Nat.cast_nonneg _
      rw [hS1 X] at g2
      refine le_of_mul_le_mul_right (a := (cap : ℝ) - 3 * C) ?_ hc3
      linarith
    have k4 : (B2.card : ℝ) ≤ N / 50 := by
      rcases hS0.eq_or_lt with h0 | h0
      · have : B2 = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun i _ => ?_
          rw [not_not]
          have h3 : |y i| ≤ S := by
            rw [hSd]
            exact Finset.single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
          rw [← h0] at h3 ⊢
          have := le_abs_self (y i)
          simp only [mul_zero, zero_div]
          linarith
        rw [this]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
      · have g1 := Finset.card_nsmul_le_sum B2 (fun i => |y i|) (50 * S / N) (by
          intro i hi
          have := (Finset.mem_filter.1 hi).2
          push Not at this
          exact this.le.trans (le_abs_self _))
        rw [nsmul_eq_mul] at g1
        have g2 := g1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B2)
          (f := fun i => |y i|) fun i _ _ => abs_nonneg _)
        rw [← hSd, mul_div_assoc', div_le_iff₀ hN0] at g2
        refine le_of_mul_le_mul_right (a := 50 * S) ?_ (by positivity)
        linarith
    have k5 := hcn T hT
    have : (0 : ℝ) < (A.filter fun i => ∀ j ∈ T, R.Adj j i).card := by linarith
    exact_mod_cast this
  -- one group moves
  have step : ∀ (t : Fin n) (s : Fin 4), ∑ u ∈ Mt t ∪ Yt t, y (φ u) ≤
      ∑ u ∈ Mt t, y (k (p u + s)) + (Yt t).card * (50 * S / N) + 16 * (C : ℝ) ^ 2 := by
    intro t s
    let φa : Fin n → Fin N := fun u => if u ∈ Mt t then k (p u + s) else φ u
    have a1 : ∀ u, u ∈ Mt t → φa u = k (p u + s) := fun u hu => if_pos hu
    have a2 : ∀ u, u ∉ Mt t → φa u = φ u := fun u hu => if_neg hu
    have hx : ∀ u v, u ∈ Mt t → v ∉ Yt t → F.Adj u v → v ∈ Mt t ∧ p u ≠ p v := by
      intro u v hu hv huv
      obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
      rcases hM u u1 v huv with h | ⟨h, h', h''⟩
      · exact absurd (Finset.mem_filter.2 ⟨h, u, hu, huv⟩) hv
      · exact ⟨Finset.mem_filter.2 ⟨h, h''.symm.trans u2⟩, h'⟩
    obtain ⟨φ', q1, q2, q3, -⟩ := gext F R (fun _ => A) ((Yt t).card + 1) 3 (Yt t) (Yt t)ᶜ φa (by
      intro u hu v hv huv
      rw [Finset.mem_compl] at hu hv
      by_cases huM : u ∈ Mt t
      · obtain ⟨v1, v2⟩ := hx u v huM hv huv
        rw [a1 u huM, a1 v v1]
        exact hk _ _ fun h => v2 (add_right_cancel h)
      · by_cases hvM : v ∈ Mt t
        · exact absurd (hx v u hvM hu huv.symm).1 huM
        · rw [a2 u huM, a2 v hvM]
          exact f2 u v huv) disjoint_compl_right
      (fun u _ => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hF u))
      (fun u _ T hT => by
        have := hAc T hT
        nlinarith)
    have q2' : ∀ u v, F.Adj u v → R.Adj (φ' u) (φ' v) := fun u v huv =>
      q2 u (by simp [Finset.mem_union, em']) v (by simp [Finset.mem_union, em']) huv
    have q4 : ∀ u, u ∉ Mt t ∪ Yt t → φ' u = φ u := by
      intro u hu
      rw [Finset.mem_union, not_or] at hu
      rw [q1 u hu.2, a2 u hu.1]
    have q5 : ∀ u ∈ Mt t, φ' u = k (p u + s) := by
      intro u hu
      rw [q1 u (Finset.disjoint_left.1 (hdis t) hu), a1 u hu]
    have hφ' : φ' ∈ Cfg := by
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, q2', ?_⟩
      · intro u hu
        rw [q4 u ?_, f1 u hu]
        rw [Finset.mem_union, not_or]
        exact ⟨fun h => Finset.disjoint_left.1 d2 hu (hMM t h),
          fun h => Finset.disjoint_left.1 d1 hu (hYX t h)⟩
      · intro i
        have hsub : (X.filter fun u => φ' u = i) ⊆
            (X.filter fun u => φ u = i) ∪ ((Yt t).filter fun u => φ' u = i) := by
          intro x hx
          obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
          by_cases hxY : x ∈ Yt t
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxY, x2⟩)
          · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨x1, ?_⟩)
            rw [← q4 x ?_]
            · exact x2
            · rw [Finset.mem_union, not_or]
              exact ⟨fun h => Finset.disjoint_left.1 d3 x1 (hMM t h), hxY⟩
        have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        rcases ((Yt t).filter fun u => φ' u = i).eq_empty_or_nonempty with h | ⟨x, hx⟩
        · rw [h, Finset.card_empty] at hc
          exact hc.trans (f3 i)
        · obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
          have h3 := (Finset.mem_filter.1 (q3 x x1)).2.1
          rw [x2] at h3
          have h4 := (Finset.card_filter_le (Yt t) fun u => φ' u = i).trans (hYc t)
          omega
    have en := energy φ φ' (Mt t ∪ Yt t) m q4 y (fun i => rfl) (hmin φ' hφ')
    rw [Finset.sum_union (hdis t) (f := fun u => y (φ' u))] at en
    have e1 : ∑ u ∈ Mt t, y (φ' u) = ∑ u ∈ Mt t, y (k (p u + s)) :=
      Finset.sum_congr rfl fun u hu => by rw [q5 u hu]
    have e2 : ∑ u ∈ Yt t, y (φ' u) ≤ (Yt t).card * (50 * S / N) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun u hu => (Finset.mem_filter.1 (q3 u hu)).2.2
    have e3 : ((Mt t ∪ Yt t).card : ℝ) ≤ 4 * C := by
      have h1 := Finset.card_union_le (Mt t) (Yt t)
      have h2 : (Mt t).card ≤ C := hgC t
      have h3 := hYc t
      exact_mod_cast (show (Mt t ∪ Yt t).card ≤ 4 * C by omega)
    have e4 : ((Mt t ∪ Yt t).card : ℝ) ^ 2 ≤ (4 * C) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) e3 2
    rw [e1] at en
    linarith
  have step4 : ∀ t : Fin n, 4 * ∑ u ∈ Mt t ∪ Yt t, y (φ u) ≤
      (Mt t).card * (-(δ * S / N)) + 4 * ((Yt t).card * (50 * S / N)) + 64 * (C : ℝ) ^ 2 := by
    intro t
    have h := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin 4))) => step t s
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h2 : ∑ u ∈ Mt t, ∑ s, y (k (p u + s)) ≤ (Mt t).card * (-(δ * S / N)) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun u _ => ?_
      exact (Equiv.sum_comp (Equiv.addLeft (p u)) fun j => y (k j)).le.trans hks
    rw [Finset.sum_comm] at h2
    rw [← Finset.mul_sum] at h
    push_cast at h
    linarith
  -- sum over groups
  have t1 := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin n))) => step4 t
  have t2 : ∀ t, ∑ u ∈ Mt t ∪ Yt t, y (φ u) = ∑ u ∈ Mt t, y (φ u) + ∑ u ∈ Yt t, y (φ u) := fun t =>
    Finset.sum_union (hdis t)
  simp only [t2, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at t1
  have t3 : ∑ t, ∑ u ∈ Mt t, y (φ u) = ∑ u ∈ M, y (φ u) :=
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have t4 : ∑ t, ((Mt t).card : ℝ) = M.card := by
    have := Finset.card_eq_sum_card_fiberwise (s := M) (t := Finset.univ) (f := g) fun _ _ => Finset.mem_univ _
    exact_mod_cast this.symm
  have t5 : ∀ z : Fin n → ℝ, (∀ x, 0 ≤ z x) → ∑ t, ∑ x ∈ Yt t, z x ≤ 3 * ∑ x ∈ X, z x := by
    intro z hz
    have e1 : ∀ t, ∑ x ∈ Yt t, z x = ∑ x ∈ X, if ∃ u ∈ Mt t, F.Adj u x then z x else 0 := fun t =>
      Finset.sum_filter _ _
    simp only [e1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hz x)
    have : (Finset.univ.filter fun t => ∃ u ∈ Mt t, F.Adj u x) ⊆
        (Finset.univ.filter fun v => F.Adj x v).image g := by
      intro t ht
      obtain ⟨u, hu, hux⟩ := (Finset.mem_filter.1 ht).2
      exact Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hux.symm⟩,
        (Finset.mem_filter.1 hu).2⟩
    exact_mod_cast (Finset.card_le_card this).trans (Finset.card_image_le.trans (hF x))
  have t6 : ∑ t, ((Yt t).card : ℝ) ≤ 3 * X.card := by
    have := t5 (fun _ => 1) fun _ => zero_le_one
    simpa using this
  have cX := habs X cap fun i => by exact_mod_cast f3 i
  have cF := habs Fx e₁ fun i => by
    rw [show (Fx.filter fun u => φ u = i) = Fx.filter fun u => φ₀ u = i from
      Finset.filter_congr fun u hu => by rw [f1 u hu]]
    exact hFx i
  have t7 : -(3 * (cap * S)) ≤ ∑ t, ∑ u ∈ Yt t, y (φ u) := by
    have h1 := t5 (fun x => |y (φ x)|) fun _ => abs_nonneg _
    have h2 : -∑ t, ∑ u ∈ Yt t, |y (φ u)| ≤ ∑ t, ∑ u ∈ Yt t, y (φ u) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun u _ => neg_abs_le _
    linarith
  have t8 : 0 ≤ ∑ u, y (φ u) := by
    rw [← hS Finset.univ y]
    have h1 : ∀ i, y i * ((Finset.univ.filter fun u => φ u = i).card : ℝ) = y i ^ 2 + m * y i := by
      intro i
      show y i * _ = (((Finset.univ.filter fun u => φ u = i).card : ℝ) - m) ^ 2 +
        m * (((Finset.univ.filter fun u => φ u = i).card : ℝ) - m)
      show (((Finset.univ.filter fun u => φ u = i).card : ℝ) - m) * _ = _
      ring
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hy0, mul_zero, add_zero]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have t9 : ∑ u, y (φ u) = ∑ u ∈ Fx, y (φ u) + (∑ u ∈ X, y (φ u) + ∑ u ∈ M, y (φ u)) := by
    rw [← Finset.sum_union d3, ← Finset.sum_union (Finset.disjoint_union_right.2 ⟨d1, d2⟩)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simpa using h1 v
  have t10 : ∑ u ∈ X, y (φ u) ≤ cap * S := (Finset.sum_le_sum fun u _ => le_abs_self _).trans cX
  have t11 : ∑ u ∈ Fx, y (φ u) ≤ e₁ * S := (Finset.sum_le_sum fun u _ => le_abs_self _).trans cF
  rw [t3, t4] at t1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at t1
  obtain ⟨w, hw⟩ : ∃ w, w = S / N := ⟨_, rfl⟩
  have hwS : w * N = S := by rw [hw]; field_simp
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have w1 : δ * S / N = δ * w := by rw [hw]; ring
  have w2 : 50 * S / N = 50 * w := by rw [hw]; ring
  rw [w1, w2] at t1
  have w3 : (∑ t, ((Yt t).card : ℝ)) * (50 * w) ≤ 3 * X.card * (50 * w) :=
    mul_le_mul_of_nonneg_right t6 (by positivity)
  have w4 : 600 * (X.card : ℝ) * w ≤ N * (δ * m / 8) * w := mul_le_mul_of_nonneg_right b3 hw0
  have w5 : (4 * e₁ + 16 * cap) * S ≤ δ * m / 8 * S := mul_le_mul_of_nonneg_right b2 hS0
  have w6 : (n : ℝ) * (δ * w) ≤ 2 * M.card * (δ * w) := mul_le_mul_of_nonneg_right b4 (by positivity)
  have w7 : (n : ℝ) * (δ * w) = δ * m * S := by rw [hnr, ← hwS]; ring
  have w8 : N * (δ * m / 8) * w = δ * m / 8 * S := by rw [← hwS]; ring
  have w9 : δ * m * S ≤ 256 * (C : ℝ) ^ 2 * N * m := by
    rw [w7] at w6
    rw [w8] at w4
    have : (n : ℝ) * (64 * (C : ℝ) ^ 2) = 64 * (C : ℝ) ^ 2 * N * m := by rw [hnr]; ring
    linarith
  show ∑ i, |y i| ≤ _
  rw [← hSd, le_div_iff₀ hδ]
  refine le_of_mul_le_mul_right (a := (m : ℝ)) ?_ hm0
  linarith

set_option maxHeartbeats 1000000 in
theorem few : Few := by
  classical
  intro γ hγ hγ'
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = γ ^ 3 / (4 * 10 ^ 6) := ⟨_, rfl⟩
  have pa₀ : 0 < a₀ := by rw [ha₀]; positivity
  have hκ : γ ^ 3 / 10 ^ 6 = 4 * a₀ := by rw [ha₀]; ring
  have hγ3 : γ ^ 3 ≤ (1 / 8) ^ 2 * γ := by
    have h1 : γ ^ 2 ≤ (1 / 8) ^ 2 := pow_le_pow_left₀ hγ.le hγ' 2
    have h2 := mul_le_mul_of_nonneg_right h1 hγ.le
    calc γ ^ 3 = γ ^ 2 * γ := by ring
      _ ≤ _ := h2
  have ha₀1 : a₀ ≤ γ / 1000 := by rw [ha₀]; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = a₀ / 4 := ⟨_, rfl⟩
  have pδ : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 / 1000 := by rw [hδ]; linarith
  obtain ⟨a, haδ⟩ : ∃ a, a = δ / 10 ^ 6 := ⟨_, rfl⟩
  have pa : 0 < a := by rw [haδ]; positivity
  refine ⟨a, pa, fun r₀ C => ?_⟩
  obtain ⟨L₀, hL₀⟩ := exists_nat_ge (256 * (C : ℝ) ^ 2 * r₀ / δ + 1)
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge (600 * (3 * C + 1) / δ + (r₀ : ℝ) ^ 2 * L₀ * C / a + 2 * C * r₀ * L₀ + 1)
  refine ⟨m₁, ?_⟩
  intro n N r m hn hN hNr hm F R U X φ₀ p g hF' hRd hRs hU hUl hXc hgood hgC'
  have hF : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3 := fun u => by
    rw [← ncF]; exact hF' u
  have hUl' : ∀ i, ((U.filter fun u => φ₀ u = i).card : ℝ) ≤ a * m := fun i => by
    have := hUl i
    rw [ncF] at this
    refine le_trans (le_of_eq ?_) this
    congr 2
    ext u
    simp
  -- numbers
  have hr : 0 < r := by
    by_contra h
    have h0 : r = 0 := by omega
    obtain ⟨i, hi, -⟩ := hRs ∅ (by rw [h0]; simp)
    exact absurd hi (Finset.notMem_empty i)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hN0' : 0 < N := by omega
  have hN4 : (N : ℝ) = 4 * r := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNr' : (N : ℝ) ≤ r₀ := by exact_mod_cast hNr
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
  have hr₀0 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hmm : (m₁ : ℝ) ≤ m := by exact_mod_cast hm
  have q1 : 0 ≤ 600 * (3 * (C : ℝ) + 1) / δ := by positivity
  have q2 : 0 ≤ (r₀ : ℝ) ^ 2 * L₀ * C / a := by positivity
  have q3 : 0 ≤ 2 * (C : ℝ) * r₀ * L₀ := by positivity
  have hm1 : 600 * (3 * (C : ℝ) + 1) ≤ δ * m := by
    have : 600 * (3 * (C : ℝ) + 1) / δ ≤ m := by linarith
    rw [div_le_iff₀ pδ] at this
    linarith
  have hm2 : (r₀ : ℝ) ^ 2 * L₀ * C ≤ a * m := by
    have : (r₀ : ℝ) ^ 2 * L₀ * C / a ≤ m := by linarith
    rw [div_le_iff₀ pa] at this
    linarith
  have hm3 : 2 * (C : ℝ) * r₀ * L₀ ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hm0' : 0 < m := by exact_mod_cast hm0
  have hL1 : 256 * (C : ℝ) ^ 2 * N / δ ≤ L₀ := by
    have : 256 * (C : ℝ) ^ 2 * N / δ ≤ 256 * (C : ℝ) ^ 2 * r₀ / δ := by gcongr
    linarith
  have hL2 : 0 < L₀ := by
    have : 0 ≤ 256 * (C : ℝ) ^ 2 * r₀ / δ := by positivity
    have : (0 : ℝ) < L₀ := by linarith
    exact_mod_cast this
  have hnr : (n : ℝ) = N * m := by exact_mod_cast hn
  have ham : 0 < a * m := by positivity
  have hsp : (N : ℝ) ^ 2 * L₀ * C ≤ a * m := by
    refine le_trans ?_ hm2
    gcongr
  -- common neighbors
  have hcn' : ∀ T : Finset (Fin N), T.card ≤ 3 →
      (1 - 12 * a₀) * (r : ℝ) ≤ (Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i).card := by
    intro T hT
    have hnR : ∀ j, ((Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) ≤ (1 + 4 * a₀) * r := by
      intro j
      have k1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => R.Adj j i)
      rw [Finset.card_univ, Fintype.card_fin] at k1
      have k2 : ((Finset.univ.filter fun i => R.Adj j i).card : ℝ) +
        (Finset.univ.filter fun i => ¬ R.Adj j i).card = N := by exact_mod_cast k1
      have k3 := hRd j
      rw [ncF, hκ] at k3
      linarith
    have k1 : (Finset.univ : Finset (Fin N)) ⊆ (Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i) ∪
        T.biUnion fun j => Finset.univ.filter fun i => ¬ R.Adj j i := by
      intro i _
      by_cases hi' : ∀ j ∈ T, R.Adj j i
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
      · push Not at hi'
        obtain ⟨j, hj, hj'⟩ := hi'
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩⟩)
    have k2 := (Finset.card_le_card k1).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ, Fintype.card_fin] at k2
    have k3 : (N : ℝ) ≤ (Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i).card +
      (T.biUnion fun j => Finset.univ.filter fun i => ¬ R.Adj j i).card := by exact_mod_cast k2
    have g1 : ((T.biUnion fun j => Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) ≤
        ∑ j ∈ T, ((Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have g2 := Finset.sum_le_card_nsmul T _ _ fun j _ => hnR j
    rw [nsmul_eq_mul] at g2
    have g3 : (T.card : ℝ) ≤ 3 := by exact_mod_cast hT
    have g4 := mul_le_mul_of_nonneg_right g3 (show 0 ≤ (1 + 4 * a₀) * (r : ℝ) by positivity)
    linarith
  have hcn : ∀ T : Finset (Fin N), T.card ≤ 3 →
      24 / 100 * (N : ℝ) ≤ (Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i).card := by
    intro T hT
    refine le_trans ?_ (hcn' T hT)
    have := mul_le_mul_of_nonneg_right (show 12 * a₀ ≤ 1 / 100 by linarith) hr0.le
    linarith
  -- cliques that allow a move
  have hkk : ∀ i j : Fin N, ∃ k : Fin 4 → Fin N, (∀ u v, u ≠ v → R.Adj (k u) (k v)) ∧ k 0 = i ∧
      ∀ u, u ≠ 0 → R.Adj (k u) j := by
    intro i j
    obtain ⟨x, hx⟩ : (Finset.univ.filter fun l => ∀ t ∈ ({i, j} : Finset (Fin N)), R.Adj t l).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := hcn {i, j} (Finset.card_le_two.trans (by norm_num))
      have : (0 : ℝ) < (Finset.univ.filter fun l => ∀ t ∈ ({i, j} : Finset (Fin N)), R.Adj t l).card := by
        linarith
      exact_mod_cast this
    obtain ⟨y, hy, z, hz, hyz⟩ := hRs (Finset.univ.filter fun l => ∀ t ∈ ({i, j, x} : Finset (Fin N)), R.Adj t l) (by
      refine le_trans ?_ (hcn' {i, j, x} Finset.card_le_three)
      exact mul_le_mul_of_nonneg_right (by linarith) hr0.le)
    have hx := (Finset.mem_filter.1 hx).2
    have hy := (Finset.mem_filter.1 hy).2
    have hz := (Finset.mem_filter.1 hz).2
    have x1 := hx i (by simp)
    have x2 := hx j (by simp)
    have y1 := hy i (by simp)
    have y2 := hy j (by simp)
    have y3 := hy x (by simp)
    have z1 := hz i (by simp)
    have z2 := hz j (by simp)
    have z3 := hz x (by simp)
    refine ⟨![i, x, y, z], ?_, rfl, ?_⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | assumption | (apply SimpleGraph.Adj.symm; assumption)
    · intro u hu
      fin_cases u
      · exact absurd rfl hu
      · exact x2.symm
      · exact y2.symm
      · exact z2.symm
  choose kk kk1 kk2 kk3 using hkk
  have i0 : Fin N := ⟨0, hN0'⟩
  -- parts of the guest
  obtain ⟨X', hX'⟩ : ∃ X' : Finset (Fin n), ∀ v, v ∈ X' ↔ v ∉ U ∧ (v ∈ X ∨ ∃ u ∈ U, F.Adj u v) :=
    ⟨Finset.univ.filter fun v => v ∉ U ∧ (v ∈ X ∨ ∃ u ∈ U, F.Adj u v), fun v => by simp⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : Finset (Fin n), ∀ v, v ∈ M₁ ↔ v ∉ U ∧ v ∉ X' :=
    ⟨Finset.univ.filter fun v => v ∉ U ∧ v ∉ X', fun v => by simp⟩
  have hMX : ∀ v ∈ M₁, v ∉ U ∪ X := by
    intro v hv h
    obtain ⟨v1, v2⟩ := (hM₁ v).1 hv
    rcases Finset.mem_union.1 h with h | h
    · exact v1 h
    · exact v2 ((hX' v).2 ⟨v1, Or.inl h⟩)
  have hMa : ∀ u ∈ M₁, ∀ v, F.Adj u v → v ∈ X' ∨ (v ∈ M₁ ∧ p u ≠ p v ∧ g u = g v) := by
    intro u hu v huv
    by_cases hv : v ∈ X'
    · exact Or.inl hv
    · have hvU : v ∉ U := fun h => ((hM₁ u).1 hu).2 ((hX' u).2 ⟨((hM₁ u).1 hu).1, Or.inr ⟨v, h, huv.symm⟩⟩)
      have hvM := (hM₁ v).2 ⟨hvU, hv⟩
      exact Or.inr ⟨hvM, hgood u (hMX u hu) v (hMX v hvM) huv⟩
  have hgC : ∀ t, (M₁.filter fun u => g u = t).card ≤ C := by
    intro t
    have := hgC' t
    rw [ncF] at this
    refine le_trans (Finset.card_le_card fun v hv => ?_) this
    obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hMX v v1, v2⟩
  have hUc : (U.card : ℝ) ≤ a * n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := U) (t := Finset.univ) (f := φ₀) fun _ _ => Finset.mem_univ _
    have h2 : (U.card : ℝ) = ∑ i, ((U.filter fun u => φ₀ u = i).card : ℝ) := by exact_mod_cast h1
    have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i (_ : i ∈ Finset.univ) => hUl' i
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← h2] at h3
    rw [hnr]
    linarith
  have hX'c : (X'.card : ℝ) ≤ 4 * (a * n) := by
    have h1 : X' ⊆ X ∪ U.biUnion fun u => Finset.univ.filter fun v => F.Adj u v := by
      intro v hv
      rcases ((hX' v).1 hv).2 with h | ⟨u, hu, huv⟩
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩⟩)
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ 3 fun u _ => hF u) _))
    have h3 : (X'.card : ℝ) ≤ X.card + U.card * 3 := by exact_mod_cast h2
    linarith
  have hM₁c : (n : ℝ) ≤ M₁.card + 5 * (a * n) := by
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ M₁ ∪ (U ∪ X') := by
      intro v _
      by_cases h : v ∈ M₁
      · exact Finset.mem_union_left _ h
      · refine Finset.mem_union_right _ ?_
        rw [hM₁, not_and_or, not_not, not_not] at h
        exact Finset.mem_union.2 h
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have h3 : (n : ℝ) ≤ M₁.card + (U.card + X'.card) := by exact_mod_cast h2
    linarith
  have hn0 : (0 : ℝ) < n := by rw [hnr]; positivity
  have han : a * n ≤ 1 / 1000 * n := mul_le_mul_of_nonneg_right (by rw [haδ]; linarith) hn0.le
  -- spare groups
  let cand : Finset (Fin n) := M₁.filter fun u => ∀ v, F.Adj u v → v ∈ M₁
  have hcand : (n : ℝ) / 2 ≤ cand.card := by
    have h1 : M₁ ⊆ cand ∪ X'.biUnion fun u => Finset.univ.filter fun v => F.Adj u v := by
      intro v hv
      by_cases h : ∀ w, F.Adj v w → w ∈ M₁
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, h⟩)
      · push Not at h
        obtain ⟨w, hw, hw'⟩ := h
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw.symm⟩⟩)
        exact (hMa v hv w hw).resolve_right fun h => hw' h.1
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ 3 fun u _ => hF u) _))
    have h3 : (M₁.card : ℝ) ≤ cand.card + X'.card * 3 := by exact_mod_cast h2
    linarith
  have hlab : N * (N * L₀) ≤ (cand.image g).card := by
    have h1 := Finset.card_le_mul_card_image (f := g) cand C fun t _ =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hgC t)
    have h2 : (cand.card : ℝ) ≤ C * (cand.image g).card := by exact_mod_cast h1
    have h3 : 2 * (C : ℝ) * N * L₀ ≤ m := le_trans (by gcongr) hm3
    have h4 := mul_le_mul_of_nonneg_left h3 hN0.le
    have hCp : (0 : ℝ) < C := by
      rcases hC0.eq_or_lt with h | h
      · rw [← h, zero_mul] at h2
        linarith
      · exact h
    have h5 : (N : ℝ) * (N * L₀) ≤ (cand.image g).card := by
      refine le_of_mul_le_mul_left (a := (C : ℝ)) ?_ hCp
      rw [hnr] at hcand
      linarith
    exact_mod_cast h5
  obtain ⟨e⟩ : Nonempty (Fin N × Fin N × Fin L₀ ↪ {t // t ∈ cand.image g}) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
      exact hlab)
  have hvv : ∀ q, ∃ v ∈ cand, g v = (e q).1 := fun q => Finset.mem_image.1 (e q).2
  choose vv vv1 vv2 using hvv
  have vvi : ∀ q q', g (vv q) = g (vv q') → q = q' := fun q q' h =>
    e.injective (Subtype.ext (by rw [← vv2, ← vv2, h]))
  have vvM : ∀ q, vv q ∈ M₁ := fun q => (Finset.mem_filter.1 (vv1 q)).1
  have vvn : ∀ q u, F.Adj (vv q) u → u ∈ M₁ := fun q => (Finset.mem_filter.1 (vv1 q)).2
  let φs : Fin n → Fin N := fun u => if h : ∃ q, g (vv q) = g u then
    kk h.choose.1 h.choose.2.1 (p u - p (vv h.choose)) else kk i0 i0 (p u)
  have s1 : ∀ q u, g (vv q) = g u → φs u = kk q.1 q.2.1 (p u - p (vv q)) := by
    intro q u h
    have hh : ∃ q, g (vv q) = g u := ⟨q, h⟩
    have e1 : hh.choose = q := vvi _ _ (hh.choose_spec.trans h.symm)
    simp only [φs, dif_pos hh]
    rw [e1]
  have s2 : ∀ u v, p u ≠ p v → g u = g v → R.Adj (φs u) (φs v) := by
    intro u v h h'
    by_cases hq : ∃ q, g (vv q) = g u
    · obtain ⟨q, hq⟩ := hq
      rw [s1 q u hq, s1 q v (hq.trans h')]
      exact kk1 _ _ _ _ fun h2 => h (sub_left_injective h2)
    · have hq' : ¬ ∃ q, g (vv q) = g v := by rw [← h']; exact hq
      simp only [φs, dif_neg hq, dif_neg hq']
      exact kk1 _ _ _ _ h
  -- first homomorphism
  obtain ⟨cap, hcap⟩ : ∃ cap : ℕ, cap = ⌊δ * (m : ℝ) / 300⌋₊ := ⟨_, rfl⟩
  have hcap1 : (cap : ℝ) ≤ δ * m / 300 := by rw [hcap]; exact Nat.floor_le (by positivity)
  have hcap2 : δ * m / 300 - 1 ≤ cap := by
    have := Nat.lt_floor_add_one (δ * (m : ℝ) / 300)
    rw [← hcap] at this
    linarith
  have hcap3 : δ * m / 600 ≤ (cap : ℝ) - 3 * C := by linarith
  have hX'2 : (X'.card : ℝ) ≤ N * (4 * (δ / 10 ^ 6 * m)) := by
    rw [hnr, haδ] at hX'c
    linarith
  have hδm : 0 < δ * m := by positivity
  let φ₁ : Fin n → Fin N := fun u => if u ∈ U then φ₀ u else φs u
  obtain ⟨φ₂, w1, w2, -, w4⟩ := gext F R (fun _ => Finset.univ) cap 3 X' X'ᶜ φ₁ (by
      intro u hu v hv huv
      rw [Finset.mem_compl] at hu hv
      by_cases huU : u ∈ U
      · have hvU : v ∈ U := by
          by_contra h
          exact hv ((hX' v).2 ⟨h, Or.inr ⟨u, huU, huv⟩⟩)
        simp only [φ₁, if_pos huU, if_pos hvU]
        exact hU u huU v hvU huv
      · have hvU : v ∉ U := fun h => hu ((hX' u).2 ⟨huU, Or.inr ⟨v, h, huv.symm⟩⟩)
        simp only [φ₁, if_neg huU, if_neg hvU]
        obtain ⟨-, h1, h2⟩ := (hMa u ((hM₁ u).2 ⟨huU, hu⟩) v huv).resolve_left hv
        exact s2 u v h1 h2) disjoint_compl_right
    (fun u _ => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hF u))
    (fun u _ T hT => by
      have h1 := hcn T hT
      have h2 := mul_le_mul (show δ * m / 600 ≤ cap by linarith) h1 (by positivity) (Nat.cast_nonneg _)
      have h3 : 0 < N * (δ * m) := by positivity
      have : (X'.card : ℝ) < cap * (Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i).card := by linarith
      exact_mod_cast this)
  have w2' : ∀ u v, F.Adj u v → R.Adj (φ₂ u) (φ₂ v) := fun u v huv =>
    w2 u (by simp [Finset.mem_union, em']) v (by simp [Finset.mem_union, em']) huv
  have wU : ∀ u ∈ U, φ₂ u = φ₀ u := by
    intro u hu
    rw [w1 u fun h => ((hX' u).1 h).1 hu]
    exact if_pos hu
  have wM : ∀ u ∈ M₁, φ₂ u = φs u := by
    intro u hu
    rw [w1 u ((hM₁ u).1 hu).2]
    exact if_neg ((hM₁ u).1 hu).1
  -- minimum energy
  let Sp : Finset (Fin n) := M₁.filter fun u => ∃ q, g (vv q) = g u
  let M : Finset (Fin n) := M₁.filter fun u => ¬ ∃ q, g (vv q) = g u
  have hSpc : (Sp.card : ℝ) ≤ a * m := by
    have h1 : Sp ⊆ (Finset.univ : Finset (Fin N × Fin N × Fin L₀)).biUnion fun q =>
        M₁.filter fun u => g u = g (vv q) := by
      intro u hu
      obtain ⟨u1, q, hq⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _, Finset.mem_filter.2 ⟨u1, hq.symm⟩⟩
    have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ C fun q _ => hgC _)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2
    have h3 : (Sp.card : ℝ) ≤ N * (N * L₀) * C := by exact_mod_cast h2
    linarith
  have hMc : (n : ℝ) ≤ 2 * M.card := by
    have h1 : Sp.card + M.card = M₁.card := Finset.card_filter_add_card_filter_not _
    have h2 : (Sp.card : ℝ) + M.card = M₁.card := by exact_mod_cast h1
    have h3 : a * m ≤ a * n := by
      refine mul_le_mul_of_nonneg_left ?_ pa.le
      rw [hnr]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN0'
      have := mul_le_mul_of_nonneg_right this hm0.le
      linarith
    linarith
  obtain ⟨φ₃, x1, x2, x3⟩ := core (C := C) (cap := cap) F R p g (U ∪ Sp) X' M φ₂ δ (2 * (a * m)) pδ hn hN0' hm0'
    (by
      intro v
      by_cases h1 : v ∈ U
      · exact Or.inl (Finset.mem_union_left _ h1)
      by_cases h2 : v ∈ X'
      · exact Or.inr (Or.inl h2)
      have h3 := (hM₁ v).2 ⟨h1, h2⟩
      by_cases h4 : ∃ q, g (vv q) = g v
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h3, h4⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨h3, h4⟩)))
    (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      rcases Finset.mem_union.1 hv with h | h
      · exact ((hX' v).1 hv').1 h
      · exact ((hM₁ v).1 (Finset.mem_filter.1 h).1).2 hv')
    (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv'
      rcases Finset.mem_union.1 hv with h | h
      · exact ((hM₁ v).1 v1).1 h
      · exact v2 (Finset.mem_filter.1 h).2)
    (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      exact ((hM₁ v).1 (Finset.mem_filter.1 hv').1).2 hv)
    (by
      intro u hu v huv
      obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
      rcases hMa u u1 v huv with h | ⟨h, h', h''⟩
      · exact Or.inl h
      · exact Or.inr ⟨Finset.mem_filter.2 ⟨h, by rw [← h'']; exact u2⟩, h', h''⟩)
    (fun t => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hgC t))
    hF w2' w4
    (by
      intro i
      have h1 : ((U ∪ Sp).filter fun u => φ₂ u = i) ⊆ (U.filter fun u => φ₀ u = i) ∪ Sp := by
        intro u hu
        obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
        rcases Finset.mem_union.1 u1 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h, by rw [← wU u h]; exact u2⟩)
        · exact Finset.mem_union_right _ h
      have h2 : (((U ∪ Sp).filter fun u => φ₂ u = i).card : ℝ) ≤ (U.filter fun u => φ₀ u = i).card + Sp.card := by
        exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      linarith [hUl' i])
    hcn
    (fun y hy => by
      have := lowK R a₀ (γ / 16) pa₀ (by positivity) (by linarith) (by
          rw [ha₀]
          have : 0 < γ ^ 3 := by positivity
          have e1 : (γ / 16) ^ 3 / 100 = γ ^ 3 / 409600 := by ring
          rw [e1]
          linarith) hN0' (by
          intro i
          have := hRd i
          rw [ncF, hκ] at this
          rw [hN4]
          linarith) (by
          intro S hS
          refine hRs S (le_trans ?_ hS)
          rw [hN4]
          have := mul_le_mul_of_nonneg_right ha₀1 hr0.le
          have : 0 < γ * r := by positivity
          linarith) ⟨kk i0 i0, kk1 i0 i0⟩ y hy
      rw [hδ]
      exact this)
    (by
      have : ((3 * C : ℕ) : ℝ) < cap := by push_cast; linarith
      exact_mod_cast this)
    (by
      have := mul_le_mul_of_nonneg_left hcap3 hN0.le
      have h3 : 0 < N * (δ * m) := by positivity
      linarith)
    (by
      have : a * m = δ * m / 10 ^ 6 := by rw [haδ]; ring
      rw [this]
      linarith)
    (by
      have h3 : 0 < N * (δ * m) := by positivity
      linarith)
    hMc
  -- exact balance
  have y1 : ∀ q u, u ∈ M₁ → g (vv q) = g u → φ₃ u = kk q.1 q.2.1 (p u - p (vv q)) := by
    intro q u hu h
    rw [x1 u (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, q, h⟩)), wM u hu, s1 q u h]
  have y2 : ∀ q u, F.Adj (vv q) u → p (vv q) ≠ p u ∧ g (vv q) = g u := by
    intro q u h
    exact ((hMa _ (vvM q) u h).resolve_left fun h' => ((hM₁ u).1 (vvn q u h)).2 h').2
  obtain ⟨φ₄, z1, z2, z3⟩ := finish F R hn U
    (fun i j l => vv (i, j, if h : l < L₀ then ⟨l, h⟩ else ⟨0, hL2⟩))
    (fun i j l => ((hM₁ _).1 (vvM _)).1) L₀ φ₃ x2
    (by
      intro i j l i' j' l' _ _ h
      have := vvi _ _ (y2 _ _ h).2
      rw [this] at h
      exact h.ne rfl)
    (by
      intro i j l i' j' l' hl hl' h
      have := vvi _ _ (congrArg g h)
      simp only [dif_pos hl, dif_pos hl', Prod.mk.injEq, Fin.mk.injEq] at this
      exact this.2.2)
    (by
      intro i j l _
      constructor
      · rw [y1 _ _ (vvM _) rfl, sub_self, kk2]
      · intro u hu
        obtain ⟨u1, u2⟩ := y2 _ _ hu
        rw [y1 _ u (vvn _ u hu) u2]
        exact kk3 _ _ _ (sub_ne_zero.2 u1.symm))
    (by
      have h1 := x3.trans hL1
      have h2 : ((∑ i, |((Finset.univ.filter fun u => φ₃ u = i).card : ℤ) - m| : ℤ) : ℝ) ≤ (2 * L₀ : ℤ) := by
        push_cast
        linarith
      exact_mod_cast h2)
  refine ⟨φ₄, fun u hu => ?_, z2, fun i => ?_⟩
  · rw [z1 u hu, x1 u (Finset.mem_union_left _ hu), wU u hu]
  · rw [ncF]
    exact z3 i

end PartB

namespace PartC
theorem ncF {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

set_option maxHeartbeats 1000000 in
theorem three : Three := by
  classical
  intro γ hγ hγ'
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro N r hr hN R hRd _ W hW
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hN4 : (N : ℝ) = 4 * r := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hγ3 : γ ^ 3 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ hγ.le hγ' 3
    norm_num at this
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 + 1 / 10 ^ 8) * r := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  -- number of vertices that are not adjacent
  have nn : ∀ j, ((Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) ≤ ρ := by
    intro j
    have k1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => R.Adj j i)
    rw [Finset.card_univ, Fintype.card_fin] at k1
    have k2 : ((Finset.univ.filter fun i => R.Adj j i).card : ℝ) +
      (Finset.univ.filter fun i => ¬ R.Adj j i).card = N := by exact_mod_cast k1
    have k3 := hRd j
    rw [ncF] at k3
    have k4 := mul_le_mul_of_nonneg_right hγ3 hr0.le
    rw [hρ]
    linarith
  have nn' : ∀ j, ((Finset.univ.filter fun i => ¬ R.Adj i j).card : ℝ) ≤ ρ := fun j => by
    have : (Finset.univ.filter fun i => ¬ R.Adj i j) = Finset.univ.filter fun i => ¬ R.Adj j i := by
      ext i; simp [R.adj_comm]
    rw [this]; exact nn j
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin N), M = Wᶜ := ⟨_, rfl⟩
  have hMc : (M.card : ℝ) = N - W.card := by
    have := Finset.card_add_card_compl W
    rw [Fintype.card_fin, ← hM] at this
    have : (W.card : ℝ) + M.card = N := by exact_mod_cast this
    linarith
  have hW0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  let b : Fin N → Fin N → Fin N → Prop := fun i j l => ∀ x ∈ M, R.Adj i x → R.Adj j x → ¬ R.Adj l x
  let c : Fin N → Fin N → ℝ := fun i j => ((Finset.univ.filter fun l => b i j l).card : ℝ)
  have hcount : ({q : Fin N × Fin N × Fin N | ∀ x, R.Adj q.1 x → R.Adj q.2.1 x → R.Adj q.2.2 x →
      x ∈ W}.ncard : ℝ) = ∑ i, ∑ j, c i j := by
    rw [ncF, Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c]
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    refine if_congr ?_ rfl rfl
    simp only [b, hM, Finset.mem_compl]
    exact ⟨fun h x hx h1 h2 h3 => hx (h x h1 h2 h3), fun h x h1 h2 h3 => by
      by_contra hx
      exact h x hx h1 h2 h3⟩
  rw [hcount]
  have cN : ∀ i j, c i j ≤ N := fun i j => by
    have := Finset.card_le_univ (Finset.univ.filter fun l => b i j l)
    rw [Fintype.card_fin] at this
    exact Nat.cast_le.2 this
  have c0 : ∀ i j, 0 ≤ c i j := fun i j => Nat.cast_nonneg _
  have cx : ∀ i j x, x ∈ M → R.Adj i x → R.Adj j x → c i j ≤ ρ := fun i j x hx h1 h2 => by
    refine le_trans ?_ (nn' x)
    refine Nat.cast_le.2 (Finset.card_le_card fun l hl => ?_)
    have h3 : b i j l := (Finset.mem_filter.1 hl).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3 x hx h1 h2⟩
  have sm : ∀ (h : Fin N → ℝ) (x : Fin N) (lo hi : ℝ), lo ≤ hi → (∀ j, h j ≤ hi) →
      (∀ j, R.Adj j x → h j ≤ lo) → ∑ j, h j ≤ N * lo + ρ * (hi - lo) := by
    intro h x lo hi hlh h1 h2
    have k1 : ∀ j ∈ (Finset.univ : Finset (Fin N)), h j ≤ lo + if ¬ R.Adj j x then hi - lo else 0 := by
      intro j _
      split_ifs with hj
      · linarith [h2 j hj]
      · linarith [h1 j]
    refine (Finset.sum_le_sum k1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right (nn' x) (sub_nonneg.2 hlh)
    linarith
  have hρN : ρ ≤ N := by rw [hρ, hN4]; linarith
  have hρ2 : ρ = (1 + 1 / 10 ^ 8) / 4 * N := by rw [hρ, hN4]; ring
  -- one common vertex of `M`
  have row : ∀ i x, x ∈ M → R.Adj i x → ∑ j, c i j ≤ N * ρ + ρ * (N - ρ) := fun i x hx hi =>
    sm (c i) x ρ N hρN (cN i) fun j hj => cx i j x hx hi hj
  have rowN : ∀ i, ∑ j, c i j ≤ N * N := fun i => by
    have := Finset.sum_le_card_nsmul Finset.univ (c i) N fun j _ => cN i j
    rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hrow : N * ρ + ρ * (N - ρ) ≤ N * N := by
    have : 0 ≤ (N - ρ) * (N - ρ) := mul_self_nonneg _
    linarith
  -- missing part
  let s : Fin N → ℝ := fun i => ((M.filter fun x => ¬ R.Adj i x).card : ℝ)
  have sρ : ∀ i, s i ≤ ρ := fun i => le_trans
    (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))) (nn i)
  have s0 : ∀ i, 0 ≤ s i := fun i => Nat.cast_nonneg _
  have ssum : ∑ i, s i ≤ M.card * ρ := by
    have h1 : ∑ i, s i = ∑ x ∈ M, ((Finset.univ.filter fun i => ¬ R.Adj i x).card : ℝ) := by
      simp only [s, Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    rw [h1]
    have := Finset.sum_le_card_nsmul M _ _ fun x (_ : x ∈ M) => nn' x
    rwa [nsmul_eq_mul] at this
  have ex : ∀ i j, s i + s j < M.card → ∃ x ∈ M, R.Adj i x ∧ R.Adj j x := by
    intro i j h
    by_contra hcon
    push Not at hcon
    have h1 : M ⊆ (M.filter fun x => ¬ R.Adj i x) ∪ M.filter fun x => ¬ R.Adj j x := by
      intro x hx
      by_cases h : R.Adj i x
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hcon x hx h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : (M.card : ℝ) ≤ s i + s j := by
      simp only [s]
      exact_mod_cast h2
    linarith
  have all : ∀ B : ℝ, (∀ i, ∑ j, c i j ≤ B) → ∑ i, ∑ j, c i j ≤ N * B := fun B hB => by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => ∑ j, c i j) B fun i _ => hB i
    rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have hN3 : (0 : ℝ) < N ^ 3 := by positivity
  have hWM : (W.card : ℝ) = N - M.card := by linarith
  rw [hWM]
  have hN2 : (0 : ℝ) < N ^ 2 := by positivity
  by_cases m1 : (M.card : ℝ) ≤ 4 / 10 * N
  · obtain ⟨x, hx⟩ : M.Nonempty := by
      rw [hM, Finset.nonempty_iff_ne_empty]
      intro h
      exact hW (by rw [← compl_compl W, h, Finset.compl_empty])
    have h1 := sm (fun i => ∑ j, c i j) x _ _ hrow rowN fun i hi => row i x hx hi
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right m1 hN2.le
    have h3 : N * (N * ρ + ρ * (N - ρ)) + ρ * (N * N - (N * ρ + ρ * (N - ρ))) ≤ 58 / 100 * (N : ℝ) ^ 3 := by
      rw [hρ2]
      nlinarith [hN3]
    linarith
  push Not at m1
  have m2 : ρ < M.card := by rw [hρ2]; linarith
  by_cases m3 : (M.card : ℝ) ≤ 53 / 100 * N
  · have h1 := all (N * ρ + ρ * (N - ρ)) fun i => by
      obtain ⟨x, hx, hx'⟩ : ∃ x ∈ M, R.Adj i x := by
        by_contra hcon
        push Not at hcon
        have h1 : M ⊆ M.filter fun x => ¬ R.Adj i x := fun x hx => Finset.mem_filter.2 ⟨hx, hcon x hx⟩
        have h2 : (M.card : ℝ) ≤ s i := Nat.cast_le.2 (Finset.card_le_card h1)
        linarith [sρ i]
      exact row i x hx hx'
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right m3 hN2.le
    have h3 : N * (N * ρ + ρ * (N - ρ)) ≤ 44 / 100 * (N : ℝ) ^ 3 := by
      rw [hρ2]
      nlinarith [hN3]
    linarith
  push Not at m3
  have cρ : ∀ i j, c i j ≤ ρ := fun i j => by
    obtain ⟨x, hx, h1, h2⟩ := ex i j (by
      have := sρ i
      have := sρ j
      linarith)
    exact cx i j x hx h1 h2
  -- the third vertex needs a large missing part of the first two
  have cz : ∀ i j, s i + s j < M.card - ρ → c i j = 0 := by
    intro i j h
    simp only [c]
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ hl
    have h1 : M ⊆ ((M.filter fun x => ¬ R.Adj i x) ∪ M.filter fun x => ¬ R.Adj j x) ∪ M.filter fun x => ¬ R.Adj l x := by
      intro x hx
      by_cases h : R.Adj i x
      · by_cases h' : R.Adj j x
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hl x hx h h'⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h'⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩))
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h3 : (M.card : ℝ) ≤ s i + s j + s l := by
      simp only [s]
      exact_mod_cast h2
    linarith [sρ l]
  by_cases m4 : (M.card : ℝ) ≤ 62 / 100 * N
  · have h1 := all (N * ρ) fun i => by
      have := Finset.sum_le_card_nsmul Finset.univ (c i) ρ fun j _ => cρ i j
      rwa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right m4 hN2.le
    have h3 : N * (N * ρ) ≤ 26 / 100 * (N : ℝ) ^ 3 := by
      rw [hρ2]
      nlinarith [hN3]
    linarith
  push Not at m4
  by_cases m5 : (M.card : ℝ) ≤ 755 / 1000 * N
  · -- first moment
    have hD : 0 < M.card - ρ := by linarith
    have h1 : ∀ i j, c i j * (M.card - ρ) ≤ ρ * (s i + s j) := by
      intro i j
      by_cases h : s i + s j < M.card - ρ
      · rw [cz i j h, zero_mul]
        exact mul_nonneg hρ0.le (add_nonneg (s0 i) (s0 j))
      · push Not at h
        exact mul_le_mul (cρ i j) h hD.le hρ0.le
    have h2 : (∑ i, ∑ j, c i j) * (M.card - ρ) ≤ ρ * (2 * N * (M.card * ρ)) := by
      rw [Finset.sum_mul]
      have k1 : ∀ i ∈ (Finset.univ : Finset (Fin N)), (∑ j, c i j) * (M.card - ρ) ≤ ρ * (N * s i + M.card * ρ) := by
        intro i _
        rw [Finset.sum_mul]
        refine (Finset.sum_le_sum fun j _ => h1 i j).trans ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) hρ0.le
      refine (Finset.sum_le_sum k1).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left ssum hN0.le
      exact mul_le_mul_of_nonneg_left (by linarith) hρ0.le
    refine le_of_mul_le_mul_right (h2.trans ?_) hD
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (M.card : ℝ) = t * N := ⟨M.card / N, (div_mul_cancel₀ _ hN0.ne').symm⟩
    rw [ht] at m4 m5 ⊢
    have t1 : 62 / 100 < t := lt_of_mul_lt_mul_right m4 hN0.le
    have t2 : t ≤ 755 / 1000 := le_of_mul_le_mul_right m5 hN0
    have key : (1 + 1 / 10 ^ 8) / 4 * (2 * (t * ((1 + 1 / 10 ^ 8) / 4))) ≤
        (1 - 1 / 100) * (1 - t) * (t - (1 + 1 / 10 ^ 8) / 4) := by
      nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 t2)]
    have hN4' : (0 : ℝ) < N ^ 4 := by positivity
    have := mul_le_mul_of_nonneg_right key hN4'.le
    rw [hρ2]
    linarith
  push Not at m5
  have h1 : ∑ i, ∑ j, c i j = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => cz i j (by
    have := sρ i
    have := sρ j
    linarith)
  rw [h1]
  rw [← hWM]
  exact mul_nonneg (mul_nonneg (by norm_num) hW0) hN2.le

end PartC

namespace PartD
theorem ncF {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- Lower bound for a sum from lower bounds on parts. -/
theorem sum_lb {ι : Type} [DecidableEq ι] (y : ι → ℝ) (S A : Finset ι) (hA : A ⊆ S) (p q : ℝ)
    (h1 : ∀ i ∈ A, p ≤ y i) (h2 : ∀ i ∈ S, i ∉ A → q ≤ y i) :
    p * A.card + q * (S.card - A.card : ℝ) ≤ ∑ i ∈ S, y i := by
  rw [← Finset.sum_sdiff hA]
  have a := Finset.card_nsmul_le_sum A y p h1
  have b := Finset.card_nsmul_le_sum (S \ A) y q fun i hi =>
    h2 i (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hi).2
  have c : ((S \ A).card : ℝ) + A.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hA
  rw [nsmul_eq_mul] at a b
  have d : ((S \ A).card : ℝ) = S.card - A.card := by linarith
  rw [d] at b
  linarith

set_option maxHeartbeats 1000000 in
/-- Dual form of the fractional triangle factor, scaled so that the minimum is `-1`. -/
theorem dual1 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 3000)
    (hd : ∀ i, (2 / 3 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 3 - 100 * a) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (hy : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj i k → 0 ≤ y i + y j + y k)
    (x : ι) (hx1 : y x = -1) (hmin : ∀ i, -1 ≤ y i) : 0 ≤ ∑ i, y i := by
  classical
  by_contra hneg
  push Not at hneg
  have hK1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have huniv : ((Finset.univ : Finset ι).card : ℝ) = Fintype.card ι := by rw [Finset.card_univ]
  generalize hKdef : (Fintype.card ι : ℝ) = K at *
  have haK : 0 < a * K := by positivity
  have haK' : a * K ≤ 1 / 3000 * K := mul_le_mul_of_nonneg_right ha' hK1.le
  let nb : ι → Finset ι := fun i => Finset.univ.filter fun j => R.Adj i j
  have mnb : ∀ i j, j ∈ nb i ↔ R.Adj i j := fun i j => by simp [nb]
  have hd' : ∀ i, (2 / 3 - a) * K ≤ (nb i).card := hd
  -- intersection with a neighborhood
  have hint : ∀ (S : Finset ι) (i : ι),
      (S.card : ℝ) + (nb i).card - K ≤ (S.filter fun j => R.Adj i j).card := by
    intro S i
    have h1 := Finset.card_union_add_card_inter S (nb i)
    have h2 : (S ∪ nb i).card ≤ (Finset.univ : Finset ι).card :=
      Finset.card_le_card (Finset.subset_univ _)
    have h3 : S ∩ nb i = S.filter fun j => R.Adj i j := by
      ext j
      simp [nb]
    rw [h3] at h1
    have h1' : ((S ∪ nb i).card : ℝ) + (S.filter fun j => R.Adj i j).card = S.card + (nb i).card := by
      exact_mod_cast h1
    have h2' : ((S ∪ nb i).card : ℝ) ≤ K := by
      rw [← huniv]
      exact_mod_cast h2
    linarith
  let N := nb x
  let W := Finset.univ \ N
  have hWN : (W.card : ℝ) + N.card = K := by
    rw [← huniv]
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.subset_univ N)
  have hN := hd' x
  have hNne : N.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (nb x).card := lt_of_lt_of_le (by linarith) hN
    exact_mod_cast this
  obtain ⟨v, hv, hvm⟩ := N.exists_min_image y hNne
  let E := N.filter fun j => R.Adj v j
  have hE1 : ∀ j ∈ E, 1 - y v ≤ y j := by
    intro j hj
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    have := hy x v j ((mnb _ _).1 hv) j2 ((mnb _ _).1 j1)
    rw [hx1] at this
    linarith
  have hEc : (N.card : ℝ) - (1 / 3 + a) * K ≤ E.card := by
    have := hint N v
    have := hd' v
    show _ ≤ ((N.filter fun j => R.Adj v j).card : ℝ)
    linarith
  have hEN : E ⊆ N := Finset.filter_subset _ _
  have hENc : (E.card : ℝ) ≤ N.card := by exact_mod_cast Finset.card_le_card hEN
  have hsplit : ∑ i ∈ W, y i + ∑ i ∈ N, y i = ∑ i, y i :=
    Finset.sum_sdiff (Finset.subset_univ N)
  -- exceptional vertices in `W` and in `N \ E`
  let W1 := W.filter fun i => -(7 / 8 : ℝ) < y i
  have hW1 := sum_lb y W W1 (Finset.filter_subset _ _) (-(7 / 8)) (-1)
    (fun i hi => (Finset.mem_filter.1 hi).2.le) (fun i _ _ => hmin i)
  let N1 := (N \ E).filter fun i => y v + 1 / 4 < y i
  have hN1 := sum_lb y (N \ E) N1 (Finset.filter_subset _ _) (y v + 1 / 4) (y v)
    (fun i hi => (Finset.mem_filter.1 hi).2.le) (fun i hi _ => hvm i (Finset.mem_sdiff.1 hi).1)
  have hNE : ((N \ E).card : ℝ) + E.card = N.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hEN
  have hEs := Finset.card_nsmul_le_sum E y (1 - y v) hE1
  rw [nsmul_eq_mul] at hEs
  have hNs : ∑ i ∈ N \ E, y i + ∑ i ∈ E, y i = ∑ i ∈ N, y i := Finset.sum_sdiff hEN
  have hyv := hmin v
  have hN1' : (0 : ℝ) ≤ N1.card := Nat.cast_nonneg _
  have hW1' : (0 : ℝ) ≤ W1.card := Nat.cast_nonneg _
  have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  -- main inequality
  have main : (1 / 2 - y v) * (2 * E.card - N.card) + 3 / 2 * N.card - K + 1 / 8 * W1.card +
      1 / 4 * N1.card < 0 := by
    have e1 : ((N \ E).card : ℝ) = N.card - E.card := by linarith
    have e2 : (W.card : ℝ) = K - N.card := by linarith
    rw [e1] at hN1
    rw [e2] at hW1
    linarith
  have hyv2 : y v < 1 / 2 := by
    by_contra h
    push Not at h
    have : (N.card : ℝ) * (1 / 2) ≤ ∑ i ∈ N, y i := by
      have := Finset.card_nsmul_le_sum N y (1 / 2) fun i hi => h.trans (hvm i hi)
      rwa [nsmul_eq_mul] at this
    have e2 : (W.card : ℝ) = K - N.card := by linarith
    rw [e2] at hW1
    -- here a direct bound is enough after the use of an edge
    have hWl : (1 / 3 - 100 * a) * K ≤ (W \ W1).card ∨ (W \ W1).card < (1 / 3 - 100 * a) * K :=
      le_or_gt _ _
    have e3 : ((W \ W1).card : ℝ) + W1.card = W.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W)
    rcases hWl with hWl | hWl
    · obtain ⟨i, hi, j, hj, hij⟩ := hx _ hWl
      have low : ∀ i ∈ W \ W1, y i ≤ -(7 / 8) := by
        intro i hi
        obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
        by_contra h
        exact i2 (Finset.mem_filter.2 ⟨i1, not_le.1 h⟩)
      -- the common neighborhood has large values
      let Y := (nb i).filter fun k => R.Adj j k
      have hY : (1 / 3 - 2 * a) * K ≤ Y.card := by
        have := hint (nb i) j
        have := hd' i
        have := hd' j
        show _ ≤ (((nb i).filter fun k => R.Adj j k).card : ℝ)
        linarith
      have hYs := sum_lb y Finset.univ Y (Finset.subset_univ _) (7 / 4) (-1) (by
        intro k hk
        obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
        have := hy i j k hij k2 ((mnb _ _).1 k1)
        have := low i hi
        have := low j hj
        linarith) (fun k _ _ => hmin k)
      -- vertices of `Y` lie in `N` up to few
      have hYW : (Y ∩ N).card + (Y ∩ W1).card ≥ Y.card := by
        rw [ge_iff_le]
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro k hk
        by_cases hkN : k ∈ N
        · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hk, hkN⟩)
        · refine Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hk, Finset.mem_filter.2
            ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hkN⟩, ?_⟩⟩)
          obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
          have := hy i j k hij k2 ((mnb _ _).1 k1)
          have := low i hi
          have := low j hj
          linarith
      have hYW' : (Y.card : ℝ) ≤ (Y ∩ N).card + W1.card := by
        have h1 : (Y ∩ W1).card ≤ W1.card := Finset.card_le_card Finset.inter_subset_right
        have : Y.card ≤ (Y ∩ N).card + W1.card := by omega
        exact_mod_cast this
      have hYN := sum_lb y N (Y ∩ N) Finset.inter_subset_right (7 / 4) (1 / 2) (by
        intro k hk
        obtain ⟨k1, k2⟩ := Finset.mem_filter.1 (Finset.mem_inter.1 hk).1
        have := hy i j k hij k2 ((mnb _ _).1 k1)
        have := low i hi
        have := low j hj
        linarith) (fun k hk _ => h.trans (hvm k hk))
      linarith
    · linarith
  -- the count of exceptions
  have hD : -(9 / 2) * a * K ≤ (1 / 2 - y v) * (2 * E.card - N.card) := by
    have h1 : -(3 * a * K) ≤ 2 * E.card - N.card := by linarith
    have h2 : 0 < 1 / 2 - y v := by linarith
    have h3 : 1 / 2 - y v ≤ 3 / 2 := by linarith
    nlinarith [mul_nonneg h2.le (by linarith : 0 ≤ 2 * (E.card : ℝ) - N.card + 3 * a * K),
      mul_nonneg (by linarith : 0 ≤ 3 / 2 - (1 / 2 - y v)) (by positivity : 0 ≤ 3 * a * K)]
  have hNle : (N.card : ℝ) ≤ (2 / 3 + 3 * a) * K := by linarith
  have hexc : 1 / 8 * (W1.card : ℝ) + 1 / 4 * N1.card ≤ 6 * a * K := by linarith
  have low : ∀ i ∈ W \ W1, y i ≤ -(7 / 8) := by
    intro i hi
    obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
    by_contra h
    exact i2 (Finset.mem_filter.2 ⟨i1, not_le.1 h⟩)
  have e3 : ((W \ W1).card : ℝ) + W1.card = W.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ W)
  obtain ⟨i, hi, j, hj, hij⟩ := hx (W \ W1) (by linarith)
  let Y := (nb i).filter fun k => R.Adj j k
  have hY : (1 / 3 - 2 * a) * K ≤ Y.card := by
    have := hint (nb i) j
    have := hd' i
    have := hd' j
    show _ ≤ (((nb i).filter fun k => R.Adj j k).card : ℝ)
    linarith
  have hYv : ∀ k ∈ Y, 7 / 4 ≤ y k := by
    intro k hk
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
    have := hy i j k hij k2 ((mnb _ _).1 k1)
    have := low i hi
    have := low j hj
    linarith
  have hYW : Y.card ≤ (Y ∩ N).card + W1.card := by
    refine le_trans (Finset.card_le_card (t := (Y ∩ N) ∪ W1) ?_) (Finset.card_union_le _ _)
    intro k hk
    by_cases hkN : k ∈ N
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hk, hkN⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2
        ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hkN⟩, ?_⟩)
      linarith [hYv k hk]
  have hYW' : (Y.card : ℝ) ≤ (Y ∩ N).card + W1.card := by exact_mod_cast hYW
  have hYN := sum_lb y N (Y ∩ N) Finset.inter_subset_right (7 / 4) (y v)
    (fun k hk => hYv k (Finset.mem_inter.1 hk).1) (fun k hk _ => hvm k hk)
  have hWs : -(W.card : ℝ) ≤ ∑ i ∈ W, y i := by linarith
  have hm0 : y v ≤ -(1 / 2) := by
    by_contra h
    push Not at h
    have h1 : (1 / 3 - 50 * a) * K ≤ (Y ∩ N).card := by linarith
    have h2 : ((Y ∩ N).card : ℝ) ≤ N.card := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h3 : -(1 / 2) * ((N.card : ℝ) - (Y ∩ N).card) ≤ y v * ((N.card : ℝ) - (Y ∩ N).card) :=
      mul_le_mul_of_nonneg_right h.le (by linarith)
    have h4 : a * K ≤ 1 / 3000 * K := mul_le_mul_of_nonneg_right ha' hK1.le
    linarith
  have hEle : 2 * (E.card : ℝ) - N.card ≤ 3 / 2 * a * K := by
    by_contra h
    push Not at h
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 / 2 - y v)
      (by linarith : 0 ≤ 2 * (E.card : ℝ) - N.card)
    linarith
  -- the low set
  let Lw := (W \ W1) ∪ ((N \ E) \ N1)
  have hLw : ∀ i ∈ Lw, y i < 0 := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · linarith [low i hi]
    · obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
      by_contra h
      exact i2 (Finset.mem_filter.2 ⟨i1, by linarith⟩)
  have hLc : (2 / 3 - 60 * a) * K ≤ Lw.card := by
    have hdis : Disjoint (W \ W1) ((N \ E) \ N1) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi).1).2
        (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hi').1).1
    have h1 : (Lw.card : ℝ) = (W \ W1).card + ((N \ E) \ N1).card := by
      exact_mod_cast Finset.card_union_of_disjoint hdis
    have h2 : (((N \ E) \ N1).card : ℝ) + N1.card = (N \ E).card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (N \ E))
    have h3 : 0 ≤ a * K := by positivity
    linarith
  have hLne : Lw.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < Lw.card := lt_of_lt_of_le (by linarith) hLc
    exact_mod_cast this
  obtain ⟨z, hz⟩ := hLne
  obtain ⟨p, hp, q, hq, hpq⟩ := hx (Lw.filter fun j => R.Adj z j) (by
    have := hint Lw z
    have := hd' z
    linarith)
  obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
  obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
  linarith [hy z p q p2 hpq q2, hLw z hz, hLw p p1, hLw q q1]

/-- Dual form of the fractional triangle factor. -/
theorem dual2 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 3000)
    (hd : ∀ i, (2 / 3 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 3 - 100 * a) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (hy : ∀ i j k, R.Adj i j → R.Adj j k → R.Adj i k → 0 ≤ y i + y j + y k) :
    0 ≤ ∑ i, y i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨x, _, hx1⟩ := Finset.univ.exists_min_image y Finset.univ_nonempty
  by_cases h0 : 0 ≤ y x
  · exact Finset.sum_nonneg fun i _ => h0.trans (hx1 i (Finset.mem_univ i))
  push Not at h0
  have h2 := dual1 R a ha ha' hd hx (fun i => y i / (-y x)) (by
    intro i j k h1 h2 h3
    have := hy i j k h1 h2 h3
    show 0 ≤ y i / (-y x) + y j / (-y x) + y k / (-y x)
    rw [← add_div, ← add_div]
    exact div_nonneg this (by linarith)) x (by
      show y x / (-y x) = -1
      rw [div_neg, div_self h0.ne]) (by
      intro i
      show -1 ≤ y i / (-y x)
      rw [le_div_iff₀ (by linarith)]
      linarith [hx1 i (Finset.mem_univ i)])
  rw [← Finset.sum_div] at h2
  by_contra h3
  push Not at h3
  exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos h3 (by linarith)))

/-- Size of a neighborhood inside a set. -/
theorem cap {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a : ℝ)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (S : Finset ι) (i : ι) :
    (S.card : ℝ) - (1 / 4 + a) * Fintype.card ι ≤ (S.filter fun j => R.Adj i j).card := by
  have h1 := Finset.card_union_add_card_inter S (Finset.univ.filter fun j => R.Adj i j)
  have h2 : (S ∪ Finset.univ.filter fun j => R.Adj i j).card ≤ Fintype.card ι :=
    Finset.card_le_univ _
  have h3 : S ∩ (Finset.univ.filter fun j => R.Adj i j) = S.filter fun j => R.Adj i j := by
    ext j
    simp
  rw [h3] at h1
  have h1' : ((S ∪ Finset.univ.filter fun j => R.Adj i j).card : ℝ) +
      (S.filter fun j => R.Adj i j).card = S.card + (Finset.univ.filter fun j => R.Adj i j).card := by
    exact_mod_cast h1
  have h2' : ((S ∪ Finset.univ.filter fun j => R.Adj i j).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast h2
  linarith [hd i]

/-- If the sum over `S` is small, then most values on `S` are close to `-1`. -/
theorem low {ι : Type} [DecidableEq ι] (y : ι → ℝ) (hmin : ∀ i, -1 ≤ y i) (S : Finset ι) (c s : ℝ)
    (hs : ∑ i ∈ S, y i ≤ s) : ∃ L ⊆ S, (∀ i ∈ L, y i ≤ -(1 - c)) ∧
      c * ((S.card : ℝ) - L.card) ≤ S.card + s := by
  let B := S.filter fun i => -(1 - c) < y i
  have h1 := sum_lb y S B (Finset.filter_subset _ _) (-(1 - c)) (-1)
    (fun i hi => (Finset.mem_filter.1 hi).2.le) (fun i _ _ => hmin i)
  have h2 : ((S \ B).card : ℝ) + B.card = S.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
  refine ⟨S \ B, Finset.sdiff_subset, ?_, ?_⟩
  · intro i hi
    obtain ⟨i1, i2⟩ := Finset.mem_sdiff.1 hi
    by_contra h
    exact i2 (Finset.mem_filter.2 ⟨i1, not_le.1 h⟩)
  · have h3 : (S.card : ℝ) - (S \ B).card = B.card := by linarith
    rw [h3]
    linarith

/-- The sum over a neighborhood, from the triangle case. -/
theorem nbsum {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1 / 30) (hab : a ≤ b / 1000)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 4 - b) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (x : ι) (hy : ∀ i j k, R.Adj x i → R.Adj x j → R.Adj x k →
      R.Adj i j → R.Adj j k → R.Adj i k → 1 ≤ y i + y j + y k) :
    1 / 3 * ((Finset.univ.filter fun j => R.Adj x j).card : ℝ) ≤
      ∑ i ∈ Finset.univ.filter fun j => R.Adj x j, y i := by
  classical
  have hN := hd x
  have hK0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  set N := Finset.univ.filter fun j => R.Adj x j with hNd
  have mN : ∀ i, i ∈ N ↔ R.Adj x i := fun i => by simp [hNd]
  have hbN : 0 ≤ b * (Fintype.card ι : ℝ) := by positivity
  have habK : a * (Fintype.card ι : ℝ) ≤ b / 1000 * Fintype.card ι :=
    mul_le_mul_of_nonneg_right hab hK0
  have hcN : Fintype.card N = N.card := Fintype.card_coe N
  have key := dual2 (R.comap (Subtype.val : N → ι)) (b / 100) (by positivity) (by linarith) (by
    intro i
    have e1 : (Finset.univ.filter fun j : N => (R.comap (Subtype.val : N → ι)).Adj i j).card =
        (N.filter fun j => R.Adj i j).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.2 ⟨j.2, (Finset.mem_filter.1 hj).2⟩
      · intro j _ j' _ h
        exact Subtype.ext h
      · intro j hj
        obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
        exact ⟨⟨j, j1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j2⟩, rfl⟩
    rw [e1, hcN]
    refine le_trans ?_ (cap R a hd N i)
    have e2 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 1 / 3 + b / 100 by linarith)
    have e3 : b * (a * (Fintype.card ι : ℝ)) ≤ 1 * (a * (Fintype.card ι : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith) (by
    intro S hS
    rw [hcN] at hS
    obtain ⟨i, hi, j, hj, hij⟩ := hx (S.map (Function.Embedding.subtype _)) (by
      rw [Finset.card_map]
      refine le_trans ?_ hS
      have e2 := mul_le_mul_of_nonneg_left hN (show 0 ≤ 1 / 3 - 100 * (b / 100) by linarith)
      have e3 : 0 ≤ b * (a * (Fintype.card ι : ℝ)) := by positivity
      linarith)
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.1 hj
    exact ⟨i', hi', j', hj', hij⟩) (fun i => y i.1 - 1 / 3) (by
    intro i j k h1 h2 h3
    have := hy i.1 j.1 k.1 ((mN _).1 i.2) ((mN _).1 j.2) ((mN _).1 k.2) h1 h2 h3
    show 0 ≤ (y i.1 - 1 / 3) + (y j.1 - 1 / 3) + (y k.1 - 1 / 3)
    linarith)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcN, nsmul_eq_mul,
    Finset.sum_coe_sort N y] at key
  linarith

/-- The sum over a set where every edge has a large sum. -/
theorem edgesum {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (hc1 : c ≤ 1)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (y : ι → ℝ) (hmin : ∀ i, -1 ≤ y i) (Y : Finset ι)
    (hY : (1 / 2 - 2 * a) * (Fintype.card ι : ℝ) ≤ Y.card)
    (hy : ∀ i ∈ Y, ∀ j ∈ Y, R.Adj i j → 2 * (1 - c) ≤ y i + y j) :
    (1 - c) * (Y.card : ℝ) - 8 * a * Fintype.card ι ≤ ∑ i ∈ Y, y i := by
  classical
  have haK : 0 ≤ a * (Fintype.card ι : ℝ) := by positivity
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · simp
    linarith
  obtain ⟨v, hv, hvm⟩ := Y.exists_min_image y hne
  rcases le_or_gt (1 - c) (y v) with h | h
  · have := Finset.card_nsmul_le_sum Y y (1 - c) fun i hi => h.trans (hvm i hi)
    rw [nsmul_eq_mul] at this
    linarith
  · have h1 := cap R a hd Y v
    set A := Y.filter fun j => R.Adj v j with hA
    have h2 := sum_lb y Y A (Finset.filter_subset _ _) (2 * (1 - c) - y v) (y v) (by
      intro i hi
      obtain ⟨i1, i2⟩ := Finset.mem_filter.1 hi
      linarith [hy v hv i i1 i2]) (fun i hi _ => hvm i hi)
    have h3 := hmin v
    have h4 : 0 ≤ (1 - c - y v) * (2 * A.card - Y.card + 4 * a * Fintype.card ι) :=
      mul_nonneg (by linarith) (by linarith)
    have h5 : (1 - c - y v) * (4 * (a * (Fintype.card ι : ℝ))) ≤ 2 * (4 * (a * (Fintype.card ι : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

set_option maxHeartbeats 1000000 in
/-- Dual form of the fractional factor by cliques of order four; the minimum is `-1`. -/
theorem dual3 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1 / 30) (hab : a ≤ b ^ 3 / 100)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 4 - b) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (hy : ∀ i j k l, R.Adj i j → R.Adj i k → R.Adj i l → R.Adj j k → R.Adj j l →
      R.Adj k l → 0 ≤ y i + y j + y k + y l)
    (x : ι) (hx1 : y x = -1) (hmin : ∀ i, -1 ≤ y i) : 0 ≤ ∑ i, y i := by
  classical
  by_contra hneg
  push Not at hneg
  have hK1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have hcap := cap R a hd
  have b2 : b ^ 2 ≤ b / 30 := by
    have := mul_le_mul_of_nonneg_left hb1 hb.le
    linarith
  have b3 : b ^ 3 ≤ b ^ 2 / 30 := by
    have := mul_le_mul_of_nonneg_left hb1 (sq_nonneg b)
    linarith
  have hsp : ∀ S : Finset ι, ∑ i ∈ Finset.univ \ S, y i + ∑ i ∈ S, y i = ∑ i, y i := fun S =>
    Finset.sum_sdiff (Finset.subset_univ S)
  have hcs : ∀ S : Finset ι, ((Finset.univ \ S).card : ℝ) + S.card = Fintype.card ι := by
    intro S
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ] at this
    exact_mod_cast this
  have hns := nbsum R a b ha hb hb1 (by linarith) hd hx y x (by
    intro i j k h1 h2 h3 h4 h5 h6
    have := hy x i j k h1 h2 h3 h4 h6 h5
    linarith)
  have hN := hd x
  have hcY : ∀ i j, (1 / 2 - 2 * a) * (Fintype.card ι : ℝ) ≤
      ((Finset.univ.filter fun k => R.Adj i k).filter fun k => R.Adj j k).card := by
    intro i j
    linarith [hcap (Finset.univ.filter fun k => R.Adj i k) j, hd i]
  have hes := fun c h0 h1 Y h2 h3 => edgesum R a c ha h0 h1 hd y hmin Y h2 h3
  generalize (Fintype.card ι : ℝ) = K at *
  have aK : 0 < a * K := by positivity
  have aK3 : a * K ≤ b ^ 3 / 100 * K := mul_le_mul_of_nonneg_right hab hK1.le
  have bK3 : b ^ 3 * K ≤ b ^ 2 / 30 * K := mul_le_mul_of_nonneg_right b3 hK1.le
  have bK2 : b ^ 2 * K ≤ b / 30 * K := mul_le_mul_of_nonneg_right b2 hK1.le
  have bK : 0 < b * K := by positivity
  have bK2' : 0 < b ^ 2 * K := by positivity
  have bK3' : 0 < b ^ 3 * K := by positivity
  -- first stage: an edge with low values
  set N := Finset.univ.filter fun j => R.Adj x j with hNd
  obtain ⟨L, hL1, hL2, hL3⟩ := low y hmin (Finset.univ \ N) (b ^ 2 / 4) (-(1 / 3 * (N.card : ℝ)))
    (by linarith [hsp N])
  have hWl : 1 / 3 * (N.card : ℝ) ≤ (Finset.univ \ N).card := by
    have := Finset.card_nsmul_le_sum (Finset.univ \ N) y (-1) fun i _ => hmin i
    rw [nsmul_eq_mul] at this
    linarith [hsp N]
  have hLc : ((Finset.univ \ N).card : ℝ) - L.card ≤ b / 10 * K := by
    refine le_of_mul_le_mul_left (a := b ^ 2 / 4) ?_ (by positivity)
    linarith [hcs N]
  obtain ⟨i, hi, j, hj, hij⟩ := hx L (by linarith)
  -- second stage: a triangle with low values
  have hY := hcY i j
  set Y := (Finset.univ.filter fun k => R.Adj i k).filter fun k => R.Adj j k with hYd
  have mY : ∀ k ∈ Y, R.Adj i k ∧ R.Adj j k := fun k hk => by
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
    exact ⟨(Finset.mem_filter.1 k1).2, k2⟩
  have hYs := hes (b ^ 2 / 4) (by positivity) (by linarith) Y hY (by
    intro k hk l hl hkl
    have := hy i j k l hij (mY k hk).1 (mY l hl).1 (mY k hk).2 (mY l hl).2 hkl
    linarith [hL2 i hi, hL2 j hj])
  have hYK : (Y.card : ℝ) ≤ K := by linarith [hcs Y, Nat.cast_nonneg (α := ℝ) (Finset.univ \ Y).card]
  have hYb : b ^ 2 / 4 * (Y.card : ℝ) ≤ b ^ 2 / 4 * ((1 / 2 + b) * K) ∨
      (1 / 2 + b) * K < Y.card := by
    rcases le_or_gt (Y.card : ℝ) ((1 / 2 + b) * K) with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left h (by positivity))
    · exact Or.inr h
  have hYb' : b ^ 2 / 4 * (Y.card : ℝ) ≤ b ^ 2 / 4 * K := mul_le_mul_of_nonneg_left hYK (by positivity)
  have hZl : (1 - b ^ 2 / 4) * (Y.card : ℝ) - 8 * a * K ≤ (Finset.univ \ Y).card := by
    have := Finset.card_nsmul_le_sum (Finset.univ \ Y) y (-1) fun i _ => hmin i
    rw [nsmul_eq_mul] at this
    linarith [hsp Y]
  have hYb2 : b ^ 2 / 4 * (Y.card : ℝ) ≤ b ^ 2 / 4 * ((1 / 2 + b) * K) := by
    rcases hYb with h | h
    · exact h
    · exfalso
      linarith [hcs Y]
  obtain ⟨L', hM1, hM2, hM3⟩ := low y hmin (Finset.univ \ Y) (b / 4)
    (-((1 - b ^ 2 / 4) * (Y.card : ℝ) - 8 * a * K)) (by linarith [hsp Y])
  have hMc : ((Finset.univ \ Y).card : ℝ) - L'.card ≤ 7 / 10 * b * K := by
    refine le_of_mul_le_mul_left (a := b / 4) ?_ (by positivity)
    linarith [hcs Y]
  have hMc2 : (1 / 2 - 9 / 10 * b) * K ≤ L'.card := by linarith
  have hMne : L'.Nonempty := by
    rw [← Finset.card_pos]
    have h0 : b * K ≤ 1 / 30 * K := mul_le_mul_of_nonneg_right hb1 hK1.le
    have : (0 : ℝ) < L'.card := by linarith
    exact_mod_cast this
  obtain ⟨z, hz⟩ := hMne
  obtain ⟨p, hp, q, hq, hpq⟩ := hx (L'.filter fun j => R.Adj z j) (by linarith [hcap L' z])
  obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
  obtain ⟨q1, q2⟩ := Finset.mem_filter.1 hq
  -- third stage: a clique of order four with low values
  have hU := hcap ((Finset.univ.filter fun k => R.Adj z k).filter fun k => R.Adj p k) q
  have hU2 := hcY z p
  set U := ((Finset.univ.filter fun k => R.Adj z k).filter fun k => R.Adj p k).filter
    fun k => R.Adj q k with hUd
  have hUs := Finset.card_nsmul_le_sum U y (3 * (1 - b / 4)) (by
    intro k hk
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
    obtain ⟨k3, k4⟩ := Finset.mem_filter.1 k1
    have := hy z p q k p2 q2 (Finset.mem_filter.1 k3).2 hpq k4 k2
    linarith [hM2 z hz, hM2 p p1, hM2 q q1])
  rw [nsmul_eq_mul] at hUs
  have hUc : (1 / 4 - 3 * a) * K ≤ U.card := by linarith
  have hU3 := mul_le_mul_of_nonneg_left hUc (show 0 ≤ 3 * (1 - b / 4) by linarith)
  have hU4 : 0 ≤ b * (a * K) := by positivity
  have hU5 : 3 * (1 / 4 - 3 * a - b / 16) * K ≤ ∑ i ∈ U, y i := by linarith
  have hVl : 3 * (1 / 4 - 3 * a - b / 16) * K ≤ (Finset.univ \ U).card := by
    have := Finset.card_nsmul_le_sum (Finset.univ \ U) y (-1) fun i _ => hmin i
    rw [nsmul_eq_mul] at this
    linarith [hsp U]
  obtain ⟨M, hP1, hP2, hP3⟩ := low y hmin (Finset.univ \ U) (1 / 2)
    (-(3 * (1 / 4 - 3 * a - b / 16) * K)) (by linarith [hsp U])
  have hPc : (3 / 4 - 7 / 10 * b) * K ≤ M.card := by linarith [hcs U]
  have hbK : b * K ≤ 1 / 30 * K := mul_le_mul_of_nonneg_right hb1 hK1.le
  obtain ⟨s, hs⟩ : M.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < M.card := by linarith
    exact_mod_cast this
  have hM' := hcap M s
  obtain ⟨t, ht⟩ : (M.filter fun j => R.Adj s j).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (M.filter fun j => R.Adj s j).card := by linarith
    exact_mod_cast this
  obtain ⟨u, hu, v, hv, huv⟩ := hx ((M.filter fun j => R.Adj s j).filter fun j => R.Adj t j) (by
    linarith [hcap (M.filter fun j => R.Adj s j) t])
  obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
  obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
  obtain ⟨u3, u4⟩ := Finset.mem_filter.1 u1
  obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
  obtain ⟨v3, v4⟩ := Finset.mem_filter.1 v1
  linarith [hy s t u v t2 u4 v4 u2 v2 huv, hP2 s hs, hP2 t t1, hP2 u u3, hP2 v v3]

/-- Dual form of the fractional factor by cliques of order four. -/
theorem dual4 {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1 / 30) (hab : a ≤ b ^ 3 / 100)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 4 - b) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j)
    (y : ι → ℝ) (hy : ∀ i j k l, R.Adj i j → R.Adj i k → R.Adj i l → R.Adj j k → R.Adj j l →
      R.Adj k l → 0 ≤ y i + y j + y k + y l) : 0 ≤ ∑ i, y i := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp
  obtain ⟨x, _, hx1⟩ := Finset.univ.exists_min_image y Finset.univ_nonempty
  by_cases h0 : 0 ≤ y x
  · exact Finset.sum_nonneg fun i _ => h0.trans (hx1 i (Finset.mem_univ i))
  push Not at h0
  have h2 := dual3 R a b ha hb hb1 hab hd hx (fun i => y i / (-y x)) (by
    intro i j k l h1 h2 h3 h4 h5 h6
    have := hy i j k l h1 h2 h3 h4 h5 h6
    show 0 ≤ y i / (-y x) + y j / (-y x) + y k / (-y x) + y l / (-y x)
    rw [← add_div, ← add_div, ← add_div]
    exact div_nonneg this (by linarith)) x (by
      show y x / (-y x) = -1
      rw [div_neg, div_self h0.ne]) (by
      intro i
      show -1 ≤ y i / (-y x)
      rw [le_div_iff₀ (by linarith)]
      linarith [hx1 i (Finset.mem_univ i)])
  rw [← Finset.sum_div] at h2
  by_contra h3
  push Not at h3
  exact absurd h2 (not_le.2 (div_neg_of_neg_of_pos h3 (by linarith)))


/-- Fractional factor by cliques of order four. -/
theorem frac {ι : Type} [Fintype ι] [DecidableEq ι] (R : SimpleGraph ι) [DecidableRel R.Adj]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1 / 30) (hab : a ≤ b ^ 3 / 100)
    (hd : ∀ i, (3 / 4 - a) * (Fintype.card ι : ℝ) ≤ (Finset.univ.filter fun j => R.Adj i j).card)
    (hx : ∀ S : Finset ι, (1 / 4 - b) * (Fintype.card ι : ℝ) ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, R.Adj i j) :
    ∃ (J : Type) (_ : Fintype J) (t : J → Fin 4 → ι) (w : J → ℝ), (∀ j, 0 ≤ w j) ∧
      (∀ j a b, a ≠ b → R.Adj (t j a) (t j b)) ∧
      Fintype.card J ≤ Fintype.card ι + 1 ∧
      ∀ i, ∑ j, w j * (∑ s, if t j s = i then (1 : ℝ) else 0) = 1 := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨Empty, inferInstance, fun j => j.elim, fun j => j.elim, fun j => j.elim, fun j => j.elim,
      by simp, fun i => (h.false i).elim⟩
  let K : ℝ := Fintype.card ι
  have hK : 0 < K := Nat.cast_pos.2 Fintype.card_pos
  let e : (Fin 4 → ι) → ι → ℝ := fun t i => ∑ s, if t s = i then (1 : ℝ) else 0
  let Tr : Finset (Fin 4 → ι) := Finset.univ.filter fun t => ∀ a b, a ≠ b → R.Adj (t a) (t b)
  let C : Set (ι → ℝ) := convexHull ℝ (e '' (Tr : Set (Fin 4 → ι)))
  have hmem : (fun _ => 4 / K : ι → ℝ) ∈ C := by
    by_contra hn
    have hcl : IsClosed C := ((Tr.finite_toSet.image e).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl hn
    let y : ι → ℝ := fun i => f (Pi.single i 1)
    have hf : ∀ v : ι → ℝ, f v = ∑ i, v i * y i := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (v i) : ι → ℝ) = v i • Pi.single i (1 : ℝ) := by
        rw [← Pi.single_smul]
        simp
      rw [this, map_smul, smul_eq_mul]
    have h3 : ∀ i j k l, R.Adj i j → R.Adj i k → R.Adj i l → R.Adj j k → R.Adj j l → R.Adj k l →
        u < y i + y j + y k + y l := by
      intro i j k l a1 a2 a3 a4 a5 a6
      have hT : (![i, j, k, l] : Fin 4 → ι) ∈ Tr := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        intro a b hab
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | skip
        · exact a1
        · exact a2
        · exact a3
        · exact a1.symm
        · exact a4
        · exact a5
        · exact a2.symm
        · exact a4.symm
        · exact a6
        · exact a3.symm
        · exact a5.symm
        · exact a6.symm
      have := h2 (e ![i, j, k, l]) (subset_convexHull ℝ _ ⟨_, hT, rfl⟩)
      rw [hf] at this
      have h' : ∑ x, e ![i, j, k, l] x * y x = ∑ s, y ((![i, j, k, l] : Fin 4 → ι) s) := by
        show ∑ x, (∑ s, if (![i, j, k, l] : Fin 4 → ι) s = x then (1 : ℝ) else 0) * y x = _
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [h', Fin.sum_univ_four] at this
      exact this
    have h4 := dual4 R a b ha hb hb1 hab hd hx (fun i => y i - u / 4) (by
      intro i j k l a1 a2 a3 a4 a5 a6
      have := h3 i j k l a1 a2 a3 a4 a5 a6
      linarith)
    rw [hf] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
    rw [← Finset.mul_sum] at h1
    have h5 : 4 / K * ∑ i, y i < u := h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hK] at h5
    have h6 : (0 : ℝ) ≤ ∑ i, y i - K * (u / 4) := h4
    linarith
  obtain ⟨J, hJ, z, w, z1, z2, w1, w2, w3⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hz : ∀ j, ∃ t ∈ Tr, e t = z j := fun j => z1 ⟨j, rfl⟩
  choose t ht1 ht2 using hz
  refine ⟨J, hJ, t, fun j => K / 4 * w j, fun j => mul_nonneg (by positivity) (w1 j).le,
    fun j => (Finset.mem_filter.1 (ht1 j)).2, ?_, ?_⟩
  · have h1 := z2.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  · intro i
    have h1 := congrFun w3 i
    rw [Finset.sum_apply] at h1
    have h2 : ∑ j, K / 4 * w j * e (t j) i = K / 4 * ∑ j, (w j • z j) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ht2, Pi.smul_apply, smul_eq_mul]
      ring
    show ∑ j, K / 4 * w j * e (t j) i = 1
    rw [h2, h1]
    field_simp


theorem perm1 (f : Fin 4 → ℝ) (s : Fin 4) : ∑ σ : Equiv.Perm (Fin 4), f (σ s) = 6 * ∑ a, f a := by
  have h : ∀ s a : Fin 4, (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => σ s = a).card = 6 := by
    decide +kernel
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun σ : Equiv.Perm (Fin 4) => σ s), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.1 hσ).2], Finset.sum_const, h s a, nsmul_eq_mul]
  norm_num

theorem perm2 (f : Fin 4 → Fin 4 → ℝ) (s t : Fin 4) (hst : s ≠ t) :
    ∑ σ : Equiv.Perm (Fin 4), f (σ s) (σ t) = 2 * ∑ a, ∑ b, if a = b then 0 else f a b := by
  have h : ∀ s t : Fin 4, s ≠ t → ∀ q : Fin 4 × Fin 4,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => (σ s, σ t) = q).card = if q.1 = q.2 then 0 else 2 := by
    decide +kernel
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun σ : Equiv.Perm (Fin 4) => (σ s, σ t)),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => (σ s, σ t) = (a, b)), f (σ s) (σ t) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => (σ s, σ t) = (a, b)), f a b :=
    Finset.sum_congr rfl fun σ hσ => by
      have := (Finset.mem_filter.1 hσ).2
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]
  rw [h1, Finset.sum_const, h s t hst (a, b), nsmul_eq_mul]
  split_ifs <;> simp

/-- Inequality for one clique. -/
theorem clique (N ρ m : ℝ) (hN : 0 < N) (hρ : ρ ≤ 2501 / 10000 * N) (hm : 49 / 100 * N ≤ m)
    (S : Fin 4 → ℝ) (c : Fin 4 → Fin 4 → ℝ) (β : Fin 4 → Fin 4 → Prop) (S0 : ∀ a, 0 ≤ S a) (Sρ : ∀ a, S a ≤ ρ)
    (h1 : ∀ a b, c a b ≤ N) (h2 : ∀ a b, β a b → m ≤ S a + S b) (h3 : ∀ a b, ¬ β a b → c a b ≤ ρ)
    (h4 : ∀ a b, ¬ β a b → c a b ≤ 21 / 20 * (S a + S b))
    (h5 : ∀ a b d, ¬ (β a b ∧ β a d ∧ β b d)) (hs : ∀ a b, c a b = c b a) :
    ∑ a, ∑ b, (if a = b then 0 else c a b) ≤ 21 / 2 * ∑ a, S a := by
  have key : c 0 1 + c 0 2 + c 0 3 + c 1 2 + c 1 3 + c 2 3 ≤ 21 / 4 * (S 0 + S 1 + S 2 + S 3) := by
    have a0 := S0 0
    have a1 := S0 1
    have a2 := S0 2
    have a3 := S0 3
    have b0 := Sρ 0
    have b1 := Sρ 1
    have b2 := Sρ 2
    have b3 := Sρ 3
    have t1 : β 0 1 → β 0 2 → β 1 2 → False := fun x y z => h5 0 1 2 ⟨x, y, z⟩
    have t2 : β 0 1 → β 0 3 → β 1 3 → False := fun x y z => h5 0 1 3 ⟨x, y, z⟩
    have t3 : β 0 2 → β 0 3 → β 2 3 → False := fun x y z => h5 0 2 3 ⟨x, y, z⟩
    have t4 : β 1 2 → β 1 3 → β 2 3 → False := fun x y z => h5 1 2 3 ⟨x, y, z⟩
    have e : ∀ a b, (β a b ∧ c a b ≤ N ∧ 49 / 100 * N ≤ S a + S b) ∨
        (¬ β a b ∧ c a b ≤ 2501 / 10000 * N ∧ c a b ≤ 21 / 20 * (S a + S b)) := fun a b => by
      by_cases h : β a b
      · exact Or.inl ⟨h, h1 a b, hm.trans (h2 a b h)⟩
      · exact Or.inr ⟨h, (h3 a b h).trans hρ, h4 a b h⟩
    rcases e 0 1 with ⟨u1, v1, w1⟩ | ⟨u1, v1, w1⟩ <;> rcases e 0 2 with ⟨u2, v2, w2⟩ | ⟨u2, v2, w2⟩ <;>
    rcases e 1 2 with ⟨u4, v4, w4⟩ | ⟨u4, v4, w4⟩
    all_goals
      rcases e 0 3 with ⟨u3, v3, w3⟩ | ⟨u3, v3, w3⟩ <;> rcases e 1 3 with ⟨u5, v5, w5⟩ | ⟨u5, v5, w5⟩ <;>
      rcases e 2 3 with ⟨u6, v6, w6⟩ | ⟨u6, v6, w6⟩ <;>
      first
      | (refine (t1 ?_ ?_ ?_).elim <;> assumption)
      | (refine (t2 ?_ ?_ ?_).elim <;> assumption)
      | (refine (t3 ?_ ?_ ?_).elim <;> assumption)
      | (refine (t4 ?_ ?_ ?_).elim <;> assumption)
      | (clear t1 t2 t3 t4 u1 u2 u3 u4 u5 u6 h1 h2 h3 h4 h5 hs S0 Sρ e; linarith)
  simp only [Fin.sum_univ_four]
  rw [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
  simp
  linarith

set_option maxHeartbeats 2000000 in
theorem pairs : Pairs := by
  classical
  intro γ hγ hγ'
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro N r hr hN R hRd hRs
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hN4 : (N : ℝ) = 4 * r := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hγ3 : γ ^ 3 ≤ 1 / 100 := by
    have := pow_le_pow_left₀ hγ.le hγ' 3
    norm_num at this
    linarith
  obtain ⟨J, _, t, x, x0, tK, -, tm⟩ := frac R (γ ^ 3 / (4 * 10 ^ 6)) (γ / 8) (by positivity) (by positivity)
    (by linarith) (by
      have : 0 < γ ^ 3 := by positivity
      have e1 : (γ / 8) ^ 3 / 100 = γ ^ 3 / 51200 := by ring
      rw [e1]
      linarith) (by
      intro i
      have := hRd i
      rw [ncF] at this
      rw [Fintype.card_fin, hN4]
      linarith) (by
      intro S hS
      refine hRs S (le_trans (le_of_eq ?_) hS)
      rw [Fintype.card_fin, hN4]
      ring)
  let w : (Fin 4 → Fin N) → ℝ := fun k => ∑ j, ∑ σ : Equiv.Perm (Fin 4),
    if (fun s => t j (σ s)) = k then x j / (6 * N) else 0
  have wE : ∀ G : (Fin 4 → Fin N) → ℝ, ∑ k, w k * G k =
      ∑ j, x j / (6 * N) * ∑ σ : Equiv.Perm (Fin 4), G fun s => t j (σ s) := by
    intro G
    simp only [w, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp
  have w0 : ∀ k, 0 ≤ w k := fun k => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun σ _ => by
    split_ifs
    · exact div_nonneg (x0 j) (by positivity)
    · exact le_rfl
  have wm : ∀ s i, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 → Fin N => k s = i), w k = 1 / N := by
    intro s i
    have h1 := wE fun k => if k s = i then 1 else 0
    have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin 4 → Fin N => k s = i), w k =
        ∑ k, w k * (if k s = i then 1 else 0) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [h2, h1]
    have h3 : ∀ j ∈ (Finset.univ : Finset J), x j / (6 * N) * ∑ σ : Equiv.Perm (Fin 4), (if t j (σ s) = i then (1 : ℝ) else 0) =
        1 / N * (x j * ∑ s, if t j s = i then (1 : ℝ) else 0) := fun j _ => by
      rw [perm1 (fun a => if t j a = i then (1 : ℝ) else 0) s]
      field_simp
    rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, tm i, mul_one]
  refine ⟨w, w0, ?_, wm, ?_⟩
  · intro k hk s s' hs
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have h1 : (fun s => t j (σ s)) = k := by
      by_contra h
      exact hσ (if_neg h)
    rw [← h1]
    exact tK j _ _ fun h => hs (σ.injective h)
  intro W hW
  have push : ∀ (s : Fin 4) (G : Fin N → ℝ), ∑ k, w k * G (k s) = 1 / N * ∑ i, G i := by
    intro s G
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun k : Fin 4 → Fin N => k s), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← wm s i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
  have w1 : ∑ k, w k = 1 := by
    have := push 0 fun _ => 1
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this]
    field_simp
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (1 + 1 / 10 ^ 8) * r := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  -- number of vertices that are not adjacent
  have nn : ∀ j, ((Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) ≤ ρ := by
    intro j
    have k1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => R.Adj j i)
    rw [Finset.card_univ, Fintype.card_fin] at k1
    have k2 : ((Finset.univ.filter fun i => R.Adj j i).card : ℝ) +
      (Finset.univ.filter fun i => ¬ R.Adj j i).card = N := by exact_mod_cast k1
    have k3 := hRd j
    rw [ncF] at k3
    have k4 := mul_le_mul_of_nonneg_right hγ3 hr0.le
    rw [hρ]
    linarith
  have nn' : ∀ j, ((Finset.univ.filter fun i => ¬ R.Adj i j).card : ℝ) ≤ ρ := fun j => by
    have : (Finset.univ.filter fun i => ¬ R.Adj i j) = Finset.univ.filter fun i => ¬ R.Adj j i := by
      ext i; simp [R.adj_comm]
    rw [this]; exact nn j
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin N), M = Wᶜ := ⟨_, rfl⟩
  have hMc : (M.card : ℝ) = N - W.card := by
    have := Finset.card_add_card_compl W
    rw [Fintype.card_fin, ← hM] at this
    have : (W.card : ℝ) + M.card = N := by exact_mod_cast this
    linarith
  have hW0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  let b : Fin N → Fin N → Fin N → Prop := fun i j l => ∀ x ∈ M, R.Adj i x → R.Adj j x → ¬ R.Adj l x
  let c : Fin N → Fin N → ℝ := fun i j => ((Finset.univ.filter fun l => b i j l).card : ℝ)
  have cN : ∀ i j, c i j ≤ N := fun i j => by
    have := Finset.card_le_univ (Finset.univ.filter fun l => b i j l)
    rw [Fintype.card_fin] at this
    exact Nat.cast_le.2 this
  have c0 : ∀ i j, 0 ≤ c i j := fun i j => Nat.cast_nonneg _
  have cx : ∀ i j x, x ∈ M → R.Adj i x → R.Adj j x → c i j ≤ ρ := fun i j x hx h1 h2 => by
    refine le_trans ?_ (nn' x)
    refine Nat.cast_le.2 (Finset.card_le_card fun l hl => ?_)
    have h3 : b i j l := (Finset.mem_filter.1 hl).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3 x hx h1 h2⟩
  have hρN : ρ ≤ N := by rw [hρ, hN4]; linarith
  have hρ2 : ρ = (1 + 1 / 10 ^ 8) / 4 * N := by rw [hρ, hN4]; ring
  -- missing part
  let S : Fin N → ℝ := fun i => ((M.filter fun x => ¬ R.Adj i x).card : ℝ)
  have sρ : ∀ i, S i ≤ ρ := fun i => le_trans
    (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))) (nn i)
  have s0 : ∀ i, 0 ≤ S i := fun i => Nat.cast_nonneg _
  have ssum : ∑ i, S i ≤ M.card * ρ := by
    have h1 : ∑ i, S i = ∑ x ∈ M, ((Finset.univ.filter fun i => ¬ R.Adj i x).card : ℝ) := by
      simp only [S, Finset.card_filter]
      push_cast
      exact Finset.sum_comm
    rw [h1]
    have := Finset.sum_le_card_nsmul M _ _ fun x (_ : x ∈ M) => nn' x
    rwa [nsmul_eq_mul] at this
  have ex : ∀ i j, S i + S j < M.card → ∃ x ∈ M, R.Adj i x ∧ R.Adj j x := by
    intro i j h
    by_contra hcon
    push Not at hcon
    have h1 : M ⊆ (M.filter fun x => ¬ R.Adj i x) ∪ M.filter fun x => ¬ R.Adj j x := by
      intro x hx
      by_cases h : R.Adj i x
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hcon x hx h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : (M.card : ℝ) ≤ S i + S j := by
      simp only [S]
      exact_mod_cast h2
    linarith
  -- the third vertex needs a large missing part of the first two
  have cz : ∀ i j, S i + S j < M.card - ρ → c i j = 0 := by
    intro i j h
    simp only [c]
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro l _ hl
    have h1 : M ⊆ ((M.filter fun x => ¬ R.Adj i x) ∪ M.filter fun x => ¬ R.Adj j x) ∪ M.filter fun x => ¬ R.Adj l x := by
      intro x hx
      by_cases h : R.Adj i x
      · by_cases h' : R.Adj j x
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hl x hx h h'⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h'⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩))
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h3 : (M.card : ℝ) ≤ S i + S j + S l := by
      simp only [S]
      exact_mod_cast h2
    linarith [sρ l]
  have cs : ∀ i j, c i j = c j i := fun i j => by
    have h : ∀ i j l, b i j l → b j i l := fun i j l h x hx h1 h2 => h x hx h2 h1
    exact congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card (Finset.filter_congr fun l _ => ⟨h i j l, h j i l⟩))
  -- reduction to different colors
  suffices main : ∀ s s' : Fin 4, s ≠ s' → ∑ k, w k * c (k s) (k s') ≤ (1 - 1 / 100) * W.card by
    intro s s' u
    have h1 : ∑ q : (Fin 4 → Fin N) × (Fin 4 → Fin N),
            Set.indicator {q | ∀ x, R.Adj (q.1 s) x → R.Adj (q.1 s') x → R.Adj (q.2 u) x → x ∈ W}
              (fun q => w q.1 * w q.2) q = 1 / N * ∑ k, w k * c (k s) (k s') := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 := push u fun l => if b (k s) (k s') l then (1 : ℝ) else 0
      have h3 : c (k s) (k s') = ∑ l, if b (k s) (k s') l then (1 : ℝ) else 0 := by
        simp only [c]
        rw [Finset.card_filter]
        push_cast
        rfl
      have h4 : 1 / N * (w k * c (k s) (k s')) = w k * (1 / N * c (k s) (k s')) := by ring
      rw [h4, h3, ← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Set.indicator_apply]
      have h5 : (∀ x, R.Adj (k s) x → R.Adj (k s') x → R.Adj (l u) x → x ∈ W) ↔ b (k s) (k s') (l u) := by
        simp only [b, hM, Finset.mem_compl]
        exact ⟨fun h x hx h1 h2 h3 => hx (h x h1 h2 h3), fun h x h1 h2 h3 => by
          by_contra hx
          exact h x hx h1 h2 h3⟩
      simp only [Set.mem_setOf_eq, h5]
      split_ifs <;> ring
    rw [h1]
    have h6 : ∑ k, w k * c (k s) (k s') ≤ (1 - 1 / 100) * W.card := by
      by_cases h : s = s'
      · obtain ⟨z, hz⟩ : ∃ z : Fin 4, s ≠ z := (by decide : ∀ s : Fin 4, ∃ z : Fin 4, s ≠ z) s
        refine le_trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (w0 k)) (main s z hz)
        rw [← h]
        refine Nat.cast_le.2 (Finset.card_le_card fun l hl => ?_)
        have h7 : b (k s) (k s) l := (Finset.mem_filter.1 hl).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx h1 _ => h7 x hx h1 h1⟩
      · exact main s s' h
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1 / (N : ℝ) by positivity)
    refine this.trans (le_of_eq (by ring))
  intro s s' hss
  have hWM : (W.card : ℝ) = N - M.card := by linarith
  rw [hWM]
  have na : ∀ (s : Fin 4) (y : Fin N), ∑ k, w k * (if ¬ R.Adj (k s) y then (1 : ℝ) else 0) ≤ 1 / N * ρ := fun s y => by
    rw [push s fun i => if ¬ R.Adj i y then (1 : ℝ) else 0, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left (nn' y) (by positivity)
  have hq : 1 / N * ρ = (1 + 1 / 10 ^ 8) / 4 := by
    rw [hρ2]
    field_simp
  by_cases m1 : (M.card : ℝ) ≤ 36 / 100 * N
  · obtain ⟨y, hy⟩ : M.Nonempty := by
      rw [hM, Finset.nonempty_iff_ne_empty]
      intro h
      exact hW (by rw [← compl_compl W, h, Finset.compl_empty])
    have h1 : ∀ k ∈ (Finset.univ : Finset (Fin 4 → Fin N)), w k * c (k s) (k s') ≤ w k * ρ +
        ((w k * if ¬ R.Adj (k s) y then (1 : ℝ) else 0) * (N - ρ) + (w k * if ¬ R.Adj (k s') y then (1 : ℝ) else 0) * (N - ρ)) := by
      intro k _
      have h2 : c (k s) (k s') ≤ ρ + ((if ¬ R.Adj (k s) y then (1 : ℝ) else 0) * (N - ρ) + (if ¬ R.Adj (k s') y then (1 : ℝ) else 0) * (N - ρ)) := by
        have := cN (k s) (k s')
        by_cases h3 : R.Adj (k s) y
        · by_cases h4 : R.Adj (k s') y
          · have := cx _ _ y hy h3 h4
            simp [h3, h4, this]
          · simp [h3, h4, this]
        · by_cases h4 : R.Adj (k s') y
          · simp [h3, h4, this]
          · simp only [h3, h4, not_false_eq_true, if_true]
            linarith
      have := mul_le_mul_of_nonneg_left h2 (w0 k)
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, w1]
    have h3 := mul_le_mul_of_nonneg_right (na s y) (show 0 ≤ N - ρ by linarith)
    have h4 := mul_le_mul_of_nonneg_right (na s' y) (show 0 ≤ N - ρ by linarith)
    rw [hq] at h3 h4
    linarith
  push Not at m1
  by_cases m2 : (M.card : ℝ) ≤ 49 / 100 * N
  · have h1 : ∑ k, w k * c (k s) (k s') = ∑ l, ∑ k, w k * if b (k s) (k s') l then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      simp only [c]
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [h1]
    have h2 : ∀ l ∈ (Finset.univ : Finset (Fin N)), (∑ k, w k * if b (k s) (k s') l then (1 : ℝ) else 0) ≤ 2 * (1 / N * ρ) := by
      intro l _
      obtain ⟨y, hy, hy'⟩ : ∃ y ∈ M, R.Adj l y := by
        by_contra hcon
        push Not at hcon
        have h1 : M ⊆ M.filter fun x => ¬ R.Adj l x := fun x hx => Finset.mem_filter.2 ⟨hx, hcon x hx⟩
        have h2 : (M.card : ℝ) ≤ S l := Nat.cast_le.2 (Finset.card_le_card h1)
        linarith [sρ l]
      have h3 : ∀ k ∈ (Finset.univ : Finset (Fin 4 → Fin N)), (w k * if b (k s) (k s') l then (1 : ℝ) else 0) ≤
          (w k * if ¬ R.Adj (k s) y then (1 : ℝ) else 0) + (w k * if ¬ R.Adj (k s') y then (1 : ℝ) else 0) := by
        intro k _
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (w0 k)
        have hb : (if b (k s) (k s') l then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        have p0 : ∀ a, (0 : ℝ) ≤ if ¬ R.Adj a y then (1 : ℝ) else 0 := fun a => by split_ifs <;> norm_num
        by_cases h3 : R.Adj (k s) y
        · by_cases h4 : R.Adj (k s') y
          · have h5 : ¬ b (k s) (k s') l := fun h => h y hy h3 h4 hy'
            rw [if_neg h5]
            exact add_nonneg (p0 _) (p0 _)
          · have h5 : (if ¬ R.Adj (k s') y then (1 : ℝ) else 0) = 1 := if_pos h4
            rw [h5]
            linarith [p0 (k s)]
        · have h5 : (if ¬ R.Adj (k s) y then (1 : ℝ) else 0) = 1 := if_pos h3
          rw [h5]
          linarith [p0 (k s')]
      refine (Finset.sum_le_sum h3).trans ?_
      rw [Finset.sum_add_distrib]
      linarith [na s y, na s' y]
    have h3 := Finset.sum_le_card_nsmul _ _ _ h2
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq] at h3
    refine h3.trans ?_
    linarith
  push Not at m2
  by_cases m3 : (M.card : ℝ) ≤ 51 / 100 * N
  · have h1 := wE fun k => c (k s) (k s')
    rw [h1]
    have h2 : ∀ j ∈ (Finset.univ : Finset J), x j / (6 * N) * ∑ σ : Equiv.Perm (Fin 4), c (t j (σ s)) (t j (σ s')) ≤
        21 / (6 * N) * (x j * ∑ a, S (t j a)) := by
      intro j _
      rw [perm2 (fun a a' => c (t j a) (t j a')) s s' hss]
      have h3 := clique N ρ M.card hN0 (by rw [hρ2]; linarith) m2.le (fun a => S (t j a)) (fun a a' => c (t j a) (t j a'))
        (fun a a' => ∀ y ∈ M, R.Adj (t j a) y → ¬ R.Adj (t j a') y) (fun a => s0 _) (fun a => sρ _) (fun a a' => cN _ _)
        (fun a a' h => by
          by_contra hcon
          push Not at hcon
          obtain ⟨y, y1, y2, y3⟩ := ex _ _ hcon
          exact h y y1 y2 y3)
        (fun a a' h => by
          push Not at h
          obtain ⟨y, y1, y2, y3⟩ := h
          exact cx _ _ y y1 y2 y3)
        (fun a a' h => by
          push Not at h
          obtain ⟨y, y1, y2, y3⟩ := h
          by_cases h' : S (t j a) + S (t j a') < M.card - ρ
          · rw [cz _ _ h']
            exact mul_nonneg (by norm_num) (add_nonneg (s0 _) (s0 _))
          · push Not at h'
            refine (cx _ _ y y1 y2 y3).trans ?_
            linarith)
        (fun a a' d h => by
          obtain ⟨g1, g2, g3⟩ := h
          have k1 : 2 * M.card ≤ (M.filter fun y => ¬ R.Adj (t j a) y).card + (M.filter fun y => ¬ R.Adj (t j a') y).card +
              (M.filter fun y => ¬ R.Adj (t j d) y).card := by
            rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              mul_comm, ← smul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_le_sum fun y hy => ?_
            have := g1 y hy
            have := g2 y hy
            have := g3 y hy
            by_cases p1 : R.Adj (t j a) y <;> by_cases p2 : R.Adj (t j a') y <;> by_cases p3 : R.Adj (t j d) y <;> simp_all
          have k2 : 2 * (M.card : ℝ) ≤ S (t j a) + S (t j a') + S (t j d) := by
            simp only [S]
            exact_mod_cast k1
          linarith [sρ (t j a), sρ (t j a'), sρ (t j d)])
        (fun a a' => cs _ _)
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ x j / (6 * N) * 2 from
        mul_nonneg (div_nonneg (x0 j) (by positivity)) (by norm_num))
      have h5 : x j / (6 * N) * 2 * (21 / 2 * ∑ a, S (t j a)) = 21 / (6 * N) * (x j * ∑ a, S (t j a)) := by ring
      rw [h5] at h4
      linarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    have h3 : ∑ j, x j * ∑ a, S (t j a) = ∑ i, S i := by
      have k1 : ∀ j, x j * ∑ a, S (t j a) = ∑ i, S i * (x j * ∑ a, if t j a = i then (1 : ℝ) else 0) := by
        intro j
        have k2 : ∀ a, S (t j a) = ∑ i, S i * if t j a = i then (1 : ℝ) else 0 := fun a => by simp
        rw [Finset.sum_congr rfl fun a _ => k2 a, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        ring
      rw [Finset.sum_congr rfl fun j _ => k1 j, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, tm i, mul_one]
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left ssum (show 0 ≤ 21 / (6 * (N : ℝ)) by positivity)
    refine h4.trans ?_
    have h5 : 21 / (6 * (N : ℝ)) * (M.card * ρ) = 7 / 2 * M.card * (1 / N * ρ) := by
      have gen : ∀ m q n : ℝ, n ≠ 0 → 21 / (6 * n) * (m * q) = 7 / 2 * m * (1 / n * q) := by
        intro m q n hn
        field_simp
        ring
      exact gen _ _ _ hN0.ne'
    rw [h5, hq]
    linarith
  push Not at m3
  have cρ : ∀ i j, c i j ≤ ρ := fun i j => by
    obtain ⟨x, hx, h1, h2⟩ := ex i j (by
      have := sρ i
      have := sρ j
      linarith)
    exact cx i j x hx h1 h2
  by_cases m4 : (M.card : ℝ) ≤ 62 / 100 * N
  · have h1 : ∑ k, w k * c (k s) (k s') ≤ ∑ k, w k * ρ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (cρ _ _) (w0 k)
    rw [← Finset.sum_mul, w1, one_mul] at h1
    linarith
  push Not at m4
  by_cases m5 : (M.card : ℝ) ≤ 755 / 1000 * N
  · have hD : 0 < M.card - ρ := by linarith
    have h1 : ∀ i j, c i j * (M.card - ρ) ≤ ρ * (S i + S j) := by
      intro i j
      by_cases h : S i + S j < M.card - ρ
      · rw [cz i j h, zero_mul]
        exact mul_nonneg hρ0.le (add_nonneg (s0 i) (s0 j))
      · push Not at h
        exact mul_le_mul (cρ i j) h hD.le hρ0.le
    have h2 : (∑ k, w k * c (k s) (k s')) * (M.card - ρ) ≤ ρ * (2 * (1 / N * (M.card * ρ))) := by
      rw [Finset.sum_mul]
      have k1 : ∀ k ∈ (Finset.univ : Finset (Fin 4 → Fin N)), w k * c (k s) (k s') * (M.card - ρ) ≤
          ρ * (w k * S (k s)) + ρ * (w k * S (k s')) := by
        intro k _
        have := mul_le_mul_of_nonneg_left (h1 (k s) (k s')) (w0 k)
        linarith
      refine (Finset.sum_le_sum k1).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, push s S, push s' S, ← mul_add]
      have := mul_le_mul_of_nonneg_left ssum (show 0 ≤ 1 / (N : ℝ) by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hρ0.le
    refine le_of_mul_le_mul_right (h2.trans ?_) hD
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (M.card : ℝ) = t * N := ⟨M.card / N, (div_mul_cancel₀ _ hN0.ne').symm⟩
    have e1 : ρ * (2 * (1 / N * (M.card * ρ))) = ρ * (2 * (M.card * (1 / N * ρ))) := by ring
    rw [e1, hq]
    rw [ht] at m4 m5 ⊢
    have t1 : 62 / 100 < t := lt_of_mul_lt_mul_right m4 hN0.le
    have t2 : t ≤ 755 / 1000 := le_of_mul_le_mul_right m5 hN0
    have key : (1 + 1 / 10 ^ 8) / 4 * (2 * (t * ((1 + 1 / 10 ^ 8) / 4))) ≤
        (1 - 1 / 100) * (1 - t) * (t - (1 + 1 / 10 ^ 8) / 4) := by
      nlinarith [mul_nonneg (sub_nonneg.2 t1.le) (sub_nonneg.2 t2)]
    have := mul_le_mul_of_nonneg_right key (show 0 ≤ (N : ℝ) ^ 2 by positivity)
    rw [hρ2]
    linarith
  push Not at m5
  have h1 : ∑ k, w k * c (k s) (k s') = 0 := Finset.sum_eq_zero fun k _ => by
    rw [cz _ _ (by
      have := sρ (k s)
      have := sρ (k s')
      linarith), mul_zero]
  rw [h1, ← hWM]
  exact mul_nonneg (by norm_num) hW0

end PartD

namespace PartE
theorem ncF {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

/-- Greedy extension of a homomorphism with capacities. -/
theorem gext {n N : ℕ} (F : SimpleGraph (Fin n)) (R : SimpleGraph (Fin N)) [DecidableRel F.Adj]
    [DecidableRel R.Adj] (A : Fin n → Finset (Fin N)) (cap k : ℕ) (E U : Finset (Fin n))
    (φ₀ : Fin n → Fin N) (hU : ∀ u ∈ U, ∀ v ∈ U, F.Adj u v → R.Adj (φ₀ u) (φ₀ v))
    (hEU : Disjoint E U)
    (hk : ∀ u ∈ E, ((U ∪ E).filter fun v => F.Adj u v).card ≤ k)
    (hA : ∀ u ∈ E, ∀ S : Finset (Fin N), S.card ≤ k →
      E.card < cap * ((A u).filter fun i => ∀ j ∈ S, R.Adj j i).card) :
    ∃ φ : Fin n → Fin N, (∀ u, u ∉ E → φ u = φ₀ u) ∧
      (∀ u ∈ U ∪ E, ∀ v ∈ U ∪ E, F.Adj u v → R.Adj (φ u) (φ v)) ∧ (∀ u ∈ E, φ u ∈ A u) ∧
      ∀ i, (E.filter fun u => φ u = i).card ≤ cap := by
  classical
  have key : ∀ S : Finset (Fin n), S ⊆ E → ∃ φ : Fin n → Fin N, (∀ u, u ∉ S → φ u = φ₀ u) ∧
      (∀ u ∈ U ∪ S, ∀ v ∈ U ∪ S, F.Adj u v → R.Adj (φ u) (φ v)) ∧ (∀ u ∈ S, φ u ∈ A u) ∧
      ∀ i, (S.filter fun u => φ u = i).card ≤ cap := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨φ₀, fun _ _ => rfl, by simpa using hU, by simp, by simp⟩
    | @insert a S ha ih =>
      intro hS
      obtain ⟨f, f0, f1, f2, f3⟩ := ih ((Finset.subset_insert _ _).trans hS)
      have haE := hS (Finset.mem_insert_self _ _)
      have haU : a ∉ U := Finset.disjoint_left.1 hEU haE
      let D := ((U ∪ S).filter fun v => F.Adj a v).image f
      have hD : D.card ≤ k := by
        refine Finset.card_image_le.trans ((Finset.card_le_card ?_).trans (hk a haE))
        exact Finset.filter_subset_filter _
          (Finset.union_subset_union_right ((Finset.subset_insert _ _).trans hS))
      let G := (A a).filter fun i => ∀ j ∈ D, R.Adj j i
      have hG : E.card < cap * G.card := hA a haE D hD
      have : ∃ i ∈ G, (S.filter fun e => f e = i).card < cap := by
        by_contra hc
        push Not at hc
        have h1 : G.card * cap ≤ ∑ i ∈ G, (S.filter fun e => f e = i).card := by
          rw [← smul_eq_mul]
          exact Finset.card_nsmul_le_sum _ _ _ hc
        have h2 : ∑ i ∈ G, (S.filter fun e => f e = i).card ≤ S.card := by
          rw [← Finset.card_biUnion]
          · refine Finset.card_le_card fun x hx => ?_
            obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
            exact (Finset.mem_filter.1 hi).1
          · intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_left]
            intro x hx hx'
            exact hij ((Finset.mem_filter.1 hx).2.symm.trans (Finset.mem_filter.1 hx').2)
        have h4 := Finset.card_le_card ((Finset.subset_insert a S).trans hS)
        rw [mul_comm] at hG
        omega
      obtain ⟨i, hi, hi'⟩ := this
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      have hne : ∀ e ∈ U ∪ S, e ≠ a := by
        intro e he h
        subst h
        rcases Finset.mem_union.1 he with h | h
        · exact haU h
        · exact ha h
      have hmem : ∀ e, e ∈ U ∪ insert a S → e = a ∨ e ∈ U ∪ S := by
        intro e he
        rcases Finset.mem_union.1 he with h | h
        · exact Or.inr (Finset.mem_union_left _ h)
        · rcases Finset.mem_insert.1 h with h | h
          · exact Or.inl h
          · exact Or.inr (Finset.mem_union_right _ h)
      refine ⟨Function.update f a i, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rw [Finset.mem_insert, not_or] at hu
        rw [Function.update_of_ne hu.1]
        exact f0 u hu.2
      · intro u hu v hv huv
        rcases hmem u hu with h1 | h1 <;> rcases hmem v hv with h2 | h2
        · exact absurd (h1.trans h2.symm) huv.ne
        · subst h1
          rw [Function.update_self, Function.update_of_ne (hne v h2)]
          exact (hi2 _ (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨h2, huv⟩, rfl⟩)).symm
        · subst h2
          rw [Function.update_self, Function.update_of_ne (hne u h1)]
          exact hi2 _ (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨h1, huv.symm⟩, rfl⟩)
        · rw [Function.update_of_ne (hne u h1), Function.update_of_ne (hne v h2)]
          exact f1 u h1 v h2 huv
      · intro e he
        rcases Finset.mem_insert.1 he with rfl | he
        · rwa [Function.update_self]
        · rw [Function.update_of_ne (hne e (Finset.mem_union_right _ he))]
          exact f2 e he
      · intro j
        have e1 : (S.filter fun e => Function.update f a i e = j) = S.filter fun e => f e = j :=
          Finset.filter_congr fun e he => by
            rw [Function.update_of_ne (hne e (Finset.mem_union_right _ he))]
        rw [Finset.filter_insert, Function.update_self, e1]
        split_ifs with hij
        · rw [← hij]
          exact (Finset.card_insert_le _ _).trans hi'
        · exact f3 j
  exact key E subset_rfl


/-- Independent groups. The product weight on placements makes functions of disjoint sets of
coordinates independent. -/
theorem ind0 {K : Type} [Fintype K] {n : ℕ} (w : K → ℝ) (S : Finset (Fin n))
    (f g : (Fin n → K) → ℝ) (hf : ∀ κ κ', (∀ t ∈ S, κ t = κ' t) → f κ = f κ')
    (hg : ∀ κ κ', (∀ t, t ∉ S → κ t = κ' t) → g κ = g κ') :
    (∑ κ : Fin n → K, (∏ t, w (κ t)) * f κ) * (∑ κ : Fin n → K, (∏ t, w (κ t)) * g κ) =
      (∑ κ : Fin n → K, ∏ t, w (κ t)) * ∑ κ : Fin n → K, (∏ t, w (κ t)) * (f κ * g κ) := by
  classical
  let e : ((Fin n → K) × (Fin n → K)) → ((Fin n → K) × (Fin n → K)) :=
    fun x => (S.piecewise x.1 x.2, S.piecewise x.2 x.1)
  have he : Function.Involutive e := by
    intro x
    refine Prod.ext ?_ ?_
    · funext t
      by_cases h : t ∈ S <;> simp [e, h]
    · funext t
      by_cases h : t ∈ S <;> simp [e, h]
  rw [mul_comm (∑ κ : Fin n → K, ∏ t, w (κ t))]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product']
  rw [Finset.univ_product_univ]
  rw [← Equiv.sum_comp (he.toPerm e) fun x : (Fin n → K) × (Fin n → K) =>
    (∏ t, w (x.1 t)) * (f x.1 * g x.1) * ∏ t, w (x.2 t)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : f (e x).1 = f x.1 := hf _ _ fun t ht => by simp [e, ht]
  have e2 : g (e x).1 = g x.2 := hg _ _ fun t ht => by simp [e, ht]
  have e3 : (∏ t, w ((e x).1 t)) * ∏ t, w ((e x).2 t) = (∏ t, w (x.1 t)) * ∏ t, w (x.2 t) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases h : t ∈ S
    · simp [e, h]
    · simp [e, h, mul_comm]
  change _ = (∏ t, w ((e x).1 t)) * (f (e x).1 * g (e x).1) * ∏ t, w ((e x).2 t)
  rw [e1, e2]
  linear_combination (-(f x.1 * g x.2)) * e3

theorem ex1 {K : Type} [Fintype K] {n : ℕ} (w : K → ℝ) (hw : ∑ k, w k = 1) (t₀ : Fin n) (f : K → ℝ) :
    ∑ κ : Fin n → K, (∏ t, w (κ t)) * f (κ t₀) = ∑ k, w k * f k := by
  classical
  have h1 : ∀ κ : Fin n → K, (∏ t, w (κ t)) * f (κ t₀) =
      ∏ t, (w (κ t) * if t = t₀ then f (κ t) else 1) := by
    intro κ
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ t₀ fun t => f (κ t)]
    simp
  rw [Finset.sum_congr rfl fun κ _ => h1 κ]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset K))
    fun t k => w k * if t = t₀ then f k else 1
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, Finset.prod_eq_single t₀]
  · simp
  · intro t _ ht
    simp [ht, hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem ex0 {K : Type} [Fintype K] {n : ℕ} (w : K → ℝ) (hw : ∑ k, w k = 1) :
    ∑ κ : Fin n → K, ∏ t, w (κ t) = 1 := by
  classical
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset K)) fun _ k => w k
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  simp [hw]

theorem exs {K : Type} [Fintype K] [DecidableEq K] {n : ℕ} (w : K → ℝ) (hw : ∑ k, w k = 1)
    (t₁ : Fin n) (G : K → (Fin n → K) → ℝ)
    (hG : ∀ k κ κ', (∀ t, t ≠ t₁ → κ t = κ' t) → G k κ = G k κ') :
    ∑ κ : Fin n → K, (∏ t, w (κ t)) * G (κ t₁) κ =
      ∑ k, w k * ∑ κ : Fin n → K, (∏ t, w (κ t)) * G k κ := by
  have h1 : ∀ κ : Fin n → K, (∏ t, w (κ t)) * G (κ t₁) κ =
      ∑ k, (∏ t, w (κ t)) * ((if κ t₁ = k then 1 else 0) * G k κ) := by
    intro κ
    rw [← Finset.mul_sum]
    congr 1
    simp [ite_mul]
  rw [Finset.sum_congr rfl fun κ _ => h1 κ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 := ind0 w {t₁} (fun κ : Fin n → K => if κ t₁ = k then (1 : ℝ) else 0) (G k)
    (fun κ κ' h => by simp only [h t₁ (Finset.mem_singleton_self _)])
    (fun κ κ' h => hG k κ κ' fun t ht => h t (by simpa using ht))
  rw [ex0 w hw, one_mul, ex1 w hw t₁ fun l => if l = k then (1 : ℝ) else 0] at h2
  rw [← h2]
  congr 1
  simp

theorem ex2 {K : Type} [Fintype K] [DecidableEq K] {n : ℕ} (w : K → ℝ) (hw : ∑ k, w k = 1)
    (t₁ t₂ : Fin n) (h12 : t₁ ≠ t₂) (G : K → K → ℝ) :
    ∑ κ : Fin n → K, (∏ t, w (κ t)) * G (κ t₁) (κ t₂) = ∑ k, w k * ∑ l, w l * G k l := by
  rw [exs w hw t₁ (fun k κ => G k (κ t₂)) fun k κ κ' h => by rw [h t₂ h12.symm]]
  exact Finset.sum_congr rfl fun k _ => by rw [ex1 w hw t₂ fun l => G k l]

theorem ex3 {K : Type} [Fintype K] [DecidableEq K] {n : ℕ} (w : K → ℝ) (hw : ∑ k, w k = 1)
    (t₁ t₂ t₃ : Fin n) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) (G : K → K → K → ℝ) :
    ∑ κ : Fin n → K, (∏ t, w (κ t)) * G (κ t₁) (κ t₂) (κ t₃) =
      ∑ k, w k * ∑ l, w l * ∑ q, w q * G k l q := by
  rw [exs w hw t₁ (fun k κ => G k (κ t₂) (κ t₃)) fun k κ κ' h => by rw [h t₂ h12.symm, h t₃ h13.symm]]
  exact Finset.sum_congr rfl fun k _ => by rw [ex2 w hw t₂ t₃ h23 fun l q => G k l q]

/-- Second moment method for finitely many sums of functions with few conflicts. -/
theorem pick {K D : Type} [Fintype K] [Fintype D] {n : ℕ} (w : K → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hw : ∑ k, w k = 1) (f : D → Fin n → (Fin n → K) → ℝ) (S : D → Fin n → Finset (Fin n))
    (hf0 : ∀ d v κ, 0 ≤ f d v κ) (hf1 : ∀ d v κ, f d v κ ≤ 1)
    (hS : ∀ d v κ κ', (∀ t ∈ S d v, κ t = κ' t) → f d v κ = f d v κ') (B : ℕ)
    (hB : ∀ d v, (Finset.univ.filter fun v' => ¬ Disjoint (S d v) (S d v')).card ≤ B) (ε : ℝ)
    (hε : 0 ≤ ε) (hn : (Fintype.card D : ℝ) * (n * B) ≤ (ε * n) ^ 2) :
    ∃ κ : Fin n → K, (∀ t, w (κ t) ≠ 0) ∧
      ∀ d, ∑ v, f d v κ ≤ ∑ v, (∑ κ' : Fin n → K, (∏ t, w (κ' t)) * f d v κ') + ε * n := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : (Fin n → K) → ℝ, ∀ κ, P κ = ∏ t, w (κ t) := ⟨_, fun _ => rfl⟩
  have P0 : ∀ κ, 0 ≤ P κ := fun κ => by rw [hP]; exact Finset.prod_nonneg fun t _ => hw0 _
  have P1 : ∑ κ, P κ = 1 := by simp only [hP]; exact ex0 w hw
  obtain ⟨E, hE⟩ : ∃ E : D → Fin n → ℝ, ∀ d v, E d v = ∑ κ, P κ * f d v κ := ⟨_, fun _ _ => rfl⟩
  have E0 : ∀ d v, 0 ≤ E d v := fun d v => by
    rw [hE]; exact Finset.sum_nonneg fun κ _ => mul_nonneg (P0 κ) (hf0 d v κ)
  have cov : ∀ d v v', ∑ κ, P κ * ((f d v κ - E d v) * (f d v' κ - E d v')) ≤
      if ¬ Disjoint (S d v) (S d v') then 1 else 0 := by
    intro d v v'
    have h1 : ∑ κ, P κ * ((f d v κ - E d v) * (f d v' κ - E d v')) =
        ∑ κ, P κ * (f d v κ * f d v' κ) - E d v * E d v' := by
      have : ∀ κ, P κ * ((f d v κ - E d v) * (f d v' κ - E d v')) =
          P κ * (f d v κ * f d v' κ) - (P κ * f d v κ) * E d v' - (P κ * f d v' κ) * E d v +
            P κ * (E d v * E d v') := fun κ => by ring
      rw [Finset.sum_congr rfl fun κ _ => this κ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← hE, ← hE, P1]
      ring
    rw [h1]
    split_ifs with h
    · have h2 := ind0 w (S d v) (f d v) (f d v') (hS d v) fun κ κ' hh =>
        hS d v' κ κ' fun t ht => hh t fun ht' => (Finset.disjoint_left.1 h) ht' ht
      rw [ex0 w hw, one_mul] at h2
      simp only [← hP, ← hE] at h2
      linarith
    · have h2 : ∑ κ, P κ * (f d v κ * f d v' κ) ≤ ∑ κ, P κ := Finset.sum_le_sum fun κ _ => by
        have := mul_le_one₀ (hf1 d v κ) (hf0 d v' κ) (hf1 d v' κ)
        exact mul_le_of_le_one_right (P0 κ) this
      have := mul_nonneg (E0 d v) (E0 d v')
      linarith
  have var : ∀ d, ∑ κ, P κ * (∑ v, (f d v κ - E d v)) ^ 2 ≤ n * B := by
    intro d
    have h1 : ∑ κ, P κ * (∑ v, (f d v κ - E d v)) ^ 2 =
        ∑ v, ∑ v', ∑ κ, P κ * ((f d v κ - E d v) * (f d v' κ - E d v')) := by
      have : ∀ κ, P κ * (∑ v, (f d v κ - E d v)) ^ 2 =
          ∑ v, ∑ v', P κ * ((f d v κ - E d v) * (f d v' κ - E d v')) := fun κ => by
        rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl fun κ _ => this κ, Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
    rw [h1]
    have h2 : ∀ v ∈ (Finset.univ : Finset (Fin n)),
        ∑ v', ∑ κ, P κ * ((f d v κ - E d v) * (f d v' κ - E d v')) ≤ (B : ℝ) := by
      intro v _
      refine (Finset.sum_le_sum fun v' _ => cov d v v').trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hB d v
    have h3 := Finset.sum_le_card_nsmul _ _ _ h2
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    exact h3
  have tot : ∑ κ, P κ * ∑ d, (∑ v, (f d v κ - E d v)) ^ 2 ≤ ∑ κ, P κ * (ε * n) ^ 2 := by
    rw [← Finset.sum_mul, P1, one_mul]
    refine le_trans ?_ hn
    have : ∀ κ, P κ * ∑ d, (∑ v, (f d v κ - E d v)) ^ 2 =
        ∑ d, P κ * (∑ v, (f d v κ - E d v)) ^ 2 := fun κ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl fun κ _ => this κ, Finset.sum_comm]
    have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun d (_ : d ∈ Finset.univ) => var d
    rw [Finset.card_univ, nsmul_eq_mul] at h3
    exact h3
  obtain ⟨κ, h1, h2⟩ : ∃ κ, P κ ≠ 0 ∧ ∑ d, (∑ v, (f d v κ - E d v)) ^ 2 ≤ (ε * n) ^ 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨κ₀, -, hκ₀⟩ : ∃ κ ∈ (Finset.univ : Finset (Fin n → K)), P κ ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [P1]; exact one_ne_zero)
    refine absurd tot (not_le.2 (Finset.sum_lt_sum (fun κ _ => ?_) ⟨κ₀, Finset.mem_univ _, ?_⟩))
    · by_cases h : P κ = 0
      · rw [h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hcon κ h).le (P0 κ)
    · exact mul_lt_mul_of_pos_left (hcon κ₀ hκ₀) (lt_of_le_of_ne (P0 κ₀) (Ne.symm hκ₀))
  refine ⟨κ, fun t ht => h1 ?_, fun d => ?_⟩
  · rw [hP]
    exact Finset.prod_eq_zero (Finset.mem_univ t) ht
  · have h3 : (∑ v, (f d v κ - E d v)) ^ 2 ≤ (ε * n) ^ 2 :=
      (Finset.single_le_sum (f := fun d => (∑ v, (f d v κ - E d v)) ^ 2) (fun d _ => sq_nonneg _)
        (Finset.mem_univ d)).trans h2
    have h4 := abs_le_of_sq_le_sq h3 (by positivity)
    have h5 := (abs_le.1 h4).2
    rw [Finset.sum_sub_distrib] at h5
    simp only [← hP, ← hE]
    linarith

/-- Exact distribution by Hall's theorem. -/
theorem hall {n N m : ℕ} (hn : n = N * m) (J : Finset (Fin n)) (φ : Fin n → Fin N)
    (A : Fin n → Finset (Fin N)) (hm : ∀ i, ((Finset.univ.filter fun u => u ∉ J ∧ φ u = i).card) ≤ m)
    (hA : ∀ T : Finset (Fin n), T ⊆ J →
      T.card ≤ ∑ i ∈ T.biUnion A, (m - (Finset.univ.filter fun u => u ∉ J ∧ φ u = i).card)) :
    ∃ φ' : Fin n → Fin N, (∀ u, u ∉ J → φ' u = φ u) ∧ (∀ u ∈ J, φ' u ∈ A u) ∧
      ∀ i, (Finset.univ.filter fun u => φ' u = i).card = m := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : Fin N → ℕ, ∀ i, L i = (Finset.univ.filter fun u => u ∉ J ∧ φ u = i).card :=
    ⟨_, fun _ => rfl⟩
  simp only [← hL] at hm hA
  let sl : {v // v ∈ J} → Finset (Σ i : Fin N, Fin (m - L i)) := fun v => (A v).sigma fun _ => Finset.univ
  obtain ⟨e, he, he'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective sl).1 (by
    intro T
    have h1 := hA (T.map (Function.Embedding.subtype _)) (by
      intro v hv
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hv
      exact x.2)
    rw [Finset.card_map] at h1
    refine h1.trans (le_of_eq ?_)
    have h2 : T.biUnion sl = ((T.map (Function.Embedding.subtype _)).biUnion A).sigma fun _ => Finset.univ := by
      ext ⟨i, x⟩
      simp [sl]
    rw [h2, Finset.card_sigma]
    simp)
  let φ' : Fin n → Fin N := fun u => if h : u ∈ J then (e ⟨u, h⟩).1 else φ u
  have h1 : ∀ u, u ∉ J → φ' u = φ u := fun u hu => dif_neg hu
  have h2 : ∀ u (h : u ∈ J), φ' u = (e ⟨u, h⟩).1 := fun u hu => dif_pos hu
  have h3 : ∀ i, (Finset.univ.filter fun u => φ' u = i).card ≤ m := by
    intro i
    have k1 : (Finset.univ.filter fun u => φ' u = i) ⊆
        (Finset.univ.filter fun u => u ∉ J ∧ φ u = i) ∪ J.filter fun u => φ' u = i := by
      intro u hu
      have hu' := (Finset.mem_filter.1 hu).2
      by_cases h : u ∈ J
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, hu'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, by rw [← h1 u h]; exact hu'⟩)
    have k2 : (J.filter fun u => φ' u = i).card ≤ m - L i := by
      have k4 : (J.filter fun u => φ' u = i).card = (Finset.univ.filter fun v : {v // v ∈ J} => (e v).1 = i).card := by
        refine (Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_).symm
        · intro v hv
          exact Finset.mem_filter.2 ⟨v.2, by rw [h2 v.1 v.2]; exact (Finset.mem_filter.1 hv).2⟩
        · intro v _ v' _ h
          exact Subtype.ext h
        · intro u hu
          obtain ⟨u1, u2⟩ := Finset.mem_filter.1 hu
          exact ⟨⟨u, u1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← h2 u u1]; exact u2⟩, rfl⟩
      have k5 : (Finset.univ.filter fun v : {v // v ∈ J} => (e v).1 = i).card ≤
          (({i} : Finset (Fin N)).sigma fun i => (Finset.univ : Finset (Fin (m - L i)))).card :=
        Finset.card_le_card_of_injOn e (fun v hv => by
          have := (Finset.mem_filter.1 hv).2
          exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_singleton.2 this, Finset.mem_univ _⟩)) he.injOn
      rw [Finset.card_sigma, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin] at k5
      omega
    have k3 := (Finset.card_le_card k1).trans (Finset.card_union_le _ _)
    rw [← hL] at k3
    have := hm i
    omega
  refine ⟨φ', h1, fun u hu => ?_, fun i => ?_⟩
  · rw [h2 u hu]
    exact (Finset.mem_sigma.1 (he' ⟨u, hu⟩)).1
  · have k1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
      (f := φ') fun _ _ => Finset.mem_univ _
    rw [Finset.card_univ, Fintype.card_fin] at k1
    have k2 : ∑ i, (Finset.univ.filter fun u => φ' u = i).card = ∑ _i : Fin N, m := by
      rw [← k1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hn]
    exact (Finset.sum_eq_sum_iff_of_le fun i _ => h3 i).1 k2 i (Finset.mem_univ _)

/-- Probability that the common neighborhood of a linking vertex is inside `W`. -/
theorem prob {n N : ℕ} (hN0 : 0 < N) (F : SimpleGraph (Fin n)) (R : SimpleGraph (Fin N))
    (hF : ∀ u, {v | F.Adj u v}.ncard ≤ 3) (p : Fin n → Fin 4) (g : Fin n → Fin n)
    (w : (Fin 4 → Fin N) → ℝ) (hw : ∑ k, w k = 1)
    (hmar : ∀ s i, ∑ k ∈ Finset.univ.filter (fun k : Fin 4 → Fin N => k s = i), w k = 1 / N)
    (W : Finset (Fin N)) (c : ℝ)
    (h3 : ({q : Fin N × Fin N × Fin N | ∀ x, R.Adj q.1 x → R.Adj q.2.1 x → R.Adj q.2.2 x →
          x ∈ W}.ncard : ℝ) ≤ (1 - c) * W.card * (N : ℝ) ^ 2)
    (h2 : ∀ s t u : Fin 4, ∑ q : (Fin 4 → Fin N) × (Fin 4 → Fin N),
            Set.indicator {q | ∀ x, R.Adj (q.1 s) x → R.Adj (q.1 t) x → R.Adj (q.2 u) x → x ∈ W}
              (fun q => w q.1 * w q.2) q ≤ (1 - c) * W.card / N)
    (v x y : Fin n) (hx : F.Adj v x) (hy : F.Adj v y) (hxy : g x ≠ g y)
    (h : (Fin n → Fin 4 → Fin N) → ℝ)
    (hh : ∀ κ, h κ = Set.indicator {κ | ∀ j, (∀ u, F.Adj v u → R.Adj (κ (g u) (p u)) j) → j ∈ W}
      (fun _ => (1 : ℝ)) κ) :
    ∑ κ : Fin n → Fin 4 → Fin N, (∏ t, w (κ t)) * h κ ≤ (1 - c) * W.card / N := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have two : ∀ a b d : Fin n, g a = g b → g a ≠ g d → (∀ u, F.Adj v u ↔ u = a ∨ u = b ∨ u = d) →
      ∑ κ : Fin n → Fin 4 → Fin N, (∏ t, w (κ t)) * h κ ≤ (1 - c) * W.card / N := by
    intro a b d hab had hu
    refine le_trans (le_of_eq ?_) (h2 (p a) (p b) (p d))
    have e1 : ∀ κ : Fin n → Fin 4 → Fin N, h κ = (fun k l : Fin 4 → Fin N =>
        if ∀ x, R.Adj (k (p a)) x → R.Adj (k (p b)) x → R.Adj (l (p d)) x → x ∈ W then (1 : ℝ) else 0)
          (κ (g a)) (κ (g d)) := by
      intro κ
      rw [hh, Set.indicator_apply]
      simp only [Set.mem_setOf_eq, hu, forall_eq_or_imp, forall_eq, ← hab, and_imp]
    rw [Finset.sum_congr rfl fun κ _ => by rw [e1 κ], ex2 w hw (g a) (g d) had (fun k l : Fin 4 → Fin N =>
        if ∀ x, R.Adj (k (p a)) x → R.Adj (k (p b)) x → R.Adj (l (p d)) x → x ∈ W then (1 : ℝ) else 0), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    split_ifs <;> ring
  obtain ⟨z, hz⟩ : ∃ z, ∀ u, F.Adj v u ↔ u = x ∨ u = y ∨ u = z := by
    have k0 : x ≠ y := fun h => hxy (by rw [h])
    have k1 := hF v
    rw [ncF] at k1
    by_cases k2 : ∃ z, F.Adj v z ∧ z ≠ x ∧ z ≠ y
    · obtain ⟨z, z1, z2, z3⟩ := k2
      refine ⟨z, fun u => ⟨fun hu => ?_, ?_⟩⟩
      · have k3 : ({x, y, z} : Finset (Fin n)) = Finset.univ.filter fun u => F.Adj v u := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rcases ht with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_eq_three.2 ⟨x, y, z, k0, z2.symm, z3.symm, rfl⟩]
            exact k1
        have k4 : u ∈ ({x, y, z} : Finset (Fin n)) := by
          rw [k3]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
        simpa using k4
      · rintro (rfl | rfl | rfl) <;> assumption
    · push Not at k2
      refine ⟨y, fun u => ⟨fun hu => ?_, ?_⟩⟩
      · by_cases h : u = x
        · exact Or.inl h
        · exact Or.inr (Or.inl (k2 u hu h))
      · rintro (rfl | rfl | rfl) <;> assumption
  by_cases a1 : g x = g z
  · exact two x z y a1 hxy fun u => by rw [hz]; tauto
  by_cases a2 : g y = g z
  · exact two y z x a2 hxy.symm fun u => by rw [hz]; tauto
  -- three groups
  have e1 : ∀ κ : Fin n → Fin 4 → Fin N, h κ = (fun k l q : Fin 4 → Fin N =>
      if ∀ j, R.Adj (k (p x)) j → R.Adj (l (p y)) j → R.Adj (q (p z)) j → j ∈ W then (1 : ℝ) else 0)
        (κ (g x)) (κ (g y)) (κ (g z)) := by
    intro κ
    rw [hh, Set.indicator_apply]
    simp only [Set.mem_setOf_eq, hz, forall_eq_or_imp, forall_eq, and_imp]
  have push : ∀ (s : Fin 4) (G : Fin N → ℝ), ∑ k, w k * G (k s) = ∑ i, 1 / N * G i := by
    intro s G
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun k : Fin 4 → Fin N => k s)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hmar s i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2]
  rw [Finset.sum_congr rfl fun κ _ => by rw [e1 κ], ex3 w hw (g x) (g y) (g z) hxy a1 a2 (fun k l q : Fin 4 → Fin N =>
      if ∀ j, R.Adj (k (p x)) j → R.Adj (l (p y)) j → R.Adj (q (p z)) j → j ∈ W then (1 : ℝ) else 0)]
  have e2 : ∀ i j : Fin N, ∑ q, w q * (if ∀ t, R.Adj i t → R.Adj j t → R.Adj (q (p z)) t → t ∈ W then (1 : ℝ) else 0) =
      ∑ l, 1 / N * (if ∀ t, R.Adj i t → R.Adj j t → R.Adj l t → t ∈ W then (1 : ℝ) else 0) := fun i j =>
    push (p z) fun l => if ∀ t, R.Adj i t → R.Adj j t → R.Adj l t → t ∈ W then (1 : ℝ) else 0
  have e3 : ∀ i : Fin N, ∑ l, w l * ∑ q, w q * (if ∀ t, R.Adj i t → R.Adj (l (p y)) t → R.Adj (q (p z)) t → t ∈ W then (1 : ℝ) else 0) =
      ∑ j, 1 / N * ∑ l, 1 / N * (if ∀ t, R.Adj i t → R.Adj j t → R.Adj l t → t ∈ W then (1 : ℝ) else 0) := fun i => by
    rw [Finset.sum_congr rfl fun l _ => by rw [e2 i (l (p y))]]
    exact push (p y) fun j => ∑ l, 1 / N * (if ∀ t, R.Adj i t → R.Adj j t → R.Adj l t → t ∈ W then (1 : ℝ) else 0)
  rw [Finset.sum_congr rfl fun k _ => by rw [e3 (k (p x))]]
  rw [push (p x) fun i => ∑ j, 1 / N * ∑ l, 1 / N * (if ∀ t, R.Adj i t → R.Adj j t → R.Adj l t → t ∈ W then (1 : ℝ) else 0)]
  rw [ncF, Finset.card_filter] at h3
  push_cast at h3
  rw [Fintype.sum_prod_type] at h3
  simp only [Fintype.sum_prod_type] at h3
  simp only [← Finset.mul_sum]
  have e4 : (1 - c) * W.card / N = 1 / N * (1 / N * (1 / N * ((1 - c) * W.card * (N : ℝ) ^ 2))) := by
    field_simp
  rw [e4]
  gcongr

set_option maxHeartbeats 1000000 in
theorem many : Three → Pairs → Many := by
  classical
  intro h₁ h₂ γ c₁ hγ hγ' hc₁
  obtain ⟨c', hc', h₁⟩ := h₁ γ hγ hγ'
  obtain ⟨c'', hc'', h₂⟩ := h₂ γ hγ hγ'
  obtain ⟨c, hc, hc1, hcc', hcc''⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ c' ∧ c ≤ c'' :=
    ⟨min 1 (min c' c''), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨d₁, hd₁, hd1, hdc⟩ : ∃ d₁ : ℝ, 0 < d₁ ∧ d₁ ≤ 1 ∧ d₁ ≤ c₁ :=
    ⟨min 1 c₁, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨a, haδ⟩ : ∃ a, a = c * d₁ / 1000 := ⟨_, rfl⟩
  have hcd : 0 < c * d₁ := by positivity
  have hcd1 : c * d₁ ≤ d₁ := mul_le_of_le_one_left hd₁.le hc1
  have pa : 0 < a := by rw [haδ]; positivity
  refine ⟨a, pa, fun r₀ C => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = c * d₁ / (16 * (r₀ + 1)) := ⟨_, rfl⟩
  have pε : 0 < ε := by rw [hε]; positivity
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge ((r₀ + 2 ^ r₀ : ℝ) * (9 * C + C) / ε ^ 2 + 1 / a + 1)
  refine ⟨m₁, ?_⟩
  intro n N r m hn hN hNr hm F R U X J φ₀ p g hF' hRd hRs hU hUl hXc hgood hgC' hJi hJn hJc
  have hF : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3 := fun u => by
    rw [← ncF]; exact hF' u
  have hr : 0 < r := by
    by_contra h
    have h0 : r = 0 := by omega
    obtain ⟨i, hi, -⟩ := hRs ∅ (by rw [h0]; simp)
    exact absurd hi (Finset.notMem_empty i)
  have hN0' : 0 < N := by omega
  have hN4 : (N : ℝ) = 4 * r := by exact_mod_cast hN
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0'
  have hNr' : (N : ℝ) ≤ r₀ := by exact_mod_cast hNr
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hmm : (m₁ : ℝ) ≤ m := by exact_mod_cast hm
  have q1 : 0 ≤ (r₀ + 2 ^ r₀ : ℝ) * (9 * C + C) / ε ^ 2 := by positivity
  have q2 : 0 < 1 / a := by positivity
  have hm1 : (r₀ + 2 ^ r₀ : ℝ) * (9 * C + C) ≤ ε ^ 2 * m := by
    have : (r₀ + 2 ^ r₀ : ℝ) * (9 * C + C) / ε ^ 2 ≤ m := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hm2 : 1 ≤ a * m := by
    have : 1 / a ≤ m := by linarith
    rw [div_le_iff₀ pa] at this
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hnr : (n : ℝ) = N * m := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by rw [hnr]; positivity
  have hmn : (m : ℝ) ≤ n := by rw [hnr]; exact le_mul_of_one_le_left hm0.le hN1
  have hεn : ε * n ≤ c * d₁ / 16 * m := by
    have h1 : ε * N ≤ c * d₁ / 16 := by
      rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (show (N : ℝ) ≤ r₀ + 1 by linarith) hcd.le
      linarith
    have := mul_le_mul_of_nonneg_right h1 hm0.le
    rw [hnr]
    linarith
  -- common neighbors
  have hγ3 : γ ^ 3 ≤ 1 := pow_le_one₀ hγ.le (by linarith)
  have hcn : ∀ T : Finset (Fin N), T.card ≤ 3 →
      24 / 100 * (N : ℝ) ≤ (Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i).card := by
    intro T hT
    have hnR : ∀ j, ((Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) ≤ (1 + 1 / 10 ^ 6) * r := by
      intro j
      have k1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => R.Adj j i)
      rw [Finset.card_univ, Fintype.card_fin] at k1
      have k2 : ((Finset.univ.filter fun i => R.Adj j i).card : ℝ) +
        (Finset.univ.filter fun i => ¬ R.Adj j i).card = N := by exact_mod_cast k1
      have k3 := hRd j
      rw [ncF] at k3
      have k4 := mul_le_mul_of_nonneg_right hγ3 hr0.le
      linarith
    have k1 : (Finset.univ : Finset (Fin N)) ⊆ (Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i) ∪
        T.biUnion fun j => Finset.univ.filter fun i => ¬ R.Adj j i := by
      intro i _
      by_cases hi' : ∀ j ∈ T, R.Adj j i
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)
      · push Not at hi'
        obtain ⟨j, hj, hj'⟩ := hi'
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hj,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩⟩)
    have k2 := (Finset.card_le_card k1).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ, Fintype.card_fin] at k2
    have k3 : (N : ℝ) ≤ (Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i).card +
      (T.biUnion fun j => Finset.univ.filter fun i => ¬ R.Adj j i).card := by exact_mod_cast k2
    have g1 : ((T.biUnion fun j => Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) ≤
        ∑ j ∈ T, ((Finset.univ.filter fun i => ¬ R.Adj j i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have g2 := Finset.sum_le_card_nsmul T _ _ fun j _ => hnR j
    rw [nsmul_eq_mul] at g2
    have g3 : (T.card : ℝ) ≤ 3 := by exact_mod_cast hT
    have g4 := mul_le_mul_of_nonneg_right g3 (show 0 ≤ (1 + 1 / 10 ^ 6) * (r : ℝ) by positivity)
    linarith
  obtain ⟨w, w0, wK, wm, w2⟩ := h₂ N r hr hN R hRd hRs
  have w1 : ∑ k, w k = 1 := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun k : Fin 4 → Fin N => k 0),
      Finset.sum_congr rfl fun i _ => wm 0 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  -- parts of the guest
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : Finset (Fin n), ∀ v, v ∈ V₀ ↔ v ∉ U ∪ X ∪ J :=
    ⟨Finset.univ.filter fun v => v ∉ U ∪ X ∪ J, fun v => by simp⟩
  obtain ⟨X', hX'⟩ : ∃ X' : Finset (Fin n), ∀ v, v ∈ X' ↔ v ∉ U ∧ (v ∈ X ∨ ∃ u ∈ U, F.Adj u v) :=
    ⟨Finset.univ.filter fun v => v ∉ U ∧ (v ∈ X ∨ ∃ u ∈ U, F.Adj u v), fun v => by simp⟩
  obtain ⟨J₂, hJ₂⟩ : ∃ J₂ : Finset (Fin n), ∀ v, v ∈ J₂ ↔ (v ∈ J ∧ v ∉ U ∧ v ∉ X') ∧ ∃ u ∈ X', F.Adj u v :=
    ⟨Finset.univ.filter fun v => (v ∈ J ∧ v ∉ U ∧ v ∉ X') ∧ ∃ u ∈ X', F.Adj u v, fun v => by simp⟩
  obtain ⟨J₃, hJ₃⟩ : ∃ J₃ : Finset (Fin n), ∀ v, v ∈ J₃ ↔ (v ∈ J ∧ v ∉ U ∧ v ∉ X') ∧ ¬ ∃ u ∈ X', F.Adj u v :=
    ⟨Finset.univ.filter fun v => (v ∈ J ∧ v ∉ U ∧ v ∉ X') ∧ ¬ ∃ u ∈ X', F.Adj u v, fun v => by simp⟩
  have hgC : ∀ t, (V₀.filter fun u => g u = t).card ≤ C := by
    intro t
    have := hgC' t
    rw [ncF] at this
    refine le_trans (Finset.card_le_card fun v hv => ?_) this
    obtain ⟨v1, v2⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hV₀ v).1 v1, v2⟩
  have cover : ∀ v, v ∈ U ∨ v ∈ X' ∨ v ∈ J₂ ∨ v ∈ J₃ ∨ (v ∈ V₀ ∧ v ∉ X') := by
    intro v
    by_cases h1 : v ∈ U
    · exact Or.inl h1
    by_cases h2 : v ∈ X'
    · exact Or.inr (Or.inl h2)
    by_cases h3 : v ∈ J
    · by_cases h4 : ∃ u ∈ X', F.Adj u v
      · exact Or.inr (Or.inr (Or.inl ((hJ₂ v).2 ⟨⟨h3, h1, h2⟩, h4⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ((hJ₃ v).2 ⟨⟨h3, h1, h2⟩, h4⟩))))
    · have h4 : v ∉ X := fun h => h2 ((hX' v).2 ⟨h1, Or.inl h⟩)
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨(hV₀ v).2 (by simp [h1, h3, h4]), h2⟩)))
  have nJ₃ : ∀ v ∈ J₃, ∀ u, F.Adj v u → u ∈ V₀ ∧ u ∉ X' := by
    intro v hv u huv
    obtain ⟨⟨v1, v2, v3⟩, v4⟩ := (hJ₃ v).1 hv
    have u1 : u ∉ U := fun h => v3 ((hX' v).2 ⟨v2, Or.inr ⟨u, h, huv.symm⟩⟩)
    have u2 : u ∉ X' := fun h => v4 ⟨u, h, huv.symm⟩
    have u3 : u ∉ J := fun h => hJi v v1 u h huv
    have u4 : u ∉ X := fun h => u2 ((hX' u).2 ⟨u1, Or.inl h⟩)
    exact ⟨(hV₀ u).2 (by simp [u1, u3, u4]), u2⟩
  -- sizes
  have hUl' : ∀ i, ((U.filter fun u => φ₀ u = i).card : ℝ) ≤ a * m := fun i => by
    have := hUl i
    rw [ncF] at this
    refine le_trans (le_of_eq ?_) this
    congr 2
    ext u
    simp
  have hUc : (U.card : ℝ) ≤ a * n := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := U) (t := Finset.univ) (f := φ₀) fun _ _ => Finset.mem_univ _
    have h2 : (U.card : ℝ) = ∑ i, ((U.filter fun u => φ₀ u = i).card : ℝ) := by exact_mod_cast h1
    have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i (_ : i ∈ Finset.univ) => hUl' i
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← h2] at h3
    rw [hnr]
    linarith
  have hX'c : (X'.card : ℝ) ≤ 4 * (a * n) := by
    have h1 : X' ⊆ X ∪ U.biUnion fun u => Finset.univ.filter fun v => F.Adj u v := by
      intro v hv
      rcases ((hX' v).1 hv).2 with h | ⟨u, hu, huv⟩
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩⟩)
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ 3 fun u _ => hF u) _))
    have h3 : (X'.card : ℝ) ≤ X.card + U.card * 3 := by exact_mod_cast h2
    linarith
  have hEc : ((X' ∪ J₂).card : ℝ) ≤ 16 * (a * n) := by
    have h1 : X' ∪ J₂ ⊆ X' ∪ X'.biUnion fun u => Finset.univ.filter fun v => F.Adj u v := by
      refine Finset.union_subset_union_right fun v hv => ?_
      obtain ⟨-, u, hu, huv⟩ := (hJ₂ v).1 hv
      exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, huv⟩⟩
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ 3 fun u _ => hF u) _))
    have h3 : ((X' ∪ J₂).card : ℝ) ≤ X'.card + X'.card * 3 := by exact_mod_cast h2
    linarith
  have hJ₃c : d₁ / 2 * n ≤ J₃.card := by
    have h1 : J ⊆ J₃ ∪ (U ∪ (X' ∪ J₂)) := by
      intro v hv
      simp only [Finset.mem_union]
      by_cases h1 : v ∈ U
      · tauto
      by_cases h2 : v ∈ X'
      · tauto
      by_cases h4 : ∃ u ∈ X', F.Adj u v
      · exact Or.inr (Or.inr (Or.inr ((hJ₂ v).2 ⟨⟨hv, h1, h2⟩, h4⟩)))
      · exact Or.inl ((hJ₃ v).2 ⟨⟨hv, h1, h2⟩, h4⟩)
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h3 : (J.card : ℝ) ≤ J₃.card + (U.card + (X' ∪ J₂).card) := by exact_mod_cast h2
    have h4 := mul_le_mul_of_nonneg_right hdc hn0.le
    have h5 : a * n ≤ d₁ / 1000 * n := mul_le_mul_of_nonneg_right (by rw [haδ]; linarith) hn0.le
    linarith
  have hV₀c : (V₀.card : ℝ) + J₃.card ≤ n := by
    have h1 : Disjoint V₀ J₃ := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      exact (hV₀ v).1 hv (Finset.mem_union_right _ ((hJ₃ v).1 hv').1.1)
    have h2 := Finset.card_le_univ (V₀ ∪ J₃)
    rw [Finset.card_union_of_disjoint h1, Fintype.card_fin] at h2
    exact_mod_cast h2
  -- random placement
  let f : (Fin N ⊕ Finset (Fin N)) → Fin n → (Fin n → Fin 4 → Fin N) → ℝ := fun d v κ =>
    Sum.elim (fun i => if v ∈ V₀ ∧ κ (g v) (p v) = i then 1 else 0)
      (fun W => if v ∈ J₃ ∧ ∀ j, (∀ u, F.Adj v u → R.Adj (κ (g u) (p u)) j) → j ∈ W then 1 else 0) d
  let S : (Fin N ⊕ Finset (Fin N)) → Fin n → Finset (Fin n) := fun d v =>
    Sum.elim (fun _ => if v ∈ V₀ then {g v} else ∅)
      (fun _ => if v ∈ J₃ then (Finset.univ.filter fun u => F.Adj v u).image g else ∅) d
  obtain ⟨κ, κ0, hκ⟩ := pick w w0 w1 f S
    (by
      rintro (i | W) v κ
      · simp only [f, Sum.elim_inl]; split_ifs <;> norm_num
      · simp only [f, Sum.elim_inr]; split_ifs <;> norm_num)
    (by
      rintro (i | W) v κ
      · simp only [f, Sum.elim_inl]; split_ifs <;> norm_num
      · simp only [f, Sum.elim_inr]; split_ifs <;> norm_num)
    (by
      rintro (i | W) v κ κ' h
      · by_cases hv : v ∈ V₀
        · have := h (g v) (by simp [S, hv])
          simp only [f, Sum.elim_inl, this]
        · simp only [f, Sum.elim_inl, hv, false_and]
      · by_cases hv : v ∈ J₃
        · have h' : ∀ u, F.Adj v u → κ (g u) = κ' (g u) := fun u hu => h (g u) (by
            simp only [S, Sum.elim_inr, if_pos hv]
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩))
          have h'' : (∀ j, (∀ u, F.Adj v u → R.Adj (κ (g u) (p u)) j) → j ∈ W) ↔
              ∀ j, (∀ u, F.Adj v u → R.Adj (κ' (g u) (p u)) j) → j ∈ W :=
            forall_congr' fun j => imp_congr_left (forall_congr' fun u => imp_congr_right fun hu => by rw [h' u hu])
          simp only [f, Sum.elim_inr, h'']
        · simp only [f, Sum.elim_inr, hv, false_and])
    (9 * C + C)
    (by
      rintro (i | W) v
      · by_cases hv : v ∈ V₀
        · refine le_trans (Finset.card_le_card fun v' hv' => ?_) ((hgC (g v)).trans (Nat.le_add_left _ _))
          have h1 := (Finset.mem_filter.1 hv').2
          by_cases hv2 : v' ∈ V₀
          · simp only [S, Sum.elim_inl, if_pos hv, if_pos hv2, Finset.disjoint_singleton, not_not] at h1
            exact Finset.mem_filter.2 ⟨hv2, h1.symm⟩
          · simp [S, hv2] at h1
        · simp [S, hv]
      · by_cases hv : v ∈ J₃
        · have h1 : (Finset.univ.filter fun v' => ¬ Disjoint (S (Sum.inr W) v) (S (Sum.inr W) v')) ⊆
              (Finset.univ.filter fun u => F.Adj v u).biUnion fun u =>
                (V₀.filter fun u' => g u' = g u).biUnion fun u' => Finset.univ.filter fun v' => F.Adj u' v' := by
            intro v' hv'
            have h1 := (Finset.mem_filter.1 hv').2
            by_cases hv2 : v' ∈ J₃
            · simp only [S, Sum.elim_inr, if_pos hv, if_pos hv2] at h1
              obtain ⟨t, t1, t2⟩ := Finset.not_disjoint_iff.1 h1
              obtain ⟨u, u1, rfl⟩ := Finset.mem_image.1 t1
              obtain ⟨u', u2, u3⟩ := Finset.mem_image.1 t2
              have u2 := (Finset.mem_filter.1 u2).2
              exact Finset.mem_biUnion.2 ⟨u, u1, Finset.mem_biUnion.2 ⟨u',
                Finset.mem_filter.2 ⟨(nJ₃ v' hv2 u' u2).1, u3⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, u2.symm⟩⟩⟩
            · simp [S, hv2] at h1
          have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _ (C * 3) fun u _ =>
            (Finset.card_biUnion_le_card_mul _ _ 3 fun u' _ => hF u').trans (Nat.mul_le_mul_right 3 (hgC (g u))))
          have h3 := Nat.mul_le_mul_right (C * 3) (hF v)
          omega
        · simp [S, hv]) ε pε.le
    (by
      rw [Fintype.card_sum, Fintype.card_finset, Fintype.card_fin]
      push_cast
      have h1 : ((N : ℝ) + 2 ^ N) * (9 * C + C) ≤ (r₀ + 2 ^ r₀ : ℝ) * (9 * C + C) := by
        refine mul_le_mul_of_nonneg_right (add_le_add hNr' ?_) (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hNr
      have h2 : ε ^ 2 * m ≤ ε ^ 2 * n := mul_le_mul_of_nonneg_left hmn (by positivity)
      have h3 := mul_le_mul_of_nonneg_right (h1.trans (hm1.trans h2)) hn0.le
      linarith)
  have hκK : ∀ t s s', s ≠ s' → R.Adj (κ t s) (κ t s') := fun t => wK _ (κ0 t)
  -- loads
  have ld : ∀ i, ((V₀.filter fun v => κ (g v) (p v) = i).card : ℝ) ≤ V₀.card / N + ε * n := by
    intro i
    have h1 := hκ (Sum.inl i)
    have h2 : ∀ v, ∑ κ' : Fin n → Fin 4 → Fin N, (∏ t, w (κ' t)) * f (Sum.inl i) v κ' ≤
        if v ∈ V₀ then 1 / (N : ℝ) else 0 := by
      intro v
      by_cases hv : v ∈ V₀
      · simp only [f, Sum.elim_inl, hv, true_and, if_true]
        rw [ex1 w w1 (g v) fun k => if k (p v) = i then (1 : ℝ) else 0, ← wm (p v) i, Finset.sum_filter]
        exact le_of_eq (Finset.sum_congr rfl fun k _ => by split_ifs <;> ring)
      · simp [f, hv]
    have h3 := h1.trans (add_le_add_left (Finset.sum_le_sum fun v _ => h2 v) _)
    have h4 : ∑ v, f (Sum.inl i) v κ = ((V₀.filter fun v => κ (g v) (p v) = i).card : ℝ) := by
      simp only [f, Sum.elim_inl]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext v
      simp
    rw [h4] at h3
    refine h3.trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    ring
  have bad : ∀ W : Finset (Fin N), W ≠ Finset.univ →
      ((J₃.filter fun v => ∀ j, (∀ u, F.Adj v u → R.Adj (κ (g u) (p u)) j) → j ∈ W).card : ℝ) ≤
        J₃.card * ((1 - c) * W.card / N) + ε * n := by
    intro W hW
    have h1 := hκ (Sum.inr W)
    have hWc : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    have h2 : ∀ v, ∑ κ' : Fin n → Fin 4 → Fin N, (∏ t, w (κ' t)) * f (Sum.inr W) v κ' ≤
        if v ∈ J₃ then (1 - c) * W.card / N else 0 := by
      intro v
      by_cases hv : v ∈ J₃
      · rw [if_pos hv]
        obtain ⟨x, y, hx, hy, hxy⟩ := hJn v ((hJ₃ v).1 hv).1.1
        refine prob hN0' F R hF' p g w w1 wm W c ((h₁ N r hr hN R hRd hRs W hW).trans ?_)
          (fun s t u => (w2 W hW s t u).trans ?_) v x y hx hy hxy (f (Sum.inr W) v) ?_
        · gcongr
        · gcongr
        · intro κ
          rw [Set.indicator_apply]
          simp only [f, Sum.elim_inr, hv, true_and, Set.mem_setOf_eq]
      · simp [f, hv]
    have h3 := h1.trans (add_le_add_left (Finset.sum_le_sum fun v _ => h2 v) _)
    have h4 : ∑ v, f (Sum.inr W) v κ =
        ((J₃.filter fun v => ∀ j, (∀ u, F.Adj v u → R.Adj (κ (g u) (p u)) j) → j ∈ W).card : ℝ) := by
      simp only [f, Sum.elim_inr]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext v
      simp
    rw [h4] at h3
    refine h3.trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  -- greedy step
  obtain ⟨cap, hcap⟩ : ∃ cap : ℕ, cap = ⌊100 * (a * (m : ℝ))⌋₊ := ⟨_, rfl⟩
  have hcap1 : (cap : ℝ) ≤ 100 * (a * m) := by rw [hcap]; exact Nat.floor_le (by positivity)
  have hcap2 : 99 * (a * m) ≤ cap := by
    have := Nat.lt_floor_add_one (100 * (a * (m : ℝ)))
    rw [← hcap] at this
    linarith
  let φ₁ : Fin n → Fin N := fun u => if u ∈ U then φ₀ u else κ (g u) (p u)
  let V₁ : Finset (Fin n) := U ∪ V₀.filter fun v => v ∉ X'
  have dV : ∀ v ∈ V₁, v ∉ X' ∧ v ∉ J₂ ∧ v ∉ J₃ := by
    intro v hv
    rcases Finset.mem_union.1 hv with h | h
    · exact ⟨fun h' => ((hX' v).1 h').1 h, fun h' => ((hJ₂ v).1 h').1.2.1 h, fun h' => ((hJ₃ v).1 h').1.2.1 h⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      have h3 : v ∉ J := fun h' => (hV₀ v).1 h1 (Finset.mem_union_right _ h')
      exact ⟨h2, fun h' => h3 ((hJ₂ v).1 h').1.1, fun h' => h3 ((hJ₃ v).1 h').1.1⟩
  obtain ⟨φ₂, z1, z2, -, z4⟩ := gext F R (fun _ => Finset.univ) cap 3 (X' ∪ J₂) V₁ φ₁ (by
      intro u hu v hv huv
      by_cases huU : u ∈ U
      · have hvU : v ∈ U := by
          by_contra h
          exact (dV v hv).1 ((hX' v).2 ⟨h, Or.inr ⟨u, huU, huv⟩⟩)
        simp only [φ₁, if_pos huU, if_pos hvU]
        exact hU u huU v hvU huv
      · have hvU : v ∉ U := fun h => (dV u hu).1 ((hX' u).2 ⟨huU, Or.inr ⟨v, h, huv.symm⟩⟩)
        have hu1 := (Finset.mem_filter.1 ((Finset.mem_union.1 hu).resolve_left huU)).1
        have hv1 := (Finset.mem_filter.1 ((Finset.mem_union.1 hv).resolve_left hvU)).1
        simp only [φ₁, if_neg huU, if_neg hvU]
        obtain ⟨h1, h2⟩ := hgood u ((hV₀ u).1 hu1) v ((hV₀ v).1 hv1) huv
        rw [h2]
        exact hκK _ _ _ h1)
    (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      rcases Finset.mem_union.1 hv with h | h
      · exact (dV v hv').1 h
      · exact (dV v hv').2.1 h)
    (fun u _ => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hF u))
    (fun u _ T hT => by
      have h1 := hcn T hT
      have h2 := mul_le_mul hcap2 h1 (by positivity) (Nat.cast_nonneg _)
      have h3 : 0 < N * (a * m) := by positivity
      rw [hnr] at hEc
      have : ((X' ∪ J₂).card : ℝ) < cap * (Finset.univ.filter fun i => ∀ j ∈ T, R.Adj j i).card := by linarith
      exact_mod_cast this)
  have nE : ∀ v ∈ V₁, φ₂ v = φ₁ v := fun v hv => z1 v fun h => by
    rcases Finset.mem_union.1 h with h | h
    · exact (dV v hv).1 h
    · exact (dV v hv).2.1 h
  have nU : ∀ u ∈ U, φ₂ u = φ₀ u := fun u hu => by
    rw [nE u (Finset.mem_union_left _ hu)]
    exact if_pos hu
  have nV : ∀ u ∈ V₀, u ∉ X' → φ₂ u = κ (g u) (p u) := fun u hu hu' => by
    rw [nE u (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, hu'⟩))]
    exact if_neg fun h => (hV₀ u).1 hu (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hom2 : ∀ u v, u ∉ J₃ → v ∉ J₃ → F.Adj u v → R.Adj (φ₂ u) (φ₂ v) := by
    have hin : ∀ u, u ∉ J₃ → u ∈ V₁ ∪ (X' ∪ J₂) := by
      intro u hu
      simp only [V₁, Finset.mem_union, Finset.mem_filter]
      have := cover u
      tauto
    exact fun u v hu hv huv => z2 u (hin u hu) v (hin v hv) huv
  -- total loads outside the last part
  have tl : ∀ i, ((Finset.univ.filter fun u => u ∉ J₃ ∧ φ₂ u = i).card : ℝ) ≤
      m - J₃.card / N + 101 * (a * m) + ε * n := by
    intro i
    have h1 : (Finset.univ.filter fun u => u ∉ J₃ ∧ φ₂ u = i) ⊆ (U.filter fun u => φ₀ u = i) ∪
        ((V₀.filter fun v => κ (g v) (p v) = i) ∪ (X' ∪ J₂).filter fun u => φ₂ u = i) := by
      intro u hu
      obtain ⟨-, u1, u2⟩ := Finset.mem_filter.1 hu
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases cover u with h | h | h | h | ⟨h, h'⟩
      · exact Or.inl ⟨h, by rw [← nU u h]; exact u2⟩
      · exact Or.inr (Or.inr ⟨Or.inl h, u2⟩)
      · exact Or.inr (Or.inr ⟨Or.inr h, u2⟩)
      · exact absurd h u1
      · exact Or.inr (Or.inl ⟨h, by rw [← nV u h h']; exact u2⟩)
    have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    have h3 : ((Finset.univ.filter fun u => u ∉ J₃ ∧ φ₂ u = i).card : ℝ) ≤ (U.filter fun u => φ₀ u = i).card +
      ((V₀.filter fun v => κ (g v) (p v) = i).card + ((X' ∪ J₂).filter fun u => φ₂ u = i).card) := by exact_mod_cast h2
    have h4 : (((X' ∪ J₂).filter fun u => φ₂ u = i).card : ℝ) ≤ cap := by exact_mod_cast z4 i
    have h5 : (V₀.card : ℝ) / N ≤ m - J₃.card / N := by
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hN0]
      rw [hnr] at hV₀c
      linarith
    linarith [hUl' i, ld i]
  have hJN : d₁ / 2 * m ≤ J₃.card / N := by
    rw [le_div_iff₀ hN0]
    rw [hnr] at hJ₃c
    linarith
  have ham : a * m = c * d₁ / 1000 * m := by rw [haδ]
  have hcm : 0 < c * d₁ * m := by positivity
  have hcm1 : c * d₁ * m ≤ d₁ * m := mul_le_mul_of_nonneg_right hcd1 hm0.le
  have hL : ∀ i, (Finset.univ.filter fun u => u ∉ J₃ ∧ φ₂ u = i).card ≤ m := by
    intro i
    have h1 := tl i
    have : ((Finset.univ.filter fun u => u ∉ J₃ ∧ φ₂ u = i).card : ℝ) ≤ m := by
      rw [ham] at h1
      linarith
    exact_mod_cast this
  obtain ⟨φ₃, y1, y2, y3⟩ := hall hn J₃ φ₂
    (fun v => Finset.univ.filter fun j => ∀ u, F.Adj v u → R.Adj (φ₂ u) j) hL (by
      intro T hT
      obtain ⟨W, hW⟩ : ∃ W, W = T.biUnion fun v => Finset.univ.filter fun j => ∀ u, F.Adj v u → R.Adj (φ₂ u) j := ⟨_, rfl⟩
      rw [← hW]
      by_cases hWu : W = Finset.univ
      · rw [hWu, Finset.sum_tsub_distrib _ fun i _ => hL i]
        have k1 := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun u => u ∉ J₃) (t := Finset.univ)
          (f := φ₂) fun _ _ => Finset.mem_univ _
        simp only [Finset.filter_filter] at k1
        rw [← k1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← hn]
        have k2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) fun u => u ∈ J₃
        rw [Finset.card_univ, Fintype.card_fin] at k2
        have k3 : (Finset.univ.filter fun u => u ∈ J₃) = J₃ := by ext; simp
        rw [k3] at k2
        have := Finset.card_le_card hT
        omega
      rcases T.eq_empty_or_nonempty with h0 | ⟨v₀, hv₀⟩
      · rw [h0]; simp
      have hW1 : (1 : ℝ) ≤ W.card := by
        have k1 := hcn ((Finset.univ.filter fun u => F.Adj v₀ u).image φ₂) (Finset.card_image_le.trans (hF v₀))
        have k2 : (Finset.univ.filter fun i => ∀ j ∈ (Finset.univ.filter fun u => F.Adj v₀ u).image φ₂, R.Adj j i) ⊆ W := by
          intro i hi
          rw [hW]
          refine Finset.mem_biUnion.2 ⟨v₀, hv₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu => ?_⟩⟩
          exact (Finset.mem_filter.1 hi).2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩))
        have k3 : ((Finset.univ.filter fun i => ∀ j ∈ (Finset.univ.filter fun u => F.Adj v₀ u).image φ₂, R.Adj j i).card : ℝ) ≤ W.card := by
          exact_mod_cast Finset.card_le_card k2
        have k4 : (0 : ℝ) < W.card := by linarith
        have k5 : 0 < W.card := by exact_mod_cast k4
        exact_mod_cast k5
      have k1 : T ⊆ J₃.filter fun v => ∀ j, (∀ u, F.Adj v u → R.Adj (κ (g u) (p u)) j) → j ∈ W := by
        intro v hv
        refine Finset.mem_filter.2 ⟨hT hv, fun j hj => ?_⟩
        rw [hW]
        refine Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu => ?_⟩⟩
        obtain ⟨u1, u2⟩ := nJ₃ v (hT hv) u hu
        rw [nV u u1 u2]
        exact hj u hu
      have k2 : (T.card : ℝ) ≤ J₃.card * ((1 - c) * W.card / N) + ε * n :=
        le_trans (by exact_mod_cast Finset.card_le_card k1) (bad W hWu)
      have k3 : (W.card : ℝ) * (J₃.card / N - 101 * (a * m) - ε * n) ≤
          ∑ i ∈ W, ((m - (Finset.univ.filter fun u => u ∉ J₃ ∧ φ₂ u = i).card : ℕ) : ℝ) := by
        have := Finset.card_nsmul_le_sum W (fun i => ((m - (Finset.univ.filter fun u => u ∉ J₃ ∧ φ₂ u = i).card : ℕ) : ℝ))
          (J₃.card / N - 101 * (a * m) - ε * n) fun i _ => by
            rw [Nat.cast_sub (hL i)]
            linarith [tl i]
        rw [nsmul_eq_mul] at this
        exact this
      have k4 : (T.card : ℝ) ≤ ∑ i ∈ W, ((m - (Finset.univ.filter fun u => u ∉ J₃ ∧ φ₂ u = i).card : ℕ) : ℝ) := by
        refine k2.trans (le_trans ?_ k3)
        have e1 : J₃.card * ((1 - c) * W.card / N) = W.card * ((1 - c) * (J₃.card / N)) := by ring
        rw [e1]
        have e2 : c * (d₁ / 2 * m) ≤ c * (J₃.card / N) := mul_le_mul_of_nonneg_left hJN hc.le
        have e3 : ε * n ≤ c * (J₃.card / N) - 101 * (a * m) - ε * n := by
          rw [ham]
          linarith
        have e4 : ε * n ≤ W.card * (c * (J₃.card / N) - 101 * (a * m) - ε * n) :=
          e3.trans (le_mul_of_one_le_left (le_trans (by positivity) e3) hW1)
        linarith
      exact_mod_cast k4)
  refine ⟨φ₃, fun u hu => ?_, fun u v huv => ?_, fun i => ?_⟩
  · rw [y1 u fun h => ((hJ₃ u).1 h).1.2.1 hu, nU u hu]
  · by_cases hu : u ∈ J₃
    · have hv : v ∉ J₃ := fun h => hJi u ((hJ₃ u).1 hu).1.1 v ((hJ₃ v).1 h).1.1 huv
      rw [y1 v hv]
      exact ((Finset.mem_filter.1 (y2 u hu)).2 v huv).symm
    · by_cases hv : v ∈ J₃
      · rw [y1 u hu]
        exact (Finset.mem_filter.1 (y2 v hv)).2 u huv.symm
      · rw [y1 u hu, y1 v hv]
        exact hom2 u v hu hv huv
  · rw [ncF]
    exact y3 i

end PartE

namespace PartF
theorem ncE {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {x | p x}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

theorem all : GuestSplit → Many → Few → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 γ hγ hγ'
  obtain ⟨a₃, ha₃, h3⟩ := h3 γ hγ hγ'
  obtain ⟨a₂, ha₂, h2⟩ := h2 γ (a₃ / 2) hγ hγ' (by positivity)
  obtain ⟨a, ha, e1, e2, e3⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ a₂ ∧ a ≤ a₃ :=
    ⟨min 1 (min a₂ a₃), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨a, ha, e1, fun r₀ => ?_⟩
  obtain ⟨C, h1⟩ := h1 (a / 8) (by positivity)
  obtain ⟨m₂, h2⟩ := h2 r₀ (4 * C + 1)
  obtain ⟨m₃, h3⟩ := h3 r₀ (4 * C + 1)
  obtain ⟨M, hM⟩ := exists_nat_ge (24 / a)
  refine ⟨m₂ + m₃ + M, ?_⟩
  intro n' N r m hN hNr hm F' R G U' φ₀' hF' hRd hRs hG hUG hU' hUl'
  -- the graph on the vertices of `G`
  obtain ⟨n, hn⟩ : ∃ n, n = N * m := ⟨_, rfl⟩
  let q : Fin n ≃ {x // x ∈ G} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hG, hn])
  have q0 : ∀ x (hx : x ∈ G), (q (q.symm ⟨x, hx⟩)).1 = x := fun x hx => by rw [Equiv.apply_symm_apply]
  have qi : ∀ u v, (q u).1 = (q v).1 → u = v := fun u v h => q.injective (Subtype.ext h)
  let F : SimpleGraph (Fin n) := F'.comap fun u => (q u).1
  have hFa : ∀ u v, F.Adj u v ↔ F'.Adj (q u).1 (q v).1 := fun u v => Iff.rfl
  let U : Finset (Fin n) := Finset.univ.filter fun u => (q u).1 ∈ U'
  have hUm : ∀ u, u ∈ U ↔ (q u).1 ∈ U' := fun u => by simp [U]
  let φ₀ : Fin n → Fin N := fun u => φ₀' (q u).1
  have hF : ∀ u, {v | F.Adj u v}.ncard ≤ 3 := fun u =>
    le_trans (Set.ncard_le_ncard_of_injOn (fun v => (q v).1) (fun v hv => hv)
      (fun x _ y _ h => qi x y h) (Set.toFinite _)) (hF' (q u).1)
  have hU : ∀ u ∈ U, ∀ v ∈ U, F.Adj u v → R.Adj (φ₀ u) (φ₀ v) := fun u hu v hv huv =>
    hU' _ ((hUm u).1 hu) _ ((hUm v).1 hv) huv
  have hUl : ∀ i, ({u | u ∈ U ∧ φ₀ u = i}.ncard : ℝ) ≤ a * m := fun i => by
    refine le_trans (Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn (fun v => (q v).1) ?_
      (fun x _ y _ h => qi x y h) (Set.toFinite _))) (hUl' i)
    intro v hv
    exact ⟨(hUm v).1 hv.1, hv.2⟩
  suffices hsuf : ∃ φ : Fin n → Fin N, (∀ u ∈ U, φ u = φ₀ u) ∧
      (∀ u v, F.Adj u v → R.Adj (φ u) (φ v)) ∧ ∀ i, {u | φ u = i}.ncard = m by
    obtain ⟨φ, f1, f2, f3⟩ := hsuf
    refine ⟨fun x => if hx : x ∈ G then φ (q.symm ⟨x, hx⟩) else φ₀' x, ?_, ?_, ?_⟩
    · intro x hx
      have hxG := hUG hx
      simp only [dif_pos hxG]
      rw [f1 _ ((hUm _).2 (by rw [q0]; exact hx))]
      show φ₀' _ = _
      rw [q0]
    · intro x hx y hy hxy
      simp only [dif_pos hx, dif_pos hy]
      refine f2 _ _ ((hFa _ _).2 ?_)
      rw [q0, q0]
      exact hxy
    · intro i
      rw [← f3 i]
      refine (Set.ncard_congr (fun u _ => (q u).1) ?_ (fun x y _ _ h => qi x y h) ?_).symm
      · intro u hu
        refine ⟨(q u).2, ?_⟩
        simp only [dif_pos (q u).2]
        have : q.symm ⟨(q u).1, (q u).2⟩ = u := by simp
        rw [this]
        exact hu
      · rintro x ⟨hx, hx'⟩
        simp only [dif_pos hx] at hx'
        exact ⟨q.symm ⟨x, hx⟩, hx', q0 x hx⟩
  -- numbers
  have hr : 0 < r := by
    by_contra h
    have h0 : r = 0 := by omega
    obtain ⟨i, hi, -⟩ := hRs ∅ (by rw [h0]; simp)
    exact absurd hi (Finset.notMem_empty i)
  have hnm : m ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_left m (by omega)
  have hna : 24 ≤ a * n := by
    have k1 : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
    have k2 := hM.trans k1
    rw [div_le_iff₀ ha] at k2
    linarith
  have hFf : ∀ u, (Finset.univ.filter fun v => F.Adj u v).card ≤ 3 := fun u => by
    rw [← ncE]; exact hF u
  have hk : (n : ℝ) ≤ 4 * ((n / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast (show n ≤ 4 * (n / 4) + 3 by omega)
  obtain ⟨I, Q, c, b, -, b2, b3, b4, b5, b6, b7⟩ := h1 n (n / 4) F (by
    refine F.maxDegree_le_of_forall_degree_le 3 fun u => ?_
    refine le_trans (Finset.card_le_card ?_) (hFf u)
    intro v hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (F.mem_neighborFinset u v).1 hv⟩)
    (by linarith) (by omega)
  -- labels
  let X : Finset (Fin n) := Q ∪ Finset.univ.filter fun v => v ∈ I ∧ ∃ x ∈ Q, F.Adj x v
  let J : Finset (Fin n) := Finset.univ.filter fun v => v ∈ I ∧ v ∉ X ∧
    ∃ x y, F.Adj v x ∧ F.Adj v y ∧ b x ≠ b y
  let g : Fin n → Fin n := fun v => if v ∈ I then
    (if h : ∃ x, F.Adj v x then b h.choose else v) else b v
  let p : Fin n → Fin 4 := fun v => if v ∈ I then 3 else c v
  have g0 : ∀ v, v ∉ I → g v = b v := fun v hv => if_neg hv
  have g1 : ∀ v, v ∈ I → v ∉ X → v ∉ J → ∀ x, F.Adj v x → g v = b x := by
    intro v hv hvX hvJ x hx
    have hh : ∃ x, F.Adj v x := ⟨x, hx⟩
    have e : g v = b hh.choose := by
      simp only [g, if_pos hv, dif_pos hh]
    rw [e]
    by_contra hne
    exact hvJ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hvX, _, x, hh.choose_spec, hx, hne⟩)
  have hXQ : ∀ v, v ∉ X → v ∉ Q := fun v hv h => hv (Finset.mem_union_left _ h)
  have hXc : (X.card : ℝ) ≤ a / 2 * n := by
    have k1 : X.card ≤ Q.card + 3 * Q.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
      have : (Finset.univ.filter fun v => v ∈ I ∧ ∃ x ∈ Q, F.Adj x v) ⊆
          Q.biUnion fun x => Finset.univ.filter fun v => F.Adj x v := by
        intro v hv
        obtain ⟨-, -, x, hx, hxv⟩ := Finset.mem_filter.1 hv
        exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxv⟩⟩
      refine (Finset.card_le_card this).trans ((Finset.card_biUnion_le_card_mul _ _ 3 fun x _ => hFf x).trans ?_)
      omega
    have k2 : (X.card : ℝ) ≤ Q.card + 3 * Q.card := by exact_mod_cast k1
    linarith
  have hgood : ∀ u, u ∉ X ∪ J → ∀ v, v ∉ X ∪ J → F.Adj u v → p u ≠ p v ∧ g u = g v := by
    intro u hu v hv huv
    rw [Finset.mem_union, not_or] at hu hv
    by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
    · exact absurd huv (b2 u huI v hvI)
    · refine ⟨?_, ?_⟩
      · simp only [p, if_pos huI, if_neg hvI]
        exact (b5 v hvI (hXQ v hv.1)).symm
      · rw [g1 u huI hu.1 hu.2 v huv, g0 v hvI]
    · refine ⟨?_, ?_⟩
      · simp only [p, if_pos hvI, if_neg huI]
        exact b5 u huI (hXQ u hu.1)
      · rw [g1 v hvI hv.1 hv.2 u huv.symm, g0 u huI]
    · refine ⟨?_, ?_⟩
      · simp only [p, if_neg hvI, if_neg huI]
        exact b4 u v huI hvI huv
      · rw [g0 u huI, g0 v hvI]
        exact b6 u v huI hvI (hXQ u hu.1) (hXQ v hv.1) huv
  have hsz : ∀ t, (Finset.univ.filter fun v => v ∉ X ∪ J ∧ g v = t).card ≤ 4 * C + 1 := by
    intro t
    let Y := Finset.univ.filter fun v => v ∉ I ∧ v ∉ Q ∧ b v = t
    have k0 : Y.card ≤ C := b7 t
    have k1 : (Finset.univ.filter fun v => v ∉ X ∪ J ∧ g v = t) ⊆
        (Y ∪ Y.biUnion fun x => Finset.univ.filter fun v => F.Adj x v) ∪
          {t} := by
      intro v hv
      obtain ⟨-, v1, v2⟩ := Finset.mem_filter.1 hv
      rw [Finset.mem_union, not_or] at v1
      by_cases hvI : v ∈ I
      · by_cases hx : ∃ x, F.Adj v x
        · obtain ⟨x, hx⟩ := hx
          have hxI : x ∉ I := fun h => b2 v hvI x h hx
          have hxQ : x ∉ Q := fun h => v1.1 (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvI, x, h, hx.symm⟩))
          rw [g1 v hvI v1.1 v1.2 x hx] at v2
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hxI, hxQ, v2⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hx.symm⟩⟩))
        · refine Finset.mem_union_right _ (Finset.mem_singleton.2 ?_)
          rw [← v2]
          simp only [g, if_pos hvI, dif_neg hx]
      · rw [g0 v hvI] at v2
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvI, hXQ v v1.1, v2⟩))
    have k2 : (Y.biUnion fun x => Finset.univ.filter fun v => F.Adj x v).card ≤ Y.card * 3 :=
      Finset.card_biUnion_le_card_mul _ _ 3 fun x _ => hFf x
    have k3 := Finset.card_le_card k1
    have k4 := Finset.card_union_le (Y ∪ Y.biUnion fun x => Finset.univ.filter fun v => F.Adj x v) {t}
    have k5 := Finset.card_union_le Y (Y.biUnion fun x => Finset.univ.filter fun v => F.Adj x v)
    rw [Finset.card_singleton] at k4
    omega
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  by_cases hJ : a₃ / 2 * n ≤ J.card
  · refine h2 n N r m hn hN hNr (by omega) F R U X J φ₀ p g hF hRd hRs hU
      (fun i => (hUl i).trans (mul_le_mul_of_nonneg_right e2 hm0)) ?_ ?_ ?_ ?_ ?_ hJ
    · refine hXc.trans (mul_le_mul_of_nonneg_right (by linarith) hn0)
    · intro u hu v hv huv
      rw [Finset.union_assoc, Finset.mem_union, not_or] at hu hv
      exact hgood u hu.2 v hv.2 huv
    · intro t
      rw [ncE]
      refine le_trans (Finset.card_le_card ?_) (hsz t)
      intro v hv
      obtain ⟨-, v1, v2⟩ := Finset.mem_filter.1 hv
      rw [Finset.union_assoc, Finset.mem_union, not_or] at v1
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, v1.2, v2⟩
    · intro u hu v hv
      exact b2 u (Finset.mem_filter.1 hu).2.1 v (Finset.mem_filter.1 hv).2.1
    · intro v hv
      obtain ⟨-, hvI, -, x, y, hx, hy, hxy⟩ := Finset.mem_filter.1 hv
      refine ⟨x, y, hx, hy, ?_⟩
      rw [g0 x fun h => b2 v hvI x h hx, g0 y fun h => b2 v hvI y h hy]
      exact hxy
  · push Not at hJ
    refine h3 n N r m hn hN hNr (by omega) F R U (X ∪ J) φ₀ p g hF hRd hRs hU
      (fun i => (hUl i).trans (mul_le_mul_of_nonneg_right e3 hm0)) ?_ ?_ ?_
    · have k1 : ((X ∪ J).card : ℝ) ≤ X.card + J.card := by exact_mod_cast Finset.card_union_le _ _
      have k2 := mul_le_mul_of_nonneg_right e3 hn0
      linarith
    · intro u hu v hv huv
      rw [Finset.mem_union, not_or] at hu hv
      exact hgood u hu.2 v hv.2 huv
    · intro t
      rw [ncE]
      refine le_trans (Finset.card_le_card ?_) (hsz t)
      intro v hv
      obtain ⟨-, v1, v2⟩ := Finset.mem_filter.1 hv
      rw [Finset.mem_union, not_or] at v1
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, v1.2, v2⟩

end PartF

end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1.H3 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3.PartF.all OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3.PartA.guest
    (OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3.PartE.many OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3.PartC.three OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3.PartD.pairs) OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H3_R1_H3.PartB.few
