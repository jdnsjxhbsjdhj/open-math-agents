import OMAReductions.R_Erdos572_erdos_572_R2
import Mathlib

-- Reduction Erdos572.erdos_572.R2.H2.R1 of step Erdos572.erdos_572.R2.H2
-- Credit: @mattdax
-- The case k = 3 (ex(n, C_6) >> n^(4/3), Benson 1966) is proved here with the algebraic Wenger graph
-- W_2(q) on (F_q)^3 plus (F_q)^3: point (a,b,c) is adjacent to line [x,y,z] iff y = a x - b and
-- z = a y - c. Three points and three lines forming a hexagon force the point abscissae to be
-- pairwise distinct and the three points to be collinear in the (a,b)-plane, which makes two of the
-- lines coincide. So W_2(q) is C_6-free with q^4 edges on 2 q^3 vertices; Bertrand's postulate
-- transfers this to every n. The hypotheses are the remaining cases of the integer core.

namespace OMA.R_Erdos572_erdos_572_R2_H2_R1

theorem hex_false {F : Type*} [Field F]
    (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : F)
    (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : F)
    (h01 : ¬ (a₀ = a₁ ∧ b₀ = b₁ ∧ c₀ = c₁))
    (h12 : ¬ (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂))
    (h20 : ¬ (a₂ = a₀ ∧ b₂ = b₀ ∧ c₂ = c₀))
    (hL01 : ¬ (x₀ = x₁ ∧ y₀ = y₁ ∧ z₀ = z₁))
    (e1 : y₀ = a₀ * x₀ - b₀) (e2 : z₀ = a₀ * y₀ - c₀)
    (e3 : y₀ = a₁ * x₀ - b₁) (e4 : z₀ = a₁ * y₀ - c₁)
    (e5 : y₁ = a₁ * x₁ - b₁) (e6 : z₁ = a₁ * y₁ - c₁)
    (e7 : y₁ = a₂ * x₁ - b₂) (e8 : z₁ = a₂ * y₁ - c₂)
    (e9 : y₂ = a₂ * x₂ - b₂) (e10 : z₂ = a₂ * y₂ - c₂)
    (e11 : y₂ = a₀ * x₂ - b₀) (e12 : z₂ = a₀ * y₂ - c₀) : False := by
  have d01 : a₀ ≠ a₁ := by
    intro h
    subst h
    exact h01 ⟨rfl, by linear_combination e1 - e3, by linear_combination e2 - e4⟩
  have d12 : a₁ ≠ a₂ := by
    intro h
    subst h
    exact h12 ⟨rfl, by linear_combination e5 - e7, by linear_combination e6 - e8⟩
  have d20 : a₂ ≠ a₀ := by
    intro h
    subst h
    exact h20 ⟨rfl, by linear_combination e9 - e11, by linear_combination e10 - e12⟩
  have s01 : a₀ - a₁ ≠ 0 := sub_ne_zero.2 d01
  have s12 : a₁ - a₂ ≠ 0 := sub_ne_zero.2 d12
  have s20 : a₂ - a₀ ≠ 0 := sub_ne_zero.2 d20
  -- (a0-a1) x0 = b0-b1 ; (a1-a2) x1 = b1-b2 ; (a2-a0) x2 = b2-b0
  have X0 : (a₀ - a₁) * x₀ = b₀ - b₁ := by linear_combination e3 - e1
  have X1 : (a₁ - a₂) * x₁ = b₁ - b₂ := by linear_combination e7 - e5
  have X2 : (a₂ - a₀) * x₂ = b₂ - b₀ := by linear_combination e11 - e9
  -- the determinant relation
  have Y0 : (a₀ - a₁) * y₀ = c₀ - c₁ := by linear_combination e4 - e2
  have Y1 : (a₁ - a₂) * y₁ = c₁ - c₂ := by linear_combination e8 - e6
  have Y2 : (a₂ - a₀) * y₂ = c₂ - c₀ := by linear_combination e12 - e10
  have D : a₁ * b₀ - a₀ * b₁ + a₂ * b₁ - a₁ * b₂ + a₀ * b₂ - a₂ * b₀ = 0 := by
    linear_combination Y0 + Y1 + Y2 - (a₀ - a₁) * e3 - (a₁ - a₂) * e7 - (a₂ - a₀) * e11 - a₁ * X0 - a₂ * X1 - a₀ * X2
  have hx : x₀ = x₁ := by
    have : (a₀ - a₁) * (a₁ - a₂) * (x₀ - x₁) = 0 := by
      linear_combination (a₁ - a₂) * X0 - (a₀ - a₁) * X1 + D
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h s01
      · exact absurd h s12
    · exact sub_eq_zero.1 h
  apply hL01
  have hy : y₀ = y₁ := by rw [e3, e5, hx]
  exact ⟨hx, hy, by rw [e4, e6, hy]⟩

theorem hexagon {q : ℕ} [Fact q.Prime] (p₀ p₁ p₂ l₀ l₁ l₂ : ZMod q × ZMod q × ZMod q)
    (h01 : p₀ ≠ p₁) (h12 : p₁ ≠ p₂) (h20 : p₂ ≠ p₀) (hl : l₀ ≠ l₁)
    (i1 : l₀.2.1 = p₀.1 * l₀.1 - p₀.2.1 ∧ l₀.2.2 = p₀.1 * l₀.2.1 - p₀.2.2)
    (i2 : l₀.2.1 = p₁.1 * l₀.1 - p₁.2.1 ∧ l₀.2.2 = p₁.1 * l₀.2.1 - p₁.2.2)
    (i3 : l₁.2.1 = p₁.1 * l₁.1 - p₁.2.1 ∧ l₁.2.2 = p₁.1 * l₁.2.1 - p₁.2.2)
    (i4 : l₁.2.1 = p₂.1 * l₁.1 - p₂.2.1 ∧ l₁.2.2 = p₂.1 * l₁.2.1 - p₂.2.2)
    (i5 : l₂.2.1 = p₂.1 * l₂.1 - p₂.2.1 ∧ l₂.2.2 = p₂.1 * l₂.2.1 - p₂.2.2)
    (i6 : l₂.2.1 = p₀.1 * l₂.1 - p₀.2.1 ∧ l₂.2.2 = p₀.1 * l₂.2.1 - p₀.2.2) : False := by
  obtain ⟨a₀, b₀, c₀⟩ := p₀
  obtain ⟨a₁, b₁, c₁⟩ := p₁
  obtain ⟨a₂, b₂, c₂⟩ := p₂
  obtain ⟨x₀, y₀, z₀⟩ := l₀
  obtain ⟨x₁, y₁, z₁⟩ := l₁
  obtain ⟨x₂, y₂, z₂⟩ := l₂
  refine hex_false a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ ?_ ?_ ?_ ?_
    i1.1 i1.2 i2.1 i2.2 i3.1 i3.2 i4.1 i4.2 i5.1 i5.2 i6.1 i6.2
  · rintro ⟨rfl, rfl, rfl⟩; exact h01 rfl
  · rintro ⟨rfl, rfl, rfl⟩; exact h12 rfl
  · rintro ⟨rfl, rfl, rfl⟩; exact h20 rfl
  · rintro ⟨rfl, rfl, rfl⟩; exact hl rfl

theorem six_false {q : ℕ} [Fact q.Prime]
    (G : SimpleGraph ((ZMod q × ZMod q × ZMod q) ⊕ (ZMod q × ZMod q × ZMod q)))
    (hll : ∀ p p', ¬ G.Adj (Sum.inl p) (Sum.inl p'))
    (hrr : ∀ p p', ¬ G.Adj (Sum.inr p) (Sum.inr p'))
    (hlr : ∀ p l, G.Adj (Sum.inl p) (Sum.inr l) ↔
      (l.2.1 = p.1 * l.1 - p.2.1 ∧ l.2.2 = p.1 * l.2.1 - p.2.2))
    (w : Fin 6 → (ZMod q × ZMod q × ZMod q) ⊕ (ZMod q × ZMod q × ZMod q))
    (hinj : Function.Injective w)
    (hadj : ∀ i : Fin 6, G.Adj (w i) (w (i + 1))) : False := by
  have hrl : ∀ p l, G.Adj (Sum.inr l) (Sum.inl p) ↔
      (l.2.1 = p.1 * l.1 - p.2.1 ∧ l.2.2 = p.1 * l.2.1 - p.2.2) := fun p l => by
    rw [G.adj_comm]; exact hlr p l
  have a0 := hadj 0
  have a1 := hadj 1
  have a2 := hadj 2
  have a3 := hadj 3
  have a4 := hadj 4
  have n02 : w 0 ≠ w 2 := fun h => by simpa using hinj h
  have n04 : w 0 ≠ w 4 := fun h => by simpa using hinj h
  have n13 : w 1 ≠ w 3 := fun h => by simpa using hinj h
  have n15 : w 1 ≠ w 5 := fun h => by simpa using hinj h
  have n24 : w 2 ≠ w 4 := fun h => by simpa using hinj h
  have n35 : w 3 ≠ w 5 := fun h => by simpa using hinj h
  have a5' : G.Adj (w 5) (w 0) := by simpa using (hadj 5).symm.symm
  simp only [show (0 : Fin 6) + 1 = 1 from rfl, show (1 : Fin 6) + 1 = 2 from rfl,
    show (2 : Fin 6) + 1 = 3 from rfl, show (3 : Fin 6) + 1 = 4 from rfl,
    show (4 : Fin 6) + 1 = 5 from rfl] at a0 a1 a2 a3 a4
  clear hadj hinj
  generalize w 0 = v0 at *
  generalize w 1 = v1 at *
  generalize w 2 = v2 at *
  generalize w 3 = v3 at *
  generalize w 4 = v4 at *
  generalize w 5 = v5 at *
  rcases v0 with p0 | l0
  · rcases v1 with p1 | l1
    · exact hll _ _ a0
    rcases v2 with p2 | l2
    swap
    · exact hrr _ _ a1
    rcases v3 with p3 | l3
    · exact hll _ _ a2
    rcases v4 with p4 | l4
    swap
    · exact hrr _ _ a3
    rcases v5 with p5 | l5
    · exact hll _ _ a4
    exact hexagon p0 p2 p4 l1 l3 l5 (fun h => n02 (congrArg Sum.inl h)) (fun h => n24 (congrArg Sum.inl h))
      (fun h => n04 (congrArg Sum.inl h).symm) (fun h => n13 (congrArg Sum.inr h))
      ((hlr _ _).1 a0) ((hrl _ _).1 a1) ((hlr _ _).1 a2) ((hrl _ _).1 a3)
      ((hlr _ _).1 a4) ((hrl _ _).1 a5')
  · rcases v1 with p1 | l1
    swap
    · exact hrr _ _ a0
    rcases v2 with p2 | l2
    · exact hll _ _ a1
    rcases v3 with p3 | l3
    swap
    · exact hrr _ _ a2
    rcases v4 with p4 | l4
    · exact hll _ _ a3
    rcases v5 with p5 | l5
    swap
    · exact hrr _ _ a4
    exact hexagon p1 p3 p5 l2 l4 l0 (fun h => n13 (congrArg Sum.inl h)) (fun h => n35 (congrArg Sum.inl h))
      (fun h => n15 (congrArg Sum.inl h).symm) (fun h => n24 (congrArg Sum.inr h))
      ((hlr _ _).1 a1) ((hrl _ _).1 a2) ((hlr _ _).1 a3) ((hrl _ _).1 a4)
      ((hlr _ _).1 a5') ((hrl _ _).1 a0)

theorem exists_graph (q : ℕ) [Fact q.Prime] :
    ∃ G : SimpleGraph ((ZMod q × ZMod q × ZMod q) ⊕ (ZMod q × ZMod q × ZMod q)),
      (∀ p p', ¬ G.Adj (Sum.inl p) (Sum.inl p')) ∧ (∀ p p', ¬ G.Adj (Sum.inr p) (Sum.inr p')) ∧
      (∀ p l, G.Adj (Sum.inl p) (Sum.inr l) ↔
        (l.2.1 = p.1 * l.1 - p.2.1 ∧ l.2.2 = p.1 * l.2.1 - p.2.2)) := by
  refine ⟨SimpleGraph.fromRel (fun u v => Sum.elim (fun p => Sum.elim (fun _ => False)
    (fun l => l.2.1 = p.1 * l.1 - p.2.1 ∧ l.2.2 = p.1 * l.2.1 - p.2.2) v) (fun _ => False) u),
    ?_, ?_, ?_⟩
  · intro p p'; simp [SimpleGraph.fromRel_adj]
  · intro p p'; simp [SimpleGraph.fromRel_adj]
  · intro p l; simp [SimpleGraph.fromRel_adj]

open Classical in
theorem edges_ge_map {q : ℕ} [Fact q.Prime] {n : ℕ}
    (G : SimpleGraph ((ZMod q × ZMod q × ZMod q) ⊕ (ZMod q × ZMod q × ZMod q)))
    (hlr : ∀ p l, G.Adj (Sum.inl p) (Sum.inr l) ↔
      (l.2.1 = p.1 * l.1 - p.2.1 ∧ l.2.2 = p.1 * l.2.1 - p.2.2))
    (e : ((ZMod q × ZMod q × ZMod q) ⊕ (ZMod q × ZMod q × ZMod q)) ↪ Fin n) :
    q ^ 4 ≤ (G.map e).edgeFinset.card := by
  classical
  have h : (Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).card ≤
      (G.map e).edgeFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun t => s(e (Sum.inl (t.1, t.2.1, t.2.2.1)), e (Sum.inr (t.2.2.2, t.1 * t.2.2.2 - t.2.1,
        t.1 * (t.1 * t.2.2.2 - t.2.1) - t.2.2.1)))) ?_ ?_
    · intro t _
      simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact (SimpleGraph.map_adj _ _ _ _).2 ⟨_, _, (hlr _ _).2 ⟨rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨a, b, c, x⟩ _ ⟨a', b', c', x'⟩ _ h
      simp only [Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at h1 h2
        obtain ⟨rfl, rfl, rfl⟩ := h1
        obtain ⟨rfl, -, -⟩ := h2
        rfl
      · simp at h1
  simpa [Fintype.card_prod, ZMod.card, pow_succ, mul_assoc] using h

theorem free_map {q : ℕ} [Fact q.Prime] {n : ℕ}
    (G : SimpleGraph ((ZMod q × ZMod q × ZMod q) ⊕ (ZMod q × ZMod q × ZMod q)))
    (hll : ∀ p p', ¬ G.Adj (Sum.inl p) (Sum.inl p'))
    (hrr : ∀ p p', ¬ G.Adj (Sum.inr p) (Sum.inr p'))
    (hlr : ∀ p l, G.Adj (Sum.inl p) (Sum.inr l) ↔
      (l.2.1 = p.1 * l.1 - p.2.1 ∧ l.2.2 = p.1 * l.2.1 - p.2.2))
    (e : ((ZMod q × ZMod q × ZMod q) ⊕ (ZMod q × ZMod q × ZMod q)) ↪ Fin n) :
    (SimpleGraph.cycleGraph 6).Free (G.map e) := by
  have cyc : ∀ i : Fin 6, (SimpleGraph.cycleGraph 6).Adj i (i + 1) := fun i => by
    rw [SimpleGraph.cycleGraph_adj]; right; exact add_sub_cancel_left _ _
  rintro ⟨c⟩
  have hmem : ∀ i, ∃ u, e u = c.toHom i := by
    intro i
    obtain ⟨u, v, -, hu, -⟩ := (SimpleGraph.map_adj _ _ _ _).1 (c.toHom.map_adj (cyc i))
    exact ⟨u, hu⟩
  choose w hw using hmem
  refine six_false G hll hrr hlr w ?_ fun i => ?_
  · intro i j hij
    apply c.injective'
    rw [← hw i, ← hw j, hij]
  · obtain ⟨u, v, huv, hu, hv⟩ := (SimpleGraph.map_adj _ _ _ _).1 (c.toHom.map_adj (cyc i))
    have h1 : u = w i := e.injective (by rw [hu, hw])
    have h2 : v = w (i + 1) := e.injective (by rw [hv, hw])
    rwa [h1, h2] at huv

theorem ext_ge {q : ℕ} [Fact q.Prime] (n : ℕ) (hn : 2 * q ^ 3 ≤ n) :
    q ^ 4 ≤ SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 6) := by
  classical
  obtain ⟨G, hll, hrr, hlr⟩ := exists_graph q
  have hle : Fintype.card ((ZMod q × ZMod q × ZMod q) ⊕ (ZMod q × ZMod q × ZMod q)) ≤ n := by
    simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card]
    nlinarith
  let e : ((ZMod q × ZMod q × ZMod q) ⊕ (ZMod q × ZMod q × ZMod q)) ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hle)
  have h1 := SimpleGraph.card_edgeFinset_le_extremalNumber (free_map G hll hrr hlr e)
  rw [Fintype.card_fin] at h1
  exact (edges_ge_map G hlr e).trans h1

theorem k3 : ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (3 + 1) ≤ C ^ 3 * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * 3)) ^ 3 := by
  refine ⟨41, 16, by norm_num, fun n hn => ?_⟩
  show n ^ 4 ≤ 41 ^ 3 * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 6) ^ 3
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.findGreatest (fun m => 2 * m ^ 3 ≤ n) n := ⟨_, rfl⟩
  have hm2 : 2 ≤ m := hm ▸ Nat.le_findGreatest (P := fun m => 2 * m ^ 3 ≤ n) (by omega)
    (by norm_num; omega)
  have hmle : 2 * m ^ 3 ≤ n := hm ▸ Nat.findGreatest_spec (P := fun m => 2 * m ^ 3 ≤ n) (m := 2)
    (by omega) (by norm_num; omega)
  have hm1 : m + 1 ≤ n := by
    have := Nat.le_self_pow (by norm_num : 3 ≠ 0) m
    omega
  have hmax : ¬ 2 * (m + 1) ^ 3 ≤ n :=
    Nat.findGreatest_is_greatest (P := fun m => 2 * m ^ 3 ≤ n) (by omega) hm1
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpm : p ≤ m := by omega
  have hmp : m + 1 ≤ 2 * p := by omega
  have h1 : 2 * p ^ 3 ≤ n := by
    have := Nat.pow_le_pow_left hpm 3
    omega
  have h2 : n < 16 * p ^ 3 := by
    have h3 := Nat.pow_le_pow_left hmp 3
    have : n < 2 * (m + 1) ^ 3 := by omega
    calc n < 2 * (m + 1) ^ 3 := this
      _ ≤ 2 * (2 * p) ^ 3 := by omega
      _ = 16 * p ^ 3 := by ring
  have hE := ext_ge (q := p) n h1
  calc n ^ 4 ≤ (16 * p ^ 3) ^ 4 := Nat.pow_le_pow_left h2.le 4
    _ = 65536 * (p ^ 4) ^ 3 := by ring
    _ ≤ 65536 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 6)) ^ 3 := by
      gcongr
    _ ≤ 41 ^ 3 * (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 6)) ^ 3 := by
      gcongr; norm_num

/-- The hexagonal case k = 5 (ex(n, C_10) >> n^(6/5), Wenger 1991 via generalized hexagons). -/
def H1 : Prop := ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (5 + 1) ≤ C ^ 5 * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * 5)) ^ 5

/-- All remaining cases k >= 4, k != 5 (open). -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k → k ≠ 5 → ∃ C N : ℕ, 0 < C ∧ ∀ n : ℕ, N ≤ n →
    n ^ (k + 1) ≤ C ^ k * SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k)) ^ k

theorem main : H1 → H2 → OMA.R_Erdos572_erdos_572_R2.H2 := by
  intro h1 h2 k hk
  by_cases h3 : k = 3
  · subst h3
    exact k3
  by_cases h5 : k = 5
  · subst h5
    exact h1
  exact h2 k (by omega) h5

end OMA.R_Erdos572_erdos_572_R2_H2_R1
