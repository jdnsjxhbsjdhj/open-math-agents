import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
Reduction of the classical small cancellation lemma of Greendlinger (leaf `...R1.H3.R1.H1` of the
rank one case of the Tarski monster construction).
Credit: @bigdegenenergy

- `H1`: the first letter lemma. It is the only place that uses planar diagrams.
- `H2`: the counting argument, by induction on the area and the length of the boundary word.
- `main`: builds the closed set of periodic words from the relators, and the area.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-- First letter lemma: remove the first boundary edge of a van Kampen diagram. `G` is a set of
periodic words with their periods, closed under shifts and inverses, and `Ar k x` says that `x` is
a product of `k` conjugates of relators. If a word `s w` has area `k`, then its first edge is a
bridge, and the diagram splits, or it is on a cell, and the cell can be removed. -/
def H1 : Prop :=
  ∀ (G : Set ((ℤ → Fin 2 × Bool) × ℕ)),
    (∀ g ∈ G, 0 < g.2 ∧ (∀ i, g.1 (i + g.2) = g.1 i) ∧
      (∀ i, g.1 (i + 1) ≠ ((g.1 i).1, !(g.1 i).2)) ∧
      ∀ j : ℤ, ((fun i => g.1 (i + j)), g.2) ∈ G ∧
        ((fun i => ((g.1 (j - i)).1, !(g.1 (j - i)).2)), g.2) ∈ G) →
    ∀ (Ar : ℕ → FreeGroup (Fin 2) → Prop),
    (∀ k x, Ar k x ↔ ∃ l : List (FreeGroup (Fin 2)), l.length = k ∧ l.prod = x ∧
      ∀ y ∈ l, ∃ g ∈ G, ∃ u, y = u * FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) * u⁻¹) →
    ∀ (k : ℕ) (s : Fin 2 × Bool) (w : List (Fin 2 × Bool)), Ar k (FreeGroup.mk (s :: w)) →
      (∃ a b k₁ k₂, w = a ++ (s.1, !s.2) :: b ∧ k₁ + k₂ ≤ k ∧ Ar k₁ (FreeGroup.mk a) ∧
        Ar k₂ (FreeGroup.mk b)) ∨
      ∃ g ∈ G, ∃ k', k' + 1 ≤ k ∧ g.1 0 = s ∧
        Ar k' ((FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i))⁻¹ * FreeGroup.mk (s :: w))

/-- Counting: the first letter lemma and short pieces give the Greendlinger lemma. -/
def H2 : Prop :=
  ∀ (G : Set ((ℤ → Fin 2 × Bool) × ℕ)),
    (∀ g ∈ G, 0 < g.2 ∧ (∀ i, g.1 (i + g.2) = g.1 i) ∧
      (∀ i, g.1 (i + 1) ≠ ((g.1 i).1, !(g.1 i).2)) ∧
      ∀ j : ℤ, ((fun i => g.1 (i + j)), g.2) ∈ G ∧
        ((fun i => ((g.1 (j - i)).1, !(g.1 (j - i)).2)), g.2) ∈ G) →
    ∀ (Ar : ℕ → FreeGroup (Fin 2) → Prop),
    (∀ k x, Ar k x ↔ ∃ l : List (FreeGroup (Fin 2)), l.length = k ∧ l.prod = x ∧
      ∀ y ∈ l, ∃ g ∈ G, ∃ u, y = u * FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) * u⁻¹) →
    (∀ (k : ℕ) (s : Fin 2 × Bool) (w : List (Fin 2 × Bool)), Ar k (FreeGroup.mk (s :: w)) →
      (∃ a b k₁ k₂, w = a ++ (s.1, !s.2) :: b ∧ k₁ + k₂ ≤ k ∧ Ar k₁ (FreeGroup.mk a) ∧
        Ar k₂ (FreeGroup.mk b)) ∨
      ∃ g ∈ G, ∃ k', k' + 1 ≤ k ∧ g.1 0 = s ∧
        Ar k' ((FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i))⁻¹ * FreeGroup.mk (s :: w))) →
    ∀ L : ℕ, (∀ g ∈ G, 16 * (L + 1) ≤ g.2) →
    (∀ g ∈ G, ∀ h ∈ G, (∀ i : ℕ, i < L → g.1 i = h.1 i) → g = h) →
    ∀ k x, Ar k x → x ≠ 1 → ∃ g ∈ G, g.2 ≤ 2 * x.norm

theorem main : H1 → H2 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2
  refine ⟨16, fun f hf L R c1 c2 c3 x hx hx1 => ?_⟩
  let iv : Fin 2 × Bool → Fin 2 × Bool := fun z => (z.1, !z.2)
  have iviv : ∀ z, iv (iv z) = z := fun z => by simp [iv]
  let G : Set ((ℤ → Fin 2 × Bool) × ℕ) := {g | ∃ r ∈ R, g.2 = r.length ∧ ∃ t : ℤ,
    (g.1 = fun i => f r (t + i)) ∨ (g.1 = fun i => iv (f r (t - i)))}
  have hper : ∀ r ∈ R, ∀ y : ℤ, f r (y + r.length) = f r y := by
    intro r _ y
    rw [hf, hf, Int.add_emod_right]
  have hG : ∀ g ∈ G, 0 < g.2 ∧ (∀ i, g.1 (i + g.2) = g.1 i) ∧
      (∀ i, g.1 (i + 1) ≠ ((g.1 i).1, !(g.1 i).2)) ∧
      ∀ j : ℤ, ((fun i => g.1 (i + j)), g.2) ∈ G ∧
        ((fun i => ((g.1 (j - i)).1, !(g.1 (j - i)).2)), g.2) ∈ G := by
    rintro ⟨g, N⟩ ⟨r, hr, hN, t, hg | hg⟩
    · simp only at hN hg
      subst hN hg
      have h3 := (c1 r hr).1
      refine ⟨by simp only; omega, fun i => ?_, fun i => ?_, fun j => ⟨⟨r, hr, rfl, t + j, Or.inl ?_⟩,
        ⟨r, hr, rfl, t + j, Or.inr ?_⟩⟩⟩
      · simp only; rw [← add_assoc, hper r hr]
      · simp only; rw [← add_assoc]; exact (c1 r hr).2 _
      · funext i; simp only; congr 1; ring
      · funext i; simp only [iv]; rw [show t + (j - i) = t + j - i by ring]
    · simp only at hN hg
      subst hN hg
      have h3 := (c1 r hr).1
      refine ⟨by simp only; omega, fun i => ?_, fun i => ?_, fun j => ⟨⟨r, hr, rfl, t - j, Or.inr ?_⟩,
        ⟨r, hr, rfl, t - j, Or.inl ?_⟩⟩⟩
      · simp only
        rw [← hper r hr (t - (i + r.length))]; congr 2; ring
      · simp only
        intro h4
        have h5 := (c1 r hr).2 (t - (i + 1))
        rw [show t - (i + 1) + 1 = t - i by ring] at h5
        apply h5
        have h6 := congrArg iv h4
        rw [iviv] at h6
        rw [h6]
        simp [iv]
      · funext i; simp only; congr 2; ring
      · funext i; simp only
        rw [show t - (j - i) = t - j + i by ring]; simp [iv]
  have hpiece : ∀ g ∈ G, ∀ h ∈ G, (∀ i : ℕ, i < L → g.1 i = h.1 i) → g = h := by
    rintro ⟨g, N⟩ ⟨r, hr, hN, t, hg⟩ ⟨h, N'⟩ ⟨q, hq, hN', t', hh⟩ hi
    simp only at hN hg hN' hh hi
    subst hN hN'
    rcases hg with hg | hg <;> rcases hh with hh | hh <;> subst hg hh <;> simp only at hi
    · obtain ⟨e1, e2⟩ := c2 r hr q hq t t' hi
      exact Prod.ext (funext fun i => e2 i) e1
    · obtain ⟨i, hiL, hne⟩ := c3 r hr q hq t t'
      exact absurd (hi i hiL) hne
    · obtain ⟨i, hiL, hne⟩ := c3 q hq r hr t' t
      exact absurd (hi i hiL).symm hne
    · obtain ⟨e1, e2⟩ := c2 r hr q hq (t - L + 1) (t' - L + 1) (fun i hiL => by
        have h4 := congrArg iv (hi (L - 1 - i) (by omega))
        rw [iviv, iviv] at h4
        rw [show t - (L : ℤ) + 1 + i = t - ((L - 1 - i : ℕ) : ℤ) by omega,
          show t' - (L : ℤ) + 1 + i = t' - ((L - 1 - i : ℕ) : ℤ) by omega]
        exact h4)
      refine Prod.ext (funext fun i => ?_) e1
      have h5 := e2 (L - 1 - i)
      rw [show t - (L : ℤ) + 1 + (L - 1 - i) = t - i by ring,
        show t' - (L : ℤ) + 1 + (L - 1 - i) = t' - i by ring] at h5
      simp only
      rw [h5]
  let Ar : ℕ → FreeGroup (Fin 2) → Prop := fun k x => ∃ l : List (FreeGroup (Fin 2)),
    l.length = k ∧ l.prod = x ∧ ∀ y ∈ l, ∃ g ∈ G, ∃ u,
      y = u * FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) * u⁻¹
  have hword : ∀ r ∈ R, (List.range r.length).map (fun i : ℕ => f r i) = r := by
    intro r _
    apply List.ext_getElem
    · simp
    · intro i a1 a2
      simp only [List.getElem_map, List.getElem_range]
      rw [hf, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a2), Int.toNat_natCast,
        List.getD_eq_getElem _ _ a2]
  have hinv : ∀ r ∈ R, ∃ g ∈ G, (FreeGroup.mk r)⁻¹ =
      FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) := by
    intro r hr
    refine ⟨((fun i => iv (f r ((r.length : ℤ) - 1 - i))), r.length),
      ⟨r, hr, rfl, (r.length : ℤ) - 1, Or.inr rfl⟩, ?_⟩
    rw [FreeGroup.inv_mk]
    congr 1
    conv_lhs => rw [← hword r hr]
    apply List.ext_getElem
    · simp [FreeGroup.invRev]
    · intro i a1 a2
      simp only [List.length_map, List.length_range] at a2
      simp only [FreeGroup.invRev, List.getElem_reverse, List.getElem_map, List.getElem_range,
        List.length_map, List.length_range, iv]
      rw [show ((r.length - 1 - i : ℕ) : ℤ) = (r.length : ℤ) - 1 - i by omega]
  have harea : ∃ k, Ar k x := by
    refine Subgroup.closure_induction (p := fun x _ => ∃ k, Ar k x) ?_ ⟨0, [], rfl, rfl, by simp⟩ ?_ ?_ hx
    · intro y hy
      obtain ⟨z, ⟨r, hr, rfl⟩, hz⟩ := Group.mem_conjugatesOfSet_iff.mp hy
      obtain ⟨u, rfl⟩ := isConj_iff.mp hz
      exact ⟨1, [u * FreeGroup.mk r * u⁻¹], rfl, by simp, fun y hy =>
        ⟨((fun i => f r (0 + i)), r.length), ⟨r, hr, rfl, 0, Or.inl rfl⟩, u, by
          rw [List.mem_singleton.mp hy]; simp only [zero_add]; rw [hword r hr]⟩⟩
    · rintro y z - - ⟨k, l, h3, h4, h5⟩ ⟨k', l', h3', h4', h5'⟩
      exact ⟨k + k', l ++ l', by simp [h3, h3'], by simp [h4, h4'], fun y hy => by
        rcases List.mem_append.mp hy with h | h
        · exact h5 y h
        · exact h5' y h⟩
    · rintro y - ⟨k, l, h3, h4, h5⟩
      refine ⟨k, (l.map (fun z => z⁻¹)).reverse, by simp [h3], by
        rw [← h4, List.prod_inv_reverse], fun z hz => ?_⟩
      simp only [List.mem_reverse, List.mem_map] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      obtain ⟨⟨g, N⟩, hg, u, rfl⟩ := h5 z' hz'
      refine ⟨_, ((hG _ hg).2.2.2 ((N : ℤ) - 1)).2, u, ?_⟩
      have h6 : (FreeGroup.mk ((List.range N).map fun i : ℕ => g i))⁻¹ =
          FreeGroup.mk ((List.range N).map fun i : ℕ =>
            ((g ((N : ℤ) - 1 - i)).1, !(g ((N : ℤ) - 1 - i)).2)) := by
        rw [FreeGroup.inv_mk]
        congr 1
        apply List.ext_getElem
        · simp [FreeGroup.invRev]
        · intro i a1 a2
          simp only [List.length_map, List.length_range] at a2
          simp only [FreeGroup.invRev, List.getElem_reverse, List.getElem_map, List.getElem_range,
            List.length_map, List.length_range]
          rw [show ((N - 1 - i : ℕ) : ℤ) = (N : ℤ) - 1 - i by omega]
      simp only
      rw [← h6]
      group
  obtain ⟨k, hk⟩ := harea
  obtain ⟨g, ⟨r, hr, hN, -⟩, hle⟩ := h2 G hG Ar (fun _ _ => Iff.rfl) (h1 G hG Ar fun _ _ => Iff.rfl) L
    (by rintro g ⟨r, hr, hN, -⟩; rw [hN]; exact (c1 r hr).1) hpiece k x hk hx1
  exact ⟨r, hr, hN ▸ hle⟩

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
