import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Rank one of the Tarski monster construction (Klyachko, Olshanskii and Osin, arXiv:1210.7895,
Section 4): classical small cancellation in the free group on two generators.
Credit: @bigdegenenergy

- `One`: the relators of rank one as explicit words; `One.H1` is the Greendlinger lemma, `One.H2`
  says that the relators have short pieces.
- `Grl`: the Greendlinger lemma from a first letter lemma (`First`) and a counting proof (`Count`),
  without planar geometry.
- `Pieces`: the proof of `One.H2`.
- The last theorem (port of the twin leaf in the `R2` chain): if `1 ∉ J`, then the relators are the powers `a ^ p` only, and each nontrivial
  consequence has length at least `p / 2`. In all cases the length is at least `n / 2`.
-/

namespace OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.One
open Filter FreeGroup

/-- Small cancellation in the free group (Greendlinger, Dehn): each nontrivial consequence of
cyclically reduced relators, whose pieces are shorter than `L` and whose lengths are at least
`c (L + 1)`, has at least half of the length of a relator. `f r` is the periodic extension
of the word `r`. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (f : List (Fin 2 × Bool) → ℤ → Fin 2 × Bool),
    (∀ r y, f r y = r.getD (y % (r.length : ℤ)).toNat (0, true)) →
    ∀ (L : ℕ) (R : Set (List (Fin 2 × Bool))),
      (∀ r ∈ R, c * (L + 1) ≤ r.length ∧ ∀ y, f r (y + 1) ≠ ((f r y).1, !(f r y).2)) →
      (∀ r ∈ R, ∀ q ∈ R, ∀ s t : ℤ, (∀ i : ℕ, i < L → f r (s + i) = f q (t + i)) →
        r.length = q.length ∧ ∀ i : ℤ, f r (s + i) = f q (t + i)) →
      (∀ r ∈ R, ∀ q ∈ R, ∀ s t : ℤ, ∃ i : ℕ, i < L ∧
        f r (s + i) ≠ ((f q (t - i)).1, !(f q (t - i)).2)) →
      ∀ x ∈ Subgroup.normalClosure (FreeGroup.mk '' R), x ≠ 1 → ∃ r ∈ R, r.length ≤ 2 * x.norm

/-- The relators of rank one satisfy the small cancellation condition. -/
def H2 : Prop :=
  ∀ c : ℕ, ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop,
    ∀ (f : List (Fin 2 × Bool) → ℤ → Fin 2 × Bool),
    (∀ r y, f r y = r.getD (y % (r.length : ℤ)).toNat (0, true)) →
    ∀ (S : Set (Fin 2 × Bool)), (∀ a ∈ S, (a.1, !a.2) ∉ S) →
    ∀ (e : Fin 2 × Bool → ℕ), (∀ a, e a = if a.1 = 1 then n else n + 1) →
    ∀ R : Set (List (Fin 2 × Bool)), (R = {r | ∃ a ∈ S, r = List.replicate p a ∨
      ∃ l, l ≠ [] ∧ l.length ≤ d ∧ (l.getD 0 (0, true)).1 ≠ a.1 ∧
        (l.getD (l.length - 1) (0, true)).1 ≠ a.1 ∧ l ≠ [(a.1 + 1, true)] ∧
        FreeGroup.IsReduced l ∧
        r = (a.1 + 1, true) :: (List.replicate (e a) a ++ (List.range (h - 1)).flatMap
          (fun k => l ++ List.replicate (e a + 2 * (k + 1)) a))}) →
      ∃ L : ℕ,
      (∀ r ∈ R, c * (L + 1) ≤ r.length ∧ ∀ y, f r (y + 1) ≠ ((f r y).1, !(f r y).2)) ∧
      (∀ r ∈ R, ∀ q ∈ R, ∀ s t : ℤ, (∀ i : ℕ, i < L → f r (s + i) = f q (t + i)) →
        r.length = q.length ∧ ∀ i : ℤ, f r (s + i) = f q (t + i)) ∧
      (∀ r ∈ R, ∀ q ∈ R, ∀ s t : ℤ, ∃ i : ℕ, i < L ∧
        f r (s + i) ≠ ((f q (t - i)).1, !(f q (t - i)).2))

lemma mk_pow (a : Fin 2 × Bool) (m : ℕ) :
    (FreeGroup.mk [a]) ^ m = FreeGroup.mk (List.replicate m a) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, ih, FreeGroup.mul_mk, List.replicate_succ']

lemma mk_prod (T : FreeGroup (Fin 2)) (a : Fin 2 × Bool) (e : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map (fun k => T * FreeGroup.mk [a] ^ (e k))).prod =
      FreeGroup.mk ((List.range m).flatMap (fun k => T.toWord ++ List.replicate (e k) a)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.flatMap_append,
      ← FreeGroup.mul_mk]
    congr 1
    simp only [List.map_cons, List.map_nil, List.prod_singleton, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [mk_pow, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]

lemma mk_inv_letter (a : Fin 2 × Bool) :
    (FreeGroup.mk [a])⁻¹ = FreeGroup.mk [(a.1, !a.2)] := by
  rw [FreeGroup.inv_mk]; rfl

/-- The shortest word of a double coset does not start or end with the period. -/
lemma gap_of_min (a : Fin 2 × Bool) (T : FreeGroup (Fin 2)) (h1 : T ≠ 1)
    (hmin : ∀ S, (∃ k l : ℤ, (FreeGroup.mk [a] ^ k * T * FreeGroup.mk [a] ^ l)⁻¹ * S = 1) →
      T.norm ≤ S.norm) :
    T.toWord ≠ [] ∧ (T.toWord.getD 0 (0, true)).1 ≠ a.1 ∧
      (T.toWord.getD (T.toWord.length - 1) (0, true)).1 ≠ a.1 := by
  have hne : T.toWord ≠ [] := by simpa using h1
  -- a letter with the generator of `a` is a power of the period
  have hpow : ∀ z : Fin 2 × Bool, z.1 = a.1 → ∃ k : ℤ, FreeGroup.mk [a] ^ k = (FreeGroup.mk [z])⁻¹ := by
    rintro ⟨i, b⟩ hz
    obtain ⟨j, b'⟩ := a
    obtain rfl : i = j := hz
    by_cases hb : b = b'
    · exact ⟨-1, by rw [zpow_neg, zpow_one, hb]⟩
    · refine ⟨1, ?_⟩
      rw [zpow_one, mk_inv_letter]
      cases b <;> cases b' <;> simp_all
  refine ⟨hne, ?_, ?_⟩
  · intro hz
    obtain ⟨z, l, hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl] at hz
    obtain ⟨k, hk⟩ := hpow z hz
    have hT : T = FreeGroup.mk [z] * FreeGroup.mk l := by
      rw [FreeGroup.mul_mk, ← T.mk_toWord, hl]; rfl
    have h2 := hmin (FreeGroup.mk l) ⟨k, 0, by rw [hk, hT]; group⟩
    have h3 : (FreeGroup.mk l).norm ≤ l.length := FreeGroup.norm_mk_le
    have h4 : T.norm = l.length + 1 := by rw [FreeGroup.norm, hl]; rfl
    omega
  · intro hz
    obtain ⟨l, z, hl⟩ := List.eq_nil_or_concat T.toWord |>.resolve_left hne
    rw [hl] at hz
    simp at hz
    obtain ⟨k, hk⟩ := hpow z hz
    have hT : T = FreeGroup.mk l * FreeGroup.mk [z] := by
      rw [FreeGroup.mul_mk, ← T.mk_toWord, hl]; simp
    have h2 := hmin (FreeGroup.mk l) ⟨0, k, by rw [hk, hT]; group⟩
    have h3 : (FreeGroup.mk l).norm ≤ l.length := FreeGroup.norm_mk_le
    have h4 : T.norm = l.length + 1 := by rw [FreeGroup.norm, hl]; simp
    omega

end OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.One

namespace OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Grl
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

theorem main : H1 → H2 → OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.One.H1 := by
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

end OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Grl

namespace OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.First

abbrev X := Fin 2 × Bool
abbrev F := FreeGroup (Fin 2)
abbrev Pw := (ℤ → X) × ℕ
def iv (z : X) : X := (z.1, !z.2)
lemma iviv (z : X) : iv (iv z) = z := by simp [iv]
/-- The formal inverse of a word. -/
def ir (w : List X) : List X := (w.map iv).reverse
lemma ir_ir (w : List X) : ir (ir w) = w := by
  simp only [ir, List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun z _ => iviv z
lemma ir_app (v w : List X) : ir (v ++ w) = ir w ++ ir v := by simp [ir]
lemma ir_cons (s : X) (w : List X) : ir (s :: w) = ir w ++ [iv s] := by simp [ir]
lemma ir_nil : ir [] = [] := rfl

/-- Derivations: van Kampen diagrams that are read from the first letter of the boundary. -/
inductive D (P : List X → Prop) : List X → ℕ → Prop
  | nil (k : ℕ) : D P [] k
  | br (s : X) (a b : List X) (k m : ℕ) : D P a k → D P b m → D P (s :: (a ++ iv s :: b)) (k + m)
  | ce (s : X) (v w : List X) (k : ℕ) : P (s :: v) → D P (ir v ++ w) k → D P (s :: w) (k + 1)

section
variable {P : List X → Prop}

lemma D.add {w : List X} {k : ℕ} (h : D P w k) (m : ℕ) : D P w (k + m) := by
  induction h with
  | nil k => exact D.nil _
  | br s a b k1 k2 _ h2 _ ih2 => rw [add_assoc]; exact D.br s a b _ _ (by assumption) ih2
  | ce s v w k hv _ ih => rw [add_right_comm]; exact D.ce s v w _ hv ih

lemma D.conc {z w : List X} {k m : ℕ} (h : D P z k) (hw : D P w m) : D P (z ++ w) (k + m) := by
  induction h with
  | nil k => rw [add_comm]; exact hw.add k
  | br s a b k1 k2 h1 _ _ ih2 =>
    rw [add_assoc, List.cons_append, List.append_assoc, List.cons_append]
    exact D.br s a _ _ _ h1 ih2
  | ce s v w' k hv _ ih =>
    rw [add_right_comm]
    exact D.ce s v _ _ hv (by change D P (ir v ++ (w' ++ w)) (k + m); rw [← List.append_assoc]; exact ih)

/-- Insert a derived word at any place. -/
lemma D.ins {w : List X} {k : ℕ} (h : D P w k) : ∀ (x y z : List X) (m : ℕ), w = x ++ y → D P z m →
    D P (x ++ (z ++ y)) (k + m) := by
  induction h with
  | nil k =>
    intro x y z m h hz
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
    rw [add_comm]; simpa using hz.add k
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro x y z m h hz
    cases x with
    | nil => rw [← (show _ = y from h), add_comm]; exact hz.conc (D.br s a b _ _ h1 h2)
    | cons s' x =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      replace h : a ++ iv s :: b = x ++ y := h'
      rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, rfl, rfl⟩
      · cases c with
        | nil =>
          simp only [List.nil_append] at hc
          subst hc
          have := D.br s _ b _ _ (ih1 a [] z m (by simp) hz) h2
          rw [add_right_comm]; simpa using this
        | cons c0 c =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          have := D.br s a _ _ _ h1 (ih2 c y z m rfl hz)
          rw [add_assoc]; simpa using this
      · have := D.br s _ b _ _ (ih1 x c z m rfl hz) h2
        rw [add_right_comm]; simpa using this
  | ce s v w' k hv h1 ih =>
    intro x y z m h hz
    cases x with
    | nil => rw [← (show _ = y from h), add_comm]; exact hz.conc (D.ce s v _ _ hv h1)
    | cons s' x =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rw [add_right_comm]
      refine D.ce s v _ _ hv ?_
      have := ih (ir v ++ x) y z m (by simp) hz
      simpa using this

lemma D.cj {z : List X} {k : ℕ} (h : D P z k) (σ : List X) : D P (ir σ ++ (z ++ σ)) k := by
  induction σ generalizing z with
  | nil => simpa [ir] using h
  | cons s σ ih =>
    have h1 := D.br (iv s) z [] k 0 h (D.nil 0)
    rw [iviv, add_zero] at h1
    have h2 := ih h1
    rw [ir_cons]
    simpa using h2

variable (hr : ∀ a b, P (a ++ b) → P (b ++ a)) (hi : ∀ a, P a → P (ir a))
include hr hi

def Rot (P : List X → Prop) (k : ℕ) : Prop := ∀ a b, D P (a ++ b) k → D P (b ++ a) k

/-- Replace a subword by the other part of a relator. -/
lemma rep {w : List X} {k : ℕ} (h : D P w k) : (∀ j ≤ k, Rot P j) → ∀ (p τ q σ : List X), w = p ++ (τ ++ q) →
    σ ≠ [] → P (τ ++ ir σ) → D P (p ++ (σ ++ q)) (k + 1) := by
  have first : ∀ (k : ℕ) (τ q σ : List X), D P (τ ++ q) k → σ ≠ [] → P (τ ++ ir σ) →
      D P (σ ++ q) (k + 1) := by
    intro k τ q σ h hσ hP
    obtain ⟨s, σ, rfl⟩ := List.exists_cons_of_ne_nil hσ
    refine D.ce s (σ ++ ir τ) _ _ ?_ ?_
    · have := hi _ hP
      rw [ir_app, ir_ir] at this
      exact this
    · rw [ir_app, ir_ir]
      have := h.ins τ q (ir σ ++ ([] ++ σ)) 0 rfl ((D.nil 0).cj σ)
      simpa using this
  induction h with
  | nil k =>
    intro _ p τ q σ h hσ hP
    obtain ⟨rfl, h⟩ := List.append_eq_nil_iff.mp h.symm
    exact first _ τ q σ (by
      have h' : τ ++ q = [] := by first | exact h | exact h.symm
      rw [h']; exact D.nil k) hσ hP
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro hR p τ q σ h hσ hP
    cases p with
    | nil => exact first _ τ q σ (by rw [← (show _ = τ ++ q from h)]; exact D.br s a b _ _ h1 h2) hσ hP
    | cons s' p =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      have inside : ∀ τ1 τ2, a = p ++ τ1 → τ = τ1 ++ iv s :: τ2 → b = τ2 ++ q →
          D P (s :: (p ++ (σ ++ q))) (k1 + k2 + 1) := by
        rintro τ1 τ2 rfl rfl rfl
        refine D.ce s (ir τ1 ++ (σ ++ ir τ2)) _ _ ?_ ?_
        · have h3 := hi _ hP
          rw [ir_app, ir_app, ir_cons, ir_ir, iviv] at h3
          have h4 := hr (σ ++ ir τ2) (s :: ir τ1) (by simpa using h3)
          simpa using h4
        · rw [ir_app, ir_app, ir_ir, ir_ir]
          have h3 := (hR k1 (by omega) _ _ h1).cj σ
          have h4 := h2.ins τ2 q _ _ rfl h3
          rw [add_comm]
          simpa using h4
      have inA : ∀ c, a = p ++ (τ ++ c) → q = c ++ iv s :: b →
          D P (s :: (p ++ (σ ++ q))) (k1 + k2 + 1) := by
        rintro c ha rfl
        have := D.br s _ b _ _ (ih1 (fun j hj => hR j (by omega)) p τ c σ ha hσ hP) h2
        rw [add_right_comm]; simpa using this
      replace h : a ++ iv s :: b = p ++ (τ ++ q) := h'
      rcases List.append_eq_append_iff.mp h with ⟨c, hp, hc⟩ | ⟨c, ha, hc⟩
      · cases c with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hp hc
          cases τ with
          | nil => exact inA [] (by simp [hp]) (by simpa using hc.symm)
          | cons t τ =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj hc
            exact inside [] τ (by simp [hp]) rfl rfl
        | cons c0 c =>
          obtain ⟨rfl, hb⟩ := List.cons.inj hc
          have := D.br s a _ _ _ h1 (ih2 (fun j hj => hR j (by omega)) c τ q σ hb hσ hP)
          rw [hp, add_assoc]; simpa using this
      · rcases List.append_eq_append_iff.mp hc with ⟨d, rfl, hq⟩ | ⟨d, rfl, hq⟩
        · exact inA d ha hq
        · cases d with
          | nil => exact inA [] (by simpa using ha) (by simpa using hq.symm)
          | cons d0 d =>
            obtain ⟨rfl, hb⟩ := List.cons.inj hq
            exact inside c d ha rfl hb
  | ce s v w' k hv h1 ih =>
    intro hR p τ q σ h hσ hP
    cases p with
    | nil => exact first _ τ q σ (by rw [← (show _ = τ ++ q from h)]; exact D.ce s v _ _ hv h1) hσ hP
    | cons s' p =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      refine D.ce s v _ _ hv ?_
      have := ih (fun j hj => hR j (by omega)) (ir v ++ p) τ q σ (by simp) hσ hP
      simpa using this

lemma rot_all (k : ℕ) : Rot P k := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  have one : ∀ s a, D P (s :: a) k → D P (a ++ [s]) k := by
    intro s a h
    generalize hw : s :: a = w at h
    cases h with
    | nil => simp at hw
    | br s' a' b k1 k2 h1 h2 =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      have h3 := D.br (iv s) b [] _ 0 h2 (D.nil 0)
      rw [iviv, add_zero] at h3
      have := h1.conc h3
      simpa using this
    | ce s' v w' j hv h1 =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      have h2 := IH j (by omega) _ _ h1
      have h3 := rep hr hi h2 (fun i hi => IH i (by omega)) a (ir v) [] [s] (by simp) (by simp) (by
        have := hi _ hv
        rw [ir_cons] at this
        exact this)
      simpa using h3
  intro a
  induction a with
  | nil => intro b h; simpa using h
  | cons s a ih =>
    intro b h
    have h1 := one s (a ++ b) h
    rw [List.append_assoc] at h1
    have := ih _ h1
    simpa using this

/-- Remove a relator at the end of a word. -/
lemma remEnd {w : List X} {k : ℕ} (h : D P w k) : ∀ p τ, w = p ++ τ → p ≠ [] → P τ → D P p (k + 1) := by
  induction h with
  | nil k => intro p τ h hp _; exact absurd (List.append_eq_nil_iff.mp h.symm).1 hp
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro p τ h hp hP
    obtain ⟨s', p, rfl⟩ := List.exists_cons_of_ne_nil hp
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    have inside : ∀ τ1 τ2, a = p ++ τ1 → τ = τ1 ++ iv s :: τ2 → b = τ2 → D P (s :: p) (k1 + k2 + 1) := by
      rintro τ1 τ2 rfl rfl rfl
      refine D.ce s (ir τ1 ++ ir b) _ _ ?_ ?_
      · have h3 := hi _ hP
        rw [ir_app, ir_cons, iviv] at h3
        have h4 := hr (ir b) (s :: ir τ1) (by simpa using h3)
        simpa using h4
      · rw [ir_app, ir_ir, ir_ir, add_comm]
        have := h2.conc (rot_all hr hi k1 _ _ h1)
        simpa using this
    replace h : a ++ iv s :: b = p ++ τ := h'
    rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, ha, hc⟩
    · cases c with
      | nil => exact inside [] b (by simp) (by simpa using hc.symm) rfl
      | cons c0 c =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hc
        rw [add_assoc]
        by_cases hc0 : c = []
        · subst hc0; exact D.br s a [] _ _ h1 (D.nil _)
        · exact D.br s a c _ _ h1 (ih2 c τ rfl hc0 hP)
    · exact inside c b ha hc rfl
  | ce s v w' k hv h1 ih =>
    intro p τ h hp hP
    obtain ⟨s', p, rfl⟩ := List.exists_cons_of_ne_nil hp
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    refine D.ce s v _ _ hv ?_
    by_cases h0 : ir v ++ p = []
    · rw [h0]; exact D.nil _
    · exact ih _ τ (by simp) h0 hP

/-- Free deletion. -/
lemma del {w : List X} {k : ℕ} (h : D P w k) : ∀ p t q, w = p ++ t :: iv t :: q → D P (p ++ q) k := by
  induction h with
  | nil k => intro p t q h; simp at h
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro p t q h
    cases p with
    | nil =>
      obtain ⟨rfl, h⟩ := List.cons.inj h
      cases a with
      | nil =>
        obtain ⟨-, rfl⟩ := List.cons.inj h
        rw [add_comm]; exact h2.add k1
      | cons a0 a =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        have := (rot_all hr hi k1 [iv s] a h1).conc h2
        simpa using this
    | cons s' p =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      replace h : a ++ iv s :: b = p ++ (t :: iv t :: q) := h'
      rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
      · cases c with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          rw [iviv] at h2
          have := h2.ins [s] q a k1 rfl h1
          rw [add_comm]; simpa using this
        | cons c0 c =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          have := D.br s a _ _ _ h1 (ih2 c t q rfl)
          simpa using this
      · cases c with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          rw [iviv] at h2
          have := h2.ins [s] q p k1 rfl (by simpa using h1)
          rw [add_comm]; simpa using this
        | cons c0 c =>
          obtain ⟨rfl, hc'⟩ := List.cons.inj hc
          cases c with
          | nil =>
            obtain ⟨h3, rfl⟩ := List.cons.inj hc'
            have h4 : t = s := by rw [← iviv t, h3, iviv]
            subst h4
            have := (rot_all hr hi k1 p [t] h1).conc h2
            simpa using this
          | cons c1 c =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj hc'
            have := D.br s _ b _ _ (ih1 p t c rfl) h2
            simpa using this
  | ce s v w' k hv h1 ih =>
    intro p t q h
    cases p with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      have h2 := hi _ hv
      rw [ir_cons] at h2
      by_cases hq : q = []
      · subst hq; exact D.nil _
      · have h3 := rot_all hr hi k (ir v ++ [iv s]) q (by simpa using h1)
        exact remEnd hr hi h3 q _ rfl hq h2
    | cons s' p =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      refine D.ce s v _ _ hv ?_
      have := ih (ir v ++ p) t q (by simp)
      simpa using this
end

lemma mk_iv (z : X) : FreeGroup.mk [iv z] = (FreeGroup.mk [z])⁻¹ := by rw [FreeGroup.inv_mk]; rfl
lemma mk_cons (z : X) (w : List X) : FreeGroup.mk (z :: w) = FreeGroup.mk [z] * FreeGroup.mk w := by
  rw [FreeGroup.mul_mk]; rfl
lemma mk_app (v w : List X) : FreeGroup.mk (v ++ w) = FreeGroup.mk v * FreeGroup.mk w :=
  FreeGroup.mul_mk.symm

/-- The subword of `g` that starts at `a` and has length `m`. -/
def wl (g : ℤ → X) (a : ℤ) (m : ℕ) : List X := (List.range m).map fun i : ℕ => g (a + i)
def wd (g : ℤ → X) (a : ℤ) (m : ℕ) : F := FreeGroup.mk (wl g a m)
def loop (g : Pw) : F := FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i)

lemma wl_len (g : ℤ → X) (a : ℤ) (m : ℕ) : (wl g a m).length = m := by simp [wl]

lemma wl_add (g : ℤ → X) (a : ℤ) (m n : ℕ) : wl g a (m + n) = wl g a m ++ wl g (a + m) n := by
  unfold wl
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  congr 1; push_cast; ring

lemma wl_shift (g : ℤ → X) (a b : ℤ) (m : ℕ) : wl (fun i => g (i + b)) a m = wl g (a + b) m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  simp only
  congr 1; ring

lemma wl_succ (g : ℤ → X) (a : ℤ) (m : ℕ) : wl g a (m + 1) = g a :: wl g (a + 1) m := by
  rw [add_comm, wl_add]
  simp [wl]

lemma loop_eq (g : Pw) : loop g = wd g.1 0 g.2 := by simp [loop, wd, wl]

lemma wd_per {g : Pw} (h : ∀ i, g.1 (i + g.2) = g.1 i) (a : ℤ) (m : ℕ) :
    wl g.1 (a + g.2) m = wl g.1 a m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  rw [← h (a + i)]
  congr 1; ring

def ArS (G : Set Pw) (Ar : ℕ → F → Prop) : Prop :=
  ∀ k x, Ar k x ↔ ∃ l : List F, l.length = k ∧ l.prod = x ∧
      ∀ y ∈ l, ∃ g ∈ G, ∃ u, y = u * FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) * u⁻¹

section
variable {G : Set Pw} {Ar : ℕ → F → Prop} (hA : ArS G Ar)
include hA

lemma ar_mul {k m : ℕ} {x y : F} (h1 : Ar k x) (h2 : Ar m y) : Ar (k + m) (x * y) := by
  obtain ⟨l, a1, a2, a3⟩ := (hA _ _).mp h1
  obtain ⟨l', b1, b2, b3⟩ := (hA _ _).mp h2
  exact (hA _ _).mpr ⟨l ++ l', by simp [a1, b1], by simp [a2, b2], fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · exact a3 y h
    · exact b3 y h⟩

lemma ar_conj {k : ℕ} {x : F} (h1 : Ar k x) (v : F) : Ar k (v * x * v⁻¹) := by
  obtain ⟨l, a1, a2, a3⟩ := (hA _ _).mp h1
  refine (hA _ _).mpr ⟨l.map (MulAut.conj v), by simp [a1], ?_, fun y hy => ?_⟩
  · rw [← map_list_prod, a2]; rfl
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨g, hg, u, rfl⟩ := a3 z hz
    exact ⟨g, hg, v * u, by simp only [MulAut.conj_apply]; group⟩

lemma ar_loop {g : Pw} (hg : g ∈ G) : Ar 1 (loop g) :=
  (hA _ _).mpr ⟨[loop g], rfl, by simp, fun y hy => ⟨g, hg, 1, by
    rw [List.mem_singleton.mp hy]; simp [loop]⟩⟩

lemma ar_zero (x : F) : Ar 0 x ↔ x = 1 := by
  rw [hA]
  constructor
  · rintro ⟨l, h1, h2, -⟩
    rw [List.length_eq_zero_iff.mp h1] at h2
    simpa using h2.symm
  · rintro rfl
    exact ⟨[], rfl, rfl, by simp⟩
end

lemma mk_ir (w : List X) : FreeGroup.mk (ir w) = (FreeGroup.mk w)⁻¹ := by
  rw [FreeGroup.inv_mk]; rfl

def Rl (G : Set Pw) (τ : List X) : Prop := ∃ g ∈ G, τ = wl g.1 0 g.2

section
variable {G : Set Pw} (hG : ∀ g ∈ G, 0 < g.2 ∧ (∀ i, g.1 (i + g.2) = g.1 i) ∧
      (∀ i, g.1 (i + 1) ≠ ((g.1 i).1, !(g.1 i).2)) ∧
      ∀ j : ℤ, ((fun i => g.1 (i + j)), g.2) ∈ G ∧
        ((fun i => ((g.1 (j - i)).1, !(g.1 (j - i)).2)), g.2) ∈ G)
include hG

lemma rl_rot (a b : List X) (h : Rl G (a ++ b)) : Rl G (b ++ a) := by
  obtain ⟨g, hg, h⟩ := h
  have hl := congrArg List.length h
  rw [wl_len, List.length_append] at hl
  refine ⟨_, ((hG g hg).2.2.2 a.length).1, ?_⟩
  simp only
  rw [wl_shift, zero_add, ← hl, add_comm, wl_add]
  rw [← hl, wl_add, zero_add] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [wl_len])
  rw [← h2]
  congr 1
  have h3 := wd_per (hG g hg).2.1 0 a.length
  rw [zero_add, ← hl] at h3
  rw [← Nat.cast_add, h3]
  exact h1

lemma rl_inv (a : List X) (h : Rl G a) : Rl G (ir a) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨_, ((hG g hg).2.2.2 ((g.2 : ℤ) - 1)).2, ?_⟩
  apply List.ext_getElem
  · simp [wl, ir]
  · intro i h1 h2
    rw [wl_len] at h2
    simp only [wl, ir, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range, iv]
    rw [show (0 : ℤ) + ((g.2 - 1 - i : ℕ) : ℤ) = (g.2 : ℤ) - 1 - (0 + i) by omega]

variable {Ar : ℕ → F → Prop} (hA : ArS G Ar)
include hA

omit hG in
lemma sound {w : List X} {k : ℕ} (h : D (Rl G) w k) : ∃ k' ≤ k, Ar k' (FreeGroup.mk w) := by
  induction h with
  | nil k => exact ⟨0, by omega, (ar_zero hA _).mpr rfl⟩
  | br s a b k1 k2 _ _ ih1 ih2 =>
    obtain ⟨m1, e1, h1⟩ := ih1
    obtain ⟨m2, e2, h2⟩ := ih2
    refine ⟨m1 + m2, by omega, ?_⟩
    have h3 := ar_mul hA (ar_conj hA h1 (FreeGroup.mk [s])) h2
    rw [mk_cons, mk_app, mk_cons (iv s), mk_iv]
    have h4 : FreeGroup.mk [s] * (FreeGroup.mk a * ((FreeGroup.mk [s])⁻¹ * FreeGroup.mk b)) =
      FreeGroup.mk [s] * FreeGroup.mk a * (FreeGroup.mk [s])⁻¹ * FreeGroup.mk b := by group
    rw [h4]; exact h3
  | ce s v w k hv _ ih =>
    obtain ⟨m, e, h1⟩ := ih
    obtain ⟨g, hg, hv⟩ := hv
    refine ⟨1 + m, by omega, ?_⟩
    have h3 := ar_mul hA (ar_loop hA hg) h1
    rw [loop_eq, wd, ← hv, mk_app, mk_ir, mk_cons s v] at h3
    rw [mk_cons]
    have h4 : FreeGroup.mk [s] * FreeGroup.mk v * ((FreeGroup.mk v)⁻¹ * FreeGroup.mk w) =
      FreeGroup.mk [s] * FreeGroup.mk w := by group
    rw [← h4]; exact h3

omit hA in
lemma one_cell {τ : List X} (h : Rl G τ) : D (Rl G) τ 1 := by
  obtain ⟨g, hg, h1⟩ := h
  have h0 := (hG g hg).1
  cases τ with
  | nil =>
    have := congrArg List.length h1
    rw [wl_len] at this
    simp only [List.length_nil] at this
    omega
  | cons s v =>
    refine D.ce s v v 0 ⟨g, hg, h1⟩ ?_
    have := (D.nil (P := Rl G) 0).cj v
    simpa using this

lemma complete {w : List X} {k : ℕ} (h : Ar k (FreeGroup.mk w)) : D (Rl G) w k := by
  have hU : ∃ U, FreeGroup.mk U = FreeGroup.mk w ∧ D (Rl G) U k := by
    obtain ⟨l, h1, h2, h3⟩ := (hA _ _).mp h
    clear h
    rw [← h2]
    clear h2
    induction l generalizing k with
    | nil => exact ⟨[], rfl, D.nil _⟩
    | cons y l ih =>
      obtain ⟨U, e1, e2⟩ := ih rfl (fun z hz => h3 z (by simp [hz]))
      obtain ⟨g, hg, u, rfl⟩ := h3 y (by simp)
      have h4 := (one_cell hG ⟨g, hg, rfl⟩).cj (ir u.toWord)
      rw [ir_ir] at h4
      refine ⟨_, ?_, by
        have h5 := h4.conc e2
        rw [← h1, List.length_cons, add_comm]
        exact h5⟩
      rw [mk_app, mk_app, mk_app, mk_ir, FreeGroup.mk_toWord, e1, List.prod_cons]
      have h6 : FreeGroup.mk (wl g.1 0 g.2) =
          FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) := (loop_eq g).symm
      rw [h6]; simp only [mul_assoc]
  obtain ⟨U, h1, h2⟩ := hU
  have h3 : D (Rl G) (w ++ (ir w ++ U)) k := by
    have h4 := ((D.nil (P := Rl G) 0).cj (ir w)).conc h2
    rw [ir_ir, zero_add] at h4
    simpa using h4
  have h5 : FreeGroup.Red (ir w ++ U) [] := by
    have h6 : FreeGroup.mk (ir w ++ U) = FreeGroup.mk [] := by
      rw [mk_app, mk_ir, h1, inv_mul_cancel]; rfl
    obtain ⟨c, a1, a2⟩ := FreeGroup.Red.exact.mp h6
    rwa [FreeGroup.Red.nil_iff.mp a2] at a1
  have h7 : ∀ V V', FreeGroup.Red V V' → D (Rl G) (w ++ V) k → D (Rl G) (w ++ V') k := by
    intro V V' hV
    induction hV with
    | refl => exact id
    | tail _ hs ih =>
      intro h8
      have h9 := ih h8
      cases hs with
      | @not L1 L2 x b =>
        have := del (rl_rot hG) (rl_inv hG) h9 (w ++ L1) (x, b) L2 (by simp [iv])
        simpa using this
  simpa using h7 _ _ h5 h3
end

end OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.First

open OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.First in
theorem OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.partFirst : OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Grl.H1 := by
  intro G hG Ar hA k s w h
  have h1 := complete hG hA h
  generalize hw : s :: w = u at h1
  cases h1 with
  | nil => simp at hw
  | br s' a b k1 k2 a1 a2 =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hw
    obtain ⟨m1, e1, b1⟩ := sound hA a1
    obtain ⟨m2, e2, b2⟩ := sound hA a2
    exact Or.inl ⟨a, b, m1, m2, rfl, by omega, b1, b2⟩
  | ce s' v w' j hv a1 =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hw
    obtain ⟨m, e, b⟩ := sound hA a1
    obtain ⟨g, hg, hv⟩ := hv
    have h0 := (hG g hg).1
    refine Or.inr ⟨g, hg, m, by omega, ?_, ?_⟩
    · obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_lt h0
      rw [hN, zero_add, wl_succ] at hv
      exact (List.cons.inj hv).1.symm
    · have h2 : FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) = FreeGroup.mk (s :: v) := by
        rw [hv]; exact loop_eq g
      rw [h2, mk_cons s v, mk_cons s w]
      rw [mk_app, mk_ir] at b
      have h3 : (FreeGroup.mk [s] * FreeGroup.mk v)⁻¹ * (FreeGroup.mk [s] * FreeGroup.mk w) =
        (FreeGroup.mk v)⁻¹ * FreeGroup.mk w := by group
      rw [h3]; exact b

namespace OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Count

abbrev X := Fin 2 × Bool
abbrev F := FreeGroup (Fin 2)
/-- A periodic word with its period. -/
abbrev Pw := (ℤ → X) × ℕ
/-- A segment of the boundary: a free segment, or an arc of a relator. -/
abbrev Sg := List X × Option Pw

def iv (z : X) : X := (z.1, !z.2)
lemma iviv (z : X) : iv (iv z) = z := by simp [iv]
lemma mk_iv (z : X) : FreeGroup.mk [iv z] = (FreeGroup.mk [z])⁻¹ := by rw [FreeGroup.inv_mk]; rfl
lemma mk_cons (z : X) (w : List X) : FreeGroup.mk (z :: w) = FreeGroup.mk [z] * FreeGroup.mk w := by
  rw [FreeGroup.mul_mk]; rfl
lemma mk_app (v w : List X) : FreeGroup.mk (v ++ w) = FreeGroup.mk v * FreeGroup.mk w :=
  FreeGroup.mul_mk.symm

/-- The subword of `g` that starts at `a` and has length `m`. -/
def wl (g : ℤ → X) (a : ℤ) (m : ℕ) : List X := (List.range m).map fun i : ℕ => g (a + i)
def wd (g : ℤ → X) (a : ℤ) (m : ℕ) : F := FreeGroup.mk (wl g a m)
def loop (g : Pw) : F := FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i)

lemma wl_len (g : ℤ → X) (a : ℤ) (m : ℕ) : (wl g a m).length = m := by simp [wl]

lemma wl_add (g : ℤ → X) (a : ℤ) (m n : ℕ) : wl g a (m + n) = wl g a m ++ wl g (a + m) n := by
  unfold wl
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  congr 1; push_cast; ring

lemma wl_shift (g : ℤ → X) (a b : ℤ) (m : ℕ) : wl (fun i => g (i + b)) a m = wl g (a + b) m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  simp only
  congr 1; ring

lemma wl_succ (g : ℤ → X) (a : ℤ) (m : ℕ) : wl g a (m + 1) = g a :: wl g (a + 1) m := by
  rw [add_comm, wl_add]
  simp [wl]

lemma wl_rev (g : ℤ → X) (a : ℤ) (m : ℕ) :
    wl (fun i => iv (g (a - i))) 0 m = FreeGroup.invRev (wl g (a - m + 1) m) := by
  apply List.ext_getElem
  · simp [wl, FreeGroup.invRev]
  · intro i h1 h2
    rw [wl_len] at h1
    simp only [wl, FreeGroup.invRev, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range, iv]
    rw [show a - (m : ℤ) + 1 + ((m - 1 - i : ℕ) : ℤ) = a - (0 + i) by omega]

lemma loop_eq (g : Pw) : loop g = wd g.1 0 g.2 := by simp [loop, wd, wl]

def Clo (G : Set Pw) : Prop := ∀ g ∈ G, 0 < g.2 ∧ (∀ i, g.1 (i + g.2) = g.1 i) ∧
      (∀ i, g.1 (i + 1) ≠ ((g.1 i).1, !(g.1 i).2)) ∧
      ∀ j : ℤ, ((fun i => g.1 (i + j)), g.2) ∈ G ∧
        ((fun i => ((g.1 (j - i)).1, !(g.1 (j - i)).2)), g.2) ∈ G

lemma wd_per {g : Pw} (h : ∀ i, g.1 (i + g.2) = g.1 i) (a : ℤ) (m : ℕ) :
    wl g.1 (a + g.2) m = wl g.1 a m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  rw [← h (a + i)]
  congr 1; ring

/-- Move a loop along an arc. -/
lemma loop_move {g : Pw} (h : ∀ i, g.1 (i + g.2) = g.1 i) (m : ℕ) :
    loop g * wd g.1 0 m = wd g.1 0 m * loop ((fun i => g.1 (i + m)), g.2) := by
  have h1 : loop ((fun i => g.1 (i + m)), g.2) = wd g.1 m g.2 := by
    rw [loop_eq]; simp only [wd]; rw [wl_shift, zero_add]
  rw [h1, loop_eq]
  have h2 : wl g.1 0 (g.2 + m) = wl g.1 0 (m + g.2) := by rw [add_comm]
  rw [wl_add, wl_add, wd_per h, zero_add] at h2
  simp only [wd]
  rw [← mk_app, ← mk_app, h2]

/-- The boundary word of a list of segments. -/
def wo (ws : List Sg) : List X := ws.flatMap Prod.fst
lemma wo_cons (s : Sg) (ws : List Sg) : wo (s :: ws) = s.1 ++ wo ws := by simp [wo]
lemma wo_app (A B : List Sg) : wo (A ++ B) = wo A ++ wo B := by simp [wo]
lemma wo_nil : wo [] = [] := rfl

def NoInv (σ : List X) : Prop := ∀ a s b, σ ≠ a ++ s :: iv s :: b

def Ok (G : Set Pw) (s : Sg) : Prop :=
  s.1 ≠ [] ∧ NoInv s.1 ∧ ∀ g, s.2 = some g → g ∈ G ∧ s.1 = wl g.1 0 s.1.length

/-- `Res m ws x`: `x` is the value of the boundary word after `m` cells are put back. -/
def Res : ℕ → List Sg → F → Prop
  | m, [], x => m = 0 ∧ x = 1
  | m, s :: ws, x => (∃ y, Res m ws y ∧ x = FreeGroup.mk s.1 * y) ∨
      ∃ m' y g, m = m' + 1 ∧ s.2 = some g ∧ Res m' ws y ∧ x = (loop g)⁻¹ * FreeGroup.mk s.1 * y

lemma res_zero (ws : List Sg) : Res 0 ws (FreeGroup.mk (wo ws)) := by
  induction ws with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ws ih => exact Or.inl ⟨_, ih, by rw [wo_cons, mk_app]⟩

lemma res_app {m n : ℕ} {A B : List Sg} {x y : F} (h1 : Res m A x) (h2 : Res n B y) :
    Res (m + n) (A ++ B) (x * y) := by
  induction A generalizing m x with
  | nil => obtain ⟨rfl, rfl⟩ := h1; simpa using h2
  | cons s A ih =>
    rcases h1 with ⟨z, hz, rfl⟩ | ⟨m', z, g, rfl, hg, hz, rfl⟩
    · exact Or.inl ⟨_, ih hz, by group⟩
    · exact Or.inr ⟨m' + n, _, g, by omega, hg, ih hz, by group⟩

lemma res_split {m : ℕ} {A B : List Sg} {x : F} (h : Res m (A ++ B) x) :
    ∃ m1 m2 y z, m = m1 + m2 ∧ Res m1 A y ∧ Res m2 B z ∧ x = y * z := by
  induction A generalizing m x with
  | nil => exact ⟨0, m, 1, x, by simp, ⟨rfl, rfl⟩, h, by simp⟩
  | cons s A ih =>
    rcases h with ⟨z, hz, rfl⟩ | ⟨m', z, g, rfl, hg, hz, rfl⟩
    · obtain ⟨m1, m2, y, w, e, h1, h2, rfl⟩ := ih hz
      exact ⟨m1, m2, _, w, e, Or.inl ⟨y, h1, rfl⟩, h2, by group⟩
    · obtain ⟨m1, m2, y, w, e, h1, h2, rfl⟩ := ih hz
      exact ⟨m1 + 1, m2, _, w, by omega, Or.inr ⟨m1, y, g, rfl, hg, h1, rfl⟩, h2, by group⟩

/-- A segment, or nothing if the word is empty. -/
def op (σ : List X) (t : Option Pw) : List Sg := if σ = [] then [] else [(σ, t)]
/-- Shift of a tag. -/
def sh (t : Option Pw) (m : ℕ) : Option Pw := t.map fun g => ((fun i => g.1 (i + m)), g.2)

lemma wo_op (σ : List X) (t : Option Pw) : wo (op σ t) = σ := by
  unfold op; split_ifs with h
  · rw [h]; rfl
  · simp [wo]

lemma res_op {m : ℕ} {σ : List X} {t : Option Pw} {x : F} (h : Res m (op σ t) x) :
    (m = 0 ∧ x = FreeGroup.mk σ) ∨ ∃ g, m = 1 ∧ t = some g ∧ x = (loop g)⁻¹ * FreeGroup.mk σ := by
  unfold op at h; split_ifs at h with h0
  · obtain ⟨rfl, rfl⟩ := h; rw [h0]; exact Or.inl ⟨rfl, rfl⟩
  · rcases h with ⟨z, ⟨rfl, rfl⟩, rfl⟩ | ⟨m', z, g, rfl, hg, ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr ⟨g, rfl, hg, by simp⟩

/-- Signed length. -/
def sc (s : Sg) : ℤ := match s.2 with
  | none => -(s.1.length : ℤ)
  | some _ => (s.1.length : ℤ)
def eps (t : Option Pw) : ℤ := match t with
  | none => -1
  | some _ => 1
lemma eps_le (t : Option Pw) : eps t ≤ 1 := by cases t <;> simp [eps]
def Sc (ws : List Sg) : ℤ := (ws.map sc).sum
lemma Sc_app (A B : List Sg) : Sc (A ++ B) = Sc A + Sc B := by simp [Sc]
lemma Sc_cons (s : Sg) (B : List Sg) : Sc (s :: B) = sc s + Sc B := by simp [Sc]
lemma Sc_op (σ : List X) (t : Option Pw) : Sc (op σ t) = eps t * σ.length := by
  unfold op; split_ifs with h
  · simp [h, Sc]
  · cases t <;> simp [Sc, sc, eps]
lemma sc_eq (σ : List X) (t : Option Pw) : sc (σ, t) = eps t * σ.length := by
  cases t <;> simp [sc, eps]
lemma eps_sh (t : Option Pw) (m : ℕ) : eps (sh t m) = eps t := by cases t <;> rfl
lemma len_op (σ : List X) (t : Option Pw) : (op σ t).length ≤ 1 := by
  unfold op; split_ifs <;> simp

lemma split_wo (ws : List Sg) (a : List X) (y : X) (b : List X) (h : wo ws = a ++ y :: b) :
    ∃ A α t β C, ws = A ++ (α ++ y :: β, t) :: C ∧ a = wo A ++ α ∧ b = β ++ wo C := by
  induction ws generalizing a with
  | nil => simp [wo] at h
  | cons s ws ih =>
    obtain ⟨σ, t⟩ := s
    rw [wo_cons] at h
    simp only at h
    rcases List.append_eq_append_iff.mp h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · obtain ⟨A, α, t', β, C, rfl, rfl, rfl⟩ := ih c h2
      exact ⟨(σ, t) :: A, α, t', β, C, rfl, by rw [h1, wo_cons]; simp, rfl⟩
    · cases c with
      | nil =>
        simp only [List.append_nil, List.nil_append] at h1 h2
        obtain ⟨A, α, t', β, C, rfl, h3, rfl⟩ := ih [] (by rw [← h2]; rfl)
        exact ⟨(σ, t) :: A, α, t', β, C, rfl, by rw [← h1, wo_cons, List.append_assoc, ← h3]; simp, rfl⟩
      | cons z c =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨[], a, t, c, ws, by rw [h1]; rfl, by simp [wo], rfl⟩

section
variable {G : Set Pw} (hG : Clo G)
include hG

lemma ok_left {α β : List X} {y : X} {t : Option Pw} (h : Ok G (α ++ y :: β, t)) :
    ∀ s ∈ op α t, Ok G s := by
  intro s hs
  unfold op at hs; split_ifs at hs with h0
  · simp at hs
  · obtain rfl := List.mem_singleton.mp hs
    refine ⟨h0, fun a z b hab => h.2.1 a z (b ++ y :: β) (by simp only at hab ⊢; rw [hab]; simp), fun g hg => ?_⟩
    obtain ⟨h1, h2⟩ := h.2.2 g hg
    refine ⟨h1, ?_⟩
    simp only [List.length_append] at h2 ⊢
    rw [wl_add] at h2
    exact (List.append_inj h2 (by rw [wl_len])).1

lemma ok_right {α β : List X} {y : X} {t : Option Pw} (h : Ok G (α ++ y :: β, t)) :
    ∀ s ∈ op β (sh t (α.length + 1)), Ok G s := by
  intro s hs
  unfold op at hs; split_ifs at hs with h0
  · simp at hs
  · obtain rfl := List.mem_singleton.mp hs
    refine ⟨h0, fun a z b hab => h.2.1 (α ++ y :: a) z b (by simp only at hab ⊢; rw [hab]; simp), fun g hg => ?_⟩
    cases t with
    | none => simp [sh] at hg
    | some g0 =>
      obtain ⟨h1, h2⟩ := h.2.2 g0 rfl
      simp only [sh, Option.map_some, Option.some.injEq] at hg
      subst hg
      refine ⟨((hG _ h1).2.2.2 _).1, ?_⟩
      have h3 : α ++ y :: β = (α ++ [y]) ++ β := by simp
      simp only at h2 ⊢
      rw [h3, List.length_append, wl_add] at h2
      have h4 := (List.append_inj h2 (by rw [wl_len])).2
      rw [wl_shift]
      simpa using h4

omit hG in
lemma resA {A C : List Sg} {α β : List X} {y : X} {t : Option Pw} {m : ℕ} {x : F}
    (h : Res m (A ++ op α t) x) :
    Res m (A ++ (α ++ y :: β, t) :: C) (x * FreeGroup.mk (y :: (β ++ wo C))) := by
  obtain ⟨m1, m2, u, v, rfl, h1, h2, rfl⟩ := res_split h
  have key : Res m2 ((α ++ y :: β, t) :: C) (v * FreeGroup.mk (y :: (β ++ wo C))) := by
    rcases res_op h2 with ⟨rfl, rfl⟩ | ⟨g, rfl, hg, rfl⟩
    · exact Or.inl ⟨_, res_zero C, by simp only [← mk_app]; simp⟩
    · refine Or.inr ⟨0, _, g, rfl, hg, res_zero C, ?_⟩
      rw [mul_assoc, mul_assoc]
      simp only [← mk_app]; simp
  rw [mul_assoc]
  exact res_app h1 key

lemma resB {A C : List Sg} {α β : List X} {y : X} {t : Option Pw} {m : ℕ} {x : F}
    (hok : Ok G (α ++ y :: β, t)) (h : Res m (op β (sh t (α.length + 1)) ++ C) x) :
    Res m (A ++ (α ++ y :: β, t) :: C) (FreeGroup.mk (wo A ++ α ++ [y]) * x) := by
  obtain ⟨m1, m2, u, v, rfl, h1, h2, rfl⟩ := res_split h
  have key : Res (m1 + m2) ((α ++ y :: β, t) :: C) (FreeGroup.mk (α ++ [y]) * (u * v)) := by
    have h3 : FreeGroup.mk (α ++ y :: β) = FreeGroup.mk (α ++ [y]) * FreeGroup.mk β := by
      rw [← mk_app]; simp
    rcases res_op h1 with ⟨rfl, rfl⟩ | ⟨g, rfl, hg, rfl⟩
    · refine Or.inl ⟨v, by simpa using h2, ?_⟩
      simp only [h3]; group
    · cases t with
      | none => simp [sh] at hg
      | some g0 =>
        simp only [sh, Option.map_some, Option.some.injEq] at hg
        refine Or.inr ⟨m2, v, g0, by omega, rfl, h2, ?_⟩
        obtain ⟨a1, a2⟩ := hok.2.2 g0 rfl
        have h4 := loop_move (hG _ a1).2.1 (α.length + 1)
        rw [hg] at h4
        have h5 : wd g0.1 0 (α.length + 1) = FreeGroup.mk (α ++ [y]) := by
          have h6 : α ++ y :: β = (α ++ [y]) ++ β := by simp
          simp only at a2
          rw [h6, List.length_append, wl_add] at a2
          have h7 := (List.append_inj a2 (by rw [wl_len])).1
          simp only [List.length_append, List.length_singleton] at h7
          rw [wd, ← h7]
        rw [h5] at h4
        simp only [h3]
        have h6 : FreeGroup.mk (α ++ [y]) * (loop g)⁻¹ = (loop g0)⁻¹ * FreeGroup.mk (α ++ [y]) := by
          rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h4]; group
        rw [← mul_assoc, ← mul_assoc, h6]
        group
  have h8 := res_app (res_zero A) key
  rw [zero_add] at h8
  have h9 : FreeGroup.mk (wo A ++ α ++ [y]) * (u * v) =
      FreeGroup.mk (wo A) * (FreeGroup.mk (α ++ [y]) * (u * v)) := by
    rw [List.append_assoc, mk_app, mul_assoc]
  rw [h9]
  exact h8
end

def ArS (G : Set Pw) (Ar : ℕ → F → Prop) : Prop :=
  ∀ k x, Ar k x ↔ ∃ l : List F, l.length = k ∧ l.prod = x ∧
      ∀ y ∈ l, ∃ g ∈ G, ∃ u, y = u * FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) * u⁻¹

section
variable {G : Set Pw} {Ar : ℕ → F → Prop} (hA : ArS G Ar)
include hA

lemma ar_mul {k m : ℕ} {x y : F} (h1 : Ar k x) (h2 : Ar m y) : Ar (k + m) (x * y) := by
  obtain ⟨l, a1, a2, a3⟩ := (hA _ _).mp h1
  obtain ⟨l', b1, b2, b3⟩ := (hA _ _).mp h2
  exact (hA _ _).mpr ⟨l ++ l', by simp [a1, b1], by simp [a2, b2], fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · exact a3 y h
    · exact b3 y h⟩

lemma ar_conj {k : ℕ} {x : F} (h1 : Ar k x) (v : F) : Ar k (v * x * v⁻¹) := by
  obtain ⟨l, a1, a2, a3⟩ := (hA _ _).mp h1
  refine (hA _ _).mpr ⟨l.map (MulAut.conj v), by simp [a1], ?_, fun y hy => ?_⟩
  · rw [← map_list_prod, a2]; rfl
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨g, hg, u, rfl⟩ := a3 z hz
    exact ⟨g, hg, v * u, by simp only [MulAut.conj_apply]; group⟩

lemma ar_loop {g : Pw} (hg : g ∈ G) : Ar 1 (loop g) :=
  (hA _ _).mpr ⟨[loop g], rfl, by simp, fun y hy => ⟨g, hg, 1, by
    rw [List.mem_singleton.mp hy]; simp [loop]⟩⟩

lemma ar_zero (x : F) : Ar 0 x ↔ x = 1 := by
  rw [hA]
  constructor
  · rintro ⟨l, h1, h2, -⟩
    rw [List.length_eq_zero_iff.mp h1] at h2
    simpa using h2.symm
  · rintro rfl
    exact ⟨[], rfl, rfl, by simp⟩
end

/-- The area is `κ`, and each cell that is put back makes the area larger by one. -/
def Inv (Ar : ℕ → F → Prop) (ws : List Sg) (κ : ℕ) : Prop :=
  Ar κ (FreeGroup.mk (wo ws)) ∧ ∀ m x k, Res m ws x → Ar k x → κ + m ≤ k

/-- The first and the last segment are arcs that continue a common mirror arc of length `t`. -/
def OC (ws : List Sg) (t : ℕ) : Prop := t = 0 ∨ ∃ σ g B τ h, ws = (σ, some g) :: (B ++ [(τ, some h)]) ∧
  ∀ i : ℕ, i < t → g.1 (-1 - i) = iv (h.1 (τ.length + i))

section
variable {G : Set Pw} (hG : Clo G) {Ar : ℕ → F → Prop} (hA : ArS G Ar) {L : ℕ}
  (hP : ∀ g ∈ G, ∀ h ∈ G, (∀ i : ℕ, i < L → g.1 i = h.1 i) → g = h)
include hG hA hP

/-- A mirror arc is short, because the area is minimal. -/
lemma oc_le {ws : List Sg} (hok : ∀ s ∈ ws, Ok G s) {κ t : ℕ} (hI : Inv Ar ws κ) (ht : OC ws t) :
    t ≤ L := by
  by_contra hcon
  rcases ht with rfl | ⟨σ, g, B, τ, h, rfl, hm⟩
  · omega
  obtain ⟨g1, g2⟩ := (hok (σ, some g) (by simp)).2.2 g rfl
  obtain ⟨h1, h2⟩ := (hok (τ, some h) (by simp)).2.2 h rfl
  have e := hP _ ((hG _ g1).2.2.2 (-1)).2 _ ((hG _ h1).2.2.2 τ.length).1 (fun i hi => by
    have := hm i (by omega)
    change iv (g.1 (-1 - i)) = h.1 (i + τ.length)
    rw [this, iviv, add_comm])
  have hloop : loop ((fun i => h.1 (i + τ.length)), h.2) = (loop g)⁻¹ := by
    rw [← e, loop_eq, loop_eq]
    simp only [wd]
    rw [FreeGroup.inv_mk]
    have h3 := wl_rev g.1 (-1) g.2
    simp only [iv] at h3
    rw [h3]
    congr 2
    rw [← wd_per (hG _ g1).2.1]
    congr 1; ring
  have hmove := loop_move (hG _ h1).2.1 τ.length
  have hτ : wd h.1 0 τ.length = FreeGroup.mk τ := by rw [wd]; simp only at h2; rw [← h2]
  rw [hτ, hloop] at hmove
  have hr : Res 2 ((σ, some g) :: (B ++ [(τ, some h)]))
      ((loop g)⁻¹ * FreeGroup.mk σ * (FreeGroup.mk (wo B) * ((loop h)⁻¹ * FreeGroup.mk τ * 1))) :=
    Or.inr ⟨1, _, g, rfl, rfl, by
      have := res_app (res_zero B) (n := 1) (B := [(τ, some h)])
        (y := (loop h)⁻¹ * FreeGroup.mk τ * 1) (Or.inr ⟨0, 1, h, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩)
      simpa using this, rfl⟩
  have hx : (loop g)⁻¹ * FreeGroup.mk σ * (FreeGroup.mk (wo B) * ((loop h)⁻¹ * FreeGroup.mk τ * 1)) =
      (loop g)⁻¹ * FreeGroup.mk (wo ((σ, some g) :: (B ++ [(τ, some h)]))) * (loop g)⁻¹⁻¹ := by
    have h5 : (loop h)⁻¹ * FreeGroup.mk τ = FreeGroup.mk τ * loop g := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hmove]; group
    rw [mul_one, h5, wo_cons, wo_app]
    simp only [wo_cons, wo_nil, List.append_nil, mk_app]
    group
  rw [hx] at hr
  have := hI.2 2 _ κ hr (ar_conj hA hI.1 _)
  omega

/-- The new segment after the removal of a cell. -/
lemma cell {s : X} {σ : List X} {t0 : Option Pw} {rest : List Sg}
    (hok : ∀ z ∈ (s :: σ, t0) :: rest, Ok G z) {κ k' : ℕ}
    (hI : Inv Ar ((s :: σ, t0) :: rest) κ) {g : Pw} (hg : g ∈ G) (hs : g.1 0 = s) (hN : 2 ≤ g.2)
    (hk : k' + 1 ≤ κ) (hk' : Ar k' ((loop g)⁻¹ * FreeGroup.mk (s :: (σ ++ wo rest)))) :
    ∃ ν g', ν.length = g.2 - 1 ∧ (∀ z ∈ (ν, some g') :: (op σ (sh t0 1) ++ rest), Ok G z) ∧
      Inv Ar ((ν, some g') :: (op σ (sh t0 1) ++ rest)) k' := by
  obtain ⟨p0, p1, p2, p3⟩ := hG _ hg
  let g' : Pw := ((fun i => iv (g.1 (((g.2 : ℤ) - 1) - i))), g.2)
  have hg' : g' ∈ G := (p3 _).2
  let ν := wl g'.1 0 (g.2 - 1)
  have hl : loop g' = (loop g)⁻¹ := by
    rw [loop_eq, loop_eq]
    simp only [wd, g']
    rw [wl_rev, FreeGroup.inv_mk]
    congr 3; ring
  have hν : FreeGroup.mk ν = (loop g)⁻¹ * FreeGroup.mk [s] := by
    have h1 : wl g'.1 0 g.2 = ν ++ [iv s] := by
      conv_lhs => rw [show g.2 = (g.2 - 1) + 1 by omega]
      rw [wl_add]
      congr 1
      simp only [wl, List.range_one, List.map_cons, List.map_nil, g']
      rw [← hs]
      congr 3
      push_cast [Nat.cast_sub (show 1 ≤ g.2 by omega)]
      ring
    have h2 : loop g' = FreeGroup.mk ν * (FreeGroup.mk [s])⁻¹ := by
      rw [loop_eq, wd]
      change FreeGroup.mk (wl g'.1 0 g.2) = _
      rw [h1, mk_app, mk_iv]
    rw [← hl, h2]; group
  have hok0 := hok (s :: σ, t0) (by simp)
  have back : ∀ m x, Res m (op σ (sh t0 1) ++ rest) x →
      Res m ((s :: σ, t0) :: rest) (FreeGroup.mk [s] * x) := by
    intro m x hx
    have := resB hG (A := []) (C := rest) (α := []) (β := σ) (y := s) (t := t0) hok0
      (by simpa using hx)
    simpa [wo_nil] using this
  refine ⟨ν, g', by rw [wl_len], ?_, ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · refine ⟨?_, ?_, ?_⟩
      · intro h
        have := congrArg List.length h
        simp only [ν, wl_len, List.length_nil] at this
        omega
      · intro a y b hab
        have h1 : ν[a.length]? = some y := by simp only at hab; rw [hab]; simp
        have h2 : ν[a.length + 1]? = some (iv y) := by simp only at hab; rw [hab]; simp
        simp only [ν, wl, List.getElem?_map, Option.map_eq_some_iff] at h1 h2
        obtain ⟨i, hi, rfl⟩ := h1
        obtain ⟨j, hj, hj'⟩ := h2
        obtain ⟨w1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
        obtain ⟨w2, rfl⟩ := List.getElem?_eq_some_iff.mp hj
        simp only [List.getElem_range] at hj'
        apply (hG _ hg').2.2.1 (0 + (a.length : ℤ))
        rw [show (0 : ℤ) + a.length + 1 = 0 + ((a.length + 1 : ℕ) : ℤ) by push_cast; ring]
        exact hj'
      · intro h hh
        obtain rfl := Option.some.inj hh
        exact ⟨hg', by simp only [ν, wl_len]⟩
    · rcases List.mem_append.mp hz with hz | hz
      · exact ok_right hG (α := []) (β := σ) (y := s) hok0 z (by simpa using hz)
      · exact hok z (by simp [hz])
  · rw [wo_cons, wo_app, wo_op, mk_app, hν, mul_assoc, ← mk_app]
    exact hk'
  · intro m x k hx hk2
    rcases hx with ⟨y, hy, rfl⟩ | ⟨m', y, g'', rfl, hg'', hy, rfl⟩
    · have h1 := back m y hy
      have h2 := ar_mul hA (ar_loop hA hg) hk2
      have h3 := hI.2 _ _ _ h1 (by
        have h4 : loop g * (FreeGroup.mk ν * y) = FreeGroup.mk [s] * y := by rw [hν]; group
        rw [← h4]; exact h2)
      omega
    · obtain rfl := Option.some.inj hg''
      have h1 := back m' y hy
      have h3 := hI.2 _ _ _ h1 (by
        have h4 : (loop g')⁻¹ * FreeGroup.mk ν * y = FreeGroup.mk [s] * y := by rw [hν, hl]; group
        rw [← h4]; exact hk2)
      omega
end

lemma wo_ne {G : Set Pw} {ws : List Sg} (hok : ∀ s ∈ ws, Ok G s) (h : wo ws = []) : ws = [] := by
  cases ws with
  | nil => rfl
  | cons s ws =>
    rw [wo_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (hok s (by simp)).1

lemma len_op_ne {σ : List X} (t : Option Pw) (h : σ ≠ []) : op σ t = [(σ, t)] := by simp [op, h]

lemma oc_cases {s : X} {σ : List X} {t0 : Option Pw} {A' : List Sg} {α : List X} {t : Option Pw} {r : ℕ}
    (hσ : σ ≠ []) (hα : α ≠ [])
    (h : OC ((s :: σ, t0) :: (A' ++ [(α ++ [iv s], t)])) r)
    (hG : ∀ g, t0 = some g → g.1 0 = s)
    (hH : ∀ h, t = some h → h.1 α.length = iv s) :
    (r = 0 ∧ eps t0 + eps t ≤ 0) ∨
      (eps t0 = 1 ∧ eps t = 1 ∧ OC ((σ, sh t0 1) :: (A' ++ [(α, t)])) (r + 1)) := by
  cases t0 with
  | none =>
    left
    refine ⟨?_, by have := eps_le t; simp only [eps] at this ⊢; omega⟩
    rcases h with h | ⟨σ', g, B, τ, h', h1, -⟩
    · exact h
    · simp at h1
  | some g0 =>
    cases t with
    | none =>
      left
      refine ⟨?_, by simp [eps]⟩
      rcases h with h | ⟨σ', g, B, τ, h', h1, -⟩
      · exact h
      · have h2 := (List.cons.inj h1).2
        have h3 := (List.append_inj' h2 rfl).2
        simp at h3
    | some h0 =>
      right
      refine ⟨rfl, rfl, Or.inr ⟨σ, _, A', α, h0, rfl, fun i hi => ?_⟩⟩
      simp only
      cases i with
      | zero =>
        have e1 := hG g0 rfl
        have e2 := hH h0 rfl
        simp only [Nat.cast_zero, add_zero, sub_zero]
        rw [e2, iviv, ← e1]
        congr 1
      | succ i =>
        rcases h with h | ⟨σ', g, B, τ, h', h1, hm⟩
        · omega
        · have h2 := List.cons.inj h1
          have h3 := (List.append_inj' h2.2 rfl).2
          simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at h2 h3
          obtain ⟨rfl, rfl⟩ := h3
          obtain ⟨⟨-, rfl⟩, -⟩ := h2
          have h4 := hm i (by omega)
          simp only [List.length_append, List.length_singleton] at h4
          rw [show (-1 : ℤ) - ((i + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = -1 - i by push_cast; ring, h4]
          congr 2; push_cast; ring

section
variable {G : Set Pw} (hG : Clo G) {Ar : ℕ → F → Prop} (hA : ArS G Ar) {L : ℕ}
  (hP : ∀ g ∈ G, ∀ h ∈ G, (∀ i : ℕ, i < L → g.1 i = h.1 i) → g = h)
  (hFL : ∀ (k : ℕ) (s : X) (w : List X), Ar k (FreeGroup.mk (s :: w)) →
      (∃ a b k₁ k₂, w = a ++ (s.1, !s.2) :: b ∧ k₁ + k₂ ≤ k ∧ Ar k₁ (FreeGroup.mk a) ∧
        Ar k₂ (FreeGroup.mk b)) ∨
      ∃ g ∈ G, ∃ k', k' + 1 ≤ k ∧ g.1 0 = s ∧
        Ar k' ((FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i))⁻¹ * FreeGroup.mk (s :: w)))
  {M N : ℤ} (hM : M = 4 * L + 4) (hN : 4 * M ≤ N) (hNG : ∀ g ∈ G, N ≤ g.2)
include hG hA hP hFL hM hN hNG

theorem count (κ : ℕ) : ∀ (n : ℕ) (ws : List Sg), (wo ws).length = n → ws ≠ [] → (∀ s ∈ ws, Ok G s) →
    Inv Ar ws κ → ∀ t, OC ws t →
    Sc ws + κ * N ≤ M * ws.length + 2 * (κ * M) - (M + 2 * L + 2) - 2 * t := by
  induction κ using Nat.strong_induction_on with
  | _ κ ihκ =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro ws hn hne hok hI t ht
  have IH : ∀ (k : ℕ) (us : List Sg), (k < κ ∨ k ≤ κ ∧ (wo us).length < n) → us ≠ [] →
      (∀ s ∈ us, Ok G s) → Inv Ar us k → ∀ t, OC us t →
      Sc us + k * N ≤ M * us.length + 2 * (k * M) - (M + 2 * L + 2) - 2 * t := by
    intro k us hk h1 h2 h3 t h4
    rcases hk with hk | ⟨hk, hl⟩
    · exact ihκ k hk _ us rfl h1 h2 h3 t h4
    · rcases Nat.lt_or_ge k κ with h5 | h5
      · exact ihκ k h5 _ us rfl h1 h2 h3 t h4
      · obtain rfl : k = κ := by omega
        exact ihn _ hl us rfl h1 h2 h3 t h4
  have htL := oc_le hG hA hP hok hI ht
  have hL0 : (0 : ℤ) ≤ L := by positivity
  have htL' : (t : ℤ) ≤ L := by exact_mod_cast htL
  have hM0 : 0 < M := by omega
  obtain ⟨⟨σ0, t0⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hok0 := hok (σ0, t0) (by simp)
  obtain ⟨s, σ, rfl⟩ := List.exists_cons_of_ne_nil hok0.1
  have hw : wo ((s :: σ, t0) :: rest) = s :: (σ ++ wo rest) := by rw [wo_cons]; rfl
  have hAr := hI.1
  rw [hw] at hAr hn
  have hlen_op := len_op σ (sh t0 1)
  have hScw : Sc ((s :: σ, t0) :: rest) = eps t0 + Sc (op σ (sh t0 1) ++ rest) := by
    rw [Sc_cons, sc_eq, Sc_app, Sc_op, eps_sh]; push_cast [List.length_cons]; ring
  have he0 := eps_le t0
  rcases hFL κ s _ hAr with ⟨a, b, k1, k2, hab, hk, hk1, hk2⟩ | ⟨g, hg, k', hk', hgs, hAr'⟩
  · -- the first edge is a bridge
    have hab' : wo (op σ (sh t0 1) ++ rest) = a ++ iv s :: b := by rw [wo_app, wo_op]; exact hab
    have hok1 : ∀ z ∈ op σ (sh t0 1) ++ rest, Ok G z := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ok_right hG (α := []) (β := σ) (y := s) hok0 z (by simpa using hz)
      · exact hok z (by simp [hz])
    have back : ∀ m x, Res m (op σ (sh t0 1) ++ rest) x →
        Res m ((s :: σ, t0) :: rest) (FreeGroup.mk [s] * x) := by
      intro m x hx
      have := resB hG (A := []) (C := rest) (α := []) (β := σ) (y := s) (t := t0) hok0
        (by simpa using hx)
      simpa [wo_nil] using this
    obtain ⟨A, α, t1, β, C, hsp, rfl, rfl⟩ := split_wo _ _ _ _ hab'
    have he1 := eps_le t1
    have hokc : Ok G (α ++ iv s :: β, t1) := hok1 _ (by rw [hsp]; simp)
    have hokA : ∀ z ∈ A ++ op α t1, Ok G z := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hok1 z (by rw [hsp]; simp [hz])
      · exact ok_left hG hokc z hz
    have hokB : ∀ z ∈ op β (sh t1 (α.length + 1)) ++ C, Ok G z := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ok_right hG hokc z hz
      · exact hok1 z (by rw [hsp]; simp [hz])
    have hwA : wo (A ++ op α t1) = wo A ++ α := by rw [wo_app, wo_op]
    have hwB : wo (op β (sh t1 (α.length + 1)) ++ C) = β ++ wo C := by rw [wo_app, wo_op]
    have hIA : Inv Ar (A ++ op α t1) k1 := by
      refine ⟨by rw [hwA]; exact hk1, fun m x k hx hkx => ?_⟩
      have h1 := back m _ (hsp ▸ resA (C := C) (β := β) (y := iv s) hx)
      have h2 := ar_mul hA (ar_conj hA hkx (FreeGroup.mk [s])) hk2
      have h3 := hI.2 _ _ _ h1 (by
        rw [mk_cons (iv s), mk_iv]
        have h4 : FreeGroup.mk [s] * x * (FreeGroup.mk [s])⁻¹ * FreeGroup.mk (β ++ wo C) =
          FreeGroup.mk [s] * (x * ((FreeGroup.mk [s])⁻¹ * FreeGroup.mk (β ++ wo C))) := by group
        rw [← h4]; exact h2)
      omega
    have hIB : Inv Ar (op β (sh t1 (α.length + 1)) ++ C) k2 := by
      refine ⟨by rw [hwB]; exact hk2, fun m x k hx hkx => ?_⟩
      have h1 := back m _ (hsp ▸ resB hG (A := A) hokc hx)
      have h2 := ar_mul hA (ar_conj hA hk1 (FreeGroup.mk [s])) hkx
      have h3 := hI.2 _ _ _ h1 (by
        rw [mk_app, mk_iv]
        have h4 : FreeGroup.mk [s] * FreeGroup.mk (wo A ++ α) * (FreeGroup.mk [s])⁻¹ * x =
          FreeGroup.mk [s] * (FreeGroup.mk (wo A ++ α) * (FreeGroup.mk [s])⁻¹ * x) := by group
        rw [← h4]; exact h2)
      omega
    have hκ : κ = k1 + k2 := by
      have h1 := hIA.2 0 _ _ (res_zero _) hIA.1
      have h2 := hI.2 0 _ (k1 + k2) (res_zero _) (by
        have h2 := ar_mul hA (ar_conj hA hk1 (FreeGroup.mk [s])) hk2
        rw [hw, hab, mk_cons s, mk_app, mk_cons (s.1, !s.2), show ((s.1, !s.2) : X) = iv s from rfl, mk_iv]
        have h4 : FreeGroup.mk [s] * FreeGroup.mk (wo A ++ α) * (FreeGroup.mk [s])⁻¹ *
            FreeGroup.mk (β ++ wo C) = FreeGroup.mk [s] * (FreeGroup.mk (wo A ++ α) *
              ((FreeGroup.mk [s])⁻¹ * FreeGroup.mk (β ++ wo C))) := by group
        rw [← h4]; exact h2)
      omega
    have hSc1 : Sc (op σ (sh t0 1) ++ rest) = Sc (A ++ op α t1) +
        Sc (op β (sh t1 (α.length + 1)) ++ C) + eps t1 := by
      rw [hsp]
      simp only [Sc_app, Sc_cons, Sc_op, sc_eq, eps_sh, List.length_append, List.length_cons]
      push_cast; ring
    have hlA : (wo (A ++ op α t1)).length < n := by
      rw [hwA, ← hn, hab]; simp only [List.length_cons, List.length_append]; omega
    have hlB : (wo (op β (sh t1 (α.length + 1)) ++ C)).length < n := by
      rw [hwB, ← hn, hab]; simp only [List.length_cons, List.length_append]; omega
    have hq : (op σ (sh t0 1)).length + rest.length = A.length + C.length + 1 := by
      have := congrArg List.length hsp
      simp only [List.length_append, List.length_cons] at this
      omega
    have ha1 := len_op α t1
    have hb1 := len_op β (sh t1 (α.length + 1))
    have mm : ∀ q r : ℕ, q ≤ r → M * (q : ℤ) ≤ M * (r : ℤ) := fun q r h =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast h) hM0.le
    have kk : ((κ : ℕ) : ℤ) * N = k1 * N + k2 * N := by rw [hκ]; push_cast; ring
    have kk' : ((κ : ℕ) : ℤ) * M = k1 * M + k2 * M := by rw [hκ]; push_cast; ring
    have hql : ((s :: σ, t0) :: rest).length = rest.length + 1 := rfl
    rw [hScw, hSc1, kk, kk', hql]
    by_cases hAe : A ++ op α t1 = []
    · -- the first two letters cancel
      have hk10 : k1 = 0 := by
        have h1 := hIA.2 0 _ 0 (res_zero _) ((ar_zero hA _).mpr (by rw [hAe]; rfl))
        omega
      have hA0 : A = [] := (List.append_eq_nil_iff.mp hAe).1
      have hα0 : α = [] := by
        by_contra h
        rw [len_op_ne _ h] at hAe
        simp at hAe
      subst hA0 hα0
      have hσ0 : σ = [] := by
        by_contra h
        rw [len_op_ne _ h] at hsp
        have h1 := (List.cons.inj hsp).1
        simp only [Prod.mk.injEq, List.nil_append] at h1
        exact hok0.2.1 [] s β (by rw [h1.1]; rfl)
      have hop0 : (op σ (sh t0 1)).length = 0 := by rw [hσ0]; rfl
      rw [hAe, hk10]
      by_cases hBe : op β (sh t1 (([] : List X).length + 1)) ++ C = []
      · have hk20 : k2 = 0 := by
          have h1 := hIB.2 0 _ 0 (res_zero _) ((ar_zero hA _).mpr (by rw [hBe]; rfl))
          omega
        rw [hBe, hk20]
        have h1 := mm 2 (rest.length + 1) (by simp only [List.length_nil] at hq; omega)
        simp only [Sc, List.map_nil, List.sum_nil]
        push_cast at h1 ⊢
        linarith
      · have h1 := IH k2 _ (Or.inr ⟨by omega, hlB⟩) hBe hokB hIB 0 (Or.inl rfl)
        have h2 := mm ((op β (sh t1 (([] : List X).length + 1)) ++ C).length + 1) (rest.length + 1) (by
          simp only [List.length_nil, List.length_append] at hq ⊢ hb1; omega)
        simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
        push_cast at h1 h2 ⊢
        linarith
    · by_cases hBe : op β (sh t1 (α.length + 1)) ++ C = []
      · have hk20 : k2 = 0 := by
          have h1 := hIB.2 0 _ 0 (res_zero _) ((ar_zero hA _).mpr (by rw [hBe]; rfl))
          omega
        have hC0 : C = [] := (List.append_eq_nil_iff.mp hBe).2
        have hβ0 : β = [] := by
          by_contra h
          rw [len_op_ne _ h] at hBe
          simp at hBe
        subst hC0 hβ0
        rw [hBe, hk20]
        by_cases hsw : σ = [] ∨ α = []
        · -- a segment is used up
          have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
          have h2 := mm ((A ++ op α t1).length + 1) (rest.length + 1) (by
            simp only [List.length_nil, List.length_append] at hq ⊢
            rcases hsw with h | h
            · have : (op σ (sh t0 1)).length = 0 := by rw [h]; rfl
              omega
            · have : (op α t1).length = 0 := by rw [h]; rfl
              omega)
          simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
          push_cast at h1 h2 ⊢
          linarith
        · -- the mirror arc continues
          push Not at hsw
          obtain ⟨hσ, hα⟩ := hsw
          rw [len_op_ne _ hσ] at hsp hq
          rw [len_op_ne _ hα] at hAe hokA hIA hlA ⊢
          cases A with
          | nil =>
            -- only one segment
            have h0 := List.cons.inj hsp
            simp only [Prod.mk.injEq] at h0
            obtain ⟨⟨e1, e2⟩, e3⟩ := h0
            have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
            have hr : rest = [] := by simpa using e3
            subst hr
            have he : eps t1 = eps t0 := by rw [← e2, eps_sh]
            have ht0 : t = 0 := by
              rcases ht with h | ⟨_, _, B, _, _, h, -⟩
              · exact h
              · simp at h
            subst ht0
            cases t0 with
            | none =>
              rw [he]
              simp only [Sc, List.map_nil, List.sum_nil, eps] at h1 ⊢
              simp only [List.nil_append, List.length_singleton, List.length_nil] at h1 ⊢
              push_cast at h1 ⊢
              linarith
            | some g0 =>
              exfalso
              have h3 : 0 ≤ Sc ([] ++ [(α, t1)]) := by
                rw [List.nil_append, Sc_cons, sc_eq, he]; simp [eps, Sc]
              have h4 : (0 : ℤ) ≤ k1 * (N - 2 * M) := mul_nonneg (by positivity) (by linarith)
              simp only [List.nil_append, List.length_singleton] at h1
              rw [List.nil_append] at h3
              push_cast at h1
              nlinarith
          | cons A0 A' =>
            have h0 := List.cons.inj hsp
            obtain ⟨rfl, hrest⟩ := h0
            change rest = A' ++ [(α ++ [iv s], t1)] at hrest
            subst hrest
            have htag0 : ∀ g, t0 = some g → g.1 0 = s := by
              intro g hg
              have h1 := (hok0.2.2 g hg).2
              simp only [List.length_cons] at h1
              rw [wl_succ] at h1
              exact (List.cons.inj h1).1.symm
            have htag1 : ∀ h, t1 = some h → h.1 α.length = iv s := by
              intro h hh
              have h1 := (hokc.2.2 h hh).2
              simp only [List.length_append, List.length_singleton] at h1
              rw [wl_add] at h1
              have h2 := (List.append_inj h1 (by rw [wl_len])).2
              simpa [wl] using h2.symm
            rcases oc_cases hσ hα ht htag0 htag1 with ⟨rfl, he⟩ | ⟨e1, e2, hoc⟩
            · have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
              simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
              simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
              push_cast at h1 ⊢
              linarith
            · have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA (t + 1) hoc
              rw [e1, e2]
              simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
              simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
              push_cast at h1 ⊢
              linarith
      · -- the diagram splits
        have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
        have h2 := IH k2 _ (Or.inr ⟨by omega, hlB⟩) hBe hokB hIB 0 (Or.inl rfl)
        have h3 := mm ((A ++ op α t1).length + (op β (sh t1 (α.length + 1)) ++ C).length)
          (rest.length + 1 + 1) (by simp only [List.length_append]; omega)
        push_cast at h1 h2 h3 ⊢
        linarith
  · -- the first edge is on a cell
    have hgN := hNG g hg
    obtain ⟨ν, g', hν, hok', hI'⟩ := cell hG hA hP hok hI hg hgs (by omega) hk' hAr'
    have h1 := IH k' _ (Or.inl (by omega)) (by simp) hok' hI' 0 (Or.inl rfl)
    have hκ : κ = k' + 1 := by
      have h2 := hI.2 0 _ (1 + k') (res_zero _) (by
        have h3 := ar_mul hA (ar_loop hA hg) hAr'
        rw [hw]
        have h4 := mul_inv_cancel_left (loop g) (FreeGroup.mk (s :: (σ ++ wo rest)))
        rw [← h4]; exact h3)
      omega
    rw [Sc_cons, sc_eq, hν] at h1
    rw [hScw, hκ]
    have h2 : M * (((ν, some g') :: (op σ (sh t0 1) ++ rest)).length : ℤ) ≤ M * ((rest.length : ℤ) + 1 + 1) :=
      mul_le_mul_of_nonneg_left (by simp only [List.length_cons, List.length_append]; push_cast; omega) hM0.le
    have h3 : ((g.2 - 1 : ℕ) : ℤ) = (g.2 : ℤ) - 1 := by omega
    rw [h3] at h1
    have he : eps (some g') = 1 := rfl
    rw [he] at h1
    simp only [List.length_cons] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    linarith
end

end OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Count

open OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Count in
theorem OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.partCount : OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Grl.H2 := by
  intro G hG Ar hA hFL L hL hP k x hx hx1
  classical
  -- the least area
  have hex : ∃ k, Ar k x := ⟨k, hx⟩
  let κ := Nat.find hex
  have hκ : Ar κ x := Nat.find_spec hex
  have hκ0 : κ ≠ 0 := by
    intro h
    rw [h] at hκ
    exact hx1 ((ar_zero hA x).mp hκ)
  -- the shortest relator
  have hGne : ∃ N, ∃ g ∈ G, g.2 = N := by
    obtain ⟨l, h1, -, h3⟩ := (hA κ x).mp hκ
    obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by
      rintro rfl; exact hκ0 h1.symm)
    obtain ⟨g, hg, -⟩ := h3 y (by simp)
    exact ⟨_, g, hg, rfl⟩
  obtain ⟨g, hg, hgN⟩ := Nat.find_spec hGne
  refine ⟨g, hg, ?_⟩
  have hw : x.toWord ≠ [] := by simpa using hx1
  have hwo : FreeGroup.mk (wo [(x.toWord, none)]) = x := by simp [wo, FreeGroup.mk_toWord]
  have h1 := count hG hA hP hFL (M := 4 * L + 4) (N := (Nat.find hGne : ℕ)) rfl
    (by have := hL g hg; rw [hgN] at this; push_cast; omega)
    (fun g' hg' => by exact_mod_cast Nat.find_min' hGne ⟨g', hg', rfl⟩) κ _ [(x.toWord, none)] rfl
    (by simp) (by
      intro s hs
      obtain rfl := List.mem_singleton.mp hs
      refine ⟨hw, fun a z b hab => ?_, fun g hg => by simp at hg⟩
      have h2 : FreeGroup.IsReduced x.toWord := FreeGroup.isReduced_toWord
      simp only at hab
      rw [hab] at h2
      have h3 := List.isChain_iff_getElem.mp h2 a.length (by simp)
      simp [iv] at h3) (by
      refine ⟨by rw [hwo]; exact hκ, fun m y k hy hk => ?_⟩
      rcases hy with ⟨z, ⟨rfl, rfl⟩, rfl⟩ | ⟨m', z, g, -, hg, -⟩
      · have h2 : FreeGroup.mk x.toWord * 1 = x := by rw [mul_one, FreeGroup.mk_toWord]
        simp only at hk
        rw [h2] at hk
        exact Nat.find_min' hex hk
      · simp at hg) 0 (Or.inl rfl)
  have h2 := hL g hg
  rw [← hgN] at h1
  simp only [Sc, sc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_singleton] at h1
  have h3 : (x.toWord.length : ℤ) = x.norm := rfl
  rw [h3] at h1
  have h4 : (1 : ℤ) ≤ κ := by omega
  have h5 : (16 : ℤ) * (L + 1) ≤ g.2 := by exact_mod_cast h2
  have h6 : (0 : ℤ) ≤ ((κ : ℤ) - 1) * ((g.2 : ℤ) - 2 * (4 * L + 4)) :=
    mul_nonneg (by linarith) (by linarith)
  push_cast at h1
  have h7 : (g.2 : ℤ) ≤ 2 * x.norm := by nlinarith
  exact_mod_cast h7

namespace OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Pieces

/-- Letters of the free group on two generators. -/
abbrev X := Fin 2 × Bool

/-- The periodic extension of a word. -/
def pf (l : List X) (y : ℤ) : X := l.getD (y % (l.length : ℤ)).toNat (0, true)

lemma pf_add (l : List X) (y W : ℤ) (hW : (l.length : ℤ) ∣ W) : pf l (y + W) = pf l y := by
  obtain ⟨c, rfl⟩ := hW
  unfold pf
  rw [Int.add_mul_emod_self_left]

lemma pf_get {l u v r : List X} (hl : l = u ++ (v ++ r)) (x : ℕ) (hx : x < v.length) (y W : ℤ)
    (hW : (l.length : ℤ) ∣ W) (hy : y = u.length + x + W) : pf l y = v.getD x (0, true) := by
  rw [hy, pf_add l _ W hW]
  have h1 : ((u.length : ℤ) + x) % (l.length : ℤ) = ((u.length + x : ℕ) : ℤ) := by
    rw [Int.emod_eq_of_lt (by positivity)]
    · push_cast; rfl
    · rw [hl]; simp only [List.length_append]; push_cast; omega
  unfold pf
  rw [h1, Int.toNat_natCast, hl, List.getD_append_right _ _ _ _ (by omega),
    List.getD_append _ _ _ _ (by omega)]
  congr 1
  omega

lemma pf_range (l : List X) : (List.range l.length).map (fun k : ℕ => pf l k) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 := pf_get (l := l) (u := []) (v := l) (r := []) (by simp) i h2 i 0 (dvd_zero _) (by simp)
    simp only [List.getElem_map, List.getElem_range]
    rw [h3, List.getD_eq_getElem _ _ h2]

/-- The word before the block number `k`. -/
def Pre (a : X) (e : ℕ) (l : List X) : ℕ → List X
  | 0 => [(a.1 + 1, true)]
  | k + 1 => Pre a e l k ++ (List.replicate (e + 2 * k) a ++ l)

/-- The relator of the second type of rank one, with blocks `0, ..., H`. -/
def RL (a : X) (e : ℕ) (l : List X) (H : ℕ) : List X :=
  Pre a e l H ++ List.replicate (e + 2 * H) a

lemma pre_prefix (a : X) (e : ℕ) (l : List X) (k t : ℕ) :
    ∃ r, Pre a e l (k + t) = Pre a e l k ++ r := by
  induction t with
  | zero => exact ⟨[], by simp⟩
  | succ t ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r ++ (List.replicate (e + 2 * (k + t)) a ++ l), by
      rw [← add_assoc, Pre, hr, List.append_assoc]⟩

variable {a : X} {e H : ℕ} {l : List X}

lemma beta_succ (k : ℕ) : (Pre a e l (k + 1)).length = (Pre a e l k).length + (e + 2 * k) + l.length := by
  simp [Pre]; omega

lemma len_RL : (RL a e l H).length = (Pre a e l H).length + (e + 2 * H) := by simp [RL]

lemma F_zero (y : ℤ) (hW : ((RL a e l H).length : ℤ) ∣ y) :
    pf (RL a e l H) y = (a.1 + 1, true) := by
  obtain ⟨r, hr⟩ := pre_prefix a e l 0 H
  rw [zero_add] at hr
  exact pf_get (u := []) (v := [(a.1 + 1, true)]) (r := r ++ List.replicate (e + 2 * H) a)
    (by rw [RL, hr]; simp [Pre]) 0 (by simp) y y hW (by simp)

lemma F_block (k : ℕ) (hk : k ≤ H) (x : ℕ) (hx : x < e + 2 * k) (y W : ℤ)
    (hW : ((RL a e l H).length : ℤ) ∣ W) (hy : y = (Pre a e l k).length + x + W) :
    pf (RL a e l H) y = a := by
  have h1 : ∃ r, RL a e l H = Pre a e l k ++ (List.replicate (e + 2 * k) a ++ r) := by
    rcases Nat.lt_or_ge k H with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      obtain ⟨r, hr⟩ := pre_prefix a e l (k + 1) t
      refine ⟨l ++ (r ++ List.replicate (e + 2 * (k + t + 1)) a), ?_⟩
      rw [RL, show k + t + 1 = k + 1 + t by omega, hr, Pre]
      simp only [List.append_assoc]
    · obtain rfl : k = H := by omega
      exact ⟨[], by simp [RL]⟩
  obtain ⟨r, hr⟩ := h1
  rw [pf_get hr x (by simpa using hx) y W hW hy, List.getD_eq_getElem _ _ (by simpa using hx)]
  simp

lemma F_gap (k : ℕ) (hk : k < H) (x : ℕ) (hx : x < l.length) (y W : ℤ)
    (hW : ((RL a e l H).length : ℤ) ∣ W)
    (hy : y = (Pre a e l k).length + (e + 2 * k : ℕ) + x + W) :
    pf (RL a e l H) y = l.getD x (0, true) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hk
  obtain ⟨r, hr⟩ := pre_prefix a e l (k + 1) t
  refine pf_get (u := Pre a e l k ++ List.replicate (e + 2 * k) a) (v := l)
    (r := r ++ List.replicate (e + 2 * (k + t + 1)) a) ?_ x hx y W hW ?_
  · rw [RL, show k + t + 1 = k + 1 + t by omega, hr, Pre]
    simp only [List.append_assoc]
  · rw [hy]; simp

lemma cover_nat (K y : ℕ) (hy : y < (Pre a e l K).length) :
    y = 0 ∨ (∃ k < K, ∃ x < e + 2 * k, y = (Pre a e l k).length + x) ∨
      ∃ k < K, ∃ x < l.length, y = (Pre a e l k).length + (e + 2 * k) + x := by
  induction K with
  | zero => left; simpa [Pre] using hy
  | succ K ih =>
    rw [beta_succ] at hy
    rcases Nat.lt_or_ge y (Pre a e l K).length with h | h
    · rcases ih h with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨k, by omega, h⟩)
      · exact Or.inr (Or.inr ⟨k, by omega, h⟩)
    · rcases Nat.lt_or_ge y ((Pre a e l K).length + (e + 2 * K)) with h' | h'
      · exact Or.inr (Or.inl ⟨K, by omega, y - (Pre a e l K).length, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨K, by omega, y - ((Pre a e l K).length + (e + 2 * K)), by omega,
          by omega⟩)

lemma len_pos : 0 < (Pre a e l H).length := by
  obtain ⟨r, hr⟩ := pre_prefix a e l 0 H
  rw [zero_add] at hr
  rw [hr]; simp [Pre]

lemma cover (y : ℤ) : ∃ W : ℤ, ((RL a e l H).length : ℤ) ∣ W ∧ (y = W ∨
    (∃ k ≤ H, ∃ x : ℕ, x < e + 2 * k ∧ y = (Pre a e l k).length + x + W) ∨
      ∃ k < H, ∃ x : ℕ, x < l.length ∧ y = (Pre a e l k).length + (e + 2 * k : ℕ) + x + W) := by
  have hN : (0 : ℤ) < (RL a e l H).length := by
    have := len_pos (a := a) (e := e) (l := l) (H := H)
    rw [len_RL]; push_cast; omega
  refine ⟨(RL a e l H).length * (y / (RL a e l H).length), dvd_mul_right _ _, ?_⟩
  have h1 := Int.emod_add_mul_ediv y (RL a e l H).length
  have h2 := Int.emod_nonneg y hN.ne'
  have h3 := Int.emod_lt_of_pos y hN
  generalize ((RL a e l H).length : ℤ) * (y / (RL a e l H).length) = W at *
  obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le h2
  rw [hz] at h1 h3
  rw [len_RL] at h3
  rcases Nat.lt_or_ge z (Pre a e l H).length with h | h
  · rcases cover_nat H z h with h | ⟨k, hk, x, hx, h⟩ | ⟨k, hk, x, hx, h⟩
    · left; omega
    · exact Or.inr (Or.inl ⟨k, by omega, x, hx, by omega⟩)
    · exact Or.inr (Or.inr ⟨k, by omega, x, hx, by omega⟩)
  · exact Or.inr (Or.inl ⟨H, le_rfl, z - (Pre a e l H).length, by push_cast at h3; omega, by omega⟩)

/-- Conditions on the gap word. -/
def Gap (a : X) (d : ℕ) (l : List X) : Prop :=
  l ≠ [] ∧ l.length ≤ d ∧ (l.getD 0 (0, true)).1 ≠ a.1 ∧
    (l.getD (l.length - 1) (0, true)).1 ≠ a.1

variable {d : ℕ}

/-- The letter before a block is not in the block. -/
lemma before (hg : Gap a d l) (k : ℕ) (hk : k ≤ H) (y W : ℤ)
    (hW : ((RL a e l H).length : ℤ) ∣ W) (hy : y + 1 = (Pre a e l k).length + W) :
    (pf (RL a e l H) y).1 ≠ a.1 := by
  have hl : 0 < l.length := List.length_pos_iff.mpr hg.1
  cases k with
  | zero =>
    have hy : y = W := by simp [Pre] at hy; omega
    rw [hy, F_zero W hW]
    revert hy; generalize a.1 = j; intro _; revert j; decide
  | succ k =>
    rw [beta_succ] at hy
    rw [F_gap k (by omega) (l.length - 1) (by omega) y W hW (by push_cast at hy ⊢; omega)]
    exact hg.2.2.2

/-- The letter after a block is not in the block. -/
lemma after (hg : Gap a d l) (k : ℕ) (hk : k ≤ H) (y W : ℤ)
    (hW : ((RL a e l H).length : ℤ) ∣ W) (hy : y = (Pre a e l k).length + (e + 2 * k : ℕ) + W) :
    (pf (RL a e l H) y).1 ≠ a.1 := by
  have hl : 0 < l.length := List.length_pos_iff.mpr hg.1
  rcases Nat.lt_or_ge k H with h | h
  · rw [F_gap k h 0 hl y W hW (by rw [hy]; simp)]
    exact hg.2.2.1
  · obtain rfl : k = H := by omega
    rw [F_zero y (by
      rw [hy, ← Nat.cast_add, ← len_RL]
      exact dvd_add dvd_rfl hW)]
    generalize a.1 = j; revert j; decide

/-- A long maximal run is a block. -/
lemma run (hg : Gap a d l) (hd : d < e) (hH : 0 < H) (c : X) (y : ℤ) (m : ℕ) (hm : d < m) (hm1 : 1 < m)
    (h1 : ∀ x : ℕ, x < m → pf (RL a e l H) (y + x) = c)
    (h0 : pf (RL a e l H) (y - 1) ≠ c) (h2 : pf (RL a e l H) (y + m) ≠ c) :
    c = a ∧ ∃ k ≤ H, ∃ W : ℤ, ((RL a e l H).length : ℤ) ∣ W ∧ y = (Pre a e l k).length + W ∧
      m = e + 2 * k := by
  have hld := hg.2.1
  obtain ⟨W, hW, h | ⟨k, hk, x, hx, h⟩ | ⟨k, hk, x, hx, h⟩⟩ := cover (a := a) (e := e) (l := l) (H := H) y
  · exfalso
    have h3 := h1 0 (by omega)
    have h4 := h1 1 hm1
    rw [F_block 0 (by omega) 0 (by omega) _ W hW (by simp [Pre]; omega)] at h4
    have h5 := before hg 0 (by omega) y W hW (by simp [Pre]; omega)
    apply h5
    simp only [Nat.cast_zero, add_zero] at h3
    rw [h3, h4]
  · have h3 := h1 0 (by omega)
    rw [F_block k hk x hx _ W hW (by rw [h]; simp)] at h3
    obtain rfl : x = 0 := by
      by_contra hne
      apply h0
      rw [F_block k hk (x - 1) (by omega) _ W hW (by omega), h3]
    refine ⟨h3.symm, k, hk, W, hW, by omega, ?_⟩
    rcases Nat.lt_trichotomy m (e + 2 * k) with h4 | h4 | h4
    · exfalso; apply h2
      rw [F_block k hk m h4 _ W hW (by omega), h3]
    · exact h4
    · exfalso
      have h5 := h1 _ h4
      apply after hg k hk (y + (e + 2 * k : ℕ)) W hW (by omega)
      rw [h5, ← h3]
  · exfalso
    have h5 := h1 (l.length - x) (by omega)
    rw [F_block (k + 1) (by omega) 0 (by omega) _ W hW (by rw [beta_succ]; push_cast; omega)] at h5
    have h6 := h1 (l.length - x - 1) (by omega)
    apply before hg (k + 1) (by omega) (y + (l.length - x - 1 : ℕ)) W hW
      (by rw [beta_succ]; push_cast; omega)
    rw [h6, h5]

/-- Each long window contains two consecutive blocks and the gap between them. -/
lemma window (hg : Gap a d l) (hH : 2 < H) (s : ℤ) : ∃ k < H, ∃ W : ℤ,
    ((RL a e l H).length : ℤ) ∣ W ∧ s + 1 ≤ (Pre a e l k).length + W ∧
      ((Pre a e l (k + 1)).length : ℤ) + (e + 2 * (k + 1) : ℕ) + W + 1 ≤ s + 5 * (e + 2 * H + d + 2) := by
  have hld := hg.2.1
  have b := fun k => beta_succ (a := a) (e := e) (l := l) k
  have b0 : (Pre a e l 0).length = 1 := rfl
  have b1 := b 0
  have hN := len_RL (a := a) (e := e) (l := l) (H := H)
  obtain ⟨W, hW, h | ⟨k, hk, x, hx, h⟩ | ⟨k, hk, x, hx, h⟩⟩ := cover (a := a) (e := e) (l := l) (H := H) s
  · refine ⟨0, by omega, W, hW, by omega, ?_⟩
    rw [zero_add, b1]; push_cast; omega
  · rcases Nat.lt_or_ge (k + 1) H with h1 | h1
    · have c1 := b k
      have c2 := b (k + 1)
      refine ⟨k + 1, h1, W, hW, by omega, ?_⟩
      rw [c2, c1]; push_cast; omega
    · refine ⟨0, by omega, W + (RL a e l H).length, dvd_add hW dvd_rfl, ?_, ?_⟩
      all_goals
        rcases Nat.lt_or_ge k H with h2 | h2
        · obtain rfl : H = k + 1 := by omega
          have c1 := b k
          rw [hN]
          first | (rw [zero_add, b1]; push_cast; omega) | (push_cast; omega)
        · obtain rfl : k = H := by omega
          rw [hN]
          first | (rw [zero_add, b1]; push_cast; omega) | (push_cast; omega)
  · rcases Nat.lt_or_ge (k + 1) H with h1 | h1
    · have c1 := b k
      have c2 := b (k + 1)
      refine ⟨k + 1, h1, W, hW, by omega, ?_⟩
      rw [c2, c1]; push_cast; omega
    · obtain rfl : H = k + 1 := by omega
      have c1 := b k
      refine ⟨0, by omega, W + (RL a e l (k + 1)).length, dvd_add hW dvd_rfl, ?_, ?_⟩
      · rw [hN]; push_cast; omega
      · rw [zero_add, b1, hN]; push_cast; omega

lemma RL_eq (a : X) (e : ℕ) (l : List X) (m : ℕ) : RL a e l m = (a.1 + 1, true) ::
    (List.replicate e a ++ (List.range m).flatMap
      (fun k => l ++ List.replicate (e + 2 * (k + 1)) a)) := by
  induction m with
  | zero => simp [RL, Pre]
  | succ m ih =>
    have h1 : RL a e l (m + 1) = RL a e l m ++ (l ++ List.replicate (e + 2 * (m + 1)) a) := by
      simp only [RL, Pre, List.append_assoc]
    rw [h1, ih, List.range_succ, List.flatMap_append]
    simp

lemma len_ge (k : ℕ) : k * e ≤ (Pre a e l k).length := by
  induction k with
  | zero => simp
  | succ k ih => rw [beta_succ, Nat.succ_mul]; omega

lemma inv_ne (z : X) : z ≠ (z.1, !z.2) := by
  intro h
  have := congrArg Prod.snd h
  simp at this

/-- The relators are cyclically reduced. -/
lemma RL_red (hg : Gap a d l) (hr : FreeGroup.IsReduced l) (he : 0 < e) (y : ℤ) :
    pf (RL a e l H) (y + 1) ≠ ((pf (RL a e l H) y).1, !(pf (RL a e l H) y).2) := by
  obtain ⟨W, hW, h | ⟨k, hk, x, hx, h⟩ | ⟨k, hk, x, hx, h⟩⟩ :=
    cover (a := a) (e := e) (l := l) (H := H) y
  · have h1 := before hg 0 (Nat.zero_le H) y W hW (by simp [Pre]; omega)
    rw [F_block 0 (Nat.zero_le H) 0 (by omega) (y + 1) W hW (by simp [Pre]; omega)]
    intro h2
    exact h1 (congrArg Prod.fst h2).symm
  · rw [F_block k hk x hx y W hW h]
    rcases Nat.lt_or_ge (x + 1) (e + 2 * k) with h1 | h1
    · rw [F_block k hk (x + 1) h1 (y + 1) W hW (by push_cast; omega)]
      exact inv_ne a
    · intro h2
      exact after hg k hk (y + 1) W hW (by omega) (by rw [h2])
  · rcases Nat.lt_or_ge (x + 1) l.length with h1 | h1
    · rw [F_gap k hk x hx y W hW h, F_gap k hk (x + 1) h1 (y + 1) W hW (by push_cast; omega),
        List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ h1]
      have h3 := List.isChain_iff_getElem.mp hr x h1
      intro h4
      have h5 := h3 (congrArg Prod.fst h4).symm
      have h6 := congrArg Prod.snd h4
      simp only at h6
      rw [← h5] at h6
      simp at h6
    · have h2 := before hg (k + 1) (by omega) y W hW (by rw [beta_succ]; push_cast; omega)
      rw [F_block (k + 1) (by omega) 0 (by omega) (y + 1) W hW (by rw [beta_succ]; push_cast; omega)]
      intro h3
      exact h2 (congrArg Prod.fst h3).symm

/-- A long window determines the relator and the position. -/
lemma same {a' : X} {l' : List X} {ε : X → ℕ} (hg : Gap a d l) (hg' : Gap a' d l')
    (hd : ∀ z, d < ε z) (hd0 : 0 < d) (hH : 2 < H) (L : ℕ) (hL : ∀ z, 5 * (ε z + 2 * H + d + 2) ≤ L) (s t : ℤ)
    (hw : ∀ i : ℕ, i < L → pf (RL a (ε a) l H) (s + i) = pf (RL a' (ε a') l' H) (t + i)) :
    (RL a (ε a) l H).length = (RL a' (ε a') l' H).length ∧
      ∀ i : ℤ, pf (RL a (ε a) l H) (s + i) = pf (RL a' (ε a') l' H) (t + i) := by
  have hl := hg.2.1
  have hl' := hg'.2.1
  have hda := hd a
  have hda' := hd a'
  have hLa := hL a
  obtain ⟨k, hk, W, hW, w1, w2⟩ := window (e := ε a) hg hH s
  have b := beta_succ (a := a) (e := ε a) (l := l) k
  have tr : ∀ y y' : ℤ, s ≤ y → y < s + L → y' = y + (t - s) →
      pf (RL a' (ε a') l' H) y' = pf (RL a (ε a) l H) y := by
    intro y y' h1 h2 h3
    have h4 := hw (y - s).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at h4
    rw [show y' = t + (y - s) by omega, ← h4]
    congr 1; omega
  have fst_ne : ∀ z : X, z.1 ≠ a.1 → z ≠ a := fun z hz h => hz (by rw [h])
  obtain ⟨haa, k1, hk1, W1, hW1, e1, m1⟩ := run (H := H) hg' hda' (by omega) a
    ((Pre a (ε a) l k).length + W + (t - s)) (ε a + 2 * k) (by omega) (by omega)
    (fun x hx => by
      rw [tr ((Pre a (ε a) l k).length + x + W) _ (by omega) (by push_cast at *; omega) (by omega)]
      exact F_block k hk.le x hx _ W hW rfl)
    (by
      rw [tr ((Pre a (ε a) l k).length + W - 1) _ (by omega) (by push_cast at *; omega) (by omega)]
      exact fst_ne _ (before hg k hk.le _ W hW (by omega)))
    (by
      rw [tr ((Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W) _ (by omega)
        (by push_cast at *; omega) (by omega)]
      exact fst_ne _ (after hg k hk.le _ W hW rfl))
  subst haa
  obtain rfl : k1 = k := by omega
  obtain ⟨-, k2, hk2, W2, hW2, e2, m2⟩ := run (H := H) hg' hda' (by omega) a
    ((Pre a (ε a) l (k1 + 1)).length + W + (t - s)) (ε a + 2 * (k1 + 1)) (by omega) (by omega)
    (fun x hx => by
      rw [tr ((Pre a (ε a) l (k1 + 1)).length + x + W) _ (by push_cast at *; omega)
        (by push_cast at *; omega) (by omega)]
      exact F_block (k1 + 1) hk x hx _ W hW rfl)
    (by
      rw [tr ((Pre a (ε a) l (k1 + 1)).length + W - 1) _ (by push_cast at *; omega)
        (by push_cast at *; omega) (by omega)]
      exact fst_ne _ (before hg (k1 + 1) hk _ W hW (by omega)))
    (by
      rw [tr ((Pre a (ε a) l (k1 + 1)).length + (ε a + 2 * (k1 + 1) : ℕ) + W) _
        (by push_cast at *; omega) (by push_cast at *; omega) (by omega)]
      exact fst_ne _ (after hg (k1 + 1) hk _ W hW rfl))
  obtain rfl : k2 = k1 + 1 := by omega
  have b' := beta_succ (a := a) (e := ε a) (l := l') k1
  have hN' := len_RL (a := a) (e := ε a) (l := l') (H := H)
  have hWW : W2 - W1 = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (dvd_sub hW2 hW1) ?_
    rw [abs_lt]
    push_cast at *
    constructor <;> omega
  have hll : l.length = l'.length := by push_cast at *; omega
  have hlist : l = l' := by
    apply List.ext_getElem hll
    intro x h1 h2
    have h3 := tr ((Pre a (ε a) l k1).length + (ε a + 2 * k1 : ℕ) + x + W)
      ((Pre a (ε a) l' k1).length + (ε a + 2 * k1 : ℕ) + x + W1) (by omega)
      (by push_cast at *; omega) (by omega)
    rw [F_gap k1 hk x h1 _ W hW rfl, F_gap k1 hk x h2 _ W1 hW1 rfl,
      List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at h3
    exact h3.symm
  subst hlist
  refine ⟨rfl, fun i => ?_⟩
  rw [show t + i = s + i + (W1 - W) by omega, pf_add _ _ _ (dvd_sub hW1 hW)]

/-- A long window is not the inverse of a window. -/
lemma opp {a' : X} {l' : List X} {ε : X → ℕ} (hg : Gap a d l) (hg' : Gap a' d l')
    (hd : ∀ z, d < ε z) (hd0 : 0 < d) (hH : 2 < H) (L : ℕ) (hL : ∀ z, 5 * (ε z + 2 * H + d + 2) ≤ L) (s t : ℤ)
    (hw : ∀ i : ℕ, i < L → pf (RL a (ε a) l H) (s + i) =
      ((pf (RL a' (ε a') l' H) (t - i)).1, !(pf (RL a' (ε a') l' H) (t - i)).2)) :
    a' = (a.1, !a.2) := by
  have hda := hd a
  have hda' := hd a'
  have hLa := hL a
  obtain ⟨k, hk, W, hW, w1, w2⟩ := window (e := ε a) hg hH s
  have b := beta_succ (a := a) (e := ε a) (l := l) k
  have tr : ∀ y y' : ℤ, s ≤ y → y < s + L → y' = t + s - y →
      pf (RL a' (ε a') l' H) y' =
        ((pf (RL a (ε a) l H) y).1, !(pf (RL a (ε a) l H) y).2) := by
    intro y y' h1 h2 h3
    have h4 := hw (y - s).toNat (by omega)
    rw [Int.toNat_of_nonneg (by omega)] at h4
    rw [show t - (y - s) = y' by omega, show s + (y - s) = y by omega] at h4
    rw [h4]
    simp
  obtain ⟨haa, -⟩ := run (H := H) hg' hda' (by omega) (a.1, !a.2)
    (t + s - ((Pre a (ε a) l k).length + W) - (ε a + 2 * k : ℕ) + 1) (ε a + 2 * k) (by omega) (by omega)
    (fun x hx => by
      rw [tr ((Pre a (ε a) l k).length + (ε a + 2 * k - 1 - x : ℕ) + W) _ (by omega)
        (by push_cast at *; omega) (by omega)]
      rw [F_block k hk.le (ε a + 2 * k - 1 - x) (by omega) _ W hW rfl])
    (by
      rw [tr ((Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W) _ (by omega)
        (by push_cast at *; omega) (by omega)]
      intro h
      have h' := congrArg Prod.fst h
      exact after hg k hk.le _ W hW rfl h')
    (by
      rw [tr ((Pre a (ε a) l k).length + W - 1) _ (by omega) (by push_cast at *; omega) (by omega)]
      intro h
      have h' := congrArg Prod.fst h
      exact before hg k hk.le ((Pre a (ε a) l k).length + W - 1) W hW (by omega) h')
  exact haa.symm

/-- A long window is not constant. -/
lemma nonconst {ε : X → ℕ} (hg : Gap a d l) (hH : 2 < H) (L : ℕ) (he : ∀ z, d < ε z)
    (hL : ∀ z, 5 * (ε z + 2 * H + d + 2) ≤ L) (s : ℤ) (c : X)
    (hw : ∀ i : ℕ, i < L → pf (RL a (ε a) l H) (s + i) = c) : False := by
  have hLa := hL a
  have hea := he a
  obtain ⟨k, hk, W, hW, w1, w2⟩ := window (e := ε a) hg hH s
  have b := beta_succ (a := a) (e := ε a) (l := l) k
  have h1 := hw ((Pre a (ε a) l k).length + W - s).toNat (by push_cast at *; omega)
  have h2 := hw ((Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W - s).toNat
    (by push_cast at *; omega)
  rw [Int.toNat_of_nonneg (by push_cast at *; omega)] at h1 h2
  rw [F_block k hk.le 0 (by omega) _ W hW (by push_cast; omega)] at h1
  apply after hg k hk.le ((Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W) W hW rfl
  rw [show s + ((Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W - s) =
    (Pre a (ε a) l k).length + (ε a + 2 * k : ℕ) + W by omega] at h2
  rw [h2, h1]

lemma pf_const (p : ℕ) (hp : 0 < p) (a : X) (y : ℤ) : pf (List.replicate p a) y = a := by
  have h1 := Int.emod_nonneg y (show (p : ℤ) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos y (show (0 : ℤ) < p by omega)
  unfold pf
  rw [List.length_replicate, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega)]
  simp

end OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Pieces

open Filter OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Pieces in
theorem OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.partPieces : OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.One.H2 := by
  intro c
  filter_upwards [eventually_ge_atTop (6 * c + 4)] with h hh
  filter_upwards [eventually_gt_atTop 0] with d hd0
  filter_upwards [eventually_ge_atTop (10 * h + 5 * d + 20)] with n hn
  filter_upwards [eventually_ge_atTop (c * (5 * (n + 1 + 2 * (h - 1) + d + 2) + 1) + 1)] with p hp
  intro f hf S hS e he R hR
  obtain rfl : f = pf := by funext r y; rw [hf]; rfl
  have hen : ∀ z, n ≤ e z ∧ e z ≤ n + 1 := by intro z; rw [he]; split_ifs <;> omega
  have hde : ∀ z, d < e z := fun z => by have := hen z; omega
  have hp0 : 0 < p := by omega
  have hLe : ∀ z, 5 * (e z + 2 * (h - 1) + d + 2) ≤ 5 * (n + 1 + 2 * (h - 1) + d + 2) :=
    fun z => by have := hen z; omega
  have hR' : ∀ r ∈ R, ∃ a ∈ S, r = List.replicate p a ∨
      ∃ l, Gap a d l ∧ FreeGroup.IsReduced l ∧ r = RL a (e a) l (h - 1) := by
    intro r hr
    rw [hR] at hr
    obtain ⟨a, ha, hr | ⟨l, g1, g2, g3, g4, -, g5, hr⟩⟩ := hr
    · exact ⟨a, ha, Or.inl hr⟩
    · exact ⟨a, ha, Or.inr ⟨l, ⟨g1, g2, g3, g4⟩, g5, by rw [hr, RL_eq]⟩⟩
  clear hR
  have hflip : ∀ z w : X, z = (w.1, !w.2) → w = (z.1, !z.2) := by
    rintro ⟨z1, z2⟩ ⟨w1, w2⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1.symm, by rw [h.2]; simp⟩
  refine ⟨5 * (n + 1 + 2 * (h - 1) + d + 2), ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨a, ha, rfl | ⟨l, hg, hred, rfl⟩⟩ := hR' r hr
    · refine ⟨by rw [List.length_replicate]; omega, fun y => ?_⟩
      rw [pf_const p hp0, pf_const p hp0]
      exact inv_ne a
    · refine ⟨?_, RL_red hg hred (by have := hde a; omega)⟩
      have h1 := len_ge (a := a) (e := e a) (l := l) (h - 1)
      rw [len_RL]
      have h2 : (h - 1) * n ≤ (h - 1) * e a := Nat.mul_le_mul_left _ (hen a).1
      have h3 : (6 * c) * n ≤ (h - 1) * n := Nat.mul_le_mul_right _ (by omega)
      have h4 : c * (5 * (n + 1 + 2 * (h - 1) + d + 2) + 1) ≤ c * (6 * n) :=
        Nat.mul_le_mul_left _ (by omega)
      have h5 : c * (6 * n) = (6 * c) * n := by ring
      omega
  · intro r hr q hq s t hw
    obtain ⟨a, ha, rfl | ⟨l, hg, -, rfl⟩⟩ := hR' r hr <;>
    obtain ⟨a', ha', rfl | ⟨l', hg', -, rfl⟩⟩ := hR' q hq
    · have h1 := hw 0 (by omega)
      rw [pf_const p hp0, pf_const p hp0] at h1
      subst h1
      exact ⟨rfl, fun i => by rw [pf_const p hp0, pf_const p hp0]⟩
    · exact (nonconst hg' (by omega) _ hde hLe t a
        (fun i hi => by rw [← hw i hi, pf_const p hp0])).elim
    · exact (nonconst hg (by omega) _ hde hLe s a'
        (fun i hi => by rw [hw i hi, pf_const p hp0])).elim
    · exact same hg hg' hde hd0 (by omega) _ hLe s t hw
  · intro r hr q hq s t
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha, rfl | ⟨l, hg, -, rfl⟩⟩ := hR' r hr <;>
    obtain ⟨a', ha', rfl | ⟨l', hg', -, rfl⟩⟩ := hR' q hq
    · have h1 := hcon 0 (by omega)
      rw [pf_const p hp0, pf_const p hp0] at h1
      exact hS a' ha' (h1 ▸ ha)
    · refine nonconst hg' (by omega) _ hde hLe
        (t - ((5 * (n + 1 + 2 * (h - 1) + d + 2) : ℕ) : ℤ) + 1) (a.1, !a.2) (fun i hi => ?_)
      have h1 := hcon (5 * (n + 1 + 2 * (h - 1) + d + 2) - 1 - i) (by omega)
      rw [pf_const p hp0] at h1
      rw [← hflip _ _ h1]
      congr 1
      omega
    · exact nonconst hg (by omega) _ hde hLe s (a'.1, !a'.2)
        (fun i hi => by rw [hcon i hi, pf_const p hp0])
    · have h1 := opp hg hg' hde hd0 (by omega) _ hLe s t hcon
      exact hS a ha (h1 ▸ ha')

open Filter FreeGroup OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.One in
theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  obtain ⟨c, h1⟩ := OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.Grl.main OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.partFirst OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.partCount
  filter_upwards [OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3.partPieces c, eventually_ge_atTop 2] with h h2 hh
  filter_upwards [h2] with d h2
  filter_upwards [h2, eventually_gt_atTop 2] with n h2 hn
  filter_upwards [h2, eventually_gt_atTop 2, eventually_ge_atTop n] with p h2 hp2 hpn
  intro hp dc per sec rel hD hP hS h0 hR J x hmem hx1
  let S : Set (Fin 2 × Bool) := {a | per ⊥ 1 (FreeGroup.mk [a])}
  let e : Fin 2 × Bool → ℕ := fun a => if a.1 = 1 then n else n + 1
  have hSS : ∀ a ∈ S, (a.1, !a.2) ∉ S := by
    intro a ha hb
    have key : ∀ x y : Fin 2 × Bool, per ⊥ 1 (FreeGroup.mk [x]) → y = (x.1, !x.2) →
        Encodable.encode [x] ≤ Encodable.encode [y] := by
      intro x y hx hy
      have h3 := ((hP _ _ _).mp hx).2.2 (FreeGroup.mk [y]) (by simp [FreeGroup.norm]) (Or.inr ⟨1, by
        rw [hy, ← mk_inv_letter, Subgroup.mem_bot]; group⟩)
      simpa using h3
    have h3 := key a _ ha rfl
    have h4 := key _ a hb (by simp)
    have h5 := Encodable.encode_injective (le_antisymm h3 h4)
    have h6 := congrArg Prod.snd (List.cons.inj h5).1
    simp at h6
  obtain ⟨L, c1, c2, c3⟩ := h2 _ (fun _ _ => rfl) S hSS e (fun _ => rfl) _ rfl
  -- the relators that are present: the second type is present only if `1 ∈ J`
  let R₁ : Set (List (Fin 2 × Bool)) := {r | ∃ a ∈ S, r = List.replicate p a ∨
      ∃ l, l ≠ [] ∧ l.length ≤ d ∧ (l.getD 0 (0, true)).1 ≠ a.1 ∧
        (l.getD (l.length - 1) (0, true)).1 ≠ a.1 ∧ l ≠ [(a.1 + 1, true)] ∧
        FreeGroup.IsReduced l ∧
        r = (a.1 + 1, true) :: (List.replicate (e a) a ++ (List.range (h - 1)).flatMap
          (fun k => l ++ List.replicate (e a + 2 * (k + 1)) a))}
  let R₂ : Set (List (Fin 2 × Bool)) := {r | r ∈ R₁ ∧ (1 ∈ J ∨ ∃ a ∈ S, r = List.replicate p a)}
  have h3 := h1 _ (fun _ _ => rfl) L R₂ (fun r hr => c1 r hr.1)
    (fun r hr q hq => c2 r hr.1 q hq.1) (fun r hr q hq => c3 r hr.1 q hq.1)
  have hper : ∀ A, per ⊥ 1 A → ∃ a ∈ S, A = FreeGroup.mk [a] := by
    intro A hA
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp ((hP _ _ _).mp hA).1
    have h4 : A = FreeGroup.mk [a] := by rw [← ha, FreeGroup.mk_toWord]
    exact ⟨a, by change per ⊥ 1 _; rwa [← h4], h4⟩
  obtain ⟨r, ⟨⟨a, -, hr⟩, hJr⟩, hlen⟩ := h3 x (by
    refine (?_ : rel J 1 ≤ _) hmem
    rw [show (1 : ℕ) = 0 + 1 from rfl, hR, h0]
    refine Subgroup.normalClosure_le_normal ?_
    rintro w ((hw | ⟨A, hA, rfl⟩) | ⟨hJ, hw⟩)
    · have hw1 : w = 1 := by simpa using hw
      rw [hw1]
      exact one_mem _
    · obtain ⟨a, ha, rfl⟩ := hper A hA
      rw [mk_pow]
      exact Subgroup.subset_normalClosure
        ⟨_, ⟨⟨a, ha, Or.inl rfl⟩, Or.inr ⟨a, ha, rfl⟩⟩, rfl⟩
    · replace hJ : 1 ∈ J := hJ
      rw [hS] at hw
      obtain ⟨A, T, hA, ⟨hT1, hTn, hTm⟩, hw⟩ := hw
      obtain ⟨a, ha, rfl⟩ := hper A hA
      have hAn : (FreeGroup.mk [a]).norm = 1 := ((hP _ _ _).mp hA).1
      rw [hAn, mul_one] at hTn
      obtain ⟨g1, g2, g3⟩ := gap_of_min a T hT1 (fun U hU => by
        rcases hTm U ((hD _ _ _ _).mpr (by simpa using hU)) with h | h
        · exact h.le
        · exact h.1.le)
      -- the generator of the period is not the generator of the first letter
      have hgen : ∀ i : Fin 2, (¬ ∃ k : ℤ, (FreeGroup.mk [a] ^ k)⁻¹ * FreeGroup.of i ∈
          (⊥ : Subgroup (FreeGroup (Fin 2)))) → a.1 ≠ i := by
        rintro i hi rfl
        apply hi
        obtain ⟨j, b⟩ := a
        cases b
        · refine ⟨-1, ?_⟩
          rw [zpow_neg, zpow_one, mk_inv_letter]
          exact Subgroup.mem_bot.mpr (inv_mul_cancel (FreeGroup.of j))
        · refine ⟨1, ?_⟩
          rw [zpow_one]
          exact Subgroup.mem_bot.mpr (inv_mul_cancel (FreeGroup.of j))
      have hne : ∀ i : Fin 2, ¬ dc ⊥ (FreeGroup.mk [a]) (FreeGroup.of i) T →
          T.toWord ≠ [(i, true)] := by
        intro i hi hT
        apply hi
        rw [hD]
        have h5 : T = FreeGroup.of i := by rw [← T.mk_toWord, hT]; rfl
        exact ⟨0, 0, by simp [h5]⟩
      rcases hw with ⟨w1, w2, rfl⟩ | ⟨w1, -, w2, rfl⟩
      · have hi := hgen 0 w1
        have hi1 : a.1 = 1 := by revert hi; generalize a.1 = j; revert j; decide
        refine Subgroup.subset_normalClosure ⟨_, ⟨⟨a, ha, Or.inr ⟨T.toWord, g1, hTn, g2, g3, ?_,
          FreeGroup.isReduced_toWord, rfl⟩⟩, Or.inl hJ⟩, ?_⟩
        · rw [hi1]; exact hne 0 w2
        · rw [mk_prod T a (fun k => n + 2 * (k + 1)), mk_pow]
          simp only [e, hi1, if_true]
          rw [FreeGroup.of, FreeGroup.mul_mk, FreeGroup.mul_mk]
          rfl
      · have hi := hgen 1 w1
        have hi1 : a.1 = 0 := by revert hi; generalize a.1 = j; revert j; decide
        refine Subgroup.subset_normalClosure ⟨_, ⟨⟨a, ha, Or.inr ⟨T.toWord, g1, hTn, g2, g3, ?_,
          FreeGroup.isReduced_toWord, rfl⟩⟩, Or.inl hJ⟩, ?_⟩
        · rw [hi1]; exact hne 1 w2
        · rw [mk_prod T a (fun k => n + 1 + 2 * (k + 1)), mk_pow]
          simp only [e, hi1, zero_ne_one, if_false]
          rw [FreeGroup.of, FreeGroup.mul_mk, FreeGroup.mul_mk]
          rfl) hx1
  have hx2 : 2 * x.norm ≤ h * x.norm := Nat.mul_le_mul_right _ hh
  constructor
  · intro _
    refine le_trans ?_ hx2
    rcases hr with rfl | ⟨l, -, -, -, -, -, -, rfl⟩
    · rw [List.length_replicate] at hlen; omega
    · have : n ≤ e a := by simp only [e]; split_ifs <;> omega
      simp only [List.length_cons, List.length_append, List.length_replicate] at hlen
      omega
  · intro hJ
    refine le_trans ?_ hx2
    rcases hJr with hJ' | ⟨b, -, rfl⟩
    · exact absurd hJ' hJ
    · rw [List.length_replicate] at hlen; omega
