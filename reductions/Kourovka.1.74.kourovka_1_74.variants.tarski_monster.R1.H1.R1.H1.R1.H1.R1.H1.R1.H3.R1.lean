import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3`:
the letters stay nontrivial in rank one (Klyachko, Olshanskii and Osin, arXiv:1210.7895, Section 4).
Credit: @bigdegenenergy

- `H1`: the classical small cancellation lemma of Greendlinger, for relators with short pieces.
- `H2`: the relators of rank one, as explicit words, have short pieces.
- `main`: translates the specification of rank one into explicit words. The shortest word `T` of a
  double coset of the period `a` does not start or end with a power of `a`.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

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

theorem main : H1 → H2 → OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨c, h1⟩ := h1
  filter_upwards [h2 c] with h h2
  filter_upwards [h2] with d h2
  filter_upwards [h2, eventually_gt_atTop 2] with n h2 hn
  filter_upwards [h2, eventually_gt_atTop 2] with p h2 hp2
  intro hp dc per sec rel hD hP hS h0 hR J hJ B hB hmem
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
  have h3 := h1 _ (fun _ _ => rfl) L _ c1 c2 c3
  have hper : ∀ A, per ⊥ 1 A → ∃ a ∈ S, A = FreeGroup.mk [a] := by
    intro A hA
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp ((hP _ _ _).mp hA).1
    have h4 : A = FreeGroup.mk [a] := by rw [← ha, FreeGroup.mk_toWord]
    exact ⟨a, by change per ⊥ 1 _; rwa [← h4], h4⟩
  have hB1 : B.norm = 1 := ((hP _ _ _).mp hB).1
  obtain ⟨r, ⟨a, -, hr⟩, hlen⟩ := h3 B (by
    refine (?_ : rel J 1 ≤ _) hmem
    rw [show (1 : ℕ) = 0 + 1 from rfl, hR, h0]
    refine Subgroup.normalClosure_le_normal ?_
    rintro w ((hw | ⟨A, hA, rfl⟩) | ⟨-, hw⟩)
    · have hw1 : w = 1 := by simpa using hw
      rw [hw1]
      exact one_mem _
    · obtain ⟨a, ha, rfl⟩ := hper A hA
      rw [mk_pow]
      exact Subgroup.subset_normalClosure ⟨_, ⟨a, ha, Or.inl rfl⟩, rfl⟩
    · rw [hS] at hw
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
        refine Subgroup.subset_normalClosure ⟨_, ⟨a, ha, Or.inr ⟨T.toWord, g1, hTn, g2, g3, ?_,
          FreeGroup.isReduced_toWord, rfl⟩⟩, ?_⟩
        · rw [hi1]; exact hne 0 w2
        · rw [mk_prod T a (fun k => n + 2 * (k + 1)), mk_pow]
          simp only [e, hi1, if_true]
          rw [FreeGroup.of, FreeGroup.mul_mk, FreeGroup.mul_mk]
          rfl
      · have hi := hgen 1 w1
        have hi1 : a.1 = 0 := by revert hi; generalize a.1 = j; revert j; decide
        refine Subgroup.subset_normalClosure ⟨_, ⟨a, ha, Or.inr ⟨T.toWord, g1, hTn, g2, g3, ?_,
          FreeGroup.isReduced_toWord, rfl⟩⟩, ?_⟩
        · rw [hi1]; exact hne 1 w2
        · rw [mk_prod T a (fun k => n + 1 + 2 * (k + 1)), mk_pow]
          simp only [e, hi1, zero_ne_one, if_false]
          rw [FreeGroup.of, FreeGroup.mul_mk, FreeGroup.mul_mk]
          rfl) (by rintro rfl; simp at hB1)
  rw [hB1] at hlen
  rcases hr with rfl | ⟨l, -, -, -, -, -, -, rfl⟩
  · rw [List.length_replicate] at hlen; omega
  · have : n ≤ e a := by simp only [e]; split_ifs <;> omega
    simp only [List.length_cons, List.length_append, List.length_replicate] at hlen
    omega

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
