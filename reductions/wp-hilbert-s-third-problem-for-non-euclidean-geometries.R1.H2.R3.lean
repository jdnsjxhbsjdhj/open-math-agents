import OMAReductions.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1
import Mathlib

-- Reduction wp-hilbert-s-third-problem-for-non-euclidean-geometries.R1.H2.R3
-- Credit: @Falcury

/-!
Separate the integral obstruction from the classification of additive
invariants. It suffices to approximate every rational-valued valuation
on any finite list of tetrahedra within error one, allowing different
additive observations of volume and of the Dehn tensor for each list.

Indeed a nontorsion counterexample survives in the divisible hull of
the scissors quotient. A rational linear functional can take arbitrarily
large values on its image. The error on a fixed signed chain, on the
other hand, stays bounded independently of the valuation. This leaves
only a prime-order obstruction, treated separately. For torsion in the
classical presentation see W. Neumann, Theorem 9.6, in
https://www.math.columbia.edu/department/neumann/preprints/budfinal.pdf
-/

namespace OMA.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1_H2_R3
open OMA.S_wp_hilbert_s_third_problem_for_non_euclidean_geometries

/-- Prime saturation of the dissection and congruence relations. -/
def H1 : Prop :=
  ∀ g : Geometry,
    let gen : Tetrahedron g → FreeAbelianGroup (Tetrahedron g) := FreeAbelianGroup.of
    let rel : AddSubgroup (FreeAbelianGroup (Tetrahedron g)) :=
      AddSubgroup.closure {d |
        (∃ A B : Tetrahedron g, Congruent A B ∧ d = gen A - gen B) ∨
        (∃ (T : Tetrahedron g) (U : Polyhedron g), region U = closedTetrahedron T ∧
          d = gen T - ∑ i, gen (U.piece i))}
    ∀ p : ℕ, p.Prime → ∀ z : FreeAbelianGroup (Tetrahedron g), p • z ∈ rel → z ∈ rel

/-- Local approximation of rational valuations by scalar readings of
the two invariants. No regularity is imposed on the additive maps. -/
def H2 : Prop :=
  ∀ (g : Geometry) (v : Tetrahedron g → ℚ),
    (∀ A B, Congruent A B → v A = v B) →
    (∀ (T : Tetrahedron g) (U : Polyhedron g), region U = closedTetrahedron T →
      v T = ∑ i, v (U.piece i)) →
    ∀ S : Finset (Tetrahedron g), ∃ (L : ℝ →+ ℚ) (D : DehnValue →+ ℚ),
      ∀ T ∈ S, |v T - (L (geometricVolume g (closedTetrahedron T)) + D (tetrahedronDehn T))| ≤ 1

/-- A finite family of test generators suffices to bound the evaluation
of every additive functional on one fixed formal chain. -/
lemma finite_test {α : Type} (z : FreeAbelianGroup α) :
    ∃ (S : Finset α) (B : ℚ), ∀ f : FreeAbelianGroup α →+ ℚ,
      (∀ a ∈ S, |f (FreeAbelianGroup.of a)| ≤ 1) → |f z| ≤ B := by
  classical
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨∅, 0, fun f _ => by simp⟩
  | of a => exact ⟨{a}, 1, fun f h => h a (Finset.mem_singleton_self a)⟩
  | neg a ih =>
    obtain ⟨S, B, h⟩ := ih
    refine ⟨S, B, fun f hf => ?_⟩
    rw [map_neg, abs_neg]
    exact h f hf
  | add x y ihx ihy =>
    obtain ⟨S, B, h⟩ := ihx
    obtain ⟨T, C, k⟩ := ihy
    refine ⟨S ∪ T, B+C, fun f hf => ?_⟩
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add
      (h f fun i hi => hf i (Finset.mem_union_left _ hi))
      (k f fun i hi => hf i (Finset.mem_union_right _ hi)))

/-- If all rational characters are bounded at a point then it is torsion. -/
lemma torsion_of_bounded {G : Type} [AddCommGroup G] (x : G) (B : ℚ)
    (bound : ∀ f : G →+ ℚ, |f x| ≤ B) :
    ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  let j := DivisibleHull.coeAddMonoidHom G
  have hx : j x = 0 := by
    by_contra hn
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hn
    have H := bound ((AddMonoidHom.mulLeft (B+1)).comp (φ.toAddMonoidHom.comp j))
    change |(B+1) * φ (j x)| ≤ B at H
    rw [hφ, mul_one] at H
    linarith [le_abs_self (B+1)]
  have he : DivisibleHull.mk x 1 = DivisibleHull.mk (0 : G) 1 :=
    hx.trans (DivisibleHull.mk_zero _).symm
  obtain ⟨u, hu⟩ := DivisibleHull.mk_eq_mk.mp he
  exact ⟨u.val, u.property, by simpa using hu⟩

lemma cancel_multiple {G : Type} [AddCommGroup G] (R : AddSubgroup G)
    (hs : ∀ p : ℕ, p.Prime → ∀ z : G, p • z ∈ R → z ∈ R)
    (z : G) (n : ℕ) (hn : 0 < n) (h : n • z ∈ R) : z ∈ R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simpa [h1] using h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have he := Nat.mul_div_cancel' hd
    refine ih (n/p) (Nat.div_lt_self hn hp.one_lt) ?_ (hs p hp _ ?_)
    · exact Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    · rw [← mul_smul, he]
      exact h

theorem main : H1 → H2 →
    OMA.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1.H2 := by
  intro sat approx g gen rel z hv hd
  let q := QuotientAddGroup.mk' rel
  obtain ⟨S, B, test⟩ := finite_test z
  have bound (f : (FreeAbelianGroup (Tetrahedron g) ⧸ rel) →+ ℚ) :
      |f (q z)| ≤ B := by
    let F := f.comp q
    let v := fun T => F (gen T)
    have killed (a : FreeAbelianGroup (Tetrahedron g)) (ha : a ∈ rel) : F a = 0 := by
      have hq : q a = 0 := (QuotientAddGroup.eq_zero_iff a).mpr ha
      exact (congrArg f hq).trans (map_zero f)
    have iso (A B : Tetrahedron g) (hab : Congruent A B) : v A = v B := by
      have hh := killed (gen A - gen B) (AddSubgroup.subset_closure (Or.inl ⟨A,B,hab,rfl⟩))
      rw [map_sub] at hh
      exact sub_eq_zero.mp hh
    have cut (T : Tetrahedron g) (U : Polyhedron g)
        (hu : region U = closedTetrahedron T) : v T = ∑ i, v (U.piece i) := by
      have hh := killed (gen T - ∑ i, gen (U.piece i))
        (AddSubgroup.subset_closure (Or.inr ⟨T,U,hu,rfl⟩))
      rw [map_sub, map_sum] at hh
      exact sub_eq_zero.mp hh
    obtain ⟨L, D, he⟩ := approx g v iso cut S
    let V := FreeAbelianGroup.lift (fun T : Tetrahedron g =>
      geometricVolume g (closedTetrahedron T))
    let W := FreeAbelianGroup.lift (fun T : Tetrahedron g => tetrahedronDehn T)
    have htest := test (F - (L.comp V + D.comp W)) (by
      intro T hT
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        V, W, FreeAbelianGroup.lift_apply_of]
      exact he T hT)
    change V z = 0 at hv
    change W z = 0 at hd
    change |F z| ≤ B
    simpa only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      hv, hd, map_zero, add_zero, sub_zero] using htest
  obtain ⟨n,hn,he⟩ := torsion_of_bounded (q z) B bound
  apply cancel_multiple rel (sat g) z n hn
  exact (QuotientAddGroup.eq_zero_iff _).mp ((map_nsmul q n z).trans he)

end OMA.R_wp_hilbert_s_third_problem_for_non_euclidean_geometries_R1_H2_R3
