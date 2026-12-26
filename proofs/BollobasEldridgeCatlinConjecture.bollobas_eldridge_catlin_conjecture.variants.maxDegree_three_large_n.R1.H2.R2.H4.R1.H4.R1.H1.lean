import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1
import Mathlib
-- Credit: @MonMothma1ABY
/-!
# Clique components and a radius-three packing in a subcubic graph

For H1 of @bigdegenenergy's reduction #367508. The packing below gives the
stronger constant 22, counting at most 1, 3, 6 and 12 vertices in the four
successive layers of a ball. The definitions mirror the private ones in H1.
-/

open Finset

namespace SmallBall

variable {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]

private def near (x : Fin n) := insert x (F.neighborFinset x)

private def three (x : Fin n) :=
  (near F x).biUnion fun y => (near F y).biUnion (near F)

private def clique (x : Fin n) : Prop :=
  (near F x).card = 4 ∧
    ∀ u ∈ near F x, ∀ v ∈ near F x, u ≠ v → F.Adj u v

private noncomputable def rest : Finset (Fin n) := by
  classical
  exact univ.filter fun x => ¬ clique F x

private lemma own (x : Fin n) : x ∈ near F x := mem_insert_self _ _

private lemma flip (x y : Fin n) (h : y ∈ near F x) : x ∈ near F y := by
  rcases mem_insert.mp h with rfl | h
  · exact own F _
  exact mem_insert_of_mem ((F.mem_neighborFinset y x).mpr ((F.mem_neighborFinset x y).mp h).symm)

private lemma size (h : F.maxDegree ≤ 3) (x : Fin n) : (near F x).card ≤ 4 := by
  have h1 := card_insert_le x (F.neighborFinset x)
  rw [F.card_neighborFinset_eq_degree] at h1
  exact h1.trans (Nat.succ_le_succ ((F.degree_le_maxDegree x).trans h))

private lemma components (h : F.maxDegree ≤ 3) :
    ∀ x ∉ rest F, ∀ y ∈ near F x, y ∉ rest F ∧ near F y = near F x := by
  classical
  intro x hx y hy
  have hc : clique F x := by simpa [rest] using hx
  have he : near F x = near F y := by
    refine eq_of_subset_of_card_le ?_ ((size F h y).trans_eq hc.1.symm)
    intro z hz
    by_cases e : y = z
    · subst z; exact own F y
    · exact mem_insert_of_mem ((F.mem_neighborFinset y z).mpr (hc.2 y hy z hz e))
  refine ⟨?_, he.symm⟩
  have hy' : clique F y := by
    unfold clique
    rw [← he]
    exact hc
  simpa [rest] using hy'

private lemma spread (A : Finset (Fin n)) : A ⊆ A.biUnion (near F) :=
  fun x hx => mem_biUnion.mpr ⟨x, hx, own F _⟩

/-- Beyond the first layer we can exclude both the vertex itself and a
predecessor. This works for the expansion of any initial set. -/
private lemma growth (h : F.maxDegree ≤ 3) (A : Finset (Fin n)) :
    let D := A.biUnion (near F)
    (D.biUnion (near F) \ D).card ≤ (D \ A).card * 2 := by
  intro D
  have sub : D.biUnion (near F) \ D ⊆
      (D \ A).biUnion (fun v => near F v \ D) := by
    intro w hw
    obtain ⟨hw', hn⟩ := mem_sdiff.mp hw
    obtain ⟨v, hv, hvw⟩ := mem_biUnion.mp hw'
    have ha : v ∉ A := fun e => hn (mem_biUnion.mpr ⟨v, e, hvw⟩)
    exact mem_biUnion.mpr ⟨v, mem_sdiff.mpr ⟨hv, ha⟩, mem_sdiff.mpr ⟨hvw, hn⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  have hf (v) (hv : v ∈ D \ A) : (near F v \ D).card ≤ 2 := by
    obtain ⟨hvd, hva⟩ := mem_sdiff.mp hv
    obtain ⟨u, hu, huv⟩ := mem_biUnion.mp hvd
    have hne : v ≠ u := fun e => hva (e.symm ▸ hu)
    have hi : ({v, u} : Finset (Fin n)) ⊆ near F v ∩ D :=
      insert_subset (mem_inter.mpr ⟨own F v, hvd⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨flip F u v huv, spread F A hu⟩))
    have k := card_le_card hi
    rw [card_pair hne] at k
    have h1 := card_sdiff_add_card_inter (near F v) D
    have h2 := size F h v
    omega
  exact (sum_le_sum hf).trans_eq (by simp)

private lemma bound (h : F.maxDegree ≤ 3) (x : Fin n) : (three F x).card ≤ 22 := by
  have h1 := size F h x
  have h2 := growth F h {x}
  have h3 := growth F h (near F x)
  dsimp only at h2 h3
  rw [singleton_biUnion] at h2
  have h4 := card_sdiff_add_card_eq_card (spread F (near F x))
  have h5 := card_sdiff_add_card_eq_card (spread F ((near F x).biUnion (near F)))
  have h6 := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr (own F x))
  rw [card_singleton] at h6
  unfold three
  rw [← biUnion_biUnion]
  omega

end SmallBall

namespace SmallBall

theorem cover {V : Type} [DecidableEq V] (B : V → Finset V) (hself : ∀ x, x ∈ B x)
    (hsym : ∀ x y, y ∈ B x → x ∈ B y) (A : Finset V) :
    ∃ S : Finset V, S ⊆ A ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ B x) ∧ A ⊆ S.biUnion B := by
  let candidates := A.powerset.filter fun S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ B x
  obtain ⟨S, hS, best⟩ := exists_max_image candidates card ⟨∅, by simp [candidates]⟩
  obtain ⟨sub, sep⟩ := mem_filter.mp hS
  rw [mem_powerset] at sub
  refine ⟨S, sub, sep, ?_⟩
  intro z hz
  by_contra miss
  have far (x : V) (hx : x ∈ S) : z ∉ B x :=
    fun h => miss (mem_biUnion.mpr ⟨x, hx, h⟩)
  have fresh : z ∉ S := fun h => far z h (hself z)
  have eligible : insert z S ∈ candidates := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz sub), ?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl | hxS <;> rcases mem_insert.mp hy with rfl | hyS
    · exact (ne rfl).elim
    · exact fun h => far y hyS (hsym _ _ h)
    · exact far x hxS
    · exact sep x hxS y hyS ne
  have size := best _ eligible
  rw [card_insert_of_notMem fresh] at size
  exact Nat.not_succ_le_self _ size

end SmallBall

open SmallBall

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1.H1 := by
  intro n F _ h
  have hself (x) : x ∈ three F x :=
    mem_biUnion.mpr ⟨x, own F x, mem_biUnion.mpr ⟨x, own F x, own F x⟩⟩
  have hsym (x y) (hxy : y ∈ three F x) : x ∈ three F y := by
    obtain ⟨u, hxu, hu⟩ := mem_biUnion.mp hxy
    obtain ⟨v, huv, hvy⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨v, SmallBall.flip F v y hvy,
      mem_biUnion.mpr ⟨u, SmallBall.flip F u v huv, SmallBall.flip F x u hxu⟩⟩
  obtain ⟨S, hs, sep, hc⟩ := SmallBall.cover (three F) hself hsym (rest F)
  have strong : (rest F).card ≤ 22 * S.card := calc
    _ ≤ (S.biUnion (three F)).card := card_le_card hc
    _ ≤ ∑ x ∈ S, (three F x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, 22 := sum_le_sum fun x _ => bound F h x
    _ = 22 * S.card := by simp [mul_comm]
  exact ⟨components F h, S, hs, sep, strong.trans (by omega)⟩

