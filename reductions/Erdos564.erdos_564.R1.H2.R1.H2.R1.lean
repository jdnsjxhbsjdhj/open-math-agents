import OMAReductions.R_Erdos564_erdos_564_R1_H2_R1

namespace OMA.R_Erdos564_erdos_564_R1_H2_R1_H2_R1
open Finset Filter Combinatorics

/-- Finiteness of ordinary binary triple Ramsey numbers. -/
def H1 : Prop := ∀ n : ℕ, ∃ m : ℕ, ∀ g : Finset (Fin m) → Bool,
  ∃ S : Finset (Fin m), S.card = n ∧ ∃ b : Bool,
    ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → g e = b

/-- Structural case where all six permutations admit branching families. -/
def H2 : Prop := ∃ d : ℝ, 0 < d ∧ ∀ᶠ n : ℕ in atTop,
  ∃ k : ℕ, d * n ≤ k ∧ k ≤ n ∧
    ∀ f : Finset (Fin (hypergraphRamsey 3 n)) → Fin 3,
      (∀ σ : Equiv.Perm (Fin 3),
        let f := σ ∘ f
        let paint := fun (g : Finset (Fin (hypergraphRamsey 3 n)) → Bool) (e : Finset (Fin (hypergraphRamsey 3 n))) =>
          if f e = 2 then g e else decide (f e = 1)
        let wins := fun (g : Finset (Fin (hypergraphRamsey 3 n)) → Bool) (p : Finset (Fin (hypergraphRamsey 3 n)) × Bool) =>
          ∀ e : Finset (Fin (hypergraphRamsey 3 n)), e ⊆ p.1 → e.card = 3 → paint g e = p.2
        ∃ A : Finset (Finset (Fin (hypergraphRamsey 3 n)) × Bool), A.Nonempty ∧ ∀ p ∈ A, p.1.card = n ∧
          (∃ F : Finset (Finset (Fin (hypergraphRamsey 3 n))), F.card = n / 6 ∧
            (∀ e ∈ F, e ⊆ p.1 ∧ e.card = 3 ∧ f e = 2) ∧
            ∀ e ∈ F, ∀ z ∈ F, e ≠ z → Disjoint e z) ∧
          ∃ g : Finset (Fin (hypergraphRamsey 3 n)) → Bool, wins g p ∧
            (∀ q ∈ A, wins g q → q = p) ∧
            ∀ e ⊆ p.1, e.card = 3 → f e = 2 →
              ∃ q ∈ A, q.2 ≠ p.2 ∧ e ⊆ q.1 ∧
                (∀ z ⊆ p.1, z ⊆ q.1 → z.card = 3 → z = e) ∧
                wins (Function.update g e (!g e)) q) →
      ∃ T : Finset (Fin (hypergraphRamsey 3 n)), T.card = k ∧
        ∃ b : Fin 3, ∀ e : Finset (Fin (hypergraphRamsey 3 n)),
          e ⊆ T → e.card = 3 → f e = b

theorem extract {V : Type} [Fintype V] [DecidableEq V] (n : ℕ)
    (f : Finset V → Fin 3)
    (force : ∀ g : Finset V → Bool, ∃ S : Finset V, S.card = n ∧
      ∃ b : Bool, ∀ e : Finset V, e ⊆ S → e.card = 3 → g e = b)
    (avoid : ∀ S : Finset V, S.card = n / 2 → ∀ b : Fin 3,
      ∃ e ⊆ S, e.card = 3 ∧ f e ≠ b) :
  let paint := fun (g : Finset V → Bool) (e : Finset V) =>
    if f e = 2 then g e else decide (f e = 1)
  let wins := fun (g : Finset V → Bool) (p : Finset V × Bool) =>
    ∀ e : Finset V, e ⊆ p.1 → e.card = 3 → paint g e = p.2
  ∃ A : Finset (Finset V × Bool), A.Nonempty ∧ ∀ p ∈ A, p.1.card = n ∧
    (∃ F : Finset (Finset V), F.card = n / 6 ∧
      (∀ e ∈ F, e ⊆ p.1 ∧ e.card = 3 ∧ f e = 2) ∧
      ∀ e ∈ F, ∀ z ∈ F, e ≠ z → Disjoint e z) ∧
    ∃ g : Finset V → Bool, wins g p ∧
      (∀ q ∈ A, wins g q → q = p) ∧
      ∀ e ⊆ p.1, e.card = 3 → f e = 2 →
        ∃ q ∈ A, q.2 ≠ p.2 ∧ e ⊆ q.1 ∧
          (∀ z ⊆ p.1, z ⊆ q.1 → z.card = 3 → z = e) ∧
          wins (Function.update g e (!g e)) q := by
  intro paint wins
  classical
  let B := (univ : Finset (Finset V × Bool)).filter fun p => p.1.card = n
  let cover := fun A : Finset (Finset V × Bool) =>
    ∀ g : Finset V → Bool, ∃ p ∈ A, wins g p
  have full : cover B := by
    intro g
    obtain ⟨S,hs,b,hb⟩ := force (paint g)
    exact ⟨(S,b),mem_filter.mpr ⟨mem_univ _,hs⟩,hb⟩
  let C := B.powerset.filter cover
  obtain ⟨A,ha,minimal⟩ := exists_min_image C Finset.card
    ⟨B,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),full⟩⟩
  obtain ⟨ab,cov⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp ab
  obtain ⟨r,hr,_⟩ := cov (fun _ => false)
  refine ⟨A,⟨r,hr⟩,?_⟩
  intro p hp
  have size : p.1.card = n := (mem_filter.mp (sub hp)).2
  have fail : ¬ cover (A.erase p) := by
    intro h
    exact (card_erase_lt_of_mem hp).not_ge (minimal _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),h⟩))
  unfold cover at fail
  push Not at fail
  obtain ⟨g,hg⟩ := fail
  have unique : ∀ q ∈ A, wins g q → q = p := by
    intro q hq w
    by_contra ne
    exact hg q (mem_erase.mpr ⟨ne,hq⟩) w
  obtain ⟨q,hq,w⟩ := cov g
  have wp : wins g p := (unique q hq w) ▸ w
  refine ⟨size,?_,g,wp,unique,?_⟩
  · let b : Fin 3 := if p.2 then 1 else 0
    obtain ⟨F,fc,good,dis⟩ :=
      OMA.R_Erdos564_erdos_564_R1_H2_R1.pack_triples (n / 6) (n / 2) p.1 f b
        (by omega) (fun S _ sc => avoid S sc b)
    refine ⟨F,fc,?_,dis⟩
    intro e he
    obtain ⟨es,ec,ne⟩ := good e he
    refine ⟨es,ec,?_⟩
    have h := wp e es ec
    unfold paint at h
    unfold b at ne
    exact (show ∀ (a : Fin 3) (x y : Bool), a ≠ (if y then 1 else 0) →
      (if a = 2 then x else decide (a = 1)) = y → a = 2 by decide) _ _ _ ne h
  · intro e ep ec fe
    let u := Function.update g e (!g e)
    have flip : paint u e ≠ p.2 := by
      rw [← wp e ep ec]
      simp [paint,fe,u]
    obtain ⟨s,hs,ws⟩ := cov u
    have es : e ⊆ s.1 := by
      by_contra miss
      have old : wins g s := by
        intro z zs zc
        have ne : z ≠ e := by rintro rfl; exact miss zs
        simpa [paint,u,ne] using ws z zs zc
      exact miss ((unique s hs old).symm ▸ ep)
    have diff : s.2 ≠ p.2 := fun h => flip ((ws e es ec).trans h)
    refine ⟨s,hs,diff,es,?_,ws⟩
    intro z zp zs zc
    by_contra ne
    apply diff
    rw [← ws z zs zc,← wp z zp zc]
    simp [paint,u,ne]

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R1_H2_R1.H2 := by
  rintro finite ⟨d,dp,step⟩
  refine ⟨min d (1/3),lt_min dp (by norm_num),?_⟩
  filter_upwards [step,eventually_ge_atTop 3] with n hn large
  obtain ⟨k,lo,hi,finish⟩ := hn
  have low : min d (1/3) * (n : ℝ) ≤ (↑(min k (n/2)) : ℝ) := by
    rw [Nat.cast_min]
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans lo
    · have h : (n : ℝ) ≤ 3 * (↑(n/2 : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ 3 * (n/2) by omega)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (by linarith)
  refine ⟨min k (n/2),low,(min_le_left _ _).trans hi,?_⟩
  intro f _
  by_contra! avoid
  have force : ∀ g : Finset (Fin (hypergraphRamsey 3 n)) → Bool,
      ∃ S : Finset (Fin (hypergraphRamsey 3 n)), S.card = n ∧
        ∃ b : Bool, ∀ e : Finset (Fin (hypergraphRamsey 3 n)),
          e ⊆ S → e.card = 3 → g e = b := by
    unfold hypergraphRamsey
    exact Nat.sInf_mem (finite n)
  obtain ⟨T,tc,b,hb⟩ := finish f (by
    intro σ
    apply extract n _ force
    intro S sc c
    obtain ⟨U,us,uc⟩ := exists_subset_card_eq ((min_le_right k (n/2)).trans_eq sc.symm)
    obtain ⟨e,eu,ec,ne⟩ := avoid U uc (σ.symm c)
    exact ⟨e,eu.trans us,ec,fun h => ne (σ.eq_symm_apply.mpr h)⟩)
  obtain ⟨U,ut,uc⟩ := exists_subset_card_eq ((min_le_left k (n/2)).trans_eq tc.symm)
  obtain ⟨e,eu,ec,ne⟩ := avoid U uc b
  exact ne (hb e (eu.trans ut) ec)

end OMA.R_Erdos564_erdos_564_R1_H2_R1_H2_R1
