import OMAReductions.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1`:
Noncommutative filtered-to-graded Krull descent (McConnell-Robson Theorem 6.5.6).
-/

namespace OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1

open OMA.S_mo_289562

private lemma hasKrullDevLe_of_strictMono_map {L₁ L₂ : Type} [PartialOrder L₁] [PartialOrder L₂]
    (f : L₁ → L₂) (hmono : ∀ ⦃x y : L₁⦄, x ≤ y → f x ≤ f y)
    (hrefl : ∀ ⦃x y : L₁⦄, x ≤ y → f x = f y → x = y) :
    ∀ (k : ℕ) {S₁ : Set L₁} {S₂ : Set L₂},
      (∀ x ∈ S₁, f x ∈ S₂) →
      HasKrullDevLe k S₂ → HasKrullDevLe k S₁
  | 0, _, _, hmap, hS₂ => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) (fun i => hmap _ (ha i)) (fun i => hmono (hanti i))
      exact ⟨N, fun i hi => hrefl (hanti i) (hN i hi)⟩
  | k + 1, _, _, hmap, hS₂ => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) (fun i => hmap _ (ha i)) (fun i => hmono (hanti i))
      refine ⟨N, fun i hi => hasKrullDevLe_of_strictMono_map f hmono hrefl k ?_ (hN i hi)⟩
      rintro x ⟨hxS, hlo, hhi⟩
      exact ⟨hmap x hxS, hmono hlo, hmono hhi⟩

private def grLeftIdeal {R G : Type} [Ring R] [Ring G]
    (F : ℕ → AddSubgroup R)
    (A : ℕ → AddSubgroup G) [GradedRing A]
    (gr : ∀ k : ℕ, F k →+ G)
    (hmul : ∀ i j : ℕ, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j))
    (hsurj : ∀ k, ∀ g ∈ A k, ∃ x : F k, gr k x = g)
    (hgrMul : ∀ i j (x : F i) (y : F j) (hxy : (x : R) * (y : R) ∈ F (i + j)),
      gr (i + j) ⟨(x : R) * (y : R), hxy⟩ = gr i x * gr j y)
    (I : Submodule R R) : Submodule G G where
  carrier := {g : G | ∀ k : ℕ, ∃ x : F k, (x : R) ∈ I ∧ gr k x = (DirectSum.decompose A g k : G)}
  zero_mem' := fun k => ⟨0, I.zero_mem, by simp⟩
  add_mem' := fun {g₁ g₂} hg₁ hg₂ k => by
    obtain ⟨x₁, hx₁I, hx₁g⟩ := hg₁ k
    obtain ⟨x₂, hx₂I, hx₂g⟩ := hg₂ k
    refine ⟨x₁ + x₂, I.add_mem hx₁I hx₂I, ?_⟩
    rw [map_add, hx₁g, hx₂g, DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add]
  smul_mem' := fun r {g} hg => by
    classical
    have hsum : ∀ s : Finset ℕ,
        (∀ i ∈ s, (DirectSum.decompose A r i : G) * g ∈
          {g : G | ∀ k : ℕ, ∃ x : F k, (x : R) ∈ I ∧ gr k x = (DirectSum.decompose A g k : G)}) →
        (∑ i ∈ s, (DirectSum.decompose A r i : G) * g) ∈
          {g : G | ∀ k : ℕ, ∃ x : F k, (x : R) ∈ I ∧ gr k x = (DirectSum.decompose A g k : G)} := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty =>
          intro k
          exact ⟨0, I.zero_mem, by simp⟩
      | cons a t hat ih =>
          intro k
          rw [Finset.sum_cons]
          obtain ⟨x₁, hx₁I, hx₁g⟩ := hs a (Finset.mem_cons_self a t) k
          obtain ⟨x₂, hx₂I, hx₂g⟩ := ih (fun i hi => hs i (Finset.mem_cons_of_mem hi)) k
          refine ⟨x₁ + x₂, I.add_mem hx₁I hx₂I, ?_⟩
          rw [map_add, hx₁g, hx₂g, DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add]
    have hdecomp : r = ∑ i ∈ (DirectSum.decompose A r).support, (DirectSum.decompose A r i : G) := by
      symm
      exact DirectSum.sum_support_decompose A r
    change r * g ∈ _
    rw [hdecomp, Finset.sum_mul]
    apply hsum
    intro i _ k
    have ha : (DirectSum.decompose A r i : G) ∈ A i := (DirectSum.decompose A r i).2
    rw [DirectSum.coe_decompose_mul_of_left_mem (𝒜 := A) (i := i) k ha]
    split_ifs with hik
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
      obtain ⟨u, hu⟩ := hsurj i (DirectSum.decompose A r i : G) ha
      obtain ⟨v, hvI, hv⟩ := hg d
      have hmulmem : (u : R) * (v : R) ∈ F (i + d) := hmul i d u u.2 v v.2
      refine ⟨⟨(u : R) * (v : R), hmulmem⟩, I.smul_mem (u : R) hvI, ?_⟩
      rw [hgrMul i d u v hmulmem, hu, Nat.add_sub_cancel_left, hv]
    · exact ⟨0, I.zero_mem, by simp⟩

private lemma grLeftIdeal_mono {R G : Type} [Ring R] [Ring G]
    (F : ℕ → AddSubgroup R)
    (A : ℕ → AddSubgroup G) [GradedRing A]
    (gr : ∀ k : ℕ, F k →+ G)
    (hmul : ∀ i j : ℕ, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j))
    (hsurj : ∀ k, ∀ g ∈ A k, ∃ x : F k, gr k x = g)
    (hgrMul : ∀ i j (x : F i) (y : F j) (hxy : (x : R) * (y : R) ∈ F (i + j)),
      gr (i + j) ⟨(x : R) * (y : R), hxy⟩ = gr i x * gr j y)
    {I J : Submodule R R} (hIJ : I ≤ J) :
    grLeftIdeal F A gr hmul hsurj hgrMul I ≤ grLeftIdeal F A gr hmul hsurj hgrMul J := by
  intro g hg k
  obtain ⟨x, hxI, hxg⟩ := hg k
  exact ⟨x, hIJ hxI, hxg⟩

private lemma grLeftIdeal_eq_imp_eq {R G : Type} [Ring R] [Ring G]
    (F : ℕ → AddSubgroup R)
    (A : ℕ → AddSubgroup G) [GradedRing A]
    (gr : ∀ k : ℕ, F k →+ G)
    (hmul : ∀ i j : ℕ, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j))
    (hexh : ∀ r : R, ∃ k : ℕ, r ∈ F k)
    (hmem : ∀ k (x : F k), gr k x ∈ A k)
    (hsurj : ∀ k, ∀ g ∈ A k, ∃ x : F k, gr k x = g)
    (hker0 : ∀ x : F 0, gr 0 x = 0 → (x : R) = 0)
    (hkerS : ∀ k (x : F (k + 1)), gr (k + 1) x = 0 → (x : R) ∈ F k)
    (hgrMul : ∀ i j (x : F i) (y : F j) (hxy : (x : R) * (y : R) ∈ F (i + j)),
      gr (i + j) ⟨(x : R) * (y : R), hxy⟩ = gr i x * gr j y)
    {I J : Submodule R R} (hIJ : I ≤ J)
    (heq : grLeftIdeal F A gr hmul hsurj hgrMul I = grLeftIdeal F A gr hmul hsurj hgrMul J) :
    I = J := by
  have hstep : ∀ k : ℕ, ∀ x : F k, (x : R) ∈ J → (x : R) ∈ I := by
    intro k
    induction k with
    | zero =>
        intro x hxJ
        have hgxJ : gr 0 x ∈ grLeftIdeal F A gr hmul hsurj hgrMul J := by
          intro m
          rw [DirectSum.decompose_of_mem A (hmem 0 x)]
          by_cases hm : m = 0
          · subst hm
            exact ⟨x, hxJ, by simp⟩
          · refine ⟨0, J.zero_mem, ?_⟩
            simp [DirectSum.of_eq_of_ne _ _ _ hm]
        have hgxI : gr 0 x ∈ grLeftIdeal F A gr hmul hsurj hgrMul I := heq ▸ hgxJ
        obtain ⟨y, hyI, hyg⟩ := hgxI 0
        rw [DirectSum.decompose_of_mem A (hmem 0 x)] at hyg
        simp only [DirectSum.of_eq_same] at hyg
        have hdiff0 : gr 0 (x - y) = 0 := by
          rw [map_sub, hyg, sub_self]
        have hxy : (x : R) - (y : R) = 0 := hker0 (x - y) hdiff0
        have heqxy : (x : R) = (y : R) := sub_eq_zero.mp hxy
        exact heqxy ▸ hyI
    | succ k ih =>
        intro x hxJ
        have hgxJ : gr (k + 1) x ∈ grLeftIdeal F A gr hmul hsurj hgrMul J := by
          intro m
          rw [DirectSum.decompose_of_mem A (hmem (k + 1) x)]
          by_cases hm : m = k + 1
          · subst hm
            exact ⟨x, hxJ, by simp⟩
          · refine ⟨0, J.zero_mem, ?_⟩
            simp [DirectSum.of_eq_of_ne _ _ _ hm]
        have hgxI : gr (k + 1) x ∈ grLeftIdeal F A gr hmul hsurj hgrMul I := heq ▸ hgxJ
        obtain ⟨y, hyI, hyg⟩ := hgxI (k + 1)
        rw [DirectSum.decompose_of_mem A (hmem (k + 1) x)] at hyg
        simp only [DirectSum.of_eq_same] at hyg
        have hdiff0 : gr (k + 1) (x - y) = 0 := by
          rw [map_sub, hyg, sub_self]
        have hmemFk : ((x - y : F (k + 1)) : R) ∈ F k := hkerS k (x - y) hdiff0
        have hdiffJ : ((x - y : F (k + 1)) : R) ∈ J := J.sub_mem hxJ (hIJ hyI)
        have hdiffI : ((x - y : F (k + 1)) : R) ∈ I := ih ⟨_, hmemFk⟩ hdiffJ
        have hadd : (x : R) = ((x - y : F (k + 1)) : R) + (y : R) := by
          change (x : R) = ((x : R) - (y : R)) + (y : R)
          abel
        rw [hadd]
        exact I.add_mem hdiffI hyI
  apply le_antisymm hIJ
  intro r hrJ
  obtain ⟨k, hk⟩ := hexh r
  exact hstep k ⟨r, hk⟩ hrJ

theorem h1_proof : OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
  intro R _ n hfilt
  rcases hfilt with ⟨F, G, _, A, _, gr, _hmono, _h1, hmul, hexh, hmem, hsurj, hker0, hkerS, hgrMul,
    hKG⟩
  exact hasKrullDevLe_of_strictMono_map
    (grLeftIdeal F A gr hmul hsurj hgrMul)
    (fun _ _ h => grLeftIdeal_mono F A gr hmul hsurj hgrMul h)
    (fun _ _ h heq => grLeftIdeal_eq_imp_eq F A gr hmul hexh hmem hsurj hker0 hkerS hgrMul h heq)
    n (fun _ _ => Set.mem_univ _) hKG

end OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1.h1_proof
