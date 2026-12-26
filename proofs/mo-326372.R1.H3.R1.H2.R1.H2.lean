import OMAReductions.R_mo_326372_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_326372_R1_H3_R1_H2_R1_H2

private def closureSeq (P : ℕ → ℕ → ℕ) (fiberSup : ℕ → ℕ → Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | m + 1 =>
      closureSeq P fiberSup m ∪ {m + 1} ∪
        (Finset.range (m + 1)).biUnion fun k =>
          (closureSeq P fiberSup m).biUnion fun y => fiberSup k (P k y)

private lemma closureSeq_subset_succ (P : ℕ → ℕ → ℕ) (fiberSup : ℕ → ℕ → Finset ℕ) (m : ℕ) :
    closureSeq P fiberSup m ⊆ closureSeq P fiberSup (m + 1) := by
  intro x hx
  simp only [closureSeq, Finset.mem_union]
  exact Or.inl (Or.inl hx)

private lemma closureSeq_mono (P : ℕ → ℕ → ℕ) (fiberSup : ℕ → ℕ → Finset ℕ) {i j : ℕ} (hij : i ≤ j) :
    closureSeq P fiberSup i ⊆ closureSeq P fiberSup j := by
  induction hij with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih => exact Finset.Subset.trans ih (closureSeq_subset_succ P fiberSup k)

private lemma mem_closureSeq_self (P : ℕ → ℕ → ℕ) (fiberSup : ℕ → ℕ → Finset ℕ) (m : ℕ) :
    m ∈ closureSeq P fiberSup m := by
  cases m with
  | zero => simp [closureSeq]
  | succ k =>
      simp [closureSeq]

private lemma closureSeq_closed (P : ℕ → ℕ → ℕ) (fiberSup : ℕ → ℕ → Finset ℕ)
    (hfiber : ∀ k c n, P k n = c → n ∈ fiberSup k c)
    {m k x y : ℕ} (hkm : k ≤ m) (hy : y ∈ closureSeq P fiberSup m) (hxy : P k x = P k y) :
    x ∈ closureSeq P fiberSup (m + 1) := by
  simp only [closureSeq, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  right
  refine ⟨k, Nat.lt_succ_of_le hkm, y, hy, ?_⟩
  exact hfiber k (P k y) x hxy

end OMA.P_mo_326372_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_326372_R1_H3_R1_H2_R1.H2 := by
  classical
  intro 𝒰 _ hQPoint P hP
  have hfiber_ex : ∀ k c : ℕ, ∃ s : Finset ℕ, ∀ n : ℕ, P k n = c → n ∈ s := by
    intro k c
    rcases hP k with ⟨_, hM⟩
    rcases hM c with ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  choose fiberSup hfiber using hfiber_ex
  let S := OMA.P_mo_326372_R1_H3_R1_H2_R1_H2.closureSeq P fiberSup
  have hex : ∀ n : ℕ, ∃ m : ℕ, n ∈ S m := fun n =>
    ⟨n, OMA.P_mo_326372_R1_H3_R1_H2_R1_H2.mem_closureSeq_self P fiberSup n⟩
  let h : ℕ → ℕ := fun n => Nat.find (hex n)
  have h_spec : ∀ n : ℕ, n ∈ S (h n) := fun n => Nat.find_spec (hex n)
  have h_min : ∀ n m : ℕ, n ∈ S m → h n ≤ m := fun n m hm => Nat.find_min' (hex n) hm
  have h_fin : ∀ m : ℕ, (h ⁻¹' {m}).Finite := by
    intro m
    refine (S m).finite_toSet.subset ?_
    intro n hn
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
    rw [Finset.mem_coe, ← hn]
    exact h_spec n
  rcases hQPoint h h_fin with ⟨U, hU_mem, hU_inj⟩
  let U0 : Set ℕ := {n ∈ U | h n % 2 = 0}
  let U1 : Set ℕ := {n ∈ U | h n % 2 = 1}
  have hunion : U = U0 ∪ U1 := by
    ext n
    simp only [U0, U1, Set.mem_union, Set.mem_setOf]
    constructor
    · intro hn
      have hmod : h n % 2 = 0 ∨ h n % 2 = 1 := Nat.mod_two_eq_zero_or_one (h n)
      rcases hmod with h0 | h1
      · exact Or.inl ⟨hn, h0⟩
      · exact Or.inr ⟨hn, h1⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hmem_union : U0 ∪ U1 ∈ 𝒰 := by
    rw [← hunion]
    exact hU_mem
  have hW : ∃ W ∈ 𝒰, W ⊆ U ∧ ∀ x ∈ W, ∀ y ∈ W, h x % 2 = h y % 2 := by
    rcases Ultrafilter.union_mem_iff.mp hmem_union with h0 | h1
    · refine ⟨U0, h0, fun _ hx => hx.1, fun x hx y hy => hx.2.trans hy.2.symm⟩
    · refine ⟨U1, h1, fun _ hx => hx.1, fun x hx y hy => hx.2.trans hy.2.symm⟩
  rcases hW with ⟨W, hW_mem, hWU, hW_mod⟩
  refine ⟨W, hW_mem, fun k => ?_⟩
  let F : Set ℕ := {n : ℕ | h n < k}
  have hF_fin : F.Finite := by
    refine (S k).finite_toSet.subset ?_
    intro n hn
    have hle : h n ≤ k := le_of_lt hn
    exact OMA.P_mo_326372_R1_H3_R1_H2_R1_H2.closureSeq_mono P fiberSup hle (h_spec n)
  refine ⟨F, hF_fin, ?_⟩
  intro x hx y hy hxy
  have hkx : k ≤ h x := Nat.le_of_not_lt hx.2
  have hky : k ≤ h y := Nat.le_of_not_lt hy.2
  have hy_in : y ∈ S (h x + 1) :=
    OMA.P_mo_326372_R1_H3_R1_H2_R1_H2.closureSeq_closed P fiberSup hfiber hkx (h_spec x) hxy.symm
  have hx_in : x ∈ S (h y + 1) :=
    OMA.P_mo_326372_R1_H3_R1_H2_R1_H2.closureSeq_closed P fiberSup hfiber hky (h_spec y) hxy
  have h1 : h y ≤ h x + 1 := h_min y (h x + 1) hy_in
  have h2 : h x ≤ h y + 1 := h_min x (h y + 1) hx_in
  have hmod : h x % 2 = h y % 2 := hW_mod x hx.1 y hy.1
  have hheq : h x = h y := by omega
  exact hU_inj (hWU hx.1) (hWU hy.1) hheq
