import OMAReductions.R_mo_396784_R1
import Mathlib

-- Credit: @GusEllerm

/-!
# Proof of `mo-396784.R1.H1`

Given a countably complete maximal nowhere-meager filter `F` on Cantor space `ℕ → Bool`,
its dual ideal `I = {s | sᶜ ∈ F}` is a proper σ-ideal containing every meagre set.
Maximality of `F` shows that for every `s ∉ I`, the refinement `F ⊓ 𝓟 sᶜ` fails to be
nowhere-meager, yielding a nonempty basic clopen cylinder `cyl l` with `cyl l \ s ∈ I`.
Enumerating the countably many basic clopen cylinders gives a countable dense family for
`I`, and splitting `cyl l` into the two disjoint nonempty sub-cylinders `cyl (l ++ [false])`
and `cyl (l ++ [true])` establishes atomlessness.
-/

namespace OMA.P_mo_396784_R1_H1

open OMA.S_mo_396784 Filter Set

local instance : TopologicalSpace Bool := ⊥

private def cyl (l : List Bool) : Set CantorSpace :=
  {x : CantorSpace | ∀ i : Fin l.length, x i.1 = l[i.1]}

private lemma isOpen_cyl (l : List Bool) : IsOpen (cyl l) := by
  have heq : cyl l = ⋂ i : Fin l.length, (fun x : CantorSpace => x i.1) ⁻¹' {l[i.1]} := by
    ext x
    simp [cyl]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => ?_
  have hopen : IsOpen ({l[i.1]} : Set Bool) := trivial
  exact hopen.preimage (continuous_apply i.1)

private lemma nonempty_cyl (l : List Bool) : (cyl l).Nonempty := by
  refine ⟨fun n => if h : n < l.length then l[n] else false, ?_⟩
  intro i
  simp [i.2]

private lemma exists_cyl_subset {U : Set CantorSpace} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ l : List Bool, cyl l ⊆ U := by
  obtain ⟨x, hx⟩ := hUne
  rw [isOpen_pi_iff] at hU
  obtain ⟨s, u, hu, hsu⟩ := hU x hx
  let N : ℕ := s.sup id + 1
  let l : List Bool := List.ofFn (fun i : Fin N => x i.1)
  refine ⟨l, fun y hy => hsu fun i hi => ?_⟩
  have hiN : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hlen : l.length = N := List.length_ofFn
  have hyi : y i = l[i]'(hlen.symm ▸ hiN) := hy ⟨i, hlen.symm ▸ hiN⟩
  have hli : l[i]'(hlen.symm ▸ hiN) = x i := by
    simp only [l, List.getElem_ofFn]
  rw [hyi, hli]
  exact (hu i hi).2

private lemma cyl_append_subset (l : List Bool) (b : Bool) : cyl (l ++ [b]) ⊆ cyl l := by
  intro x hx i
  have hi : i.1 < (l ++ [b]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  have hxi := hx ⟨i.1, hi⟩
  simpa [List.getElem_append_left i.2] using hxi

private lemma cyl_append_disjoint (l : List Bool) :
    Disjoint (cyl (l ++ [false])) (cyl (l ++ [true])) := by
  rw [Set.disjoint_left]
  intro x h0 h1
  have hlt : l.length < (l ++ [false]).length := by simp
  have hlt' : l.length < (l ++ [true]).length := by simp
  have hx0 : x l.length = (l ++ [false])[l.length]'hlt := h0 ⟨l.length, hlt⟩
  have hx1 : x l.length = (l ++ [true])[l.length]'hlt' := h1 ⟨l.length, hlt'⟩
  simp only [List.getElem_append_right (le_refl l.length), Nat.sub_self,
    List.getElem_cons_zero] at hx0 hx1
  exact Bool.false_ne_true (hx0.symm.trans hx1)

private lemma meagre_compl_mem_filter
    {F : Filter CantorSpace} (hF : IsNowhereMeagerFilter F)
    (hmax : ∀ G : Filter CantorSpace, G ≤ F → IsNowhereMeagerFilter G → G = F)
    {M : Set CantorSpace} (hM : IsMeagre M) :
    Mᶜ ∈ F := by
  let G : Filter CantorSpace := F ⊓ 𝓟 Mᶜ
  have hGF : G ≤ F := inf_le_left
  have hGnm : IsNowhereMeagerFilter G := by
    intro w hw U hU hUne hmeag
    rw [Filter.mem_inf_iff] at hw
    obtain ⟨t, ht, u, hu, rfl⟩ := hw
    have hMu : Mᶜ ⊆ u := Filter.mem_principal.mp hu
    have hsub : t ∩ U ⊆ ((t ∩ u) ∩ U) ∪ M := by
      intro x ⟨hxt, hxU⟩
      by_cases hxM : x ∈ M
      · exact Or.inr hxM
      · exact Or.inl ⟨⟨hxt, hMu hxM⟩, hxU⟩
    exact hF t ht U hU hUne ((hmeag.union hM).mono hsub)
  have hEq : G = F := hmax G hGF hGnm
  rw [← hEq]
  exact Filter.mem_inf_of_right (Filter.mem_principal_self Mᶜ)

theorem main_proof : OMA.R_mo_396784_R1.H1 := by
  intro F hF hmax hcnt
  let I : Set (Set CantorSpace) := {s : Set CantorSpace | sᶜ ∈ F}
  have hmemI : ∀ s : Set CantorSpace, s ∈ I ↔ sᶜ ∈ F := fun _ => Iff.rfl
  have hI_univ : Set.univ ∉ I := by
    intro huniv
    have hempty : (∅ : Set CantorSpace) ∈ F := by
      simpa [I] using huniv
    exact hF ∅ hempty Set.univ isOpen_univ ⟨fun _ => false, trivial⟩ (by simpa using IsMeagre.empty)
  have hI_down : ∀ s t : Set CantorSpace, s ⊆ t → t ∈ I → s ∈ I := by
    intro s t hst ht
    exact Filter.mem_of_superset ht (Set.compl_subset_compl.mpr hst)
  have hI_union : ∀ s t : Set CantorSpace, s ∈ I → t ∈ I → s ∪ t ∈ I := by
    intro s t hs ht
    rw [hmemI, Set.compl_union]
    exact Filter.inter_mem hs ht
  have hI_iUnion : ∀ f : ℕ → Set CantorSpace, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I := by
    intro f hf
    rw [hmemI, Set.compl_iUnion]
    exact countable_iInter_mem.mpr hf
  have hI_meagre : ∀ M : Set CantorSpace, IsMeagre M → M ∈ I := fun M hM =>
    meagre_compl_mem_filter hF hmax hM
  have hcyl_not_I : ∀ l : List Bool, cyl l ∉ I := by
    intro l hl
    have hnm := hF (cyl l)ᶜ hl (cyl l) (isOpen_cyl l) (nonempty_cyl l)
    exact hnm (by simpa [Set.compl_inter_self] using IsMeagre.empty)
  have hdense_cyl : ∀ s : Set CantorSpace, s ∉ I → ∃ l : List Bool, cyl l \ s ∈ I := by
    intro s hs
    let G : Filter CantorSpace := F ⊓ 𝓟 sᶜ
    have hnot : ¬ IsNowhereMeagerFilter G := by
      intro hG
      have hEq : G = F := hmax G inf_le_left hG
      apply hs
      rw [hmemI, ← hEq]
      exact Filter.mem_inf_of_right (Filter.mem_principal_self sᶜ)
    unfold IsNowhereMeagerFilter at hnot
    push Not at hnot
    obtain ⟨w, hw, hwnm⟩ := hnot
    unfold IsNowhereMeager at hwnm
    push Not at hwnm
    obtain ⟨U, hU, hUne, hwU⟩ := hwnm
    rw [Filter.mem_inf_iff] at hw
    obtain ⟨t, ht, u, hu, rfl⟩ := hw
    have hsu : sᶜ ⊆ u := Filter.mem_principal.mp hu
    obtain ⟨l, hlU⟩ := exists_cyl_subset hU hUne
    refine ⟨l, ?_⟩
    have hMsub : (t ∩ sᶜ) ∩ cyl l ⊆ (t ∩ u) ∩ U := fun x ⟨⟨hxt, hxs⟩, hxl⟩ =>
      ⟨⟨hxt, hsu hxs⟩, hlU hxl⟩
    have hM : ((t ∩ sᶜ) ∩ cyl l) ∈ I := hI_meagre _ (hwU.mono hMsub)
    have htc : tᶜ ∈ I := by
      rw [hmemI, compl_compl]
      exact ht
    have hsub : cyl l \ s ⊆ tᶜ ∪ ((t ∩ sᶜ) ∩ cyl l) := by
      intro x ⟨hxl, hxs⟩
      by_cases hxt : x ∈ t
      · exact Or.inr ⟨⟨hxt, hxs⟩, hxl⟩
      · exact Or.inl hxt
    exact hI_down _ _ hsub (hI_union _ _ htc hM)
  have hI_atomless : ∀ s : Set CantorSpace, s ∉ I → ∃ t ⊆ s, t ∉ I ∧ s \ t ∉ I := by
    intro s hs
    obtain ⟨l, hl⟩ := hdense_cyl s hs
    let u₀ := cyl (l ++ [false])
    let u₁ := cyl (l ++ [true])
    refine ⟨s ∩ u₀, Set.inter_subset_left, ?_, ?_⟩
    · intro ht
      have hsub : u₀ ⊆ (s ∩ u₀) ∪ (cyl l \ s) := by
        intro x hx
        by_cases hxs : x ∈ s
        · exact Or.inl ⟨hxs, hx⟩
        · exact Or.inr ⟨cyl_append_subset l false hx, hxs⟩
      exact hcyl_not_I (l ++ [false]) (hI_down _ _ hsub (hI_union _ _ ht hl))
    · intro hst
      have hdisj := cyl_append_disjoint l
      have hsub : u₁ ⊆ (s \ (s ∩ u₀)) ∪ (cyl l \ s) := by
        intro x hx
        by_cases hxs : x ∈ s
        · refine Or.inl ⟨hxs, fun ⟨_, hx0⟩ => ?_⟩
          exact Set.disjoint_left.mp hdisj hx0 hx
        · exact Or.inr ⟨cyl_append_subset l true hx, hxs⟩
      exact hcyl_not_I (l ++ [true]) (hI_down _ _ hsub (hI_union _ _ hst hl))
  obtain ⟨e, he⟩ := exists_surjective_nat (List Bool)
  refine ⟨I, hI_univ, hI_down, hI_iUnion, hI_atomless, fun n => cyl (e n), ?_, ?_⟩
  · intro n
    exact hcyl_not_I (e n)
  · intro s hs
    obtain ⟨l, hl⟩ := hdense_cyl s hs
    obtain ⟨n, hn⟩ := he l
    exact ⟨n, by dsimp only; rw [hn]; exact hl⟩

end OMA.P_mo_396784_R1_H1

theorem OMA.solution : OMA.R_mo_396784_R1.H1 :=
  OMA.P_mo_396784_R1_H1.main_proof
