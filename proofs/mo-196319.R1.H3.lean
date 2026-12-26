import OMAReductions.R_mo_196319_R1

/-
Proof of `mo-196319.R1.H3`:
No pair `(T, Q)` of predicates on `Finset (Fin 10)` satisfies the six Borsuk-covering
combinatorial axioms with `∃ S, Q S`.

Proof outline:
1. Fix `S₀` with `Q S₀` (`|S₀| = 4`, `|S₀ᶜ| = 6`).
2. No 4-subset `K ⊆ S₀ᶜ` has all four of its 3-subsets in `T` (by Axioms 5 and 6 on `S₀`).
   Hence by Axiom 2, no `S` with `Q S` is contained in `S₀ᶜ`.
3. For each `x ∈ S₀`, Axiom 4 on `S₀ \ {x}` produces `v x ∈ S₀ᶜ` with `Q (insert (v x) (S₀ \ {x}))`.
4. For any 3-subset `U ⊆ S₀ᶜ` with `T U` and any `x ∈ S₀` with `Q (insert x U)`, we must have
   `v x ∈ U`: otherwise Axioms 2 and 5 imply all four 3-subsets of `insert (v x) U ⊆ S₀ᶜ` lie in `T`,
   contradicting (2).
5. By Axiom 4 and (2), every 3-subset `U ⊆ S₀ᶜ` with `T U` has at least two distinct `x ∈ S₀`
   with `Q (insert x U)`, hence `∑ u ∈ U, m u ≥ 2` where `m u = |{x ∈ S₀ | v x = u}|`.
6. Since `∑ u ∈ S₀ᶜ, m u = 4`, let `B = {u ∈ S₀ᶜ | 2 ≤ m u}` (`|B| ≤ 2`):
   - If `|B| = 2`: `m = 0` on `S₀ᶜ \ B` (card 4), while Axiom 6 allows only 2 elements `d ∈ S₀ᶜ \ B`
     with `T (insert d B)`; choosing `d ∈ S₀ᶜ \ B` with `¬ T (insert d B)`, Axiom 5 gives
     `T (S₀ᶜ \ insert d B)` with `m`-sum `0 < 2`, contradiction.
   - If `|B| ≤ 1`: `Z = {u ∈ S₀ᶜ | m u = 0}` has `|Z| ≥ 2`; picking distinct `a, b ∈ Z`, Axiom 6
     gives two distinct `w₁, w₂ ∈ S₀ᶜ \ {a, b}` with `T {a, b, wᵢ}`; at least one `w ∉ B` has
     `m w ≤ 1`, giving `m`-sum `≤ 1 < 2` on `{a, b, w}`, contradiction.
-/

-- Credit: @GusEllerm

namespace OMA.R_mo_196319_R1

open Finset
open scoped Classical

private lemma no_four_subset_all_T {T Q : Finset (Fin 10) → Prop}
    (h5 : ∀ S U, Q S → U ⊆ Sᶜ → U.card = 3 → (T U ↔ ¬ T (Sᶜ \ U)))
    (h6 : ∀ S P, Q S → P ⊆ Sᶜ → P.card = 2 →
      ((Sᶜ \ P).filter (fun w => T (insert w P))).card = 2)
    {S₀ K : Finset (Fin 10)} (hQ0 : Q S₀) (hS0 : S₀.card = 4)
    (hKsub : K ⊆ S₀ᶜ) (hKcard : K.card = 4)
    (hKall : ∀ U ⊆ K, U.card = 3 → T U) : False := by
  have hScard : S₀ᶜ.card = 6 := by
    rw [Finset.card_compl, Fintype.card_fin, hS0]
  have hdiff_card : (S₀ᶜ \ K).card = 2 := by
    rw [Finset.card_sdiff_of_subset hKsub, hScard, hKcard]
  obtain ⟨a, b, hab, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff_card
  have ha_mem : a ∈ S₀ᶜ \ K := by rw [hdiff_eq]; simp
  have hb_mem : b ∈ S₀ᶜ \ K := by rw [hdiff_eq]; simp
  have hnot_ext : ∀ P ⊆ K, P.card = 2 → ∀ w ∈ S₀ᶜ \ K, ¬ T (insert w P) := by
    intro P hPK hPcard w hw hTw
    have hKP_card : (K \ P).card = 2 := by
      rw [Finset.card_sdiff_of_subset hPK, hKcard, hPcard]
    have hsub_filt : insert w (K \ P) ⊆ (S₀ᶜ \ P).filter (fun u => T (insert u P)) := by
      intro u hu
      rw [Finset.mem_filter, Finset.mem_sdiff]
      rcases Finset.mem_insert.mp hu with rfl | huKP
      · exact ⟨⟨(Finset.mem_sdiff.mp hw).1, fun h => (Finset.mem_sdiff.mp hw).2 (hPK h)⟩, hTw⟩
      · have huK : u ∈ K := (Finset.mem_sdiff.mp huKP).1
        have huP : u ∉ P := (Finset.mem_sdiff.mp huKP).2
        refine ⟨⟨hKsub huK, huP⟩, hKall (insert u P) ?_ ?_⟩
        · exact Finset.insert_subset_iff.mpr ⟨huK, hPK⟩
        · rw [Finset.card_insert_of_notMem huP, hPcard]
    have hw_not_KP : w ∉ K \ P := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_sdiff.mp h).1
    have hcard_ge : 3 ≤ ((S₀ᶜ \ P).filter (fun u => T (insert u P))).card := by
      calc 3 = (insert w (K \ P)).card := by rw [Finset.card_insert_of_notMem hw_not_KP, hKP_card]
        _ ≤ ((S₀ᶜ \ P).filter (fun u => T (insert u P))).card := Finset.card_le_card hsub_filt
    have hcard_eq := h6 S₀ P hQ0 (hPK.trans hKsub) hPcard
    omega
  obtain ⟨P, hPK, hPcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ K.card by omega)
  have ha_not_P : a ∉ P := fun h => (Finset.mem_sdiff.mp ha_mem).2 (hPK h)
  have hU_sub : insert a P ⊆ S₀ᶜ :=
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ha_mem).1, hPK.trans hKsub⟩
  have hU_card : (insert a P).card = 3 := by
    rw [Finset.card_insert_of_notMem ha_not_P, hPcard]
  have hnotTa : ¬ T (insert a P) := hnot_ext P hPK hPcard a ha_mem
  have hTcomp : T (S₀ᶜ \ insert a P) := by
    have hiff := h5 S₀ (insert a P) hQ0 hU_sub hU_card
    tauto
  have hcomp_eq : S₀ᶜ \ insert a P = insert b (K \ P) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hzS, hznot⟩
      by_cases hzK : z ∈ K
      · right; exact ⟨hzK, fun hzP => hznot (Or.inr hzP)⟩
      · left
        have hzdiff : z ∈ S₀ᶜ \ K := Finset.mem_sdiff.mpr ⟨hzS, hzK⟩
        rw [hdiff_eq] at hzdiff
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzdiff
        rcases hzdiff with rfl | rfl
        · exact absurd (Or.inl rfl) hznot
        · rfl
    · rintro (rfl | ⟨hzK, hzP⟩)
      · refine ⟨(Finset.mem_sdiff.mp hb_mem).1, ?_⟩
        rintro (hba | hbP)
        · exact hab hba.symm
        · exact (Finset.mem_sdiff.mp hb_mem).2 (hPK hbP)
      · refine ⟨hKsub hzK, ?_⟩
        rintro (rfl | h)
        · exact (Finset.mem_sdiff.mp ha_mem).2 hzK
        · exact hzP h
  rw [hcomp_eq] at hTcomp
  have hKP_card : (K \ P).card = 2 := by
    rw [Finset.card_sdiff_of_subset hPK, hKcard, hPcard]
  exact hnot_ext (K \ P) Finset.sdiff_subset hKP_card b hb_mem hTcomp

end OMA.R_mo_196319_R1

theorem OMA.solution :
    OMA.R_mo_196319_R1.H3 := by
  open Finset OMA.R_mo_196319_R1 in
  open scoped Classical in
  rintro T Q ⟨h1, h2, h3, h4, h5, h6⟩ ⟨S₀, hQ0⟩
  have hS0_card : S₀.card = 4 := h1 S₀ hQ0
  have hSc_card : S₀ᶜ.card = 6 := by rw [Finset.card_compl, Fintype.card_fin, hS0_card]
  -- Step 1: No Q-quadruple is contained in S₀ᶜ
  have hno_sub : ∀ S, Q S → ¬ S ⊆ S₀ᶜ := fun S hQS hsub =>
    no_four_subset_all_T h5 h6 hQ0 hS0_card hsub (h1 S hQS) (fun U hUS hU => h2 S U hQS hUS hU)
  -- Step 2: For each x ∈ S₀, find v x ∈ S₀ᶜ with Q (insert (v x) (S₀.erase x))
  have hv_exists : ∀ x ∈ S₀, ∃ v ∈ S₀ᶜ, Q (insert v (S₀.erase x)) := by
    intro x hx
    have hU_sub : S₀.erase x ⊆ S₀ := Finset.erase_subset x S₀
    have hU_card : (S₀.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx, hS0_card]
    obtain ⟨S', hQS', hsub', hne'⟩ := h4 S₀ (S₀.erase x) hQ0 hU_sub hU_card
    have hdiff_card : (S' \ S₀.erase x).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub', h1 S' hQS', hU_card]
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hv_mem : v ∈ S' \ S₀.erase x := by rw [hv_eq]; simp
    have hvS' : v ∈ S' := (Finset.mem_sdiff.mp hv_mem).1
    have hv_not_er : v ∉ S₀.erase x := (Finset.mem_sdiff.mp hv_mem).2
    have hS'_eq : S' = insert v (S₀.erase x) := by
      ext z
      by_cases hz : z ∈ S₀.erase x
      · simp [hz, hsub' hz]
      · simp only [Finset.mem_insert, hz, or_false]
        constructor
        · intro hzS'
          have : z ∈ S' \ S₀.erase x := Finset.mem_sdiff.mpr ⟨hzS', hz⟩
          rw [hv_eq, Finset.mem_singleton] at this
          exact this
        · rintro rfl; exact hvS'
    have hv_not_S0 : v ∉ S₀ := by
      intro hvS0
      have hvx : v = x := by
        by_contra hne
        exact hv_not_er (Finset.mem_erase.mpr ⟨hne, hvS0⟩)
      subst hvx
      have : S' = S₀ := by rw [hS'_eq, Finset.insert_erase hx]
      exact hne' this
    refine ⟨v, Finset.mem_compl.mpr hv_not_S0, ?_⟩
    rwa [← hS'_eq]
  choose v hv_mem hv_Q using fun x : {x // x ∈ S₀} => hv_exists x.1 x.2
  let vf : Fin 10 → Fin 10 := fun x => if hx : x ∈ S₀ then v ⟨x, hx⟩ else 0
  have hvf_mem : ∀ x ∈ S₀, vf x ∈ S₀ᶜ := fun x hx => by simp [vf, hx, hv_mem]
  have hvf_Q : ∀ x ∈ S₀, Q (insert (vf x) (S₀.erase x)) := fun x hx => by simp [vf, hx, hv_Q]
  -- Step 3: If U ⊆ S₀ᶜ, |U| = 3, T U, x ∈ S₀, and Q (insert x U), then vf x ∈ U
  have hv_in_U : ∀ {U : Finset (Fin 10)} {x : Fin 10},
      U ⊆ S₀ᶜ → U.card = 3 → T U → x ∈ S₀ → Q (insert x U) → vf x ∈ U := by
    intro U x hUsub hUcard hTU hx hQxU
    by_contra hv_not_U
    let S' := insert (vf x) (S₀.erase x)
    have hQS' : Q S' := hvf_Q x hx
    have hv_not_S0 : vf x ∉ S₀ := Finset.mem_compl.mp (hvf_mem x hx)
    have hS'c_eq : S'ᶜ = insert x (S₀ᶜ.erase (vf x)) := by
      ext z
      simp only [Finset.mem_compl, S', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      by_cases hzx : z = x
      · subst hzx
        simp only [true_or, iff_true]
        exact ⟨fun h => hv_not_S0 (h ▸ hx), fun h => absurd rfl h⟩
      · simp only [hzx, false_or, ne_eq, not_false_eq_true, forall_true_left]
    -- Show all four 3-subsets of K = insert (vf x) U ⊆ S₀ᶜ are in T
    let K := insert (vf x) U
    have hKsub : K ⊆ S₀ᶜ := Finset.insert_subset_iff.mpr ⟨hvf_mem x hx, hUsub⟩
    have hKcard : K.card = 4 := by rw [Finset.card_insert_of_notMem hv_not_U, hUcard]
    refine no_four_subset_all_T h5 h6 hQ0 hS0_card hKsub hKcard ?_
    intro W hWK hWcard
    by_cases hvW : vf x ∈ W
    · let P := W.erase (vf x)
      have hPU : P ⊆ U := by
        intro z hz
        have hzK := hWK (Finset.mem_of_mem_erase hz)
        rcases Finset.mem_insert.mp hzK with rfl | hzU
        · exact absurd (Finset.ne_of_mem_erase hz) (by simp)
        · exact hzU
      have hPcard : P.card = 2 := by rw [Finset.card_erase_of_mem hvW, hWcard]
      have hx_not_P : x ∉ P := fun h => (Finset.mem_compl.mp (hUsub (hPU h))) hx
      have hTxP : T (insert x P) := by
        refine h2 (insert x U) (insert x P) hQxU (Finset.insert_subset_insert x hPU) ?_
        rw [Finset.card_insert_of_notMem hx_not_P, hPcard]
      have hxP_sub_S'c : insert x P ⊆ S'ᶜ := by
        rw [hS'c_eq]
        refine Finset.insert_subset_insert x fun z hz => ?_
        exact Finset.mem_erase.mpr ⟨fun h => hv_not_U (h ▸ hPU hz), hUsub (hPU hz)⟩
      have hxP_card : (insert x P).card = 3 := by
        rw [Finset.card_insert_of_notMem hx_not_P, hPcard]
      have hnotTcomp : ¬ T (S'ᶜ \ insert x P) := (h5 S' (insert x P) hQS' hxP_sub_S'c hxP_card).mp hTxP
      -- Note S'ᶜ \ insert x P = S₀ᶜ \ insert (vf x) P = S₀ᶜ \ W
      have hW_eq : insert (vf x) P = W := Finset.insert_erase hvW
      have hcomp_eq : S'ᶜ \ insert x P = S₀ᶜ \ W := by
        rw [hS'c_eq, ← hW_eq]
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        constructor
        · rintro ⟨rfl | ⟨hzne, hzSc⟩, hzx, hzP⟩
          · exact absurd rfl hzx
          · exact ⟨hzSc, hzne, hzP⟩
        · rintro ⟨hzSc, hzne, hzP⟩
          refine ⟨Or.inr ⟨hzne, hzSc⟩, ?_, hzP⟩
          rintro rfl
          exact (Finset.mem_compl.mp hzSc) hx
      rw [hcomp_eq] at hnotTcomp
      exact (h5 S₀ W hQ0 (hWK.trans hKsub) hWcard).mpr hnotTcomp
    · have hWU : W ⊆ U := fun z hz => by
        rcases Finset.mem_insert.mp (hWK hz) with rfl | hzU
        · exact absurd hz hvW
        · exact hzU
      have hWeq : W = U := Finset.eq_of_subset_of_card_le hWU (by omega)
      rwa [hWeq]
  -- Step 4: Every U ⊆ S₀ᶜ with |U| = 3 and T U has at least two x ∈ S₀ with vf x ∈ U
  let m : Fin 10 → ℕ := fun u => (S₀.filter fun x => vf x = u).card
  have hsum_m : ∑ u ∈ S₀ᶜ, m u = 4 := by
    have hmaps : ∀ x ∈ S₀, vf x ∈ S₀ᶜ := hvf_mem
    have hfib := Finset.sum_card_fiberwise_eq_card_filter S₀ S₀ᶜ vf
    have hfilt : (S₀.filter fun x => vf x ∈ S₀ᶜ) = S₀ :=
      Finset.filter_true_of_mem hmaps
    rw [hfilt, hS0_card] at hfib
    exact hfib
  have hU_ge_two : ∀ U ⊆ S₀ᶜ, U.card = 3 → T U → 2 ≤ ∑ u ∈ U, m u := by
    intro U hUsub hUcard hTU
    obtain ⟨S₁, hQS₁, hUS₁⟩ := h3 U hTU
    obtain ⟨S₂, hQS₂, hUS₂, hS₂ne⟩ := h4 S₁ U hQS₁ hUS₁ hUcard
    have hfind : ∀ S, Q S → U ⊆ S → ∃ x ∈ S₀, S = insert x U := by
      intro S hQS hUS
      have hnot_sub : ¬ S ⊆ S₀ᶜ := hno_sub S hQS
      obtain ⟨x, hxS, hxnot⟩ := Finset.not_subset.mp hnot_sub
      have hxS0 : x ∈ S₀ := by simpa using hxnot
      have hx_not_U : x ∉ U := fun h => hxnot (hUsub h)
      have hins_sub : insert x U ⊆ S := Finset.insert_subset_iff.mpr ⟨hxS, hUS⟩
      have hins_card : (insert x U).card = 4 := by rw [Finset.card_insert_of_notMem hx_not_U, hUcard]
      exact ⟨x, hxS0, (Finset.eq_of_subset_of_card_le hins_sub (by rw [h1 S hQS, hins_card])).symm⟩
    obtain ⟨x₁, hx₁, rfl⟩ := hfind S₁ hQS₁ hUS₁
    obtain ⟨x₂, hx₂, rfl⟩ := hfind S₂ hQS₂ hUS₂
    have hxne : x₁ ≠ x₂ := fun h => hS₂ne (by rw [h])
    have hv₁ : vf x₁ ∈ U := hv_in_U hUsub hUcard hTU hx₁ hQS₁
    have hv₂ : vf x₂ ∈ U := hv_in_U hUsub hUcard hTU hx₂ hQS₂
    have hsub_fib : ({x₁, x₂} : Finset (Fin 10)) ⊆ S₀.filter (fun x => vf x ∈ U) := by
      intro x hx
      rw [Finset.mem_filter]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨hx₁, hv₁⟩
      · rw [Finset.mem_singleton.mp hx']; exact ⟨hx₂, hv₂⟩
    have hfib_U := Finset.sum_card_fiberwise_eq_card_filter S₀ U vf
    rw [hfib_U]
    calc 2 = ({x₁, x₂} : Finset (Fin 10)).card := (Finset.card_pair hxne).symm
      _ ≤ (S₀.filter fun x => vf x ∈ U).card := Finset.card_le_card hsub_fib
  -- Step 5: Split on B = {u ∈ S₀ᶜ | 2 ≤ m u}
  let B : Finset (Fin 10) := S₀ᶜ.filter fun u => 2 ≤ m u
  have hB_card_le : B.card ≤ 2 := by
    have hle : 2 * B.card ≤ ∑ u ∈ B, m u := by
      calc 2 * B.card = ∑ _u ∈ B, 2 := by simp [Finset.sum_const, mul_comm]
        _ ≤ ∑ u ∈ B, m u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
    have hle2 : ∑ u ∈ B, m u ≤ ∑ u ∈ S₀ᶜ, m u :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  by_cases hB2 : B.card = 2
  · -- Case A: |B| = 2, so m = 0 outside B
    have hm_zero_out : ∀ u ∈ S₀ᶜ \ B, m u = 0 := by
      have hge4 : 4 ≤ ∑ u ∈ B, m u := by
        calc 4 = ∑ _u ∈ B, 2 := by simp [Finset.sum_const, hB2]
          _ ≤ ∑ u ∈ B, m u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
      have hsplit : ∑ u ∈ S₀ᶜ \ B, m u + ∑ u ∈ B, m u = ∑ u ∈ S₀ᶜ, m u :=
        Finset.sum_sdiff (Finset.filter_subset _ _)
      have hout0 : ∑ u ∈ S₀ᶜ \ B, m u = 0 := by omega
      intro u hu
      exact Finset.sum_eq_zero_iff.mp hout0 u hu
    have hdiff_card : (S₀ᶜ \ B).card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hSc_card, hB2]
    have hfilt_card : ((S₀ᶜ \ B).filter fun d => T (insert d B)).card = 2 :=
      h6 S₀ B hQ0 (Finset.filter_subset _ _) hB2
    have hrem_pos : 0 < ((S₀ᶜ \ B).filter fun d => ¬ T (insert d B)).card := by
      have hdisj : Disjoint ((S₀ᶜ \ B).filter fun d => T (insert d B))
          ((S₀ᶜ \ B).filter fun d => ¬ T (insert d B)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : ((S₀ᶜ \ B).filter fun d => T (insert d B)) ∪
          ((S₀ᶜ \ B).filter fun d => ¬ T (insert d B)) = S₀ᶜ \ B := by
        ext d; simp; tauto
      have hsum_c : ((S₀ᶜ \ B).filter fun d => T (insert d B)).card +
          ((S₀ᶜ \ B).filter fun d => ¬ T (insert d B)).card = (S₀ᶜ \ B).card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hrem_pos
    have hd_mem : d ∈ S₀ᶜ \ B := (Finset.mem_filter.mp hd).1
    have hd_notT : ¬ T (insert d B) := (Finset.mem_filter.mp hd).2
    have hdB_sub : insert d B ⊆ S₀ᶜ :=
      Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hd_mem).1, Finset.filter_subset _ _⟩
    have hdB_card : (insert d B).card = 3 := by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hd_mem).2, hB2]
    have hTU : T (S₀ᶜ \ insert d B) := by
      have hiff := h5 S₀ (insert d B) hQ0 hdB_sub hdB_card
      tauto
    have hU_card : (S₀ᶜ \ insert d B).card = 3 := by
      rw [Finset.card_sdiff_of_subset hdB_sub, hSc_card, hdB_card]
    have hge2 := hU_ge_two (S₀ᶜ \ insert d B) Finset.sdiff_subset hU_card hTU
    have hzero : ∑ u ∈ S₀ᶜ \ insert d B, m u = 0 := by
      refine Finset.sum_eq_zero fun u hu => hm_zero_out u ?_
      rw [Finset.mem_sdiff] at hu ⊢
      exact ⟨hu.1, fun huB => hu.2 (Finset.mem_insert_of_mem huB)⟩
    omega
  · -- Case B: |B| ≤ 1
    have hB_le1 : B.card ≤ 1 := by omega
    let Z : Finset (Fin 10) := S₀ᶜ.filter fun u => m u = 0
    have hZ_ge2 : 2 ≤ Z.card := by
      let P := S₀ᶜ.filter fun u => 0 < m u
      have hP_le4 : P.card ≤ 4 := by
        have h1 : P.card ≤ ∑ u ∈ P, m u := by
          calc P.card = ∑ _u ∈ P, 1 := by simp
            _ ≤ ∑ u ∈ P, m u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
        have h2 : ∑ u ∈ P, m u ≤ ∑ u ∈ S₀ᶜ, m u :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        omega
      have hdisj : Disjoint Z P :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hunion : Z ∪ P = S₀ᶜ := by
        ext u
        simp only [Finset.mem_union, Z, P, Finset.mem_filter]
        by_cases h : u ∈ S₀ᶜ <;> simp [h]
        omega
      have hsum_c : Z.card + P.card = S₀ᶜ.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hSc_card] at hsum_c
      omega
    obtain ⟨P, hPZ, hPcard⟩ := Finset.exists_subset_card_eq hZ_ge2
    have hPsub : P ⊆ S₀ᶜ := hPZ.trans (Finset.filter_subset _ _)
    have hfilt_card : ((S₀ᶜ \ P).filter fun w => T (insert w P)).card = 2 :=
      h6 S₀ P hQ0 hPsub hPcard
    have hnot_sub_B : ¬ ((S₀ᶜ \ P).filter fun w => T (insert w P)) ⊆ B := fun hsub => by
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, hw_filt, hw_notB⟩ := Finset.not_subset.mp hnot_sub_B
    have hw_sdiff : w ∈ S₀ᶜ \ P := (Finset.mem_filter.mp hw_filt).1
    have hw_T : T (insert w P) := (Finset.mem_filter.mp hw_filt).2
    have hw_Sc : w ∈ S₀ᶜ := (Finset.mem_sdiff.mp hw_sdiff).1
    have hw_notP : w ∉ P := (Finset.mem_sdiff.mp hw_sdiff).2
    have hmw_le1 : m w ≤ 1 := by
      have : ¬ 2 ≤ m w := fun h => hw_notB (Finset.mem_filter.mpr ⟨hw_Sc, h⟩)
      omega
    have hU_sub : insert w P ⊆ S₀ᶜ := Finset.insert_subset_iff.mpr ⟨hw_Sc, hPsub⟩
    have hU_card : (insert w P).card = 3 := by rw [Finset.card_insert_of_notMem hw_notP, hPcard]
    have hge2 := hU_ge_two (insert w P) hU_sub hU_card hw_T
    have hsum_P : ∑ u ∈ P, m u = 0 :=
      Finset.sum_eq_zero fun u hu => (Finset.mem_filter.mp (hPZ hu)).2
    rw [Finset.sum_insert hw_notP, hsum_P, add_zero] at hge2
    omega
