import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H3_R1_H1

private def zsmulIdeal {R : Type*} [Ring R] (c : ℤ) (B : Ideal R) : Ideal R where
  carrier := {x : R | ∃ b ∈ B, x = c • b}
  add_mem' := by
    rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
    exact ⟨b₁ + b₂, B.add_mem hb₁ hb₂, (smul_add c b₁ b₂).symm⟩
  zero_mem' := ⟨0, B.zero_mem, (smul_zero c).symm⟩
  smul_mem' := by
    rintro r _ ⟨b, hb, rfl⟩
    refine ⟨r * b, B.mul_mem_left r hb, ?_⟩
    change r * (c • b) = c • (r * b)
    exact mul_smul_comm c r b

private lemma zsmulIdeal_le {R : Type*} [Ring R] (c : ℤ) (B : Ideal R) :
    zsmulIdeal c B ≤ B := by
  rintro _ ⟨b, hb, rfl⟩
  rw [zsmul_eq_mul]
  exact B.mul_mem_left (c : R) hb

private lemma monotone_of_step {α : Type*} [Preorder α] {f : ℕ → α}
    (hf : ∀ n, f n ≤ f (n + 1)) : Monotone f := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hf _)

private def cumProd (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => cumProd m k * m k

private lemma cumProd_ne_zero {m : ℕ → ℕ} (hm : ∀ k, m k ≠ 0) :
    ∀ k, cumProd m k ≠ 0
  | 0 => Nat.one_ne_zero
  | k + 1 => Nat.mul_ne_zero (cumProd_ne_zero hm k) (hm k)

private lemma cumProd_dvd_of_le (m : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    cumProd m a ∣ cumProd m b := by
  induction hab with
  | refl => exact dvd_refl _
  | step _ ih => exact ih.trans (dvd_mul_right _ _)

private lemma exists_ne_zero_not_mem_add_zsmul {E : Type*} [AddCommGroup E]
    (U V : Submodule ℤ E) (hnot : ¬ V ≤ U) :
    ∀ (s : Finset E), (∀ x ∈ s, x ∈ V) →
      V ≤ U ⊔ Submodule.span ℤ (s : Set E) →
      ∃ m : ℕ, m ≠ 0 ∧ ∃ x ∈ V, ∀ u ∈ U, ∀ v ∈ V, x ≠ u + (m : ℤ) • v := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hsV hspan
    by_cases hs : s = ∅
    · subst hs
      exfalso
      apply hnot
      simpa using hspan
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      let s' := s.erase a
      have hs'lt : s' ⊂ s := Finset.erase_ssubset ha
      by_cases hspan' : V ≤ U ⊔ Submodule.span ℤ (s' : Set E)
      · exact ih s' hs'lt (fun x hx => hsV x (Finset.mem_of_mem_erase hx)) hspan'
      · let W : Submodule ℤ E := U ⊔ Submodule.span ℤ (s' : Set E)
        have hUW : U ≤ W := le_sup_left
        have haV : a ∈ V := hsV a ha
        have hV_le : V ≤ W ⊔ Submodule.span ℤ ({a} : Set E) := by
          have hs_eq : (s : Set E) = ({a} : Set E) ∪ (s' : Set E) := by
            ext x
            by_cases hxa : x = a
            · subst hxa
              simp [ha]
            · simp [s', hxa]
          calc
            V ≤ U ⊔ Submodule.span ℤ (s : Set E) := hspan
            _ = U ⊔ (Submodule.span ℤ ({a} : Set E) ⊔ Submodule.span ℤ (s' : Set E)) := by
              rw [hs_eq, Submodule.span_union]
            _ = W ⊔ Submodule.span ℤ ({a} : Set E) := by
              rw [sup_comm (Submodule.span ℤ ({a} : Set E)), ← sup_assoc]
        have haW : a ∉ W := by
          intro hmem
          apply hspan'
          refine hV_le.trans ?_
          refine sup_le le_rfl ?_
          rw [Submodule.span_singleton_le_iff_mem]
          exact hmem
        have hdecomp : ∀ v ∈ V, ∃ w ∈ W, ∃ k : ℤ, v = w + k • a := by
          intro v hv
          have hv' : v ∈ W ⊔ Submodule.span ℤ ({a} : Set E) := hV_le hv
          rcases Submodule.mem_sup.mp hv' with ⟨w, hw, z, hz, rfl⟩
          rcases Submodule.mem_span_singleton.mp hz with ⟨k, rfl⟩
          exact ⟨w, hw, k, rfl⟩
        by_cases htor : ∃ m : ℕ, m ≠ 0 ∧ (m : ℤ) • a ∈ W
        · rcases htor with ⟨m, hm, hma⟩
          refine ⟨m, hm, a, haV, ?_⟩
          intro u hu v hv heq
          rcases hdecomp v hv with ⟨w, hw, k, rfl⟩
          apply haW
          have hmem : u + (m : ℤ) • w + k • ((m : ℤ) • a) ∈ W :=
            W.add_mem (W.add_mem (hUW hu) (W.smul_mem (m : ℤ) hw)) (W.smul_mem k hma)
          have hrew : u + (m : ℤ) • (w + k • a) = u + (m : ℤ) • w + k • ((m : ℤ) • a) := by
            rw [smul_add, smul_comm, add_assoc]
          rw [heq, hrew]
          exact hmem
        · push Not at htor
          refine ⟨2, by omega, a, haV, ?_⟩
          intro u hu v hv heq
          rcases hdecomp v hv with ⟨w, hw, k, rfl⟩
          have hsub : (1 - 2 * k) • a = u + (2 : ℤ) • w := by
            rw [sub_smul, one_smul, mul_smul]
            have h1 : a = u + (2 : ℤ) • w + (2 : ℤ) • (k • a) := by
              simpa [smul_add, add_assoc] using heq
            exact sub_eq_of_eq_add h1
          have hmem : (1 - 2 * k) • a ∈ W := by
            rw [hsub]
            exact W.add_mem (hUW hu) (W.smul_mem 2 hw)
          have hne : (1 - 2 * k : ℤ) ≠ 0 := by omega
          have hnat_ne : (1 - 2 * k).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne
          have hnat_mem : ((1 - 2 * k).natAbs : ℤ) • a ∈ W := by
            rcases Int.natAbs_eq (1 - 2 * k) with hpos | hneg
            · rw [← hpos]; exact hmem
            · have hneg' : ((1 - 2 * k).natAbs : ℤ) = -(1 - 2 * k) := by omega
              rw [hneg', neg_smul]
              exact W.neg_mem hmem
          exact htor (1 - 2 * k).natAbs hnat_ne hnat_mem

end OMA.P_mo_474516_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1.H1 := by
  intro G _ hcoinv J hJ_mono hJ_sat
  classical
  let R := MonoidAlgebra ℤ G
  let I : Ideal R :=
    Ideal.span {z : R | ∃ g : G, z = MonoidAlgebra.single g (1 : ℤ) - 1}
  have hJ_mon : Monotone J := OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.monotone_of_step hJ_mono
  by_contra hnot
  push Not at hnot
  let idx : ℕ → ℕ := Nat.rec
    (Classical.choose (hnot 0))
    (fun _ prev => Classical.choose (hnot (prev + 1)))
  have hidx_not : ∀ k, ¬ J (idx k + 1) ≤ J (idx k) ⊔ (I * J (idx k + 1)) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hnot 0)).2
    | succ k => exact (Classical.choose_spec (hnot (idx k + 1))).2
  have hidx_step : ∀ k, idx k + 1 ≤ idx (k + 1) := by
    intro k
    exact (Classical.choose_spec (hnot (idx k + 1))).1
  let A : ℕ → Ideal R := fun k => J (idx k)
  let B : ℕ → Ideal R := fun k => J (idx k + 1)
  have hAB : ∀ k, A k ≤ B k := fun k => hJ_mono (idx k)
  have hBA : ∀ k, B k ≤ A (k + 1) := fun k => hJ_mon (hidx_step k)
  have hB_mon : Monotone B :=
    OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.monotone_of_step fun k => (hBA k).trans (hAB (k + 1))
  have hA_sat : ∀ k (m : ℕ), m ≠ 0 → ∀ x : R, (m : ℤ) • x ∈ A k → x ∈ A k :=
    fun k => hJ_sat (idx k)
  have hB_sat : ∀ k (m : ℕ), m ≠ 0 → ∀ x : R, (m : ℤ) • x ∈ B k → x ∈ B k :=
    fun k => hJ_sat (idx k + 1)
  have hm_ex : ∀ k, ∃ m : ℕ, m ≠ 0 ∧ ∃ x ∈ B k,
      ∀ u ∈ A k ⊔ (I * B k), ∀ v ∈ B k, x ≠ u + (m : ℤ) • v := by
    intro k
    rcases hcoinv (B k) with ⟨s, hsB, hs_gen⟩
    have hnotk : ¬ (B k).restrictScalars ℤ ≤ (A k ⊔ (I * B k)).restrictScalars ℤ := by
      intro hle
      exact hidx_not k fun x hx => hle hx
    have hspank : (B k).restrictScalars ℤ ≤
        (A k ⊔ (I * B k)).restrictScalars ℤ ⊔ Submodule.span ℤ (s : Set R) := by
      intro x hx
      rcases hs_gen x hx with ⟨y, hy, hxy⟩
      have hxy' : x - y ∈ (A k ⊔ (I * B k)).restrictScalars ℤ :=
        Submodule.mem_sup_right hxy
      have hsum : (x - y) + y ∈
          (A k ⊔ (I * B k)).restrictScalars ℤ ⊔ Submodule.span ℤ (s : Set R) :=
        Submodule.add_mem_sup hxy' hy
      simpa using hsum
    exact OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.exists_ne_zero_not_mem_add_zsmul
      ((A k ⊔ (I * B k)).restrictScalars ℤ) ((B k).restrictScalars ℤ)
      hnotk s hsB hspank
  choose m hm_ne hm_wit using hm_ex
  let q : ℕ → ℕ := OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.cumProd m
  have hq_ne : ∀ k, q k ≠ 0 := OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.cumProd_ne_zero hm_ne
  let L : Ideal R := ⨆ k : ℕ, OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.zsmulIdeal (q k : ℤ) (B k)
  rcases hcoinv L with ⟨s, hsL, hs_gen⟩
  have hL_le : L ≤ ⨆ k : ℕ, B k :=
    iSup_le fun k =>
      (OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.zsmulIdeal_le (q k : ℤ) (B k)).trans (le_iSup B k)
  have hmem_B : ∀ x ∈ L, ∃ k : ℕ, x ∈ B k := by
    intro x hx
    exact (Submodule.mem_iSup_of_directed B hB_mon.directed_le).mp (hL_le hx)
  let f : R → ℕ := fun x => if hx : x ∈ L then Classical.choose (hmem_B x hx) else 0
  let K : ℕ := s.sup f
  have hs_in_A : ∀ x ∈ s, x ∈ A (K + 1) := by
    intro x hx
    have hxL : x ∈ L := hsL x hx
    have hxf : x ∈ B (f x) := by
      simpa [f, hxL] using Classical.choose_spec (hmem_B x hxL)
    have hle : f x ≤ K := Finset.le_sup (f := f) hx
    exact hBA K (hB_mon hle hxf)
  have hspan_s : Submodule.span ℤ (s : Set R) ≤ (A (K + 1)).restrictScalars ℤ := by
    rw [Submodule.span_le]
    intro x hx
    exact hs_in_A x hx
  let T : Ideal R :=
    A (K + 1) ⊔
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.zsmulIdeal (q (K + 1) : ℤ) (I * B (K + 1)) ⊔
      OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.zsmulIdeal ((q (K + 1) * m (K + 1) : ℕ) : ℤ) ⊤
  have hIL : I * L ≤ T := by
    change I * (⨆ k : ℕ, OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.zsmulIdeal (q k : ℤ) (B k)) ≤ T
    rw [Ideal.mul_iSup]
    refine iSup_le fun k => ?_
    rw [Ideal.mul_le]
    rintro a ha _ ⟨b, hb, rfl⟩
    have hmul : a * ((q k : ℤ) • b) = (q k : ℤ) • (a * b) := mul_smul_comm (q k : ℤ) a b
    rw [hmul]
    by_cases hk1 : k ≤ K
    · have hab : a * b ∈ A (K + 1) := hBA K (hB_mon hk1 ((B k).mul_mem_left a hb))
      have hqab : (q k : ℤ) • (a * b) ∈ A (K + 1) := by
        rw [zsmul_eq_mul]
        exact (A (K + 1)).mul_mem_left ((q k : ℤ) : R) hab
      exact Submodule.mem_sup_left (Submodule.mem_sup_left hqab)
    · by_cases hk2 : k = K + 1
      · subst hk2
        have hab : a * b ∈ I * B (K + 1) := Ideal.mul_mem_mul ha hb
        exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨a * b, hab, rfl⟩)
      · have hk3 : K + 2 ≤ k := by omega
        have hdvd : q (K + 2) ∣ q k :=
          OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.cumProd_dvd_of_le m hk3
        rcases hdvd with ⟨d, hd⟩
        have hq_eq : q k = (q (K + 1) * m (K + 1)) * d := hd
        refine Submodule.mem_sup_right ⟨(d : ℤ) • (a * b), trivial, ?_⟩
        rw [hq_eq, Nat.cast_mul, mul_smul]
  rcases hm_wit (K + 1) with ⟨x, hxB, hx_not⟩
  have hqx_L : (q (K + 1) : ℤ) • x ∈ L :=
    le_iSup (fun k => OMA.P_mo_474516_R1_H3_R1_H3_R1_H1.zsmulIdeal (q k : ℤ) (B k)) (K + 1)
      ⟨x, hxB, rfl⟩
  rcases hs_gen ((q (K + 1) : ℤ) • x) hqx_L with ⟨y, hy_span, hxy_IL⟩
  have hyA : y ∈ A (K + 1) := hspan_s hy_span
  have hxy_T : (q (K + 1) : ℤ) • x - y ∈ T := hIL hxy_IL
  have hy_T : y ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_left hyA)
  have hqx_T : (q (K + 1) : ℤ) • x ∈ T := by
    have hsum := T.add_mem hxy_T hy_T
    simpa using hsum
  rcases Submodule.mem_sup.mp hqx_T with ⟨z₁, hz₁, z₂, hz₂, hsum1⟩
  rcases Submodule.mem_sup.mp hz₁ with ⟨a, haA, z₃, hz₃, hsum2⟩
  rcases hz₃ with ⟨c, hcIB, rfl⟩
  rcases hz₂ with ⟨r, -, rfl⟩
  have hsum : a + (q (K + 1) : ℤ) • c + ((q (K + 1) * m (K + 1) : ℕ) : ℤ) • r =
      (q (K + 1) : ℤ) • x := by
    rw [← hsum1, ← hsum2]
  have ha_eq : (q (K + 1) : ℤ) • (x - c - (m (K + 1) : ℤ) • r) = a := by
    rw [smul_sub, smul_sub, ← mul_smul, ← Nat.cast_mul]
    rw [← hsum]
    abel
  have ha'_mem : x - c - (m (K + 1) : ℤ) • r ∈ A (K + 1) :=
    hA_sat (K + 1) (q (K + 1)) (hq_ne (K + 1)) _ (ha_eq.symm ▸ haA)
  have hmr_eq : (m (K + 1) : ℤ) • r = x - c - (x - c - (m (K + 1) : ℤ) • r) := by
    abel
  have hmr_mem : (m (K + 1) : ℤ) • r ∈ B (K + 1) := by
    rw [hmr_eq]
    exact (B (K + 1)).sub_mem
      ((B (K + 1)).sub_mem hxB (Ideal.mul_le_right hcIB))
      (hAB (K + 1) ha'_mem)
  have hr_mem : r ∈ B (K + 1) :=
    hB_sat (K + 1) (m (K + 1)) (hm_ne (K + 1)) r hmr_mem
  have hu_mem : (x - c - (m (K + 1) : ℤ) • r) + c ∈ A (K + 1) ⊔ (I * B (K + 1)) :=
    Submodule.add_mem_sup ha'_mem hcIB
  have hx_eq : x = ((x - c - (m (K + 1) : ℤ) • r) + c) + (m (K + 1) : ℤ) • r := by
    abel
  exact hx_not _ hu_mem r hr_mem hx_eq
