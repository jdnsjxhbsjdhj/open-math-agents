import OMAReductions.R_mo_289562_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_289562

namespace OMA.P_mo_289562_R1_H2_R1_H2

private lemma hasKrullDevLe_of_orderMap {L₁ L₂ : Type} [PartialOrder L₁] [PartialOrder L₂] :
    ∀ (k : ℕ) {S₁ : Set L₁} {S₂ : Set L₂} (f : L₁ → L₂),
      (∀ x ∈ S₁, f x ∈ S₂) →
      (∀ x ∈ S₁, ∀ y ∈ S₁, f x ≤ f y ↔ x ≤ y) →
      HasKrullDevLe k S₂ → HasKrullDevLe k S₁
  | 0, _, _, f, hmem, hiff, hS₂ => fun a ha hanti => by
      have hb_mem : ∀ i, f (a i) ∈ _ := fun i => hmem (a i) (ha i)
      have hb_anti : ∀ i, f (a (i + 1)) ≤ f (a i) :=
        fun i => (hiff _ (ha (i + 1)) _ (ha i)).mpr (hanti i)
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) hb_mem hb_anti
      refine ⟨N, fun i hi => le_antisymm (hanti i) ?_⟩
      exact (hiff _ (ha i) _ (ha (i + 1))).mp (le_of_eq (hN i hi).symm)
  | k + 1, _, _, f, hmem, hiff, hS₂ => fun a ha hanti => by
      have hb_mem : ∀ i, f (a i) ∈ _ := fun i => hmem (a i) (ha i)
      have hb_anti : ∀ i, f (a (i + 1)) ≤ f (a i) :=
        fun i => (hiff _ (ha (i + 1)) _ (ha i)).mpr (hanti i)
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) hb_mem hb_anti
      refine ⟨N, fun i hi => ?_⟩
      refine hasKrullDevLe_of_orderMap k f ?_ ?_ (hN i hi)
      · rintro x ⟨hxS, hlo, hhi⟩
        exact ⟨hmem x hxS,
          (hiff _ (ha (i + 1)) _ hxS).mpr hlo,
          (hiff _ hxS _ (ha i)).mpr hhi⟩
      · intro x hx y hy
        exact hiff x hx.1 y hy.1

private lemma eventually_essential_above {R : Type} [Ring R] [IsNoetherianRing R]
    (P : Submodule R R) (a : ℕ → Submodule R R)
    (hPa : ∀ i, P ≤ a i) (ha : ∀ i, a (i + 1) ≤ a i) :
    ∃ N, ∀ i, N ≤ i → ∀ c : Submodule R R, P ≤ c → c ≤ a i → c ⊓ a (i + 1) = P → c = P := by
  have ha_anti : Antitone a := antitone_nat_of_succ_le ha
  by_contra h
  push Not at h
  have step : ∀ n : ℕ, ∃ p : ℕ × Submodule R R,
      n ≤ p.1 ∧ P ≤ p.2 ∧ p.2 ≤ a p.1 ∧ p.2 ⊓ a (p.1 + 1) = P ∧ p.2 ≠ P := fun n => by
    obtain ⟨i, hi, c, hPc, hca, hci, hcP⟩ := h n
    exact ⟨⟨i, c⟩, hi, hPc, hca, hci, hcP⟩
  choose f hf_ge hf_P hf_le hf_inf hf_ne using step
  let g : ℕ → ℕ × Submodule R R := Nat.rec (f 0) (fun _ p => f (p.1 + 1))
  let idx : ℕ → ℕ := fun k => (g k).1
  let c : ℕ → Submodule R R := fun k => (g k).2
  have hidx_step : ∀ k, idx k + 1 ≤ idx (k + 1) := fun k => hf_ge ((g k).1 + 1)
  have hc_P : ∀ k, P ≤ c k := fun k => by
    cases k with
    | zero => exact hf_P 0
    | succ k => exact hf_P ((g k).1 + 1)
  have hc_le : ∀ k, c k ≤ a (idx k) := fun k => by
    cases k with
    | zero => exact hf_le 0
    | succ k => exact hf_le ((g k).1 + 1)
  have hc_inf : ∀ k, c k ⊓ a (idx k + 1) = P := fun k => by
    cases k with
    | zero => exact hf_inf 0
    | succ k => exact hf_inf ((g k).1 + 1)
  have hc_ne : ∀ k, c k ≠ P := fun k => by
    cases k with
    | zero => exact hf_ne 0
    | succ k => exact hf_ne ((g k).1 + 1)
  let d : ℕ → Submodule R R := Nat.rec P (fun k dk => dk ⊔ c k)
  have hd_mono : Monotone d := monotone_nat_of_le_succ fun k => le_sup_left
  have hd_P : ∀ k, P ≤ d k := fun k => hd_mono (Nat.zero_le k)
  have hd_inf : ∀ k, d k ⊓ a (idx k) = P := by
    intro k
    induction k with
    | zero => exact inf_eq_left.mpr (hPa (idx 0))
    | succ k ih =>
      apply le_antisymm _ (le_inf (hd_P (k + 1)) (hPa (idx (k + 1))))
      rintro x ⟨hx_d, hx_a⟩
      rcases Submodule.mem_sup.mp hx_d with ⟨u, hu, v, hv, rfl⟩
      have ha_step : a (idx (k + 1)) ≤ a (idx k + 1) := ha_anti (hidx_step k)
      have ha_step' : a (idx (k + 1)) ≤ a (idx k) := ha_step.trans (ha (idx k))
      have hu_a : u ∈ a (idx k) := by
        have hv_a : v ∈ a (idx k) := hc_le k hv
        have hxa : u + v ∈ a (idx k) := ha_step' hx_a
        simpa using (a (idx k)).sub_mem hxa hv_a
      have hu_P : u ∈ P := by
        have : u ∈ d k ⊓ a (idx k) := ⟨hu, hu_a⟩
        rwa [ih] at this
      have hv_a1 : v ∈ a (idx k + 1) := by
        have hu_a1 : u ∈ a (idx k + 1) := hPa (idx k + 1) hu_P
        have hxa1 : u + v ∈ a (idx k + 1) := ha_step hx_a
        simpa using (a (idx k + 1)).sub_mem hxa1 hu_a1
      have hv_P : v ∈ P := by
        have : v ∈ c k ⊓ a (idx k + 1) := ⟨hv, hv_a1⟩
        rwa [hc_inf k] at this
      exact P.add_mem hu_P hv_P
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨d, hd_mono⟩
  have hdN : d (N + 1) = d N := (hN (N + 1) (Nat.le_succ N)).symm.trans (hN N le_rfl)
  have hcN_le : c N ≤ d N := hdN ▸ (le_sup_right : c N ≤ d N ⊔ c N)
  have hcN_eq : c N = P :=
    le_antisymm (by rw [← hd_inf N]; exact le_inf hcN_le (hc_le N)) (hc_P N)
  exact hc_ne N hcN_eq

private lemma exists_maximal_compl_above {R : Type} [Ring R] [IsNoetherianRing R]
    (P A : Submodule R R) (hPA : P ≤ A) :
    ∃ C : Submodule R R, P ≤ C ∧ C ⊓ A = P ∧
      ∀ D : Submodule R R, C < D → D ⊓ A ≠ P := by
  let S : Set (Submodule R R) := {C | P ≤ C ∧ C ⊓ A = P}
  have hne : S.Nonempty := ⟨P, le_rfl, inf_eq_left.mpr hPA⟩
  obtain ⟨C, hCS, hCmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S hne
  refine ⟨C, hCS.1, hCS.2, fun D hCD hDA => ?_⟩
  have hDS : D ∈ S := ⟨hCS.1.trans hCD.le, hDA⟩
  exact hCmax D hDS hCD

end OMA.P_mo_289562_R1_H2_R1_H2

open OMA.P_mo_289562_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_289562_R1_H2_R1.H2 := by
  intro R _ _ P k hE a hPa ha
  obtain ⟨N, hN⟩ := eventually_essential_above P a hPa ha
  refine ⟨N, fun i hi => ?_⟩
  obtain ⟨C, hPC, hCA, hCmax⟩ := exists_maximal_compl_above P (a i) (hPa i)
  let E : Submodule R R := a (i + 1) ⊔ C
  have hPE : P ≤ E := (hPa (i + 1)).trans le_sup_left
  have hEess : ∀ D : Submodule R R, P ≤ D → D ⊓ E = P → D = P := by
    intro D hPD hDE
    by_contra hDP
    have hnotle : ¬ D ≤ C := fun hDC => hDP (le_antisymm
      (by rw [← hDE]; exact le_inf le_rfl (hDC.trans le_sup_right)) hPD)
    have hClt : C < D ⊔ C := lt_of_le_of_ne le_sup_right fun h =>
      hnotle (h ▸ le_sup_left)
    have hBne : (D ⊔ C) ⊓ a i ≠ P := hCmax (D ⊔ C) hClt
    let B : Submodule R R := (D ⊔ C) ⊓ a i
    have hPB : P ≤ B := le_inf (hPC.trans le_sup_right) (hPa i)
    have hBa : B ≤ a i := inf_le_right
    have hBinf : B ⊓ a (i + 1) = P := by
      apply le_antisymm _ (le_inf hPB (hPa (i + 1)))
      rintro x ⟨⟨hxDC, _⟩, hxa1⟩
      rcases Submodule.mem_sup.mp hxDC with ⟨d, hd, c, hc, rfl⟩
      have hdE : d ∈ E := by
        have h1 : d + c ∈ E := Submodule.mem_sup_left hxa1
        have h2 : c ∈ E := Submodule.mem_sup_right hc
        simpa using E.sub_mem h1 h2
      have hdP : d ∈ P := by
        have : d ∈ D ⊓ E := ⟨hd, hdE⟩
        rwa [hDE] at this
      have hxC : d + c ∈ C := C.add_mem (hPC hdP) hc
      have hxai : d + c ∈ a i := ha i hxa1
      have : d + c ∈ C ⊓ a i := ⟨hxC, hxai⟩
      rwa [hCA] at this
    exact hBne (hN i hi B hPB hBa hBinf)
  have hEk : HasKrullDevLe k {I : Submodule R R | E ≤ I} := hE E hPE hEess
  refine hasKrullDevLe_of_orderMap k (fun x => x ⊔ C) ?_ ?_ hEk
  · rintro x ⟨_, hlo, _⟩
    exact sup_le_sup_right hlo C
  · rintro x ⟨_, hxlo, hxhi⟩ y ⟨_, hylo, hyhi⟩
    constructor
    · intro hle z hz
      have hz' : z ∈ y ⊔ C := hle (Submodule.mem_sup_left hz)
      rcases Submodule.mem_sup.mp hz' with ⟨u, hu, v, hv, rfl⟩
      have hvai : v ∈ a i := by
        have huai : u ∈ a i := hyhi hu
        have huvai : u + v ∈ a i := hxhi hz
        simpa using (a i).sub_mem huvai huai
      have hvP : v ∈ P := by
        have : v ∈ C ⊓ a i := ⟨hv, hvai⟩
        rwa [hCA] at this
      exact y.add_mem hu ((hPa (i + 1)).trans hylo hvP)
    · intro hle
      exact sup_le_sup_right hle C
