import OMAReductions.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1.H4` (the noncommutative open core of
Goodearl-Warfield Problem 1, `Kdim R ≤ gldim R`) to a minimal counterexample.

From any failure of `HasKrullDevLe n` above a prime ideal, the proof below makes these choices:
* `n` is replaced by the exact value of the left global dimension;
* `Q` is a two-sided ideal maximal with `R ⧸ Q` of Krull deviation above `n`. Then `Q` is prime and
  every strictly larger two-sided ideal has a quotient of Krull deviation at most `n`;
* `L` is a left ideal which contains an element regular modulo `Q`, and `R ⧸ L` is a critical module.

The two hypotheses split by the exact Krull deviation of `R ⧸ Q`:
1. `H1` (gap one): the Krull deviation of `R ⧸ Q` is exactly `n + 1`, and `R ⧸ L` is `n`-critical.
2. `H2` (gap two or more): the Krull deviation of `R ⧸ Q` is above `n + 1`, and `R ⧸ L` is
   `(n + 1)`-critical, uniform, and fully faithful over `R ⧸ Q`. This case does not occur when
   `R ⧸ Q` is left bounded, because then `L` contains a nonzero two-sided ideal of `R ⧸ Q`.

Both hypotheses remain open in general: together they are the original inequality.
-/

namespace OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1

open OMA.S_mo_289562

private lemma hasKrullDevLe_mono {L : Type} [PartialOrder L] :
    ∀ (k : ℕ) {S T : Set L}, S ⊆ T → HasKrullDevLe k T → HasKrullDevLe k S
  | 0, _, _, hST, hT => fun a ha hanti => hT a (fun i => hST (ha i)) hanti
  | k + 1, _, _, hST, hT => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hT a (fun i => hST (ha i)) hanti
      refine ⟨N, fun i hi => hasKrullDevLe_mono k ?_ (hN i hi)⟩
      rintro x ⟨hxS, hlo, hhi⟩
      exact ⟨hST hxS, hlo, hhi⟩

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

private lemma hasKrullDevLe_of_subsingleton {L : Type} [PartialOrder L] :
    ∀ (k : ℕ) {S : Set L}, S.Subsingleton → HasKrullDevLe k S
  | 0, _, hS => fun _ ha _ => ⟨0, fun i _ => hS (ha (i + 1)) (ha i)⟩
  | k + 1, _, hS => fun _ _ _ => ⟨0, fun _ _ =>
      hasKrullDevLe_of_subsingleton k (hS.anti fun _ hx => hx.1)⟩

private lemma hasKrullDevLe_modular_split {R : Type} [Ring R] :
    ∀ (k : ℕ) {S : Set (Submodule R R)} (B : Submodule R R),
      HasKrullDevLe k ((· ⊔ B) '' S) →
      HasKrullDevLe k ((· ⊓ B) '' S) →
      HasKrullDevLe k S
  | 0, S, B, hsup, hinf => fun a ha hanti => by
      obtain ⟨N₁, hN₁⟩ := hsup (fun i => a i ⊔ B)
        (fun i => ⟨a i, ha i, rfl⟩) (fun i => sup_le_sup_right (hanti i) B)
      obtain ⟨N₂, hN₂⟩ := hinf (fun i => a i ⊓ B)
        (fun i => ⟨a i, ha i, rfl⟩) (fun i => inf_le_inf_right B (hanti i))
      refine ⟨max N₁ N₂, fun i hi => le_antisymm (hanti i) ?_⟩
      have hs : a (i + 1) ⊔ B = a i ⊔ B := hN₁ i (le_of_max_le_left hi)
      have hj : a (i + 1) ⊓ B = a i ⊓ B := hN₂ i (le_of_max_le_right hi)
      intro x hx
      have hx' : x ∈ a (i + 1) ⊔ B := hs ▸ Submodule.mem_sup_left hx
      rcases Submodule.mem_sup.mp hx' with ⟨u, hu, v, hv, rfl⟩
      have hvai : v ∈ a i := by
        have huai : u ∈ a i := hanti i hu
        simpa using (a i).sub_mem hx huai
      have hv1 : v ∈ a (i + 1) := by
        have : v ∈ a i ⊓ B := ⟨hvai, hv⟩
        rw [← hj] at this
        exact this.1
      exact (a (i + 1)).add_mem hu hv1
  | k + 1, S, B, hsup, hinf => fun a ha hanti => by
      obtain ⟨N₁, hN₁⟩ := hsup (fun i => a i ⊔ B)
        (fun i => ⟨a i, ha i, rfl⟩) (fun i => sup_le_sup_right (hanti i) B)
      obtain ⟨N₂, hN₂⟩ := hinf (fun i => a i ⊓ B)
        (fun i => ⟨a i, ha i, rfl⟩) (fun i => inf_le_inf_right B (hanti i))
      refine ⟨max N₁ N₂, fun i hi => ?_⟩
      refine hasKrullDevLe_modular_split k B ?_ ?_
      · refine hasKrullDevLe_mono k ?_ (hN₁ i (le_of_max_le_left hi))
        rintro _ ⟨x, ⟨hxS, hlo, hhi⟩, rfl⟩
        exact ⟨⟨x, hxS, rfl⟩, sup_le_sup_right hlo B, sup_le_sup_right hhi B⟩
      · refine hasKrullDevLe_mono k ?_ (hN₂ i (le_of_max_le_right hi))
        rintro _ ⟨x, ⟨hxS, hlo, hhi⟩, rfl⟩
        exact ⟨⟨x, hxS, rfl⟩, inf_le_inf_right B hlo, inf_le_inf_right B hhi⟩

private lemma hasKrullDevLe_interval_trans {R : Type} [Ring R] (n : ℕ)
    {A B : Submodule R R} (hAB : A ≤ B)
    (hB : HasKrullDevLe n {I : Submodule R R | B ≤ I})
    (hAB_dev : HasKrullDevLe n {I : Submodule R R | A ≤ I ∧ I ≤ B}) :
    HasKrullDevLe n {I : Submodule R R | A ≤ I} := by
  refine hasKrullDevLe_modular_split n (S := {I : Submodule R R | A ≤ I}) B ?_ ?_
  · refine hasKrullDevLe_mono n ?_ hB
    rintro _ ⟨I, _, rfl⟩
    exact (le_sup_right : B ≤ I ⊔ B)
  · refine hasKrullDevLe_mono n ?_ hAB_dev
    rintro _ ⟨I, hAI, rfl⟩
    exact ⟨le_inf hAI hAB, inf_le_right⟩

private lemma hasKrullDevLe_cyclic_step {R : Type} [Ring R] (n : ℕ)
    {P B : Submodule R R} {x : R}
    (hPx : ∀ p ∈ P, p * x ∈ B)
    (hP : HasKrullDevLe n {I : Submodule R R | P ≤ I}) :
    HasKrullDevLe n {I : Submodule R R | B ≤ I ∧ I ≤ B ⊔ Submodule.span R {x}} := by
  let f : Submodule R R → Submodule R R := fun I =>
    { carrier := {r : R | r * x ∈ I}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simpa [add_mul] using I.add_mem ha hb
      smul_mem' := fun r {a} ha => by
        change (r * a) * x ∈ I
        rw [mul_assoc]
        exact I.smul_mem r ha }
  refine hasKrullDevLe_of_orderMap n f ?_ ?_ hP
  · rintro I ⟨hBI, _⟩ p hp
    exact hBI (hPx p hp)
  · rintro I₁ ⟨hBI₁, hI₁le⟩ I₂ ⟨hBI₂, _⟩
    constructor
    · intro hle z hz
      have hz' : z ∈ B ⊔ Submodule.span R {x} := hI₁le hz
      rcases Submodule.mem_sup.mp hz' with ⟨b, hb, u, hu, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
      have hrx1 : r * x ∈ I₁ := by
        have hb1 : b ∈ I₁ := hBI₁ hb
        have := I₁.sub_mem hz hb1
        simpa [smul_eq_mul] using this
      have hrx2 : r * x ∈ I₂ := hle hrx1
      exact I₂.add_mem (hBI₂ hb) (by simpa [smul_eq_mul] using hrx2)
    · intro hle r hr
      exact hle hr

private lemma hasKrullDevLe_of_mul_le {R : Type} [Ring R] [IsNoetherianRing R] (n : ℕ)
    {P J K : Submodule R R} (hKJ : K ≤ J) (hPJ : ∀ p ∈ P, ∀ x ∈ J, p * x ∈ K)
    (hP : HasKrullDevLe n {I : Submodule R R | P ≤ I}) :
    HasKrullDevLe n {I : Submodule R R | K ≤ I ∧ I ≤ J} := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  suffices ∀ t : Finset R, (t : Set R) ⊆ J →
      HasKrullDevLe n {I : Submodule R R | K ≤ I ∧ I ≤ K ⊔ Submodule.span R (t : Set R)} by
    have h1 := this s (by rw [← hs]; exact Submodule.subset_span)
    have hKJ_eq : K ⊔ Submodule.span R (s : Set R) = J := by
      rw [hs, sup_eq_right.mpr hKJ]
    rwa [hKJ_eq] at h1
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    apply hasKrullDevLe_of_subsingleton
    rintro I₁ ⟨h1, h1'⟩ I₂ ⟨h2, h2'⟩
    simp only [Finset.coe_empty, Submodule.span_empty, sup_bot_eq] at h1' h2'
    exact (le_antisymm h1' h1).trans (le_antisymm h2' h2).symm
  | @insert x t _ ih =>
    intro hxt
    have htJ : (t : Set R) ⊆ J := Set.Subset.trans (by simp) hxt
    have hxJ : x ∈ J := hxt (by simp)
    let B : Submodule R R := K ⊔ Submodule.span R (t : Set R)
    have hT : K ⊔ Submodule.span R ((insert x t : Finset R) : Set R) =
        B ⊔ Submodule.span R {x} := by
      rw [Finset.coe_insert, Submodule.span_insert]
      change K ⊔ (Submodule.span R {x} ⊔ Submodule.span R (t : Set R)) =
        (K ⊔ Submodule.span R (t : Set R)) ⊔ Submodule.span R {x}
      rw [sup_comm (Submodule.span R {x}) (Submodule.span R (t : Set R)), ← sup_assoc]
    rw [hT]
    refine hasKrullDevLe_modular_split n
      (S := {I : Submodule R R | K ≤ I ∧ I ≤ B ⊔ Submodule.span R {x}}) B ?_ ?_
    · refine hasKrullDevLe_mono n ?_ (hasKrullDevLe_cyclic_step n (B := B)
        (fun p hp => (le_sup_left : K ≤ B) (hPJ p hp x hxJ)) hP)
      rintro _ ⟨I, ⟨_, hIT⟩, rfl⟩
      exact ⟨(le_sup_right : B ≤ I ⊔ B), sup_le hIT le_sup_left⟩
    · refine hasKrullDevLe_mono n ?_ (ih htJ)
      rintro _ ⟨I, ⟨hKI, _⟩, rfl⟩
      exact ⟨le_inf hKI le_sup_left, inf_le_right⟩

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

private lemma essential_reduction : OMA.R_mo_289562_R1_H2_R1.H2 := by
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

private def lann {R : Type} [Ring R] (P : Submodule R R) (x : R) : Submodule R R where
  carrier := {y : R | y * x ∈ P}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by simpa [add_mul] using P.add_mem ha hb
  smul_mem' := fun r {a} ha => by
    change (r * a) * x ∈ P
    rw [mul_assoc]
    exact P.smul_mem r ha

private lemma mem_lann {R : Type} [Ring R] {P : Submodule R R} {x y : R} :
    y ∈ lann P x ↔ y * x ∈ P := Iff.rfl

private lemma P_le_lann {R : Type} [Ring R] (P : Submodule R R) (hP2 : Ideal.IsTwoSided P)
    (x : R) : P ≤ lann P x := fun _ hy => hP2.mul_mem_of_left x hy

private lemma lann_le_lann_mul {R : Type} [Ring R] (P : Submodule R R) (hP2 : Ideal.IsTwoSided P)
    (x y : R) : lann P x ≤ lann P (x * y) := fun z hz => by
  rw [mem_lann, ← mul_assoc]
  exact hP2.mul_mem_of_left y hz

private lemma exists_not_nilpotent_mod {R : Type} [Ring R] [IsNoetherianRing R]
    (P : Submodule R R) (hP2 : Ideal.IsTwoSided P)
    (hPprime : ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P)
    (I : Submodule R R) (hPI : P ≤ I) (hIne : I ≠ P) :
    ∃ a ∈ I, ∀ m : ℕ, a ^ (m + 1) ∉ P := by
  by_contra hnil
  push Not at hnil
  have hneI : ∃ x ∈ I, x ∉ P := by
    by_contra h
    push Not at h
    exact hIne (le_antisymm h hPI)
  let S : Set (Submodule R R) := {L | ∃ x ∈ I, x ∉ P ∧ L = lann P x}
  obtain ⟨x₀, hx₀I, hx₀P⟩ := hneI
  obtain ⟨L, ⟨a, haI, haP, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance S ⟨lann P x₀, x₀, hx₀I, hx₀P, rfl⟩
  have hara : ∀ r : R, a * r * a ∈ P := by
    intro r
    by_contra hara_not
    have hraI : r * a ∈ I := I.smul_mem r haI
    obtain ⟨k₀, hk₀⟩ := hnil (r * a) hraI
    have hex : ∃ k : ℕ, a * (r * a) ^ (k + 1) ∈ P :=
      ⟨k₀, P.smul_mem a hk₀⟩
    classical
    let k := Nat.find hex
    have hk_mem : a * (r * a) ^ (k + 1) ∈ P := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0] at hk_mem
      exact hara_not (by simpa [mul_assoc] using hk_mem)
    have hk_prev : a * (r * a) ^ k ∉ P := by
      have hlt : k - 1 < k := Nat.sub_lt hk_pos Nat.zero_lt_one
      have hspec := Nat.find_min hex hlt
      rwa [Nat.sub_add_cancel hk_pos] at hspec
    let y : R := a * (r * a) ^ k
    have hyI : y ∈ I := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      rw [show y = a * (r * a) ^ ((k - 1) + 1) from by rw [← hk1]]
      rw [pow_succ, ← mul_assoc]
      exact I.smul_mem (a * (r * a) ^ (k - 1)) hraI
    have hle : lann P a ≤ lann P y := lann_le_lann_mul P hP2 a ((r * a) ^ k)
    have heq : lann P a = lann P y := by
      by_contra hne
      exact hmax (lann P y) ⟨y, hyI, hk_prev, rfl⟩ (lt_of_le_of_ne hle hne)
    have hary : (a * r) * y ∈ P := by
      have : (a * r) * y = a * (r * a) ^ (k + 1) := by
        simp only [y, pow_succ', mul_assoc]
      rw [this]
      exact hk_mem
    have har_mem : a * r ∈ lann P a := heq ▸ (mem_lann.mpr hary)
    exact hara_not (mem_lann.mp har_mem)
  rcases hPprime a a hara with h | h <;> exact haP h

private lemma exists_good_elem_mod {R : Type} [Ring R] [IsNoetherianRing R]
    (P : Submodule R R) (hP2 : Ideal.IsTwoSided P)
    (hPprime : ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P)
    (I : Submodule R R) (hPI : P ≤ I) (hIne : I ≠ P) :
    ∃ a ∈ I, a ∉ P ∧ lann P a ⊓ (P ⊔ Submodule.span R {a}) = P := by
  obtain ⟨b, hbI, hbnot⟩ := exists_not_nilpotent_mod P hP2 hPprime I hPI hIne
  let f : ℕ → Submodule R R := fun k => lann P (b ^ (k + 1))
  have hf_mono : Monotone f := monotone_nat_of_le_succ fun k => by
    change lann P (b ^ (k + 1)) ≤ lann P (b ^ (k + 1 + 1))
    rw [pow_succ b (k + 1)]
    exact lann_le_lann_mul P hP2 (b ^ (k + 1)) b
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨f, hf_mono⟩
  let a : R := b ^ (N + 1)
  have haI : a ∈ I := by
    change b ^ (N + 1) ∈ I
    rw [pow_succ]
    exact I.smul_mem (b ^ N) hbI
  have haP : a ∉ P := hbnot N
  have ha2 : lann P (a * a) = lann P a := by
    have hpow : a * a = b ^ (2 * N + 1 + 1) := by
      simp only [a, ← pow_add]
      congr 1
      omega
    rw [hpow]
    exact (hN (2 * N + 1) (by omega)).symm.trans (hN N le_rfl)
  refine ⟨a, haI, haP, ?_⟩
  apply le_antisymm _ (le_inf (P_le_lann P hP2 a) le_sup_left)
  rintro z ⟨hz_lann, hz_sup⟩
  rcases Submodule.mem_sup.mp hz_sup with ⟨p, hp, u, hu, rfl⟩
  rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
  have h1 : (p + r * a) * a ∈ P := by
    have hz' : (p + r • a) * a ∈ P := mem_lann.mp hz_lann
    simpa [smul_eq_mul] using hz'
  have h2 : p * a ∈ P := hP2.mul_mem_of_left a hp
  have h3 : r * (a * a) ∈ P := by
    have := P.sub_mem h1 h2
    rw [add_mul, add_sub_cancel_left, mul_assoc] at this
    exact this
  have h4 : r ∈ lann P a := ha2 ▸ (mem_lann.mpr h3)
  exact P.add_mem hp (by simpa [smul_eq_mul] using mem_lann.mp h4)

private lemma singular_eq_P {R : Type} [Ring R] [IsNoetherianRing R]
    (P : Submodule R R) (hP2 : Ideal.IsTwoSided P)
    (hPprime : ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) :
    ∀ a : R, (∀ C : Submodule R R, P ≤ C → C ⊓ lann P a = P → C = P) → a ∈ P := by
  by_contra h
  push Not at h
  let S : Set (Submodule R R) :=
    {L | ∃ a : R, a ∉ P ∧ (∀ C : Submodule R R, P ≤ C → C ⊓ lann P a = P → C = P) ∧
      L = lann P a}
  obtain ⟨a₀, ha₀_ess, ha₀P⟩ := h
  obtain ⟨L, ⟨a, haP, ha_ess, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance S ⟨lann P a₀, a₀, ha₀P, ha₀_ess, rfl⟩
  have hara : ∀ r : R, a * r * a ∈ P := by
    intro r
    by_contra hara_not
    have harP : a * r ∉ P := fun hmem => hara_not (hP2.mul_mem_of_left a hmem)
    let C : Submodule R R := P ⊔ Submodule.span R {a * r}
    have hPC : P ≤ C := le_sup_left
    have hCne : C ≠ P := fun hEq =>
      harP (hEq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton (a * r))))
    have hCinf : C ⊓ lann P a ≠ P := fun hinf => hCne (ha_ess C hPC hinf)
    have hex : ∃ z ∈ C ⊓ lann P a, z ∉ P := by
      by_contra hno
      push Not at hno
      exact hCinf (le_antisymm hno (le_inf hPC (P_le_lann P hP2 a)))
    obtain ⟨z, ⟨hzC, hz_lann⟩, hzP⟩ := hex
    rcases Submodule.mem_sup.mp hzC with ⟨p, hp, u, hu, rfl⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨s, rfl⟩
    have hsar_not : s * (a * r) ∉ P := fun hm =>
      hzP (P.add_mem hp (by simpa [smul_eq_mul] using hm))
    have hs_ara : s * (a * r * a) ∈ P := by
      have h1 : (p + s * (a * r)) * a ∈ P := by
        have hz' : (p + s • (a * r)) * a ∈ P := mem_lann.mp hz_lann
        simpa [smul_eq_mul] using hz'
      have h2 : p * a ∈ P := hP2.mul_mem_of_left a hp
      have := P.sub_mem h1 h2
      rw [add_mul, add_sub_cancel_left, mul_assoc, mul_assoc] at this
      simpa [mul_assoc] using this
    have hle : lann P a ≤ lann P (a * r * a) := by
      rw [mul_assoc]
      exact lann_le_lann_mul P hP2 a (r * a)
    have hara_ess : ∀ D : Submodule R R, P ≤ D → D ⊓ lann P (a * r * a) = P → D = P := by
      intro D hPD hDinf
      apply ha_ess D hPD
      apply le_antisymm _ (le_inf hPD (P_le_lann P hP2 a))
      have hsub : D ⊓ lann P a ≤ D ⊓ lann P (a * r * a) := inf_le_inf_left D hle
      rwa [hDinf] at hsub
    have heq : lann P a = lann P (a * r * a) := by
      by_contra hne
      exact hmax (lann P (a * r * a)) ⟨a * r * a, hara_not, hara_ess, rfl⟩
        (lt_of_le_of_ne hle hne)
    have hsa_mem : s ∈ lann P a := heq ▸ (mem_lann.mpr hs_ara)
    have hsa : s * a ∈ P := mem_lann.mp hsa_mem
    exact hsar_not (by rw [← mul_assoc]; exact hP2.mul_mem_of_left r hsa)
  rcases hPprime a a hara with h | h <;> exact haP h

private lemma right_reg_of_left_reg_mod {R : Type} [Ring R] [IsNoetherianRing R]
    (P : Submodule R R) (hP2 : Ideal.IsTwoSided P)
    (hPprime : ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P)
    (c : R) (hcL : ∀ x : R, x * c ∈ P → x ∈ P) :
    ∀ x : R, c * x ∈ P → x ∈ P := by
  have hcL_pow : ∀ (k : ℕ) (x : R), x * c ^ k ∈ P → x ∈ P := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ, ← mul_assoc] at hx
      exact ih x (hcL (x * c ^ k) hx)
  have hIc_ess : ∀ A : Submodule R R, P ≤ A → A ⊓ (P ⊔ Submodule.span R {c}) = P → A = P := by
    intro A hPA hAinf
    let mk : ℕ → Submodule R R := fun k =>
      Submodule.map (LinearMap.mulRight R (c ^ k)) A
    let d : ℕ → Submodule R R := Nat.rec P (fun k dk => dk ⊔ mk k)
    have hd_mono : Monotone d := monotone_nat_of_le_succ fun k => le_sup_left
    have hd_P : ∀ k, P ≤ d k := fun k => hd_mono (Nat.zero_le k)
    have hd_inf : ∀ k, d k ⊓ (P ⊔ Submodule.span R {c ^ k}) = P := by
      intro k
      induction k with
      | zero => exact inf_eq_left.mpr le_sup_left
      | succ k ih =>
        apply le_antisymm _ (le_inf (hd_P (k + 1)) le_sup_left)
        rintro z ⟨hz_d, hz_pow⟩
        rcases Submodule.mem_sup.mp hz_d with ⟨u, hu, v, hv, rfl⟩
        rcases hv with ⟨a, haA, rfl⟩
        rcases Submodule.mem_sup.mp hz_pow with ⟨p, hp, w, hw, heq⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
        have hu_mem : u ∈ P ⊔ Submodule.span R {c ^ k} := by
          have h1 : u = p + (r * c - a) * c ^ k := by
            have h2 : u + a * c ^ k = p + r * c ^ (k + 1) := by
              simpa [smul_eq_mul, LinearMap.mulRight_apply] using heq.symm
            rw [pow_succ', ← mul_assoc] at h2
            calc
              u = (u + a * c ^ k) - a * c ^ k := (add_sub_cancel_right _ _).symm
              _ = (p + r * c * c ^ k) - a * c ^ k := by rw [h2]
              _ = p + (r * c - a) * c ^ k := by rw [sub_mul, add_sub_assoc]
          rw [h1]
          exact Submodule.add_mem_sup hp
            (Submodule.mem_span_singleton.mpr ⟨r * c - a, by simp [smul_eq_mul]⟩)
        have huP : u ∈ P := by
          have : u ∈ d k ⊓ (P ⊔ Submodule.span R {c ^ k}) := ⟨hu, hu_mem⟩
          rwa [ih] at this
        have hdiff : (a - r * c) * c ^ k ∈ P := by
          have h2 : u + a * c ^ k = p + r * c ^ (k + 1) := by
            simpa [smul_eq_mul, LinearMap.mulRight_apply] using heq.symm
          rw [pow_succ', ← mul_assoc] at h2
          have h3 : (a - r * c) * c ^ k = p - u := by
            rw [sub_mul]
            have := congrArg (fun t => t - u - r * c * c ^ k) h2
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
          rw [h3]
          exact P.sub_mem hp huP
        have harc : a - r * c ∈ P := hcL_pow k (a - r * c) hdiff
        have ha_mem : a ∈ P ⊔ Submodule.span R {c} := by
          have : a = (a - r * c) + r * c := (sub_add_cancel a (r * c)).symm
          rw [this]
          exact Submodule.add_mem_sup harc
            (Submodule.mem_span_singleton.mpr ⟨r, by simp [smul_eq_mul]⟩)
        have haP : a ∈ P := by
          have : a ∈ A ⊓ (P ⊔ Submodule.span R {c}) := ⟨haA, ha_mem⟩
          rwa [hAinf] at this
        change u + a * c ^ k ∈ P
        exact P.add_mem huP (hP2.mul_mem_of_left (c ^ k) haP)
    obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨d, hd_mono⟩
    have hdN : d (N + 1) = d N := (hN (N + 1) (Nat.le_succ N)).symm.trans (hN N le_rfl)
    have hmk_le : mk N ≤ d N := hdN ▸ (le_sup_right : mk N ≤ d N ⊔ mk N)
    apply le_antisymm _ hPA
    intro a haA
    have hac_d : a * c ^ N ∈ d N := hmk_le ⟨a, haA, rfl⟩
    have hac_span : a * c ^ N ∈ P ⊔ Submodule.span R {c ^ N} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨a, by simp [smul_eq_mul]⟩)
    have hacP : a * c ^ N ∈ P := by
      have : a * c ^ N ∈ d N ⊓ (P ⊔ Submodule.span R {c ^ N}) := ⟨hac_d, hac_span⟩
      rwa [hd_inf N] at this
    exact hcL_pow N a hacP
  intro x hcx
  apply singular_eq_P P hP2 hPprime x
  intro C hPC hCinf
  apply hIc_ess C hPC
  apply le_antisymm _ (le_inf hPC le_sup_left)
  have hle' : P ⊔ Submodule.span R {c} ≤ lann P x := by
    refine sup_le (P_le_lann P hP2 x) ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact mem_lann.mpr hcx
  have hsub : C ⊓ (P ⊔ Submodule.span R {c}) ≤ C ⊓ lann P x := inf_le_inf_left C hle'
  rwa [hCinf] at hsub

private lemma goldie_regular : OMA.R_mo_289562_R1_H2_R1.H3 := by
  intro R _ _ P hP2 _ hPprime E hPE hEess
  let Good : Set (Submodule R R) :=
    {D | ∃ c ∈ E, P ≤ D ∧ D ≤ E ∧ c ∈ D ∧ lann P c ⊓ D = P}
  have hPgood : P ∈ Good :=
    ⟨0, E.zero_mem, le_rfl, hPE, P.zero_mem, inf_eq_right.mpr (P_le_lann P hP2 0)⟩
  obtain ⟨D, ⟨c, hcE, hPD, hDE, hcD, hDinf⟩, hDmax⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance Good ⟨P, hPgood⟩
  have hclann : lann P c = P := by
    by_contra hne
    let I : Submodule R R := lann P c ⊓ E
    have hPI : P ≤ I := le_inf (P_le_lann P hP2 c) hPE
    have hIne : I ≠ P := fun hIeq => hne (hEess (lann P c) (P_le_lann P hP2 c) hIeq)
    obtain ⟨a, haI, haP, ha_inf⟩ := exists_good_elem_mod P hP2 hPprime I hPI hIne
    have ha_lann : a ∈ lann P c := haI.1
    have haE : a ∈ E := haI.2
    let c' : R := c + a
    let D' : Submodule R R := D ⊔ Submodule.span R {a}
    have hc'E : c' ∈ E := E.add_mem hcE haE
    have hPD' : P ≤ D' := hPD.trans le_sup_left
    have hD'E : D' ≤ E := sup_le hDE (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haE))
    have hc'D' : c' ∈ D' := Submodule.add_mem_sup hcD
      (Submodule.subset_span (Set.mem_singleton a))
    have hlann_c' : lann P c' ≤ lann P c ⊓ lann P a := by
      intro x hx
      have hx_ca : x * (c + a) ∈ P := mem_lann.mp hx
      have hxac : x * (a * c) ∈ P := P.smul_mem x (mem_lann.mp ha_lann)
      have hxcc : (x * c) * c ∈ P := by
        have h1 : (x * (c + a)) * c ∈ P := hP2.mul_mem_of_left c hx_ca
        have h2 : (x * c) * c = (x * (c + a)) * c - x * (a * c) := by
          rw [mul_add, add_mul, mul_assoc x a c, add_sub_cancel_right]
        rw [h2]
        exact P.sub_mem h1 hxac
      have hxcD : x * c ∈ D := D.smul_mem x hcD
      have hxcP : x * c ∈ P := by
        have : x * c ∈ lann P c ⊓ D := ⟨mem_lann.mpr hxcc, hxcD⟩
        rwa [hDinf] at this
      have hxaP : x * a ∈ P := by
        have : x * a = x * (c + a) - x * c := by rw [mul_add, add_sub_cancel_left]
        rw [this]
        exact P.sub_mem hx_ca hxcP
      exact ⟨mem_lann.mpr hxcP, mem_lann.mpr hxaP⟩
    have hD'inf : lann P c' ⊓ D' = P := by
      apply le_antisymm _ (le_inf (P_le_lann P hP2 c') hPD')
      rintro z ⟨hz_lann, hzD'⟩
      have hzc : z ∈ lann P c := (hlann_c' hz_lann).1
      have hza : z ∈ lann P a := (hlann_c' hz_lann).2
      rcases Submodule.mem_sup.mp hzD' with ⟨d, hd, u, hu, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
      have hra_lann : r * a ∈ lann P c := (lann P c).smul_mem r ha_lann
      have hd_lann : d ∈ lann P c := by
        have := (lann P c).sub_mem hzc hra_lann
        simpa [smul_eq_mul] using this
      have hdP : d ∈ P := by
        have : d ∈ lann P c ⊓ D := ⟨hd_lann, hd⟩
        rwa [hDinf] at this
      have hz_span : d + r • a ∈ P ⊔ Submodule.span R {a} :=
        Submodule.add_mem_sup hdP (Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
      have : d + r • a ∈ lann P a ⊓ (P ⊔ Submodule.span R {a}) := ⟨hza, hz_span⟩
      rwa [ha_inf] at this
    have hD'good : D' ∈ Good := ⟨c', hc'E, hPD', hD'E, hc'D', hD'inf⟩
    have hDeq : D = D' := by
      by_contra hne'
      exact hDmax D' hD'good (lt_of_le_of_ne le_sup_left hne')
    have haD : a ∈ D := hDeq ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton a))
    have haP' : a ∈ P := by
      have : a ∈ lann P c ⊓ D := ⟨ha_lann, haD⟩
      rwa [hDinf] at this
    exact haP haP'
  have hcL : ∀ x : R, x * c ∈ P → x ∈ P := fun x hx => hclann ▸ (mem_lann.mpr hx)
  exact ⟨c, hcE, hcL, right_reg_of_left_reg_mod P hP2 hPprime c hcL⟩


private lemma hasKrullDevLe_succ {L : Type} [PartialOrder L] :
    ∀ (k : ℕ) {S : Set L}, HasKrullDevLe k S → HasKrullDevLe (k + 1) S
  | 0, _, h => fun a ha hanti => by
      obtain ⟨N, hN⟩ := h a ha hanti
      refine ⟨N, fun i hi => hasKrullDevLe_of_subsingleton 0 ?_⟩
      rintro x ⟨_, h1, h2⟩ y ⟨_, h3, h4⟩
      rw [hN i hi] at h1 h3
      exact (le_antisymm h2 h1).trans (le_antisymm h4 h3).symm
  | k + 1, _, h => fun a ha hanti => by
      obtain ⟨N, hN⟩ := h a ha hanti
      exact ⟨N, fun i hi => hasKrullDevLe_succ k (hN i hi)⟩

private lemma hasKrullDevLe_level {L : Type} [PartialOrder L] {S : Set L} {k m : ℕ} (hkm : k ≤ m)
    (h : HasKrullDevLe k S) : HasKrullDevLe m S := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact hasKrullDevLe_succ _ ih

/-- A two-sided ideal maximal with quotient of Krull deviation above `m` is prime. -/
private lemma prime_of_max {R : Type} [Ring R] [IsNoetherianRing R] (m : ℕ) (Q : Submodule R R)
    (hQ2 : Ideal.IsTwoSided Q) (hQ : ¬ HasKrullDevLe m {J : Submodule R R | Q ≤ J})
    (hmax : ∀ I : Submodule R R, Ideal.IsTwoSided I → Q < I →
      HasKrullDevLe m {J : Submodule R R | I ≤ J}) :
    ∀ a b : R, (∀ r : R, a * r * b ∈ Q) → a ∈ Q ∨ b ∈ Q := by
  intro a b hab
  by_contra hcon
  push Not at hcon
  let A : Submodule R R :=
    { carrier := {x : R | ∀ r : R, x * r * b ∈ Q}
      zero_mem' := fun r => by simp
      add_mem' := fun {x y} hx hy r => by
        simpa [add_mul] using Q.add_mem (hx r) (hy r)
      smul_mem' := fun t {x} hx r => by
        have h := Q.smul_mem t (hx r)
        simpa [smul_eq_mul, mul_assoc] using h }
  have hA2 : Ideal.IsTwoSided A := ⟨fun {x} t hx r => by
    have h := hx (t * r)
    simpa [mul_assoc] using h⟩
  let J : Submodule R R :=
    { carrier := {y : R | ∀ x ∈ A, ∀ r : R, x * r * y ∈ Q}
      zero_mem' := fun x _ r => by simp
      add_mem' := fun {y z} hy hz x hx r => by
        simpa [mul_add] using Q.add_mem (hy x hx r) (hz x hx r)
      smul_mem' := fun t {y} hy x hx r => by
        have h := hy x hx (r * t)
        simpa [smul_eq_mul, mul_assoc] using h }
  have hJ2 : Ideal.IsTwoSided J := ⟨fun {y} t hy x hx r => by
    have h := hQ2.mul_mem_of_left t (hy x hx r)
    simpa [mul_assoc] using h⟩
  have hQA : Q < A := lt_of_le_of_ne
    (fun x hx r => hQ2.mul_mem_of_left b (hQ2.mul_mem_of_left r hx))
    (fun h => hcon.1 (by rw [h]; exact hab))
  have hQJ : Q < J := lt_of_le_of_ne
    (fun y hy x _ r => Q.smul_mem (x * r) hy)
    (fun h => hcon.2 (by rw [h]; exact fun x hx r => hx r))
  apply hQ
  refine hasKrullDevLe_interval_trans m hQJ.le (hmax J hJ2 hQJ) ?_
  refine hasKrullDevLe_of_mul_le m hQJ.le ?_ (hmax A hA2 hQA)
  intro p hp x hx
  have h := hx p hp 1
  simpa using h

/-- A nonzero submodule of a critical cyclic module over `R ⧸ Q` has annihilator `Q`. -/
private lemma faithful_of_critical {R : Type} [Ring R] [IsNoetherianRing R] (m : ℕ)
    (Q L : Submodule R R) (hQ2 : Ideal.IsTwoSided Q) (hQL : Q ≤ L)
    (hmax : ∀ I : Submodule R R, Ideal.IsTwoSided I → Q < I →
      HasKrullDevLe m {J : Submodule R R | I ≤ J})
    (hL : ¬ HasKrullDevLe m {J : Submodule R R | L ≤ J})
    (hLmax : ∀ I : Submodule R R, L < I → HasKrullDevLe m {J : Submodule R R | I ≤ J}) :
    ∀ x : R, x ∉ L → ∀ r : R, (∀ s : R, r * s * x ∈ L) → r ∈ Q := by
  intro x hx r hr
  by_contra hrQ
  let I : Submodule R R :=
    { carrier := {y : R | ∀ s : R, y * s * x ∈ L}
      zero_mem' := fun s => by simp
      add_mem' := fun {y z} hy hz s => by
        simpa [add_mul] using L.add_mem (hy s) (hz s)
      smul_mem' := fun t {y} hy s => by
        have h := L.smul_mem t (hy s)
        simpa [smul_eq_mul, mul_assoc] using h }
  have hI2 : Ideal.IsTwoSided I := ⟨fun {y} t hy s => by
    have h := hy (t * s)
    simpa [mul_assoc] using h⟩
  have hQI : Q < I := lt_of_le_of_ne
    (fun y hy s => hQL (hQ2.mul_mem_of_left x (hQ2.mul_mem_of_left s hy)))
    (fun h => hrQ (by rw [h]; exact hr))
  have hLJ : L < L ⊔ Submodule.span R {x} := lt_of_le_of_ne le_sup_left
    (fun h => hx (by
      rw [h]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))))
  apply hL
  refine hasKrullDevLe_interval_trans m hLJ.le (hLmax _ hLJ) ?_
  refine hasKrullDevLe_cyclic_step m (P := I) ?_ (hmax I hI2 hQI)
  intro p hp
  have h := hp 1
  simpa using h

/-- A critical cyclic module is uniform. -/
private lemma uniform_of_critical {R : Type} [Ring R] (m : ℕ) (L : Submodule R R)
    (hL : ¬ HasKrullDevLe m {J : Submodule R R | L ≤ J})
    (hLmax : ∀ I : Submodule R R, L < I → HasKrullDevLe m {J : Submodule R R | I ≤ J}) :
    ∀ I J : Submodule R R, L < I → L < J → L < I ⊓ J := by
  intro I J hI hJ
  refine lt_of_le_of_ne (le_inf hI.le hJ.le) fun h => hL ?_
  refine hasKrullDevLe_interval_trans m hJ.le (hLmax J hJ) ?_
  refine hasKrullDevLe_of_orderMap m (fun x => x ⊔ I) ?_ ?_ (hLmax I hI)
  · rintro x _
    exact (le_sup_right : I ≤ x ⊔ I)
  · rintro x ⟨_, hxJ⟩ y ⟨hLy, hyJ⟩
    constructor
    · intro hle z hz
      rcases Submodule.mem_sup.mp (hle (Submodule.mem_sup_left hz)) with ⟨u, hu, v, hv, huv⟩
      have hvJ : v ∈ J := by
        have h1 : u + v ∈ J := by rw [huv]; exact hxJ hz
        simpa using J.sub_mem h1 (hyJ hu)
      have hvL : v ∈ L := by rw [h]; exact ⟨hv, hvJ⟩
      rw [← huv]
      exact y.add_mem hu (hLy hvL)
    · intro hle
      exact sup_le_sup_right hle I

/-- A cyclic module whose proper quotients have Krull deviation at most `m` has Krull deviation
at most `m + 1`. -/
private lemma succ_of_critical {R : Type} [Ring R] (m : ℕ) (L : Submodule R R)
    (hLmax : ∀ I : Submodule R R, L < I → HasKrullDevLe m {J : Submodule R R | I ≤ J}) :
    HasKrullDevLe (m + 1) {J : Submodule R R | L ≤ J} := by
  intro a ha hanti
  have hA : Antitone a := antitone_nat_of_succ_le hanti
  by_cases hex : ∃ j, a j = L
  · obtain ⟨j, hj⟩ := hex
    refine ⟨j, fun i hi => hasKrullDevLe_of_subsingleton m ?_⟩
    have hle : a i ≤ L := hj ▸ hA hi
    rintro x ⟨hx, _, hx2⟩ y ⟨hy, _, hy2⟩
    exact (le_antisymm (hx2.trans hle) hx).trans (le_antisymm (hy2.trans hle) hy).symm
  · push Not at hex
    refine ⟨0, fun i _ => ?_⟩
    refine hasKrullDevLe_mono m ?_
      (hLmax (a (i + 1)) (lt_of_le_of_ne (ha (i + 1)) (hex (i + 1)).symm))
    rintro x ⟨_, hx, _⟩
    exact hx

/-- Above a prime `Q` with Krull deviation above `k + 1` there is a left ideal `L` with a regular
element and with `R ⧸ L` critical of Krull deviation above `k`. -/
private lemma exists_critical {R : Type} [Ring R] [IsNoetherianRing R] (k : ℕ) (Q : Submodule R R)
    (hQ2 : Ideal.IsTwoSided Q) (hQtop : Q ≠ ⊤)
    (hQp : ∀ a b : R, (∀ r : R, a * r * b ∈ Q) → a ∈ Q ∨ b ∈ Q)
    (hQ : ¬ HasKrullDevLe (k + 1) {J : Submodule R R | Q ≤ J}) :
    ∃ (L : Submodule R R) (c : R), Q ≤ L ∧ c ∈ L ∧
      (∀ x : R, x * c ∈ Q → x ∈ Q) ∧ (∀ x : R, c * x ∈ Q → x ∈ Q) ∧
      ¬ HasKrullDevLe k {J : Submodule R R | L ≤ J} ∧
      (∀ I : Submodule R R, L < I → HasKrullDevLe k {J : Submodule R R | I ≤ J}) := by
  have hE : ∃ E : Submodule R R, Q ≤ E ∧
      (∀ C : Submodule R R, Q ≤ C → C ⊓ E = Q → C = Q) ∧
      ¬ HasKrullDevLe k {J : Submodule R R | E ≤ J} := by
    by_contra hno
    push Not at hno
    exact hQ (essential_reduction R Q k hno)
  obtain ⟨E, hQE, hEess, hEk⟩ := hE
  obtain ⟨c, hcE, hc1, hc2⟩ := goldie_regular R Q hQ2 hQtop hQp E hQE hEess
  obtain ⟨L, ⟨hEL, hLk⟩, hLmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance
    {L : Submodule R R | E ≤ L ∧ ¬ HasKrullDevLe k {J : Submodule R R | L ≤ J}} ⟨E, le_rfl, hEk⟩
  refine ⟨L, c, hQE.trans hEL, hEL hcE, hc1, hc2, hLk, fun I hI => ?_⟩
  by_contra hIk
  exact hLmax I ⟨hEL.trans hI.le, hIk⟩ hI

/-- Gap one: a minimal counterexample whose prime quotient has Krull deviation exactly `n + 1`. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n → leftGlobalDim R ≤ (n : ℕ∞) → ¬ leftGlobalDim R ≤ ((n - 1 : ℕ) : ℕ∞) →
    ¬ (∀ a b : R, a * b = b * a) →
    ¬ (∃ C : Subring R, Module.Finite C R ∧ HasKrullDevLe n (Set.univ : Set (Submodule C C))) →
    ∀ Q : Submodule R R, Ideal.IsTwoSided Q → Q ≠ ⊤ →
      (∀ a b : R, (∀ r : R, a * r * b ∈ Q) → a ∈ Q ∨ b ∈ Q) →
      (∀ I : Submodule R R, Ideal.IsTwoSided I → Q < I →
        HasKrullDevLe n {J : Submodule R R | I ≤ J}) →
      ¬ HasKrullDevLe n {J : Submodule R R | Q ≤ J} →
      HasKrullDevLe (n + 1) {J : Submodule R R | Q ≤ J} →
      ∀ (L : Submodule R R) (c : R), Q ≤ L → c ∈ L →
        (∀ x : R, x * c ∈ Q → x ∈ Q) → (∀ x : R, c * x ∈ Q → x ∈ Q) →
        ¬ HasKrullDevLe (n - 1) {J : Submodule R R | L ≤ J} →
        (∀ I : Submodule R R, L < I → HasKrullDevLe (n - 1) {J : Submodule R R | I ≤ J}) →
        False

/-- Gap two or more: a minimal counterexample with a fully faithful `(n + 1)`-critical cyclic
torsion module over a prime quotient of Krull deviation above `n + 1`. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n → leftGlobalDim R ≤ (n : ℕ∞) → ¬ leftGlobalDim R ≤ ((n - 1 : ℕ) : ℕ∞) →
    ¬ (∀ a b : R, a * b = b * a) →
    ¬ (∃ C : Subring R, Module.Finite C R ∧ HasKrullDevLe n (Set.univ : Set (Submodule C C))) →
    ∀ Q : Submodule R R, Ideal.IsTwoSided Q → Q ≠ ⊤ →
      (∀ a b : R, (∀ r : R, a * r * b ∈ Q) → a ∈ Q ∨ b ∈ Q) →
      (∀ I : Submodule R R, Ideal.IsTwoSided I → Q < I →
        HasKrullDevLe n {J : Submodule R R | I ≤ J}) →
      ¬ HasKrullDevLe (n + 1) {J : Submodule R R | Q ≤ J} →
      ∀ (L : Submodule R R) (c : R), Q ≤ L → c ∈ L →
        (∀ x : R, x * c ∈ Q → x ∈ Q) → (∀ x : R, c * x ∈ Q → x ∈ Q) →
        ¬ HasKrullDevLe n {J : Submodule R R | L ≤ J} →
        HasKrullDevLe (n + 1) {J : Submodule R R | L ≤ J} →
        (∀ I : Submodule R R, L < I → HasKrullDevLe n {J : Submodule R R | I ≤ J}) →
        (∀ I J : Submodule R R, L < I → L < J → L < I ⊓ J) →
        (∀ x : R, x ∉ L → ∀ r : R, (∀ s : R, r * s * x ∈ L) → r ∈ Q) →
        False

theorem main : H1 → H2 → OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  classical
  intro h1 h2 R _ _ _ n hn hgd hgd1 hcomm hfin P hP2 _ _ hPn _ _ _
  exfalso
  have hex : ∃ m : ℕ, leftGlobalDim R ≤ (m : ℕ∞) := ⟨n, hgd⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, leftGlobalDim R ≤ (m : ℕ∞) ∧
      ∀ k < m, ¬ leftGlobalDim R ≤ (k : ℕ∞) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hmn : m ≤ n := by
    by_contra h
    exact hmin n (by omega) hgd
  have hm2 : 2 ≤ m := by
    by_contra h
    refine hgd1 (hm.trans ?_)
    exact_mod_cast (by omega : m ≤ 1)
  have hm1 : ¬ leftGlobalDim R ≤ ((m - 1 : ℕ) : ℕ∞) := hmin (m - 1) (by omega)
  have hfin' : ¬ (∃ C : Subring R, Module.Finite C R ∧
      HasKrullDevLe m (Set.univ : Set (Submodule C C))) := by
    rintro ⟨C, hC, hCm⟩
    exact hfin ⟨C, hC, hasKrullDevLe_level hmn hCm⟩
  have hPm : ¬ HasKrullDevLe m {J : Submodule R R | P ≤ J} := fun h =>
    hPn (hasKrullDevLe_level hmn h)
  obtain ⟨Q, ⟨hQ2, hQm⟩, hQmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance
    {Q : Submodule R R | Ideal.IsTwoSided Q ∧ ¬ HasKrullDevLe m {J : Submodule R R | Q ≤ J}}
    ⟨P, hP2, hPm⟩
  have hmax : ∀ I : Submodule R R, Ideal.IsTwoSided I → Q < I →
      HasKrullDevLe m {J : Submodule R R | I ≤ J} := by
    intro I hI2 hQI
    by_contra h
    exact hQmax I ⟨hI2, h⟩ hQI
  have hQtop : Q ≠ ⊤ := by
    rintro rfl
    apply hQm
    apply hasKrullDevLe_of_subsingleton
    intro x hx y hy
    exact (top_le_iff.mp hx).trans (top_le_iff.mp hy).symm
  have hQp := prime_of_max m Q hQ2 hQm hmax
  by_cases hgap : HasKrullDevLe (m + 1) {J : Submodule R R | Q ≤ J}
  · have hQm' : ¬ HasKrullDevLe ((m - 1) + 1) {J : Submodule R R | Q ≤ J} := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
      exact hQm
    obtain ⟨L, c, hQL, hcL, hc1, hc2, hLk, hLmax⟩ :=
      exists_critical (m - 1) Q hQ2 hQtop hQp hQm'
    exact h1 R m hm2 hm hm1 hcomm hfin' Q hQ2 hQtop hQp hmax hQm hgap L c hQL hcL hc1 hc2 hLk hLmax
  · obtain ⟨L, c, hQL, hcL, hc1, hc2, hLk, hLmax⟩ := exists_critical m Q hQ2 hQtop hQp hgap
    exact h2 R m hm2 hm hm1 hcomm hfin' Q hQ2 hQtop hQp hmax hgap L c hQL hcL hc1 hc2 hLk
      (succ_of_critical m L hLmax) hLmax (uniform_of_critical m L hLk hLmax)
      (faithful_of_critical m Q L hQ2 hQL hmax hLk hLmax)

end OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
