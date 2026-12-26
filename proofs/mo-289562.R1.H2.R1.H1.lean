import OMAReductions.R_mo_289562_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_289562

namespace OMA.P_mo_289562_R1_H2_R1_H1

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

private def idealMul {R : Type} [Ring R] (A B : Submodule R R) : Submodule R R :=
  Submodule.span R {z : R | ∃ a ∈ A, ∃ b ∈ B, z = a * b}

private lemma mul_mem_idealMul {R : Type} [Ring R] {A B : Submodule R R}
    {a b : R} (ha : a ∈ A) (hb : b ∈ B) : a * b ∈ idealMul A B :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

private lemma idealMul_le_right {R : Type} [Ring R] (A B : Submodule R R) :
    idealMul A B ≤ B := by
  rw [idealMul, Submodule.span_le]
  rintro _ ⟨a, _, b, hb, rfl⟩
  exact B.smul_mem a hb

private lemma idealMul_mono {R : Type} [Ring R] {A₁ A₂ B₁ B₂ : Submodule R R}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) : idealMul A₁ B₁ ≤ idealMul A₂ B₂ := by
  apply Submodule.span_mono
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, hA ha, b, hB hb, rfl⟩

private lemma idealMul_le_of_mul_mem {R : Type} [Ring R] {A B M : Submodule R R}
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b ∈ M) : idealMul A B ≤ M := by
  rw [idealMul, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

private lemma idealMul_assoc_le {R : Type} [Ring R] (A B C : Submodule R R)
    (hA2 : Ideal.IsTwoSided A) :
    idealMul A (idealMul B C) ≤ idealMul (idealMul A B) C := by
  apply idealMul_le_of_mul_mem
  intro a ha y hy
  revert a ha
  induction hy using Submodule.span_induction with
  | mem z hz =>
    intro a ha
    rcases hz with ⟨b, hb, c, hc, rfl⟩
    rw [← mul_assoc]
    exact mul_mem_idealMul (mul_mem_idealMul ha hb) hc
  | zero =>
    intro a _
    simp
  | add z₁ z₂ _ _ h₁ h₂ =>
    intro a ha
    rw [mul_add]
    exact (idealMul (idealMul A B) C).add_mem (h₁ a ha) (h₂ a ha)
  | smul s z _ hz =>
    intro a ha
    change a * (s * z) ∈ idealMul (idealMul A B) C
    rw [← mul_assoc]
    exact hz (a * s) (hA2.mul_mem_of_left s ha)

private def listProd {R : Type} [Ring R] : List (Submodule R R) → Submodule R R
  | [] => ⊤
  | P :: L => idealMul P (listProd L)

private lemma listProd_append_le {R : Type} [Ring R] :
    ∀ (L₁ L₂ : List (Submodule R R)),
      (∀ P ∈ L₁, Ideal.IsTwoSided P) →
      listProd (L₁ ++ L₂) ≤ idealMul (listProd L₁) (listProd L₂)
  | [], L₂, _ => by
    intro x hx
    change x ∈ idealMul ⊤ (listProd L₂)
    have h1 : (1 : R) * x ∈ idealMul (⊤ : Submodule R R) (listProd L₂) :=
      mul_mem_idealMul trivial hx
    simpa using h1
  | P :: L₁, L₂, hL₁ => by
    have hP2 : Ideal.IsTwoSided P := hL₁ P (by simp)
    have hrest : ∀ Q ∈ L₁, Ideal.IsTwoSided Q := fun Q hQ => hL₁ Q (by simp [hQ])
    change idealMul P (listProd (L₁ ++ L₂)) ≤ idealMul (idealMul P (listProd L₁)) (listProd L₂)
    exact (idealMul_mono le_rfl (listProd_append_le L₁ L₂ hrest)).trans
      (idealMul_assoc_le P (listProd L₁) (listProd L₂) hP2)

private def IsPrimeTwoSided {R : Type} [Ring R] (P : Submodule R R) : Prop :=
  Ideal.IsTwoSided P ∧ P ≠ ⊤ ∧ ∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P

private lemma exists_prime_listProd_eq_bot {R : Type} [Ring R] [IsNoetherianRing R] :
    ∃ L : List (Submodule R R), (∀ P ∈ L, IsPrimeTwoSided P) ∧ listProd L = ⊥ := by
  let Bad : Set (Submodule R R) :=
    {I | Ideal.IsTwoSided I ∧ ¬ ∃ L : List (Submodule R R),
      (∀ P ∈ L, IsPrimeTwoSided P) ∧ listProd L ≤ I}
  by_cases hbot : (⊥ : Submodule R R) ∈ Bad
  · exfalso
    obtain ⟨M, ⟨hM2, hMno⟩, hMmax⟩ :=
      set_has_maximal_iff_noetherian.mpr inferInstance Bad ⟨⊥, hbot⟩
    have hMtop : M ≠ ⊤ := by
      intro h
      apply hMno
      exact ⟨[], by simp, by simp [listProd, h]⟩
    have hMnotprime : ¬ (∀ a b : R, (∀ r : R, a * r * b ∈ M) → a ∈ M ∨ b ∈ M) := by
      intro hprime
      apply hMno
      refine ⟨[M], fun P hP => ?_, ?_⟩
      · rcases List.mem_singleton.mp hP with rfl
        exact ⟨hM2, hMtop, hprime⟩
      · apply idealMul_le_of_mul_mem
        intro a ha b _
        exact hM2.mul_mem_of_left b ha
    push Not at hMnotprime
    obtain ⟨a, b, hab, haM, hbM⟩ := hMnotprime
    let Ia : Submodule R R := (TwoSidedIdeal.span {a}).asIdeal
    let Ib : Submodule R R := (TwoSidedIdeal.span {b}).asIdeal
    let A : Submodule R R := M ⊔ Ia
    let B : Submodule R R := M ⊔ Ib
    have hA2 : Ideal.IsTwoSided A := ⟨fun {x} r hx => by
      rcases Submodule.mem_sup.mp hx with ⟨m, hm, u, hu, rfl⟩
      rw [add_mul]
      exact Submodule.add_mem_sup (hM2.mul_mem_of_left r hm)
        (TwoSidedIdeal.mul_mem_right _ _ _ hu)⟩
    have hB2 : Ideal.IsTwoSided B := ⟨fun {x} r hx => by
      rcases Submodule.mem_sup.mp hx with ⟨m, hm, v, hv, rfl⟩
      rw [add_mul]
      exact Submodule.add_mem_sup (hM2.mul_mem_of_left r hm)
        (TwoSidedIdeal.mul_mem_right _ _ _ hv)⟩
    have haA : a ∈ A := Submodule.mem_sup_right (TwoSidedIdeal.subset_span (Set.mem_singleton a))
    have hbB : b ∈ B := Submodule.mem_sup_right (TwoSidedIdeal.subset_span (Set.mem_singleton b))
    have hMA_lt : M < A := lt_of_le_of_ne le_sup_left fun h => haM (h ▸ haA)
    have hMB_lt : M < B := lt_of_le_of_ne le_sup_left fun h => hbM (h ▸ hbB)
    have hA_good : ∃ L₁ : List (Submodule R R),
        (∀ P ∈ L₁, IsPrimeTwoSided P) ∧ listProd L₁ ≤ A := by
      by_contra h
      exact hMmax A ⟨hA2, h⟩ hMA_lt
    have hB_good : ∃ L₂ : List (Submodule R R),
        (∀ P ∈ L₂, IsPrimeTwoSided P) ∧ listProd L₂ ≤ B := by
      by_contra h
      exact hMmax B ⟨hB2, h⟩ hMB_lt
    obtain ⟨L₁, hL₁p, hL₁le⟩ := hA_good
    obtain ⟨L₂, hL₂p, hL₂le⟩ := hB_good
    have hIaIb_gen : ∀ u ∈ TwoSidedIdeal.span ({a} : Set R),
        ∀ (r : R) (v : R), v ∈ TwoSidedIdeal.span ({b} : Set R) → u * r * v ∈ M := by
      intro u hu
      induction hu using TwoSidedIdeal.span_induction with
      | mem x hx =>
        have hxa : x = a := Set.mem_singleton_iff.mp hx
        subst hxa
        intro r v hv
        revert r
        induction hv using TwoSidedIdeal.span_induction with
        | mem y hy =>
          have hyb : y = b := Set.mem_singleton_iff.mp hy
          subst hyb
          intro r
          exact hab r
        | zero => intro r; simp
        | add v₁ v₂ _ _ h₁ h₂ =>
          intro r; rw [mul_add]; exact M.add_mem (h₁ r) (h₂ r)
        | neg v _ hv' =>
          intro r; rw [mul_neg]; exact M.neg_mem (hv' r)
        | left_absorb s v _ hv' =>
          intro r
          have : x * r * (s * v) = x * (r * s) * v := by simp [mul_assoc]
          rw [this]
          exact hv' (r * s)
        | right_absorb s v _ hv' =>
          intro r
          rw [← mul_assoc]
          exact hM2.mul_mem_of_left s (hv' r)
      | zero => intro _ _ _; simp
      | add u₁ u₂ _ _ h₁ h₂ =>
        intro r v hv
        rw [add_mul, add_mul]
        exact M.add_mem (h₁ r v hv) (h₂ r v hv)
      | neg u _ hu' =>
        intro r v hv
        rw [neg_mul, neg_mul]
        exact M.neg_mem (hu' r v hv)
      | left_absorb s u _ hu' =>
        intro r v hv
        have : s * u * r * v = s * (u * r * v) := by simp [mul_assoc]
        rw [this]
        exact M.smul_mem s (hu' r v hv)
      | right_absorb s u _ hu' =>
        intro r v hv
        have : u * s * r * v = u * (s * r) * v := by simp [mul_assoc]
        rw [this]
        exact hu' (s * r) v hv
    have hIaIb : ∀ u ∈ TwoSidedIdeal.span ({a} : Set R),
        ∀ v ∈ TwoSidedIdeal.span ({b} : Set R), u * v ∈ M := fun u hu v hv => by
      simpa using hIaIb_gen u hu 1 v hv
    have hAB_le : idealMul A B ≤ M := by
      apply idealMul_le_of_mul_mem
      intro x hx y hy
      rcases Submodule.mem_sup.mp hx with ⟨m₁, hm₁, u, hu, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨m₂, hm₂, v, hv, rfl⟩
      have h1 : (m₁ + u) * (m₂ + v) = m₁ * (m₂ + v) + (u * m₂ + u * v) := by
        rw [add_mul, mul_add u m₂ v]
      rw [h1]
      exact M.add_mem (hM2.mul_mem_of_left _ hm₁)
        (M.add_mem (M.smul_mem u hm₂) (hIaIb u hu v hv))
    apply hMno
    refine ⟨L₁ ++ L₂, fun P hP => ?_, ?_⟩
    · rcases List.mem_append.mp hP with h | h
      · exact hL₁p P h
      · exact hL₂p P h
    · exact (listProd_append_le L₁ L₂ (fun P hP => (hL₁p P hP).1)).trans
        ((idealMul_mono hL₁le hL₂le).trans hAB_le)
  · have hbot2 : Ideal.IsTwoSided (⊥ : Submodule R R) := ⟨fun {x} r hx => by
      simp only [Submodule.mem_bot] at hx ⊢
      simp [hx]⟩
    have hnot : ¬ ¬ ∃ L : List (Submodule R R),
        (∀ P ∈ L, IsPrimeTwoSided P) ∧ listProd L ≤ ⊥ := fun h => hbot ⟨hbot2, h⟩
    push Not at hnot
    obtain ⟨L, hLp, hLle⟩ := hnot
    exact ⟨L, hLp, le_bot_iff.mp hLle⟩

end OMA.P_mo_289562_R1_H2_R1_H1

open OMA.P_mo_289562_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_289562_R1_H2_R1.H1 := by
  intro R _ _ n hprimes
  obtain ⟨L, hLp, hLbot⟩ := exists_prime_listProd_eq_bot (R := R)
  have hdev : HasKrullDevLe n {I : Submodule R R | listProd L ≤ I} := by
    clear hLbot
    induction L with
    | nil =>
      apply hasKrullDevLe_of_subsingleton
      intro I₁ h₁ I₂ h₂
      have e₁ : I₁ = ⊤ := top_le_iff.mp h₁
      have e₂ : I₂ = ⊤ := top_le_iff.mp h₂
      exact e₁.trans e₂.symm
    | cons P L ih =>
      have hP : IsPrimeTwoSided P := hLp P (by simp)
      have hrest : ∀ Q ∈ L, IsPrimeTwoSided Q := fun Q hQ => hLp Q (by simp [hQ])
      have hLdev : HasKrullDevLe n {I : Submodule R R | listProd L ≤ I} := ih hrest
      have hPdev : HasKrullDevLe n {I : Submodule R R | P ≤ I} :=
        hprimes P hP.1 hP.2.1 hP.2.2
      have hstep : HasKrullDevLe n {I : Submodule R R |
          idealMul P (listProd L) ≤ I ∧ I ≤ listProd L} :=
        hasKrullDevLe_of_mul_le n (idealMul_le_right P (listProd L))
          (fun p hp x hx => mul_mem_idealMul hp hx) hPdev
      exact hasKrullDevLe_interval_trans n (idealMul_le_right P (listProd L)) hLdev hstep
  have huniv : {I : Submodule R R | listProd L ≤ I} = Set.univ := by
    ext I
    simp [hLbot]
  rwa [huniv] at hdev
