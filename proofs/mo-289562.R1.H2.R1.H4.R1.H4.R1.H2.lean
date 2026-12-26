import OMAReductions.R_mo_289562_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

namespace OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H2

-- Part 1: Krull deviation helpers and classical-to-Gabriel-Rentschler bridge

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

private lemma hasKrullDevLe_modular_split {R : Type} [CommRing R] :
    ∀ (k : ℕ) {S : Set (Ideal R)} (B : Ideal R),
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

private lemma hasKrullDevLe_interval_trans {R : Type} [CommRing R] (n : ℕ)
    {A B : Ideal R} (hAB : A ≤ B)
    (hB : HasKrullDevLe n {I : Ideal R | B ≤ I})
    (hAB_dev : HasKrullDevLe n {I : Ideal R | A ≤ I ∧ I ≤ B}) :
    HasKrullDevLe n {I : Ideal R | A ≤ I} := by
  refine hasKrullDevLe_modular_split n (S := {I : Ideal R | A ≤ I}) B ?_ ?_
  · refine hasKrullDevLe_mono n ?_ hB
    rintro _ ⟨I, _, rfl⟩
    exact (le_sup_right : B ≤ I ⊔ B)
  · refine hasKrullDevLe_mono n ?_ hAB_dev
    rintro _ ⟨I, hAI, rfl⟩
    exact ⟨le_inf hAI hAB, inf_le_right⟩

private lemma hasKrullDevLe_cyclic_step {R : Type} [CommRing R] (n : ℕ)
    {P B : Ideal R} {x : R} (hPx : ∀ p ∈ P, p * x ∈ B)
    (hP : HasKrullDevLe n {I : Ideal R | P ≤ I}) :
    HasKrullDevLe n {I : Ideal R | B ≤ I ∧ I ≤ B ⊔ Ideal.span {x}} := by
  let f : Ideal R → Ideal R := fun I =>
    { carrier := {r : R | r * x ∈ I}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simpa [add_mul] using I.add_mem ha hb
      smul_mem' := fun r {a} ha => by
        change (r * a) * x ∈ I
        rw [mul_assoc]
        exact I.mul_mem_left r ha }
  refine hasKrullDevLe_of_orderMap n f ?_ ?_ hP
  · rintro I ⟨hBI, _⟩ p hp
    exact hBI (hPx p hp)
  · rintro I₁ ⟨hBI₁, hI₁le⟩ I₂ ⟨hBI₂, _⟩
    constructor
    · intro hle z hz
      have hz' : z ∈ B ⊔ Ideal.span {x} := hI₁le hz
      rcases Submodule.mem_sup.mp hz' with ⟨b, hb, u, hu, rfl⟩
      rcases Ideal.mem_span_singleton.mp hu with ⟨r, rfl⟩
      have hrx1 : r * x ∈ I₁ := by
        have hb1 : b ∈ I₁ := hBI₁ hb
        have := I₁.sub_mem hz hb1
        simpa [mul_comm] using this
      have hrx2 : r * x ∈ I₂ := hle hrx1
      exact I₂.add_mem (hBI₂ hb) (by simpa [mul_comm] using hrx2)
    · intro hle r hr
      exact hle hr

private lemma hasKrullDevLe_of_mul_le {R : Type} [CommRing R] [IsNoetherianRing R] (n : ℕ)
    {P J K : Ideal R} (hKJ : K ≤ J) (hPJ : P * J ≤ K)
    (hP : HasKrullDevLe n {I : Ideal R | P ≤ I}) :
    HasKrullDevLe n {I : Ideal R | K ≤ I ∧ I ≤ J} := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  suffices ∀ t : Finset R, (t : Set R) ⊆ J →
      HasKrullDevLe n {I : Ideal R | K ≤ I ∧ I ≤ K ⊔ Ideal.span (t : Set R)} by
    have h1 := this s (by rw [← hs]; exact Submodule.subset_span)
    have hKJ_eq : K ⊔ Ideal.span (s : Set R) = J := by
      change K ⊔ Submodule.span R (s : Set R) = J
      rw [hs, sup_eq_right.mpr hKJ]
    rwa [hKJ_eq] at h1
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    apply hasKrullDevLe_of_subsingleton
    rintro I₁ ⟨h1, h1'⟩ I₂ ⟨h2, h2'⟩
    simp only [Finset.coe_empty, Ideal.span_empty, sup_bot_eq] at h1' h2'
    exact (le_antisymm h1' h1).trans (le_antisymm h2' h2).symm
  | @insert x t _ ih =>
    intro hxt
    have htJ : (t : Set R) ⊆ J := Set.Subset.trans (by simp) hxt
    have hxJ : x ∈ J := hxt (by simp)
    let B : Ideal R := K ⊔ Ideal.span (t : Set R)
    have hT : K ⊔ Ideal.span ((insert x t : Finset R) : Set R) = B ⊔ Ideal.span {x} := by
      rw [Finset.coe_insert, Ideal.span_insert]
      change K ⊔ (Ideal.span {x} ⊔ Ideal.span (t : Set R)) =
        (K ⊔ Ideal.span (t : Set R)) ⊔ Ideal.span {x}
      rw [sup_comm (Ideal.span {x}) (Ideal.span (t : Set R)), ← sup_assoc]
    rw [hT]
    refine hasKrullDevLe_modular_split n
      (S := {I : Ideal R | K ≤ I ∧ I ≤ B ⊔ Ideal.span {x}}) B ?_ ?_
    · refine hasKrullDevLe_mono n ?_ (hasKrullDevLe_cyclic_step n (B := B)
        (fun p hp => (le_sup_left : K ≤ B) (hPJ (Ideal.mul_mem_mul hp hxJ))) hP)
      rintro _ ⟨I, ⟨_, hIT⟩, rfl⟩
      exact ⟨(le_sup_right : B ≤ I ⊔ B), sup_le hIT le_sup_left⟩
    · refine hasKrullDevLe_mono n ?_ (ih htJ)
      rintro _ ⟨I, ⟨hKI, _⟩, rfl⟩
      exact ⟨le_inf hKI le_sup_left, inf_le_right⟩

private lemma exists_prime_list_prod_eq_bot {R : Type} [CommRing R] [IsNoetherianRing R] :
    ∃ L : List (Ideal R), (∀ P ∈ L, P.IsPrime) ∧ L.prod = ⊥ := by
  let Bad : Set (Ideal R) :=
    {I | ¬ ∃ L : List (Ideal R), (∀ P ∈ L, P.IsPrime) ∧ L.prod ≤ I}
  by_cases hbot : (⊥ : Ideal R) ∈ Bad
  · exfalso
    obtain ⟨M_sub, hMno, hMmax⟩ :=
      set_has_maximal_iff_noetherian.mpr inferInstance Bad ⟨⊥, hbot⟩
    let M : Ideal R := M_sub
    have hMtop : M ≠ ⊤ := by
      intro h
      apply hMno
      exact ⟨[], by simp, by simp [M, h]⟩
    have hMnotprime : ¬ M.IsPrime := by
      intro hp
      apply hMno
      exact ⟨[M], fun P hP => by rcases List.mem_singleton.mp hP with rfl; exact hp, by simp [M]⟩
    rw [Ideal.isPrime_iff] at hMnotprime
    push Not at hMnotprime
    obtain ⟨a, b, hab, ha, hb⟩ := hMnotprime hMtop
    let A : Ideal R := M ⊔ Ideal.span {a}
    let B : Ideal R := M ⊔ Ideal.span {b}
    have hMA : M < A := lt_of_le_of_ne le_sup_left fun h =>
      ha (h ▸ Submodule.mem_sup_right (Ideal.subset_span rfl))
    have hMB : M < B := lt_of_le_of_ne le_sup_left fun h =>
      hb (h ▸ Submodule.mem_sup_right (Ideal.subset_span rfl))
    have hAnot : A ∉ Bad := fun h => hMmax A h hMA
    have hBnot : B ∉ Bad := fun h => hMmax B h hMB
    change ¬ ¬ ∃ L : List (Ideal R), (∀ P ∈ L, P.IsPrime) ∧ L.prod ≤ A at hAnot
    change ¬ ¬ ∃ L : List (Ideal R), (∀ P ∈ L, P.IsPrime) ∧ L.prod ≤ B at hBnot
    push Not at hAnot hBnot
    obtain ⟨L₁, hL₁p, hL₁le⟩ := hAnot
    obtain ⟨L₂, hL₂p, hL₂le⟩ := hBnot
    apply hMno
    refine ⟨L₁ ++ L₂, fun P hP => by
      rcases List.mem_append.mp hP with h | h
      · exact hL₁p P h
      · exact hL₂p P h, ?_⟩
    rw [List.prod_append]
    refine (Ideal.mul_mono hL₁le hL₂le).trans ?_
    rw [Ideal.mul_le]
    intro x hx y hy
    rcases Submodule.mem_sup.mp hx with ⟨m₁, hm₁, u, hu, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨m₂, hm₂, v, hv, rfl⟩
    rcases Ideal.mem_span_singleton.mp hu with ⟨r, rfl⟩
    rcases Ideal.mem_span_singleton.mp hv with ⟨s, rfl⟩
    have h1 : m₁ * (m₂ + b * s) ∈ M := M.mul_mem_right _ hm₁
    have h2 : (a * r) * m₂ ∈ M := M.mul_mem_left _ hm₂
    have h3 : (a * r) * (b * s) ∈ M := by
      have : (a * r) * (b * s) = (r * s) * (a * b) := by ring
      rw [this]
      exact M.mul_mem_left _ hab
    have h4 : (m₁ + a * r) * (m₂ + b * s) =
        m₁ * (m₂ + b * s) + ((a * r) * m₂ + (a * r) * (b * s)) := by ring
    rw [h4]
    exact M.add_mem h1 (M.add_mem h2 h3)
  · change ¬ ¬ ∃ L : List (Ideal R), (∀ P ∈ L, P.IsPrime) ∧ L.prod ≤ (⊥ : Ideal R) at hbot
    push Not at hbot
    obtain ⟨L, hLp, hLle⟩ := hbot
    exact ⟨L, hLp, le_antisymm hLle bot_le⟩

private lemma hasKrullDevLe_of_forall_prime {R : Type} [CommRing R] [IsNoetherianRing R] (n : ℕ)
    (hprime : ∀ P : Ideal R, P.IsPrime → HasKrullDevLe n {I : Ideal R | P ≤ I}) :
    HasKrullDevLe n (Set.univ : Set (Ideal R)) := by
  obtain ⟨L, hLp, hLbot⟩ := exists_prime_list_prod_eq_bot (R := R)
  suffices ∀ M : List (Ideal R), (∀ P ∈ M, P.IsPrime) →
      HasKrullDevLe n {I : Ideal R | M.prod ≤ I} by
    have h := this L hLp
    rw [hLbot] at h
    refine hasKrullDevLe_mono n ?_ h
    intro I _
    exact (bot_le : (⊥ : Ideal R) ≤ I)
  intro M
  induction M with
  | nil =>
    intro _
    apply hasKrullDevLe_of_subsingleton
    intro I₁ h₁ I₂ h₂
    have h₁' : I₁ = ⊤ := top_le_iff.mp (by simpa [List.prod_nil, Ideal.one_eq_top] using h₁)
    have h₂' : I₂ = ⊤ := top_le_iff.mp (by simpa [List.prod_nil, Ideal.one_eq_top] using h₂)
    exact h₁'.trans h₂'.symm
  | cons P M ih =>
    intro hPM
    have hP : P.IsPrime := hPM P (by simp)
    have hM : ∀ Q ∈ M, Q.IsPrime := fun Q hQ => hPM Q (by simp [hQ])
    rw [List.prod_cons]
    refine hasKrullDevLe_interval_trans n Ideal.mul_le_right (ih hM) ?_
    exact hasKrullDevLe_of_mul_le n Ideal.mul_le_right le_rfl (hprime P hP)

private lemma hasKrullDevLe_quotient_iff {R : Type} [CommRing R] (J : Ideal R) (k : ℕ) :
    HasKrullDevLe k {I : Ideal R | J ≤ I} ↔ HasKrullDevLe k (Set.univ : Set (Ideal (R ⧸ J))) := by
  constructor
  · intro h
    refine hasKrullDevLe_of_orderMap k (Ideal.comap (Ideal.Quotient.mk J)) ?_ ?_ h
    · intro I _ x hx
      change Ideal.Quotient.mk J x ∈ I
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact I.zero_mem
    · intro I₁ _ I₂ _
      exact Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective I₁ I₂
  · intro h
    refine hasKrullDevLe_of_orderMap k (Ideal.map (Ideal.Quotient.mk J))
      (fun _ _ => Set.mem_univ _) ?_ h
    intro I₁ h₁ I₂ h₂
    constructor
    · intro hle x hx
      have hx' : Ideal.Quotient.mk J x ∈ Ideal.map (Ideal.Quotient.mk J) I₂ :=
        hle (Ideal.mem_map_of_mem _ hx)
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx'
      obtain ⟨y, hy, hxy⟩ := hx'
      have hsub : x - y ∈ J := Ideal.Quotient.eq.mp hxy.symm
      simpa using I₂.add_mem (h₂ hsub) hy
    · intro hle
      exact Ideal.map_mono hle

private lemma hasKrullDevLe_zero_of_isArtinianRing {R : Type} [CommRing R] [IsArtinianRing R] :
    HasKrullDevLe 0 (Set.univ : Set (Ideal R)) := by
  intro a _ ha
  have hanti : Antitone a := antitone_nat_of_succ_le ha
  let b : ℕ →o (Ideal R)ᵒᵈ := ⟨fun i => OrderDual.toDual (a i), fun _ _ h => hanti h⟩
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition b
  refine ⟨N, fun i hi => ?_⟩
  have h1 : a N = a i := hN i hi
  have h2 : a N = a (i + 1) := hN (i + 1) (Nat.le_succ_of_le hi)
  exact h2.symm.trans h1

private lemma hasKrullDevLe_of_ringKrullDim_le :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R],
      ringKrullDim R ≤ (d : WithBot ℕ∞) →
      HasKrullDevLe d (Set.univ : Set (Ideal R))
  | 0, R, _, _, hdim => by
      have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (by simpa using hdim)
      have : IsArtinianRing R := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
      exact hasKrullDevLe_zero_of_isArtinianRing
  | d + 1, R, _, _, hdim => by
      apply hasKrullDevLe_of_forall_prime (d + 1)
      intro P hP
      have : P.IsPrime := hP
      rw [hasKrullDevLe_quotient_iff P (d + 1)]
      let S := R ⧸ P
      have hdimS : ringKrullDim S ≤ ((d + 1 : ℕ) : WithBot ℕ∞) :=
        (ringKrullDim_quotient_le P).trans hdim
      intro a _ ha
      by_cases hbot : ∃ k, a k = ⊥
      · obtain ⟨k, hk⟩ := hbot
        have ha_anti : Antitone a := antitone_nat_of_succ_le ha
        refine ⟨k, fun i hi => ?_⟩
        apply hasKrullDevLe_of_subsingleton
        have hai : a i = ⊥ := le_antisymm ((ha_anti hi).trans hk.le) bot_le
        rintro I₁ ⟨_, _, h1⟩ I₂ ⟨_, _, h2⟩
        rw [hai] at h1 h2
        exact (le_antisymm h1 bot_le).trans (le_antisymm h2 bot_le).symm
      · push Not at hbot
        refine ⟨0, fun i _ => ?_⟩
        have hne : a (i + 1) ≠ ⊥ := hbot (i + 1)
        obtain ⟨x, hxmem, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        have hxreg : x ∈ nonZeroDivisors S := mem_nonZeroDivisors_of_ne_zero hxne
        have hdrop : ringKrullDim (S ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim S :=
          ringKrullDim_quotient_succ_le_of_nonZeroDivisor hxreg
        have hdimQ : ringKrullDim (S ⧸ Ideal.span {x}) ≤ (d : WithBot ℕ∞) := by
          have h1 : ringKrullDim (S ⧸ Ideal.span {x}) + ((1 : ℕ) : WithBot ℕ∞) ≤
              (d : WithBot ℕ∞) + ((1 : ℕ) : WithBot ℕ∞) := by
            have h2 := hdrop.trans hdimS
            rw [Nat.cast_add] at h2
            simpa only [Nat.cast_one] using h2
          exact ENat.WithBot.add_le_add_natCast_right_iff.mp h1
        have hQ : HasKrullDevLe d (Set.univ : Set (Ideal (S ⧸ Ideal.span {x}))) :=
          hasKrullDevLe_of_ringKrullDim_le d (S ⧸ Ideal.span {x}) hdimQ
        have hSpan : HasKrullDevLe d {I : Ideal S | Ideal.span {x} ≤ I} :=
          (hasKrullDevLe_quotient_iff (Ideal.span {x}) d).mpr hQ
        refine hasKrullDevLe_mono d ?_ hSpan
        rintro I ⟨_, hlo, _⟩
        exact (Ideal.span_singleton_le_iff_mem I).mpr (hlo hxmem)

-- Part 2: Lifting finite modules over localizations and Serre's inequality

private lemma exists_fg_localized_iso {R : Type} [CommRing R] [IsNoetherianRing R]
    (S : Submonoid R) (M : ModuleCat.{0} (Localization S)) [Module.Finite (Localization S) M] :
    ∃ (L : ModuleCat.{0} R), Module.Finite R L ∧ Nonempty (L.localizedModule S ≅ M) := by
  classical
  let A := Localization S
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing S A inferInstance
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M :=
    ⟨fun r a m => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  obtain ⟨t, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := M)
  let π : (Fin t → A) →ₗ[A] M :=
    { toFun := fun u => ∑ j, u j • g j
      map_add' := fun u₁ u₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a u => by simp [Finset.smul_sum, mul_smul] }
  have hπ_surj : Function.Surjective π := by
    intro m
    have hm : m ∈ Submodule.span A (Set.range g) := hg ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨u, rfl⟩ := hm
    exact ⟨u, rfl⟩
  let K : Submodule A (Fin t → A) := LinearMap.ker π
  have hKfg : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
  obtain ⟨s, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := K)
  have hrep : ∀ (i : Fin s) (j : Fin t), ∃ (r : R) (d : S),
      (v i : Fin t → A) j * algebraMap R A (d : R) = algebraMap R A r := fun i j => by
    obtain ⟨⟨r, d⟩, h⟩ := IsLocalization.surj S ((v i : Fin t → A) j)
    exact ⟨r, d, h⟩
  choose num den hnumden using hrep
  let D : Fin s → S := fun i => ∏ j : Fin t, den i j
  let a : Fin s → Fin t → R := fun i j =>
    num i j * ∏ k ∈ Finset.univ.erase j, (den i k : R)
  have ha_eq : ∀ (i : Fin s) (j : Fin t),
      algebraMap R A (a i j) = algebraMap R A (D i : R) * (v i : Fin t → A) j := fun i j => by
    have hD : (D i : R) = (den i j : R) * ∏ k ∈ Finset.univ.erase j, (den i k : R) := by
      simp only [D, Submonoid.coe_finsetProd]
      rw [← Finset.mul_prod_erase Finset.univ (fun k => (den i k : R)) (Finset.mem_univ j)]
    rw [hD, map_mul]
    simp only [a, map_mul]
    rw [← hnumden i j]
    ring
  let φ : (Fin s → R) →ₗ[R] (Fin t → R) :=
    { toFun := fun u j => ∑ i : Fin s, u i * a i j
      map_add' := fun u₁ u₂ => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u => by ext j; simp [Finset.mul_sum, mul_assoc] }
  let Lmod := (Fin t → R) ⧸ LinearMap.range φ
  let L : ModuleCat.{0} R := ModuleCat.of R Lmod
  have hLfin : Module.Finite R L := Module.Finite.quotient R (LinearMap.range φ)
  let f₀ : (Fin t → R) →ₗ[R] M :=
    { toFun := fun u => ∑ j : Fin t, algebraMap R A (u j) • g j
      map_add' := fun u₁ u₂ => by simp [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        change (∑ j : Fin t, algebraMap R A (r * u j) • g j) =
          algebraMap R A r • ∑ j : Fin t, algebraMap R A (u j) • g j
        simp [map_mul, mul_smul, Finset.smul_sum] }
  have hker : LinearMap.range φ ≤ LinearMap.ker f₀ := by
    rintro _ ⟨u, rfl⟩
    change ∑ j : Fin t, algebraMap R A (∑ i : Fin s, u i * a i j) • g j = 0
    have hsum : ∀ j : Fin t, algebraMap R A (∑ i : Fin s, u i * a i j) • g j =
        ∑ i : Fin s, (algebraMap R A (u i) * algebraMap R A (D i : R)) •
          ((v i : Fin t → A) j • g j) := fun j => by
      rw [map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ha_eq i j, ← mul_assoc, mul_smul]
    simp_rw [hsum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.smul_sum]
    have hvi : ∑ j : Fin t, (v i : Fin t → A) j • g j = 0 := (v i).2
    rw [hvi, smul_zero]
  let f : Lmod →ₗ[R] M := Submodule.liftQ (LinearMap.range φ) f₀ hker
  have hf_loc : IsLocalizedModule S f := by
    refine ⟨?_, ?_, ?_⟩
    · intro d
      obtain ⟨u, hu⟩ := IsLocalization.map_units A d
      refine ⟨⟨algebraMap R (Module.End R M) d,
        { toFun := fun m => ((u⁻¹ : Aˣ) : A) • m
          map_add' := fun _ _ => smul_add _ _ _
          map_smul' := fun r m => by
            change ((u⁻¹ : Aˣ) : A) • (algebraMap R A r • m) =
              algebraMap R A r • (((u⁻¹ : Aˣ) : A) • m)
            rw [← mul_smul, ← mul_smul, mul_comm] },
        by
          ext m
          change algebraMap R A (d : R) • (((u⁻¹ : Aˣ) : A) • m) = m
          rw [← hu, ← mul_smul]
          simp,
        by
          ext m
          change ((u⁻¹ : Aˣ) : A) • (algebraMap R A (d : R) • m) = m
          rw [← hu, ← mul_smul]
          simp⟩, rfl⟩
    · intro m
      obtain ⟨u, rfl⟩ := hπ_surj m
      have hu_rep : ∀ j : Fin t, ∃ (r : R) (d : S),
          u j * algebraMap R A (d : R) = algebraMap R A r := fun j => by
        obtain ⟨⟨r, d⟩, h⟩ := IsLocalization.surj S (u j)
        exact ⟨r, d, h⟩
      choose rnum rden hr using hu_rep
      let E : S := ∏ j : Fin t, rden j
      let w : Fin t → R := fun j => rnum j * ∏ k ∈ Finset.univ.erase j, (rden k : R)
      refine ⟨⟨Submodule.Quotient.mk w, E⟩, ?_⟩
      change algebraMap R A (E : R) • ∑ j, u j • g j = ∑ j : Fin t, algebraMap R A (w j) • g j
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_smul]
      congr 1
      have hE : (E : R) = (rden j : R) * ∏ k ∈ Finset.univ.erase j, (rden k : R) := by
        simp only [E, Submonoid.coe_finsetProd]
        rw [← Finset.mul_prod_erase Finset.univ (fun k => (rden k : R)) (Finset.mem_univ j)]
      rw [hE, map_mul]
      simp only [w, map_mul]
      rw [← hr j]
      ring
    · intro x y hxy
      suffices ∀ z : Lmod, f z = 0 → ∃ d : S, (d : R) • z = 0 by
        obtain ⟨d, hd⟩ := this (x - y) (by rw [map_sub, hxy, sub_self])
        exact ⟨d, sub_eq_zero.mp (by rwa [smul_sub] at hd)⟩
      intro z hz
      induction z using Submodule.Quotient.induction_on with
      | _ u =>
        have huK : (fun j => algebraMap R A (u j)) ∈ K := hz
        have hspan : (⟨fun j => algebraMap R A (u j), huK⟩ : K) ∈ Submodule.span A (Set.range v) :=
          hv ▸ Submodule.mem_top
        rw [Submodule.mem_span_range_iff_exists_fun] at hspan
        obtain ⟨c, hc⟩ := hspan
        have hc_val : ∀ j : Fin t,
            algebraMap R A (u j) = ∑ i : Fin s, c i * (v i : Fin t → A) j := by
          intro j
          have := congrFun (congrArg Subtype.val hc) j
          simpa using this.symm
        have hb_exists : ∀ i : Fin s, ∃ b : A, b * algebraMap R A (D i : R) = c i := fun i => by
          obtain ⟨uD, huD⟩ := IsLocalization.map_units A (D i)
          exact ⟨c i * ((uD⁻¹ : Aˣ) : A), by rw [← huD, mul_assoc]; simp⟩
        choose b hb using hb_exists
        have hb_rep : ∀ i : Fin s, ∃ (r : R) (d : S),
            b i * algebraMap R A (d : R) = algebraMap R A r := fun i => by
          obtain ⟨⟨r, d⟩, h⟩ := IsLocalization.surj S (b i)
          exact ⟨r, d, h⟩
        choose bnum bden hbrep using hb_rep
        let E : S := ∏ i : Fin s, bden i
        let q : Fin s → R := fun i => bnum i * ∏ k ∈ Finset.univ.erase i, (bden k : R)
        have hq_eq : ∀ i : Fin s,
            algebraMap R A (q i) = algebraMap R A (E : R) * b i := fun i => by
          have hE : (E : R) = (bden i : R) * ∏ k ∈ Finset.univ.erase i, (bden k : R) := by
            simp only [E, Submonoid.coe_finsetProd]
            rw [← Finset.mul_prod_erase Finset.univ (fun k => (bden k : R)) (Finset.mem_univ i)]
          rw [hE, map_mul]
          simp only [q, map_mul]
          rw [← hbrep i]
          ring
        have hmap_eq : ∀ j : Fin t,
            algebraMap R A ((E : R) * u j) = algebraMap R A (∑ i : Fin s, q i * a i j) := fun j => by
          rw [map_mul, hc_val j, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, hq_eq i, ha_eq i j, ← hb i]
          ring
        have hex : ∀ j : Fin t, ∃ e : S,
            (e : R) * ((E : R) * u j) = (e : R) * (∑ i : Fin s, q i * a i j) :=
          fun j => (IsLocalization.eq_iff_exists S A).mp (hmap_eq j)
        choose e he using hex
        let F : S := ∏ j : Fin t, e j
        refine ⟨F * E, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        refine ⟨fun i => (F : R) * q i, ?_⟩
        ext j
        change ∑ i : Fin s, ((F : R) * q i) * a i j = ((F : R) * (E : R)) * u j
        have hF : (F : R) = (e j : R) * ∏ k ∈ Finset.univ.erase j, (e k : R) := by
          simp only [F, Submonoid.coe_finsetProd]
          rw [← Finset.mul_prod_erase Finset.univ (fun k => (e k : R)) (Finset.mem_univ j)]
        have hsum : ∑ i : Fin s, ((F : R) * q i) * a i j = (F : R) * ∑ i : Fin s, q i * a i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, hF, mul_assoc, mul_comm (∏ k ∈ Finset.univ.erase j, (e k : R)),
          ← mul_assoc (e j : R), ← he j]
        ring
  have : IsLocalizedModule S (L.localizedModuleMkLinearMap S) :=
    ModuleCat.localizedModule_isLocalizedModule L S
  let eR : L.localizedModule S ≃ₗ[R] M :=
    IsLocalizedModule.linearEquiv S (L.localizedModuleMkLinearMap S) f
  let eA : L.localizedModule S ≃ₗ[A] M :=
    LinearEquiv.extendScalarsOfIsLocalization S A eR
  exact ⟨L, hLfin, ⟨eA.toModuleIso⟩⟩

private lemma localized_iso_quot_torsion {A : Type} [CommRing A]
    (S : Submonoid A) (x : A) (hx : x ∈ S) (M : ModuleCat.{0} A) :
    let T : Submodule A M :=
      { carrier := {m : M | ∃ k : ℕ, x ^ k • m = 0}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun {m₁ m₂} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₁ + k₂, by
          have h1' : (x ^ k₁ * x ^ k₂) • m₁ = 0 := by rw [mul_comm, mul_smul, h₁, smul_zero]
          have h2' : (x ^ k₁ * x ^ k₂) • m₂ = 0 := by rw [mul_smul, h₂, smul_zero]
          rw [pow_add, smul_add, h1', h2', add_zero]⟩
        smul_mem' := fun a {m} ⟨k, hk⟩ => ⟨k, by
          rw [smul_comm, hk, smul_zero]⟩ }
    let M' : ModuleCat.{0} A := ModuleCat.of A (M ⧸ T)
    IsSMulRegular M' x ∧ Nonempty (M.localizedModule S ≅ M'.localizedModule S) := by
  intro T M'
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ hu
    have hsub : x • (u₁ - u₂) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr hu
    refine sub_eq_zero.mp ?_
    generalize u₁ - u₂ = d at hsub ⊢
    induction d using Submodule.Quotient.induction_on with
    | _ m =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hsub
      obtain ⟨k, hk⟩ := hsub
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨k + 1, by rw [pow_succ, mul_smul]; exact hk⟩
  · let g : M →ₗ[A] M'.localizedModule S :=
      (M'.localizedModuleMkLinearMap S).comp T.mkQ
    have hg : IsLocalizedModule S g := by
      have hm' : IsLocalizedModule S (M'.localizedModuleMkLinearMap S) :=
        ModuleCat.localizedModule_isLocalizedModule M' S
      refine ⟨hm'.map_units, ?_, ?_⟩
      · intro y
        obtain ⟨⟨q, s⟩, hqs⟩ := hm'.surj y
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective T q
        exact ⟨⟨m, s⟩, hqs⟩
      · intro m₁ m₂ h
        obtain ⟨s, hs⟩ := hm'.exists_of_eq h
        have hsub : (s : A) • (m₁ - m₂) ∈ T := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul,
            Submodule.Quotient.mk_sub, smul_sub]
          exact sub_eq_zero.mpr hs
        obtain ⟨k, hk⟩ := hsub
        have hxk : x ^ k ∈ S := pow_mem hx k
        refine ⟨⟨x ^ k, hxk⟩ * s, ?_⟩
        change (x ^ k * (s : A)) • m₁ = (x ^ k * (s : A)) • m₂
        rw [← sub_eq_zero, ← smul_sub, mul_smul]
        exact hk
    have : IsLocalizedModule S (M.localizedModuleMkLinearMap S) :=
      ModuleCat.localizedModule_isLocalizedModule M S
    let eR : M.localizedModule S ≃ₗ[A] M'.localizedModule S :=
      IsLocalizedModule.linearEquiv S (M.localizedModuleMkLinearMap S) g
    let eS : M.localizedModule S ≃ₗ[Localization S] M'.localizedModule S :=
      LinearEquiv.extendScalarsOfIsLocalization S (Localization S) eR
    exact ⟨eS.toModuleIso⟩

private lemma ringKrullDim_le_of_forall_finite_projDim :
    ∀ (n : ℕ) (R : Type) [CommRing R] [IsNoetherianRing R],
      (∀ (M : ModuleCat.{0} R), Module.Finite R M →
        CategoryTheory.projectiveDimension M ≤ (n : WithBot ℕ∞)) →
      ringKrullDim R ≤ (n : WithBot ℕ∞)
  | 0, R, _, _, hpd => by
      have hle0 : Ring.KrullDimLE 0 R := by
        rw [Ring.krullDimLE_zero_iff]
        intro P hP
        refine Ideal.isMaximal_iff.mpr ⟨fun h1 => hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one), fun I x hPI hxP hxI => ?_⟩
        have hfin : Module.Finite R (ModuleCat.of R (R ⧸ I)) :=
          Module.Finite.quotient R I
        have hproj0 : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) 0 :=
          (CategoryTheory.projectiveDimension_le_iff _ 0).mp (hpd (ModuleCat.of R (R ⧸ I)) hfin)
        have hprojC : Projective (ModuleCat.of R (R ⧸ I)) :=
          CategoryTheory.projective_iff_hasProjectiveDimensionLT_one.mpr hproj0
        have hepi : Epi (ModuleCat.ofHom I.mkQ) :=
          (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective I)
        let secHom : ModuleCat.of R (R ⧸ I) ⟶ ModuleCat.of R R :=
          Projective.factorThru (𝟙 (ModuleCat.of R (R ⧸ I))) (ModuleCat.ofHom I.mkQ)
        have hsec_comp : secHom ≫ ModuleCat.ofHom I.mkQ = 𝟙 (ModuleCat.of R (R ⧸ I)) :=
          Projective.factorThru_comp (𝟙 _) (ModuleCat.ofHom I.mkQ)
        let sec : (R ⧸ I) →ₗ[R] R := secHom.hom
        have hsec_apply : ∀ y : R ⧸ I, I.mkQ (sec y) = y := fun y =>
          LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hsec_comp) y
        let e : R := 1 - sec (I.mkQ 1)
        have heI : e ∈ I := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change I.mkQ (1 - sec (I.mkQ 1)) = 0
          rw [map_sub, hsec_apply (I.mkQ 1), sub_self]
        have hxsec : x * sec (I.mkQ 1) = 0 := by
          have h1 : x • sec (I.mkQ 1) = sec (x • I.mkQ 1) := (map_smul sec x (I.mkQ 1)).symm
          have h2 : x • I.mkQ 1 = 0 := by
            rw [← map_smul, smul_eq_mul, mul_one]
            exact (Submodule.Quotient.mk_eq_zero I).mpr hxI
          rw [smul_eq_mul] at h1
          rw [h1, h2, map_zero]
        have h1meP : sec (I.mkQ 1) ∈ P := by
          have hmul : x * sec (I.mkQ 1) ∈ P := by rw [hxsec]; exact P.zero_mem
          exact (hP.mem_or_mem hmul).resolve_left hxP
        have hsum : e + sec (I.mkQ 1) = 1 := sub_add_cancel 1 _
        rw [← hsum]
        exact I.add_mem heI (hPI h1meP)
      simpa using Ring.krullDimLE_iff.mp hle0
  | n + 1, R, _, _, hpd => by
      rw [ringKrullDim, Order.krullDim]
      refine iSup_le fun p => ?_
      cases hlen : p.length with
      | zero =>
        exact WithBot.coe_le_coe.mpr bot_le
      | succ k =>
        let Q_spec : PrimeSpectrum R := p (Fin.last p.length)
        let P_spec : PrimeSpectrum R := p ⟨k, by omega⟩
        have hPQ_lt : P_spec < Q_spec :=
          p.strictMono (show (⟨k, by omega⟩ : Fin (p.length + 1)) < Fin.last p.length by
            simp [Fin.lt_def, hlen])
        let A := Localization.AtPrime Q_spec.asIdeal
        have : IsNoetherianRing A :=
          IsLocalization.isNoetherianRing Q_spec.asIdeal.primeCompl A inferInstance
        have hpdA : ∀ (M : ModuleCat.{0} A), Module.Finite A M →
            CategoryTheory.projectiveDimension M ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
          intro M hM
          obtain ⟨L, hLfin, ⟨eLM⟩⟩ := exists_fg_localized_iso Q_spec.asIdeal.primeCompl M
          calc
            CategoryTheory.projectiveDimension M =
                CategoryTheory.projectiveDimension (L.localizedModule Q_spec.asIdeal.primeCompl) :=
              (CategoryTheory.projectiveDimension_eq_of_iso eLM).symm
            _ ≤ CategoryTheory.projectiveDimension L :=
              ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule
                Q_spec.asIdeal.primeCompl L
            _ ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := hpd L hLfin
        let eA : PrimeSpectrum A ≃o Set.Iic Q_spec :=
          IsLocalization.AtPrime.primeSpectrumOrderIso A Q_spec.asIdeal
        let PA_spec : PrimeSpectrum A := eA.symm ⟨P_spec, Set.mem_Iic.mpr hPQ_lt.le⟩
        let QA_spec : PrimeSpectrum A := eA.symm ⟨Q_spec, Set.mem_Iic.mpr le_rfl⟩
        have hPA_lt_QA : PA_spec < QA_spec := eA.symm.strictMono hPQ_lt
        have hPA_lt_max : PA_spec.asIdeal < IsLocalRing.maximalIdeal A :=
          lt_of_lt_of_le hPA_lt_QA (IsLocalRing.le_maximalIdeal QA_spec.isPrime.ne_top)
        obtain ⟨x, hx_max, hx_not_PA⟩ := SetLike.exists_of_lt hPA_lt_max
        let B := Localization.AtPrime PA_spec.asIdeal
        have : IsNoetherianRing B :=
          IsLocalization.isNoetherianRing PA_spec.asIdeal.primeCompl B inferInstance
        have hpdB : ∀ (N : ModuleCat.{0} B), Module.Finite B N →
            CategoryTheory.projectiveDimension N ≤ (n : WithBot ℕ∞) := by
          intro N hN
          obtain ⟨M, hMfin, ⟨eMN⟩⟩ := exists_fg_localized_iso PA_spec.asIdeal.primeCompl N
          obtain ⟨hreg, ⟨eMM'⟩⟩ := localized_iso_quot_torsion PA_spec.asIdeal.primeCompl x hx_not_PA M
          let T : Submodule A M :=
            { carrier := {m : M | ∃ j : ℕ, x ^ j • m = 0}
              zero_mem' := ⟨0, by simp⟩
              add_mem' := fun {m₁ m₂} ⟨j₁, h₁⟩ ⟨j₂, h₂⟩ => ⟨j₁ + j₂, by
                have h1' : (x ^ j₁ * x ^ j₂) • m₁ = 0 := by rw [mul_comm, mul_smul, h₁, smul_zero]
                have h2' : (x ^ j₁ * x ^ j₂) • m₂ = 0 := by rw [mul_smul, h₂, smul_zero]
                rw [pow_add, smul_add, h1', h2', add_zero]⟩
              smul_mem' := fun a {m} ⟨j, hj⟩ => ⟨j, by rw [smul_comm, hj, smul_zero]⟩ }
          let M' : ModuleCat.{0} A := ModuleCat.of A (M ⧸ T)
          have hM'fin : Module.Finite A M' := Module.Finite.quotient A T
          have hQfin : Module.Finite A (ModuleCat.of A (QuotSMulTop x M')) :=
            Module.Finite.quotient A _
          have hsucc :
              CategoryTheory.projectiveDimension (ModuleCat.of A (QuotSMulTop x M')) =
                CategoryTheory.projectiveDimension M' + 1 :=
            ModuleCat.projectiveDimension_quotSMulTop_eq_succ_of_isSMulRegular M' x hreg hx_max
          have hM'pd : CategoryTheory.projectiveDimension M' ≤ (n : WithBot ℕ∞) := by
            have h1 : CategoryTheory.projectiveDimension M' + ((1 : ℕ) : WithBot ℕ∞) ≤
                (n : WithBot ℕ∞) + ((1 : ℕ) : WithBot ℕ∞) := by
              have h2 := hpdA (ModuleCat.of A (QuotSMulTop x M')) hQfin
              rw [hsucc, Nat.cast_add] at h2
              simpa only [Nat.cast_one] using h2
            exact ENat.WithBot.add_le_add_natCast_right_iff.mp h1
          calc
            CategoryTheory.projectiveDimension N =
                CategoryTheory.projectiveDimension (M.localizedModule PA_spec.asIdeal.primeCompl) :=
              (CategoryTheory.projectiveDimension_eq_of_iso eMN).symm
            _ = CategoryTheory.projectiveDimension (M'.localizedModule PA_spec.asIdeal.primeCompl) :=
              CategoryTheory.projectiveDimension_eq_of_iso eMM'
            _ ≤ CategoryTheory.projectiveDimension M' :=
              ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule
                PA_spec.asIdeal.primeCompl M'
            _ ≤ (n : WithBot ℕ∞) := hM'pd
        have hdimB : ringKrullDim B ≤ (n : WithBot ℕ∞) :=
          ringKrullDim_le_of_forall_finite_projDim n B hpdB
        let eB : PrimeSpectrum B ≃o Set.Iic PA_spec :=
          IsLocalization.AtPrime.primeSpectrumOrderIso B PA_spec.asIdeal
        let q : LTSeries (PrimeSpectrum B) :=
          { length := k
            toFun := fun i =>
              eB.symm ⟨eA.symm ⟨p ⟨i.1, by omega⟩,
                Set.mem_Iic.mpr (p.strictMono.monotone (show (⟨i.1, by omega⟩ : Fin (p.length + 1)) ≤ Fin.last p.length by
                  simp [Fin.le_def, hlen]))⟩,
                Set.mem_Iic.mpr (eA.symm.monotone (p.strictMono.monotone (show (⟨i.1, by omega⟩ : Fin (p.length + 1)) ≤ ⟨k, by omega⟩ by
                  simp [Fin.le_def]; omega)))⟩
            step := fun i =>
              eB.symm.strictMono (eA.symm.strictMono (p.strictMono (show (⟨i.1, by omega⟩ : Fin (p.length + 1)) < ⟨i.1 + 1, by omega⟩ by
                simp [Fin.lt_def]))) }
        have hq_le : (k : WithBot ℕ∞) ≤ ringKrullDim B :=
          le_iSup (fun s : LTSeries (PrimeSpectrum B) => (s.length : WithBot ℕ∞)) q
        have hk_le : (k : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := hq_le.trans hdimB
        have hk_nat : k ≤ n := by
          exact_mod_cast hk_le
        exact_mod_cast Nat.succ_le_succ hk_nat

private lemma projectiveDimension_le_of_projDim_le {R : Type} [Ring R]
    {M : ModuleCat.{0} R} {n : ℕ} (h : projDim R M ≤ (n : ℕ∞)) :
    CategoryTheory.projectiveDimension M ≤ (n : WithBot ℕ∞) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  rw [CategoryTheory.projectiveDimension_le_iff]
  change HasProjectiveDimensionLT M (n + 1)
  rw [CategoryTheory.hasProjectiveDimensionLT_iff]
  intro i hi Y e
  have hsub : Subsingleton (Ext.{0} M Y i) := by
    by_contra hns
    have hnt : Nontrivial (Ext.{0} M Y i) := not_subsingleton_iff_nontrivial.mp hns
    have hle : (i : ℕ∞) ≤ projDim R M :=
      le_iSup_of_le Y (le_iSup_of_le i (le_iSup_of_le hnt le_rfl))
    exact not_lt_of_ge (hle.trans h) (Nat.cast_lt.mpr (Nat.lt_of_succ_le hi))
  exact Subsingleton.elim e 0


private lemma hasKrullDevLe_of_commRing_leftGlobalDim_le {C : Type} [CommRing C]
    [IsNoetherianRing C] (n : ℕ) (hgd : leftGlobalDim C ≤ (n : ℕ∞)) :
    HasKrullDevLe n (Set.univ : Set (Ideal C)) := by
  have hpd : ∀ (M : ModuleCat.{0} C), Module.Finite C M →
      CategoryTheory.projectiveDimension M ≤ (n : WithBot ℕ∞) := fun M _ =>
    projectiveDimension_le_of_projDim_le ((le_iSup (projDim C) M).trans hgd)
  have hdimC : ringKrullDim C ≤ (n : WithBot ℕ∞) :=
    ringKrullDim_le_of_forall_finite_projDim n C hpd
  exact hasKrullDevLe_of_ringKrullDim_le n C hdimC

private lemma mul_pow_mem_of_regL {R : Type} [Ring R] (P : Submodule R R) (c : R)
    (hcregL : ∀ x : R, x * c ∈ P → x ∈ P) :
    ∀ (m : ℕ) (x : R), x * c ^ m ∈ P → x ∈ P
  | 0, x, hx => by simpa using hx
  | m + 1, x, hx => by
      apply mul_pow_mem_of_regL P c hcregL m x
      apply hcregL
      simpa [pow_succ, mul_assoc] using hx

private def mulRightMap {R : Type} [Ring R] (d : R) : R →ₗ[R] R where
  toFun r := r * d
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := mul_assoc _ _ _

private lemma hasKrullDevLe_regular_drop {R : Type} [Ring R]
    (P : Submodule R R) (c : R) (hcregL : ∀ x : R, x * c ∈ P → x ∈ P)
    (k : ℕ) (hk : HasKrullDevLe (k + 1) {I : Submodule R R | P ≤ I}) :
    HasKrullDevLe k {I : Submodule R R | P ≤ I ∧ c ∈ I} := by
  let a : ℕ → Submodule R R := fun i => P ⊔ Submodule.span R {c ^ i}
  have ha_mem : ∀ i, a i ∈ {I : Submodule R R | P ≤ I} := fun i => (le_sup_left : P ≤ a i)
  have ha_anti : ∀ i, a (i + 1) ≤ a i := fun i => by
    refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_sup_right ?_
    rw [pow_succ']
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  obtain ⟨N, hN⟩ := hk a ha_mem ha_anti
  have hInt := hN N le_rfl
  let f : Submodule R R → Submodule R R := fun I => P ⊔ I.map (mulRightMap (c ^ N))
  refine hasKrullDevLe_of_orderMap k f ?_ ?_ hInt
  · rintro I ⟨hPI, hcI⟩
    refine ⟨(le_sup_left : P ≤ f I), ?_, ?_⟩
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.mem_sup_right ⟨c, hcI, ?_⟩
      change c * c ^ N = c ^ (N + 1)
      rw [← pow_succ']
    · refine sup_le le_sup_left ?_
      rintro _ ⟨r, _, rfl⟩
      refine Submodule.mem_sup_right ?_
      change r * c ^ N ∈ Submodule.span R {c ^ N}
      exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  · rintro I ⟨hPI, _⟩ J ⟨hPJ, _⟩
    constructor
    · intro hle r hrI
      have hmem : r * c ^ N ∈ f J := hle (Submodule.mem_sup_right ⟨r, hrI, rfl⟩)
      rcases Submodule.mem_sup.mp hmem with ⟨p, hpP, _, ⟨s, hsJ, rfl⟩, heq⟩
      have hsub : (r - s) * c ^ N ∈ P := by
        have h1 : (r - s) * c ^ N = p := by
          rw [sub_mul, sub_eq_iff_eq_add]
          simpa [mulRightMap, add_comm] using heq.symm
        rw [h1]
        exact hpP
      have hrs : r - s ∈ P := mul_pow_mem_of_regL P c hcregL N (r - s) hsub
      have hrsJ : r - s ∈ J := hPJ hrs
      simpa using J.add_mem hrsJ hsJ
    · intro hIJ
      exact sup_le_sup_left (Submodule.map_mono hIJ) P


-- Part 3: PBW / filtered-to-graded regular commutative descent

private lemma hasKrullDevLe_of_strictMono {L₁ L₂ : Type} [PartialOrder L₁] [PartialOrder L₂] :
    ∀ (k : ℕ) {S₁ : Set L₁} {S₂ : Set L₂} (f : L₁ → L₂),
      (∀ x ∈ S₁, f x ∈ S₂) →
      (∀ x ∈ S₁, ∀ y ∈ S₁, x ≤ y → f x ≤ f y) →
      (∀ x ∈ S₁, ∀ y ∈ S₁, x ≤ y → f x = f y → x = y) →
      HasKrullDevLe k S₂ → HasKrullDevLe k S₁
  | 0, _, _, f, hmem, hmono, hstrict, hS₂ => fun a ha hanti => by
      have hb_mem : ∀ i, f (a i) ∈ _ := fun i => hmem (a i) (ha i)
      have hb_anti : ∀ i, f (a (i + 1)) ≤ f (a i) :=
        fun i => hmono _ (ha (i + 1)) _ (ha i) (hanti i)
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) hb_mem hb_anti
      exact ⟨N, fun i hi => hstrict _ (ha (i + 1)) _ (ha i) (hanti i) (hN i hi)⟩
  | k + 1, _, _, f, hmem, hmono, hstrict, hS₂ => fun a ha hanti => by
      have hb_mem : ∀ i, f (a i) ∈ _ := fun i => hmem (a i) (ha i)
      have hb_anti : ∀ i, f (a (i + 1)) ≤ f (a i) :=
        fun i => hmono _ (ha (i + 1)) _ (ha i) (hanti i)
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) hb_mem hb_anti
      refine ⟨N, fun i hi => ?_⟩
      refine hasKrullDevLe_of_strictMono k f ?_ ?_ ?_ (hN i hi)
      · rintro x ⟨hxS, hlo, hhi⟩
        exact ⟨hmem x hxS,
          hmono _ (ha (i + 1)) _ hxS hlo,
          hmono _ hxS _ (ha i) hhi⟩
      · intro x hx y hy hxy
        exact hmono x hx.1 y hy.1 hxy
      · intro x hx y hy hxy hfx
        exact hstrict x hx.1 y hy.1 hxy hfx

private def grIdeal {R G : Type} [Ring R] [CommRing G]
    (F : ℕ → AddSubgroup R) (A : ℕ → AddSubgroup G) [GradedRing A]
    (gr : ∀ k : ℕ, F k →+ G)
    (hFmul : ∀ i j : ℕ, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j))
    (hgr_mem : ∀ k (x : F k), gr k x ∈ A k)
    (hgr_surj : ∀ k, ∀ g ∈ A k, ∃ x : F k, gr k x = g)
    (hgr_mul : ∀ i j (x : F i) (y : F j) (hxy : (x : R) * (y : R) ∈ F (i + j)),
      gr (i + j) ⟨(x : R) * (y : R), hxy⟩ = gr i x * gr j y)
    (I : Submodule R R) : Ideal G where
  carrier := {g : G | ∀ k : ℕ, ∃ x : F k, (x : R) ∈ I ∧ gr k x = (DirectSum.decompose A g k : G)}
  zero_mem' := fun k => ⟨0, by simp, by simp⟩
  add_mem' := fun {g₁ g₂} h₁ h₂ k => by
    obtain ⟨x₁, hx₁I, hx₁⟩ := h₁ k
    obtain ⟨x₂, hx₂I, hx₂⟩ := h₂ k
    refine ⟨x₁ + x₂, I.add_mem hx₁I hx₂I, ?_⟩
    rw [map_add, hx₁, hx₂]
    change (GradedRing.proj A k g₁) + (GradedRing.proj A k g₂) = GradedRing.proj A k (g₁ + g₂)
    exact (map_add (GradedRing.proj A k) g₁ g₂).symm
  smul_mem' := fun g {h} hh k => by
    classical
    have hproj_sum : ∀ (S : Finset ℕ) (f : ℕ → G),
        (∀ m ∈ S, ∃ x : F k, (x : R) ∈ I ∧ gr k x = f m) →
        ∃ x : F k, (x : R) ∈ I ∧ gr k x = ∑ m ∈ S, f m := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => exact ⟨0, by simp, by simp⟩
      | @insert a S ha ih =>
        obtain ⟨xa, hxaI, hxa⟩ := hf a (Finset.mem_insert_self a S)
        obtain ⟨xS, hxSI, hxS⟩ := ih (fun m hm => hf m (Finset.mem_insert_of_mem hm))
        refine ⟨xa + xS, I.add_mem hxaI hxSI, ?_⟩
        rw [map_add, hxa, hxS, Finset.sum_insert ha]
    have hg_eq : g = ∑ i ∈ (DirectSum.decompose A g).support, (DirectSum.decompose A g i : G) :=
      (DirectSum.sum_support_decompose A g).symm
    have hh_eq : h = ∑ j ∈ (DirectSum.decompose A h).support, (DirectSum.decompose A h j : G) :=
      (DirectSum.sum_support_decompose A h).symm
    have hmul_eq : g • h =
        ∑ i ∈ (DirectSum.decompose A g).support,
          ∑ j ∈ (DirectSum.decompose A h).support,
            (DirectSum.decompose A g i : G) * (DirectSum.decompose A h j : G) := by
      change g * h = _
      conv_lhs => rw [hg_eq, hh_eq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    have hcomp_eq : (DirectSum.decompose A (g • h) k : G) =
        ∑ i ∈ (DirectSum.decompose A g).support,
          ∑ j ∈ (DirectSum.decompose A h).support,
            (DirectSum.decompose A
              ((DirectSum.decompose A g i : G) * (DirectSum.decompose A h j : G)) k : G) := by
      change GradedRing.proj A k (g • h) =
        ∑ i ∈ (DirectSum.decompose A g).support,
          ∑ j ∈ (DirectSum.decompose A h).support,
            GradedRing.proj A k ((DirectSum.decompose A g i : G) * (DirectSum.decompose A h j : G))
      rw [hmul_eq, map_sum]
      refine Finset.sum_congr rfl fun i _ => map_sum (GradedRing.proj A k) _ _
    rw [hcomp_eq]
    refine hproj_sum _ _ fun i _ => hproj_sum _ _ fun j _ => ?_
    obtain ⟨x, hx⟩ := hgr_surj i (DirectSum.decompose A g i : G) (DirectSum.decompose A g i).2
    obtain ⟨y, hyI, hy⟩ := hh j
    have hxyF : (x : R) * (y : R) ∈ F (i + j) := hFmul i j x.1 x.2 y.1 y.2
    have hxyA : (DirectSum.decompose A g i : G) * (DirectSum.decompose A h j : G) ∈ A (i + j) := by
      rw [← hx, ← hy, ← hgr_mul i j x y hxyF]
      exact hgr_mem (i + j) ⟨(x : R) * (y : R), hxyF⟩
    by_cases hijk : i + j = k
    · subst hijk
      rw [DirectSum.decompose_of_mem_same A hxyA]
      refine ⟨⟨(x : R) * (y : R), hxyF⟩, I.smul_mem (x : R) hyI, ?_⟩
      rw [hgr_mul i j x y hxyF, hx, hy]
    · rw [DirectSum.decompose_of_mem_ne A hxyA hijk]
      exact ⟨0, by simp, by simp⟩

end OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H2

open OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro R _ _ _ n hn ⟨F, G, _, _, A, _, gr, _, _, hFmul, hFexh, hgr_mem, hgr_surj,
    hgr0, hgr_succ, hgr_mul, hgdG⟩ P _ _ _ c hcregL _
  have hG_dev : HasKrullDevLe n (Set.univ : Set (Ideal G)) :=
    hasKrullDevLe_of_commRing_leftGlobalDim_le n hgdG
  let φ : Submodule R R → Ideal G :=
    grIdeal F A gr hFmul hgr_mem hgr_surj hgr_mul
  have hφ_mono : ∀ I J : Submodule R R, I ≤ J → φ I ≤ φ J := by
    intro I J hIJ g hg k
    obtain ⟨x, hxI, hx⟩ := hg k
    exact ⟨x, hIJ hxI, hx⟩
  have hφ_strict : ∀ I J : Submodule R R, I ≤ J → φ I = φ J → I = J := by
    intro I J hIJ heq
    have hstep : ∀ k : ℕ, ∀ x : F k, (x : R) ∈ J → (x : R) ∈ I := by
      intro k
      induction k with
      | zero =>
        intro x hxJ
        have hmemJ : gr 0 x ∈ φ J := by
          intro m
          by_cases hm : 0 = m
          · subst hm
            rw [DirectSum.decompose_of_mem_same A (hgr_mem 0 x)]
            exact ⟨x, hxJ, rfl⟩
          · rw [DirectSum.decompose_of_mem_ne A (hgr_mem 0 x) hm]
            exact ⟨0, by simp, by simp⟩
        have hmemI : gr 0 x ∈ φ I := heq ▸ hmemJ
        obtain ⟨y, hyI, hy⟩ := hmemI 0
        rw [DirectSum.decompose_of_mem_same A (hgr_mem 0 x)] at hy
        have hsub0 : gr 0 (x - y) = 0 := by rw [map_sub, hy, sub_self]
        have hxy0 : ((x - y : F 0) : R) = 0 := hgr0 (x - y) hsub0
        have hx_eq : (x : R) = (y : R) := sub_eq_zero.mp hxy0
        exact hx_eq ▸ hyI
      | succ k ih =>
        intro x hxJ
        have hmemJ : gr (k + 1) x ∈ φ J := by
          intro m
          by_cases hm : k + 1 = m
          · subst hm
            rw [DirectSum.decompose_of_mem_same A (hgr_mem (k + 1) x)]
            exact ⟨x, hxJ, rfl⟩
          · rw [DirectSum.decompose_of_mem_ne A (hgr_mem (k + 1) x) hm]
            exact ⟨0, by simp, by simp⟩
        have hmemI : gr (k + 1) x ∈ φ I := heq ▸ hmemJ
        obtain ⟨y, hyI, hy⟩ := hmemI (k + 1)
        rw [DirectSum.decompose_of_mem_same A (hgr_mem (k + 1) x)] at hy
        have hsub0 : gr (k + 1) (x - y) = 0 := by rw [map_sub, hy, sub_self]
        have hsubF : ((x - y : F (k + 1)) : R) ∈ F k := hgr_succ k (x - y) hsub0
        have hsubJ : ((x - y : F (k + 1)) : R) ∈ J := J.sub_mem hxJ (hIJ hyI)
        have hsubI : ((x - y : F (k + 1)) : R) ∈ I := ih ⟨((x - y : F (k + 1)) : R), hsubF⟩ hsubJ
        have hadd : (x : R) = (y : R) + ((x - y : F (k + 1)) : R) := by
          change (x : R) = (y : R) + ((x : R) - (y : R))
          abel
        rw [hadd]
        exact I.add_mem hyI hsubI
    refine le_antisymm hIJ fun r hrJ => ?_
    obtain ⟨k, hk⟩ := hFexh r
    exact hstep k ⟨r, hk⟩ hrJ
  have hR_dev : HasKrullDevLe n (Set.univ : Set (Submodule R R)) :=
    hasKrullDevLe_of_strictMono n φ (fun _ _ => Set.mem_univ _)
      (fun I _ J _ h => hφ_mono I J h) (fun I _ J _ h1 h2 => hφ_strict I J h1 h2) hG_dev
  have hP_dev : HasKrullDevLe n {I : Submodule R R | P ≤ I} :=
    hasKrullDevLe_mono n (Set.subset_univ _) hR_dev
  have hn' : (n - 1) + 1 = n := by omega
  rw [← hn'] at hP_dev
  exact hasKrullDevLe_regular_drop P c hcregL (n - 1) hP_dev
