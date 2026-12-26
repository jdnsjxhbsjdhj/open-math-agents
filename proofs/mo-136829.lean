import OMAStatements.S_mo_136829
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_136829

lemma rel_of {n : ℕ} (t t' : Fin (n + 1) → ℂ) (hz : ∀ i, t i = 0 ↔ t' i = 0)
    (hp : ∏ i, t i = ∏ i, t' i) :
    ∃ σ : Fin (n + 1) → ℂˣ, ∏ i, σ i = 1 ∧ t' = actBase σ t := by
  classical
  have hex : ∀ i, ∃ u : ℂˣ, t' i = (u : ℂ) * t i := by
    intro i
    by_cases h : t i = 0
    · exact ⟨1, by simp [h, (hz i).1 h]⟩
    · have h' : t' i ≠ 0 := fun h0 => h ((hz i).2 h0)
      exact ⟨Units.mk0 (t' i / t i) (div_ne_zero h' h), by simp [h]⟩
  choose τ hτ using hex
  by_cases hj : ∃ j, t j = 0
  · obtain ⟨j, hj⟩ := hj
    refine ⟨fun i => τ i * (if i = j then (∏ i, τ i)⁻¹ else 1), ?_, ?_⟩
    · rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    · funext i
      by_cases hi : i = j
      · subst hi
        simp [actBase, hj, (hz i).1 hj]
      · simp [actBase, hi, hτ i]
  · push Not at hj
    refine ⟨τ, ?_, funext hτ⟩
    have h0 : ∏ i, t i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hj i
    have h1 : ∏ i, t i = (∏ i, (τ i : ℂ)) * ∏ i, t i := by
      rw [← Finset.prod_mul_distrib]
      exact hp.trans (Finset.prod_congr rfl fun i _ => hτ i)
    apply Units.ext
    rw [Units.coe_prod, Units.val_one]
    exact mul_right_cancel₀ h0 (by rw [one_mul]; exact h1.symm)

lemma prod_act {n : ℕ} (σ : Fin (n + 1) → ℂˣ) (h : ∏ i, σ i = 1) (t : Fin (n + 1) → ℂ) :
    ∏ i, actBase σ t i = ∏ i, t i := by
  have := congrArg (Units.val) h
  rw [Units.coe_prod, Units.val_one] at this
  simp only [actBase]
  rw [Finset.prod_mul_distrib, this, one_mul]

lemma zero_inv {n : ℕ} {M : Type} (act : (Fin (n + 1) → ℂˣ) → M → M)
    (p : M → (Fin (n + 1) → ℂ))
    (hp : ∀ σ m, ∏ i, σ i = 1 → p (act σ m) = actBase σ (p m)) (x y : M)
    (h : Quot.mk (rel act) x = Quot.mk (rel act) y) (i : Fin (n + 1)) :
    p x i = 0 ↔ p y i = 0 := by
  have := congrArg (Quot.lift (fun m => p m i = 0) (by
    rintro a b ⟨σ, h1, rfl⟩
    simp [hp σ a h1, actBase])) h
  exact iff_of_eq this

def sec {n : ℕ} (j : Fin (n + 1)) (s : ℂ) : U n :=
  ⟨Function.update 1 j s, by
    have key : ∀ i, Function.update (1 : Fin (n + 1) → ℂ) j s i = 0 → i = j := by
      intro i hi
      by_contra h
      simp [Function.update_of_ne h] at hi
    intro a b ha hb
    rw [key a ha, key b hb]⟩

lemma sec_cont {n : ℕ} (j : Fin (n + 1)) : Continuous (sec j) := by
  refine Continuous.subtype_mk (f := fun s : ℂ => Function.update (1 : Fin (n + 1) → ℂ) j s) ?_ _
  exact continuous_const.update j continuous_id

lemma sec_prod {n : ℕ} (j : Fin (n + 1)) (s : ℂ) : ∏ i, (sec j s).1 i = s := by
  simp [sec, Finset.prod_update_of_mem]

lemma sec_zero {n : ℕ} (j : Fin (n + 1)) (s : ℂ) (i : Fin (n + 1)) :
    (sec j s).1 i = 0 ↔ i = j ∧ s = 0 := by
  by_cases h : i = j
  · subst h; simp [sec]
  · simp [sec, h]

lemma relU {n : ℕ} (t t' : U n) (hz : ∀ i, t.1 i = 0 ↔ t'.1 i = 0)
    (hp : ∏ i, t.1 i = ∏ i, t'.1 i) : rel (actU (n := n)) t t' := by
  obtain ⟨σ, h1, h2⟩ := rel_of t.1 t'.1 hz hp
  exact ⟨σ, h1, Subtype.ext h2⟩

lemma mk_sec {n : ℕ} (j : Fin (n + 1)) (t : U n) (h : ∀ i, i ≠ j → t.1 i ≠ 0) :
    Quot.mk (rel (actU (n := n))) (sec j (∏ i, t.1 i)) = Quot.mk _ t := by
  refine Quot.sound (relU _ _ (fun i => ?_) (sec_prod _ _))
  rw [sec_zero, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨rfl, k, -, hk⟩
    by_cases hki : k = i
    · exact hki ▸ hk
    · exact absurd hk (h k hki)
  · intro hi
    exact ⟨by_contra fun hne => h i hne hi, i, Finset.mem_univ _, hi⟩

lemma exists_idx {n : ℕ} (t : U n) : ∃ j, ∀ i, i ≠ j → t.1 i ≠ 0 := by
  by_cases h : ∃ j, t.1 j = 0
  · obtain ⟨j, hj⟩ := h
    exact ⟨j, fun i hi h0 => hi (t.2 i j h0 hj)⟩
  · push Not at h
    exact ⟨0, fun i _ => h i⟩

def qq (n : ℕ) : Quot (rel (actU (n := n))) → ℂ :=
  Quot.lift (fun t => ∏ i, t.1 i) (by
    rintro a b ⟨σ, h1, rfl⟩
    exact (prod_act σ h1 a.1).symm)

lemma sec_open {n : ℕ} (j : Fin (n + 1)) :
    Topology.IsOpenEmbedding (fun s => Quot.mk (rel (actU (n := n))) (sec j s)) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_quot_mk.comp (sec_cont j)) ?_ ?_
  · intro a b h
    have := congrArg (qq n) h
    simpa [qq, sec_prod] using this
  · intro W hW
    have hc : ∀ i, Continuous (fun t : U n => t.1 i) := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    rw [← isQuotientMap_quot_mk.isOpen_preimage]
    have : Quot.mk (rel (actU (n := n))) ⁻¹'
        ((fun s => Quot.mk (rel (actU (n := n))) (sec j s)) '' W) =
        (⋂ i, {t : U n | i ≠ j → t.1 i ≠ 0}) ∩ (fun t : U n => ∏ i, t.1 i) ⁻¹' W := by
      ext t
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨s, hs, h⟩
        constructor
        · intro i hi h0
          exact hi ((sec_zero j s i).1
            ((zero_inv actU (fun t : U n => t.1) (fun _ _ _ => rfl) _ _ h i).2 h0)).1
        · have := congrArg (qq n) h
          simp only [qq, sec_prod] at this
          exact this ▸ hs
      · rintro ⟨h, hW⟩
        exact ⟨_, hW, mk_sec j t h⟩
    rw [this]
    refine IsOpen.inter (isOpen_iInter_of_finite fun i => ?_)
      (hW.preimage (continuous_finsetProd _ fun i _ => hc i))
    by_cases hi : i = j
    · simp [hi]
    · simp only [ne_eq, hi, not_false_eq_true, true_imp_iff]
      exact isOpen_ne_fun (hc i) continuous_const

lemma part4 (n : ℕ) :
    Nat.card {z : Quot (rel (actBase (n := n))) // ∃ t, z = Quot.mk _ t ∧ ∏ i, t i = 0}
      = 2 ^ (n + 1) - 1 := by
  classical
  let f : {S : Finset (Fin (n + 1)) // S ≠ ∅} →
      {z : Quot (rel (actBase (n := n))) // ∃ t, z = Quot.mk _ t ∧ ∏ i, t i = 0} :=
    fun S => ⟨Quot.mk _ (fun i => if i ∈ S.1 then 0 else 1), _, rfl, by
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 S.2
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])⟩
  have hf : Function.Bijective f := by
    constructor
    · intro S T h
      have h' := congrArg Subtype.val h
      apply Subtype.ext
      ext i
      have := zero_inv actBase (fun t => t) (fun _ _ _ => rfl) _ _ h' i
      simpa using this
    · rintro ⟨z, t, rfl, ht⟩
      obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 ht
      refine ⟨⟨Finset.univ.filter (fun i => t i = 0),
        Finset.nonempty_iff_ne_empty.1 ⟨k, by simp [hk]⟩⟩, Subtype.ext (Quot.sound ?_)⟩
      refine rel_of _ _ (fun i => by simp) ?_
      rw [ht]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp

end OMA_Helpers

open OMA.S_mo_136829 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_136829.main := by
  intro n
  refine ⟨?_, ⟨qq n, fun _ => rfl, ?_, ?_, ?_, ?_⟩, part4 n, ?_⟩
  · intro σ t h1 h
    have hi : ∀ i, t.1 i ≠ 0 → σ i = 1 := by
      intro i hi
      have h2 : (σ i : ℂ) * t.1 i = t.1 i := congrFun (congrArg Subtype.val h) i
      exact Units.ext (mul_right_cancel₀ hi (by simpa using h2))
    obtain ⟨j, hj⟩ := exists_idx t
    funext i
    by_cases hij : i = j
    · subst hij
      rw [Finset.prod_eq_single i (fun k _ hk => hi k (hj k hk)) (by simp)] at h1
      exact h1
    · exact hi i (hj i hij)
  · exact fun s => ⟨Quot.mk _ (sec 0 s), sec_prod 0 s⟩
  · apply IsLocalHomeomorph.mk
    rintro ⟨t⟩
    obtain ⟨j, hj⟩ := exists_idx t
    refine ⟨((sec_open j).toOpenPartialHomeomorph _).symm, ?_, ?_⟩
    · simp only [OpenPartialHomeomorph.symm_source,
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨_, mk_sec j t hj⟩
    · intro x hx
      simp only [OpenPartialHomeomorph.symm_source,
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hx
      obtain ⟨s, rfl⟩ := hx
      have h2 := ((sec_open j).toOpenPartialHomeomorph _).left_inv
        (x := s) (by simp)
      simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h2
      exact (sec_prod j s).trans h2.symm
  · intro s hs
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨Quot.mk _ (sec 0 s), sec_prod 0 s⟩⟩⟩
    rintro ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩
    have ha' : ∏ i, a.1 i = s := ha
    have hb' : ∏ i, b.1 i = s := hb
    refine Subtype.ext (Quot.sound (relU a b (fun i => ?_) (ha'.trans hb'.symm)))
    have h1 := Finset.prod_ne_zero_iff.1 (ha'.symm ▸ hs) i (Finset.mem_univ i)
    have h2 := Finset.prod_ne_zero_iff.1 (hb'.symm ▸ hs) i (Finset.mem_univ i)
    exact iff_of_false h1 h2
  · let f : Fin (n + 1) → (qq n ⁻¹' {0}) := fun j => ⟨Quot.mk _ (sec j 0), sec_prod j 0⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b h
        have := zero_inv actU (fun t : U n => t.1) (fun _ _ _ => rfl) _ _
          (congrArg Subtype.val h) a
        simpa [sec_zero] using this
      · rintro ⟨⟨t⟩, ht⟩
        have ht' : ∏ i, t.1 i = 0 := ht
        obtain ⟨j, hj⟩ := exists_idx t
        refine ⟨j, Subtype.ext ?_⟩
        have := mk_sec j t hj
        rw [ht'] at this
        exact this
    rw [← Nat.card_eq_of_bijective f hf]
    simp
  · intro hn M _ act p s hp hs hact hsact hps q hq hsep
    let g : Fin (n + 1) → ℂ → Quot (rel act) := fun j z => Quot.mk _ (s (sec j z))
    have hg : ∀ j, Continuous (g j) := fun j => continuous_quot_mk.comp (hs.comp (sec_cont j))
    have hqg : ∀ j, q (g j 0) = 0 := by
      intro j
      rw [hq, hps, sec_prod]
    let k : Fin (n + 1) := ⟨1, by omega⟩
    have hk : (0 : Fin (n + 1)) ≠ k := by
      intro h
      have := congrArg Fin.val h
      simp [k] at this
    have hne : g 0 0 ≠ g k 0 := by
      intro h
      have := zero_inv act p hact _ _ h 0
      rw [hps, hps, sec_zero, sec_zero] at this
      exact hk (this.1 ⟨rfl, rfl⟩).1
    obtain ⟨A, B, hA, hB, h0, h1, hd⟩ := hsep _ _ ((hqg 0).trans (hqg k).symm) hne
    have hev : ∀ᶠ z in nhds (0 : ℂ), g 0 z ∈ A ∧ g k z ∈ B :=
      ((hg 0).continuousAt.eventually (hA.mem_nhds h0)).and
        ((hg k).continuousAt.eventually (hB.mem_nhds h1))
    obtain ⟨z, ⟨hzA, hzB⟩, hz⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ nhdsWithin (0 : ℂ) {0}ᶜ)).exists
    have hz' : z ≠ 0 := hz
    have heq : g 0 z = g k z := by
      obtain ⟨σ, h1, h2⟩ := relU (sec 0 z) (sec k z)
        (fun i => by simp [sec_zero, hz']) (by rw [sec_prod, sec_prod])
      exact Quot.sound ⟨σ, h1, by rw [h2, hsact σ _ h1]⟩
    exact Set.disjoint_left.1 hd hzA (heq ▸ hzB)
