import OMAStatements.S_mo_78006
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_78006

variable {n : ℕ}

lemma mulX_mono (i : Fin n) (a : Fin n → ℤ) : mulX i (mono a) = mono (a + Pi.single i 1) := by
  simp [mulX, mono]

lemma der_mono (i : Fin n) (a : Fin n → ℤ) :
    der i (mono a) = (a i : ℂ) • mono (a - Pi.single i 1) := by
  simp [der, mono]

lemma mulX_apply (i : Fin n) (f : Laurent n) (b : Fin n → ℤ) :
    mulX i f b = f (b - Pi.single i 1) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single a c =>
    have h : (Finsupp.single a c : Laurent n) = c • mono a := by simp [mono]
    rw [h, map_smul, mulX_mono]
    simp only [mono, Finsupp.smul_apply, Finsupp.single_apply, eq_sub_iff_add_eq]

lemma der_apply (i : Fin n) (f : Laurent n) (b : Fin n → ℤ) :
    der i f b = ((b i : ℂ) + 1) * f (b + Pi.single i 1) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single a c =>
    have h : (Finsupp.single a c : Laurent n) = c • mono a := by simp [mono]
    rw [h, map_smul, der_mono]
    simp only [mono, Finsupp.smul_apply, Finsupp.single_apply, sub_eq_iff_eq_add]
    by_cases hab : a = b + Pi.single i 1
    · subst hab
      simp
      ring
    · simp [hab]

def neg (a : Fin n → ℤ) : Finset (Fin n) := Finset.univ.filter fun i => a i < 0

lemma mem_neg (a : Fin n → ℤ) (i : Fin n) : i ∈ neg a ↔ a i < 0 := by simp [neg]

lemma neg_negInd (I : Finset (Fin n)) : neg (negInd I) = I := by
  ext i
  rw [mem_neg]
  by_cases h : i ∈ I <;> simp [negInd, h]

lemma mono_mem_of_mem {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) (a : Fin n → ℤ) :
    ∀ (k : ℕ) (f : Laurent n), f.support.card ≤ k → f ∈ W → f a ≠ 0 → mono a ∈ W := by
  intro k
  induction k with
  | zero =>
    intro f hk _ ha
    have : f = 0 := by simpa using hk
    simp [this] at ha
  | succ k ih =>
    intro f hk hf ha
    by_cases h : ∃ b, b ≠ a ∧ f b ≠ 0
    · obtain ⟨b, hba, hb⟩ := h
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hba
      have key : ∀ c, (mulX i (der i f) - (b i : ℂ) • f) c = ((c i : ℂ) - b i) * f c := by
        intro c
        rw [Finsupp.sub_apply, mulX_apply, der_apply]
        simp
        ring
      refine ih (mulX i (der i f) - (b i : ℂ) • f) ?_ ?_ ?_
      · have hlt : (mulX i (der i f) - (b i : ℂ) • f).support ⊂ f.support := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro c hc
            rw [Finsupp.mem_support_iff, key] at hc
            exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hc)
          · intro he
            have : b ∈ f.support := Finsupp.mem_support_iff.mpr hb
            rw [← he, Finsupp.mem_support_iff, key] at this
            simp at this
        have := Finset.card_lt_card hlt
        omega
      · exact W.sub_mem ((hW i).1 _ ((hW i).2 _ hf)) (W.smul_mem _ hf)
      · rw [key]
        refine mul_ne_zero ?_ ha
        rw [sub_ne_zero]
        exact_mod_cast hi.symm
    · push Not at h
      have hfa : mono a = (f a)⁻¹ • f := by
        ext c
        by_cases hc : c = a
        · subst hc
          simp [mono, ha]
        · simp [mono, h c hc, Finsupp.single_apply, Ne.symm hc]
      rw [hfa]
      exact W.smul_mem _ hf

lemma step {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) (a : Fin n → ℤ) (h : mono a ∈ W)
    (i : Fin n) (t : ℤ) (ht : t < 0 → a i < 0) : mono (Function.update a i t) ∈ W := by
  have up : ∀ k : ℕ, mono (Function.update a i (a i + k)) ∈ W := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have := (hW i).1 _ ih
      rw [mulX_mono] at this
      convert this using 2
      ext j
      by_cases hj : j = i
      · subst hj
        simp
        ring
      · simp [hj]
  have down : ∀ k : ℕ, (∀ j < k, a i - (j : ℤ) ≠ 0) →
      mono (Function.update a i (a i - k)) ∈ W := by
    intro k
    induction k with
    | zero => intro _; simpa using h
    | succ k ih =>
      intro hk
      have := (hW i).2 _ (ih fun j hj => hk j (by omega))
      rw [der_mono] at this
      have h0 : ((Function.update a i (a i - k) i : ℤ) : ℂ) ≠ 0 := by
        rw [Function.update_self]
        exact_mod_cast hk k (by omega)
      have := (W.smul_mem_iff h0).mp this
      convert this using 2
      ext j
      by_cases hj : j = i
      · subst hj
        simp
        ring
      · simp [hj]
  rcases le_total (a i) t with hl | hl
  · have := up (t - a i).toNat
    rwa [show a i + ((t - a i).toNat : ℤ) = t by omega] at this
  · have := down (a i - t).toNat (by intro j hj; omega)
    rwa [show a i - ((a i - t).toNat : ℤ) = t by omega] at this

lemma move {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) {a b : Fin n → ℤ} (h : mono a ∈ W)
    (hab : neg b ⊆ neg a) : mono b ∈ W := by
  have key : ∀ s : Finset (Fin n), mono (fun i => if i ∈ s then b i else a i) ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h
    | insert i s his ih =>
      have := step hW _ ih i (b i) (by
        intro hb
        simpa [his] using (mem_neg a i).mp (hab ((mem_neg b i).mpr hb)))
      convert this using 2
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
  simpa using key Finset.univ

lemma mem_iff {W : Submodule ℂ (Laurent n)} (hW : IsDSub W) (f : Laurent n) :
    f ∈ W ↔ ∀ a, f a ≠ 0 → mono (negInd (neg a)) ∈ W := by
  constructor
  · intro hf a ha
    exact move hW (mono_mem_of_mem hW a _ f le_rfl hf ha) (by rw [neg_negInd])
  · intro h
    rw [← Finsupp.sum_single f]
    refine W.sum_mem fun a ha => ?_
    have h1 : mono a ∈ W := move hW (h a (Finsupp.mem_support_iff.mp ha)) (by rw [neg_negInd])
    have h2 : (Finsupp.single a (f a) : Laurent n) = f a • mono a := by simp [mono]
    change Finsupp.single a (f a) ∈ W
    rw [h2]
    exact W.smul_mem _ h1

noncomputable def ofL (J : LowerSet (Finset (Fin n))) : Submodule ℂ (Laurent n) :=
  Finsupp.supported ℂ ℂ {a | neg a ∈ J}

lemma mem_ofL (J : LowerSet (Finset (Fin n))) (f : Laurent n) :
    f ∈ ofL J ↔ ∀ a, neg a ∉ J → f a = 0 := by
  rw [ofL, Finsupp.mem_supported']
  rfl

lemma mono_mem_ofL (J : LowerSet (Finset (Fin n))) (b : Fin n → ℤ) :
    mono b ∈ ofL J ↔ neg b ∈ J := by
  rw [mem_ofL]
  constructor
  · intro h
    by_contra hb
    have := h b hb
    simp [mono] at this
  · intro hb a ha
    have : b ≠ a := by rintro rfl; exact ha hb
    simp [mono, Finsupp.single_apply, this]

lemma ofL_isDSub (J : LowerSet (Finset (Fin n))) : IsDSub (ofL J) := by
  refine fun i => ⟨fun f hf => ?_, fun f hf => ?_⟩
  · rw [mem_ofL] at hf ⊢
    intro b hb
    rw [mulX_apply]
    refine hf _ fun h => hb (J.lower (fun j hj => ?_) h)
    rw [mem_neg] at hj ⊢
    by_cases hji : j = i
    · subst hji
      simp
      omega
    · simpa [hji] using hj
  · rw [mem_ofL] at hf ⊢
    intro b hb
    rw [der_apply]
    by_cases h0 : b i = -1
    · simp [h0]
    · rw [hf, mul_zero]
      refine fun h => hb (J.lower (fun j hj => ?_) h)
      rw [mem_neg] at hj ⊢
      by_cases hji : j = i
      · subst hji
        simp
        omega
      · simpa [hji] using hj

noncomputable def Phi (n : ℕ) :
    {W : Submodule ℂ (Laurent n) // IsDSub W} ≃o LowerSet (Finset (Fin n)) where
  toFun W := ⟨{I | mono (negInd I) ∈ W.1}, fun I K hKI hI =>
    move W.2 hI (by rw [neg_negInd, neg_negInd]; exact hKI)⟩
  invFun J := ⟨ofL J, ofL_isDSub J⟩
  left_inv W := by
    apply Subtype.ext
    ext f
    rw [mem_iff W.2, mem_ofL]
    exact forall_congr' fun a => not_imp_comm
  right_inv J := by
    ext I
    change mono (negInd I) ∈ ofL J ↔ I ∈ J
    rw [mono_mem_ofL, neg_negInd]
  map_rel_iff' := by
    intro W V
    constructor
    · intro h f hf
      rw [mem_iff W.2] at hf
      exact (mem_iff V.2 f).mpr fun a ha => h (hf a ha)
    · intro h I hI
      exact h hI

lemma span_eq (n : ℕ) :
    Submodule.span ℂ {f : Laurent n | ∃ a : Fin n → ℤ, (∀ i, 0 ≤ a i) ∧ f = mono a} =
      ofL (LowerSet.Iic ∅) := by
  rw [ofL, Finsupp.supported_eq_span_single]
  congr 1
  ext f
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ?_, rfl⟩
    simp [neg, Finset.filter_eq_empty_iff, ha]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a, ?_, rfl⟩
    simpa [neg, Finset.filter_eq_empty_iff] using ha

end OMA_Helpers

open OMA.S_mo_78006 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_78006.main := by
  intro n
  refine ⟨fun i j f => ⟨?_, ?_, ?_⟩, ⟨Phi n, fun W I => Iff.rfl, fun I => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩, ?_, ?_⟩
  · ext b
    rw [Finsupp.sub_apply, der_apply, mulX_apply, mulX_apply, der_apply]
    by_cases h : i = j
    · subst h
      simp
      ring
    · have e : b + Pi.single i 1 - Pi.single j 1 = b - Pi.single j 1 + Pi.single i 1 := by abel
      simp [h, e]
  · ext b
    simp only [mulX_apply]
    rw [sub_right_comm]
  · ext b
    simp only [der_apply]
    rw [add_right_comm b]
    by_cases h : i = j
    · subst h
      rfl
    · simp [h, Ne.symm h]
      ring
  · change _ ∈ ofL (LowerSet.Iio I)
    rw [mulX_mono, mono_mem_ofL, LowerSet.mem_Iio_iff, Finset.lt_iff_ssubset,
      Finset.ssubset_iff_of_subset]
    · refine ⟨i, hi, ?_⟩
      rw [mem_neg]
      simp [negInd, hi]
    · intro j hj
      by_contra hjI
      have hji : j ≠ i := by rintro rfl; exact hjI hi
      rw [mem_neg] at hj
      simp [negInd, hjI, hji] at hj
  · rw [der_mono]
    simp [negInd, hi]
  · rw [span_eq]
    exact ofL_isDSub _
  · intro W hW hne
    obtain ⟨f, hf, hf0⟩ := W.ne_bot_iff.mp hne
    obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hf0
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    refine move hW (mono_mem_of_mem hW a _ f le_rfl hf ha) fun i hi => ?_
    rw [mem_neg] at hi
    exact absurd (hb i) (not_le.mpr hi)
