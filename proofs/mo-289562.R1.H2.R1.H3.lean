import OMAReductions.R_mo_289562_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_289562_R1_H2_R1_H3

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

end OMA.P_mo_289562_R1_H2_R1_H3

open OMA.P_mo_289562_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_289562_R1_H2_R1.H3 := by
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
