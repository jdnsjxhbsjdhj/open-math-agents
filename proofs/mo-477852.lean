import OMAStatements.S_mo_477852

open OMA.S_mo_477852

namespace OMA.S_mo_477852

lemma deg_add {P : Type} (D E : P →₀ ℤ) : deg (D + E) = deg D + deg E :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

noncomputable def degHom (P : Type) : (P →₀ ℤ) →+ ℤ := AddMonoidHom.mk' deg deg_add

lemma deg_sub {P : Type} (D E : P →₀ ℤ) : deg (D - E) = deg D - deg E := map_sub (degHom P) D E
lemma deg_neg {P : Type} (D : P →₀ ℤ) : deg (-D) = -deg D := map_neg (degHom P) D
lemma deg_nsmul {P : Type} (n : ℕ) (D : P →₀ ℤ) : deg (n • D) = n • deg D := map_nsmul (degHom P) n D
lemma deg_single {P : Type} (p : P) (n : ℤ) : deg (Finsupp.single p n) = n :=
  Finsupp.sum_single_index rfl

lemma eff_deg_zero {P : Type} (E : P →₀ ℤ) (hE : ∀ p, 0 ≤ E p) (h0 : deg E = 0) : E = 0 := by
  ext p
  by_cases hp : p ∈ E.support
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hE q)).mp h0 p hp
    simpa using this
  · simpa using hp

end OMA.S_mo_477852

theorem OMA.solution : type_of% @OMA.S_mo_477852.main := by
  intro P Prin h K η g l hPrin heff hRR hK hgon hl hη hηP htor A B
  have hneg : h (-η) = 0 := by
    by_contra hne
    obtain ⟨E, hE, hmem⟩ := (heff _).1 hne
    have hdE : deg E = 0 := by
      have := hPrin _ hmem
      rw [deg_sub, deg_neg, hη] at this
      omega
    rw [eff_deg_zero E hE hdE, sub_zero] at hmem
    exact hηP (by simpa using Prin.neg_mem hmem)
  set AB : P →₀ ℤ := Finsupp.single A 1 + Finsupp.single B 1 with hAB
  have hABeff : ∀ p, 0 ≤ AB p := by
    intro p
    classical
    simp only [hAB, Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> norm_num
  have hABdeg : deg AB = 2 := by
    rw [hAB, deg_add, deg_single, deg_single]; norm_num
  have hdiff : h (AB - η) = 0 := by
    by_contra hne
    obtain ⟨E, hE, hmem⟩ := (heff _).1 hne
    have hdE : deg E = 2 := by
      have := hPrin _ hmem
      rw [deg_sub, deg_sub, hABdeg, hη] at this
      omega
    have h1 : l • AB - l • E ∈ Prin := by
      have h2 := Prin.add_mem (Prin.nsmul_mem hmem l) htor
      have e : l • (AB - η - E) + l • η = l • AB - l • E := by
        simp only [smul_sub]; abel
      rwa [e] at h2
    have h3 : l • AB = l • E := by
      refine hgon _ _ ?_ ?_ h1 ?_
      · intro p
        rw [Finsupp.smul_apply]
        exact nsmul_nonneg (hABeff p) l
      · intro p
        rw [Finsupp.smul_apply]
        exact nsmul_nonneg (hE p) l
      · rw [deg_nsmul, hABdeg, nsmul_eq_mul]; omega
    have h4 : AB = E := by
      ext p
      have := DFunLike.congr_fun h3 p
      simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
      exact mul_left_cancel₀ (by exact_mod_cast hl.ne') this
    rw [← h4] at hmem
    have : AB - η - AB = -η := by abel
    rw [this] at hmem
    exact hηP (by simpa using Prin.neg_mem hmem)
  have r1 := hRR (K + η)
  have r2 := hRR (K + η - AB)
  have e1 : K - (K + η) = -η := by abel
  have e2 : K - (K + η - AB) = AB - η := by abel
  rw [e1, hneg, deg_add, hK, hη] at r1
  rw [e2, hdiff, deg_sub, deg_add, hK, hη, hABdeg] at r2
  have e3 : K + η - Finsupp.single A 1 - Finsupp.single B 1 = K + η - AB := by
    rw [hAB]; abel
  rw [e3]
  omega
