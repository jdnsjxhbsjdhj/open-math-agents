import OMAReductions.R_oeis_a397128_R2_H2_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin

section H2Proof

open Finset Real

private lemma four_pow_card_le_four_mul_prod {U : Finset ℕ} (hU : ∀ q ∈ U, Nat.Prime q) :
    4 ^ U.card ≤ 4 * ∏ q ∈ U, q := by
  have hsmall : ∀ S : Finset ℕ, S ⊆ {2, 3} → 4 ^ S.card ≤ 4 * ∏ q ∈ S, q := by
    intro S hS
    have hcases : S = ∅ ∨ S = {2} ∨ S = {3} ∨ S = {2, 3} := by
      have := Finset.mem_powerset.mpr hS
      decide +revert
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num
  let S := U.filter (fun q => q ∈ ({2, 3} : Finset ℕ))
  let L := U.filter (fun q => q ∉ ({2, 3} : Finset ℕ))
  have hcard : U.card = S.card + L.card := (Finset.card_filter_add_card_filter_not _).symm
  have hprod : ∏ q ∈ U, q = (∏ q ∈ S, q) * (∏ q ∈ L, q) :=
    (Finset.prod_filter_mul_prod_filter_not U _ _).symm
  have hS_le : 4 ^ S.card ≤ 4 * ∏ q ∈ S, q :=
    hsmall S (fun q hq => (Finset.mem_filter.mp hq).2)
  have hL_le : 4 ^ L.card ≤ ∏ q ∈ L, q := by
    calc 4 ^ L.card = ∏ _q ∈ L, 4 := by simp
      _ ≤ ∏ q ∈ L, q := by
        apply Finset.prod_le_prod'
        intro q hq
        have hqU := (Finset.mem_filter.mp hq).1
        have hqnot := (Finset.mem_filter.mp hq).2
        have hp := hU q hqU
        have hge2 := hp.two_le
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hqnot
        omega
  rw [hcard, hprod, pow_add]
  calc 4 ^ S.card * 4 ^ L.card ≤ (4 * ∏ q ∈ S, q) * ∏ q ∈ L, q := Nat.mul_le_mul hS_le hL_le
    _ = 4 * ((∏ q ∈ S, q) * ∏ q ∈ L, q) := by ring

private lemma prime_mul_sq_le_sixteen_mul {A : Finset ℕ} {X : ℕ}
    (hA : ∀ m ∈ A, 1 < m ∧ m ≤ X) {T : Finset ℕ} {k : ℕ}
    (hk : k ≤ (A.filter (fun m => m.primeFactors = T)).card)
    {p : ℕ} (hp : p ∈ T) :
    p * k ^ 2 ≤ 16 * X := by
  let F := A.filter (fun m => m.primeFactors = T)
  let rad := ∏ q ∈ T, q
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hF_ne : F.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero hk0) hk)
  have hT_prime : ∀ q ∈ T, Nat.Prime q := by
    obtain ⟨m, hm⟩ := hF_ne
    have hmT := (Finset.mem_filter.mp hm).2
    intro q hq
    exact Nat.prime_of_mem_primeFactors (hmT ▸ hq)
  have hrad_pos : 0 < rad := Finset.prod_pos (fun q hq => (hT_prime q hq).pos)
  -- Map each m ∈ F to (v.primeFactors, u) where m / rad = u^2 * v, Squarefree v
  have hrad_dvd : ∀ m ∈ F, rad ∣ m := by
    intro m hm
    have hmT := (Finset.mem_filter.mp hm).2
    have hcop : Set.Pairwise (T : Set ℕ) (fun q₁ q₂ => Nat.Coprime q₁ q₂) := by
      intro q₁ hq₁ q₂ hq₂ hne
      exact (Nat.coprime_primes (hT_prime q₁ hq₁) (hT_prime q₂ hq₂)).mpr hne
    have haux : ∀ S : Finset ℕ, S ⊆ T → (∏ q ∈ S, q) ∣ m := by
      intro S hST
      induction S using Finset.induction_on with
      | empty => simp
      | @insert q S hqS ih =>
        rw [Finset.prod_insert hqS]
        have hqT : q ∈ T := hST (Finset.mem_insert_self q S)
        have hST' : S ⊆ T := Finset.Subset.trans (Finset.subset_insert q S) hST
        have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors (hmT ▸ hqT)
        have hcop_q : Nat.Coprime q (∏ r ∈ S, r) :=
          Nat.Coprime.prod_right (fun r hr => hcop hqT (hST' hr) (fun h => hqS (h ▸ hr)))
        exact hcop_q.mul_dvd_of_dvd_of_dvd hqd (ih hST')
    exact haux T (Finset.Subset.refl T)
  let target := T.powerset ×ˢ Finset.Icc 1 (Nat.sqrt (X / rad))
  have hdecomp : ∀ m : ℕ, ∃ u v : ℕ, u ^ 2 * v = m / rad ∧ (m ∈ F → Squarefree v ∧ u ∈ Finset.Icc 1 (Nat.sqrt (X / rad)) ∧ v.primeFactors ⊆ T) := by
    intro m
    obtain ⟨v, u, huv, hsqf⟩ := Nat.sq_mul_squarefree (m / rad)
    refine ⟨u, v, huv.symm ▸ by ring, fun hm => ⟨hsqf, ?_, ?_⟩⟩
    · have hmA := (Finset.mem_filter.mp hm).1
      have hpos_m : 0 < m := by have := (hA m hmA).1; omega
      have hle_m : m ≤ X := (hA m hmA).2
      have hpos_y : 0 < m / rad := Nat.div_pos (Nat.le_of_dvd hpos_m (hrad_dvd m hm)) hrad_pos
      have hle_y : m / rad ≤ X / rad := Nat.div_le_div_right hle_m
      have hu_pos : 0 < u := by
        by_contra hu0
        simp only [not_lt, Nat.le_zero] at hu0
        subst hu0
        simp at huv
        omega
      have hv_pos : 0 < v := by
        by_contra hv0
        simp only [not_lt, Nat.le_zero] at hv0
        subst hv0
        simp at huv
        omega
      have hu_sq : u ^ 2 ≤ X / rad := by
        calc u ^ 2 = u ^ 2 * 1 := (mul_one _).symm
          _ ≤ u ^ 2 * v := Nat.mul_le_mul_left _ hv_pos
          _ = m / rad := by rw [← huv]
          _ ≤ X / rad := hle_y
      exact Finset.mem_Icc.mpr ⟨hu_pos, Nat.le_sqrt'.mpr hu_sq⟩
    · have hmA := (Finset.mem_filter.mp hm).1
      have hmT := (Finset.mem_filter.mp hm).2
      have hpos_m : 0 < m := by have := (hA m hmA).1; omega
      have hpos_y : 0 < m / rad := Nat.div_pos (Nat.le_of_dvd hpos_m (hrad_dvd m hm)) hrad_pos
      have hv_dvd_y : v ∣ m / rad := ⟨u ^ 2, by rw [← huv]; ring⟩
      have hy_dvd_m : m / rad ∣ m := Nat.div_dvd_of_dvd (hrad_dvd m hm)
      have hv_dvd_m : v ∣ m := dvd_trans hv_dvd_y hy_dvd_m
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := dvd_trans (Nat.dvd_of_mem_primeFactors hq) hv_dvd_m
      rw [← hmT]
      exact Nat.mem_primeFactors.mpr ⟨hqp, hqd, hpos_m.ne'⟩
  choose uOf vOf huvOf hpropOf using hdecomp
  have hcard_le : F.card ≤ target.card := by
    apply Finset.card_le_card_of_injOn (fun m => ((vOf m).primeFactors, uOf m))
    · intro m hm
      obtain ⟨_, hu_mem, hv_sub⟩ := hpropOf m hm
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hv_sub, hu_mem⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Prod.mk.inj heq
      have hsqf₁ := (hpropOf m₁ hm₁).1
      have hsqf₂ := (hpropOf m₂ hm₂).1
      have hv_eq : vOf m₁ = vOf m₂ := by
        rw [← Nat.prod_primeFactors_of_squarefree hsqf₁,
            ← Nat.prod_primeFactors_of_squarefree hsqf₂, h1.1]
      have hy_eq : m₁ / rad = m₂ / rad := by
        rw [← huvOf m₁, ← huvOf m₂, hv_eq, h1.2]
      calc m₁ = rad * (m₁ / rad) := (Nat.mul_div_cancel' (hrad_dvd m₁ hm₁)).symm
        _ = rad * (m₂ / rad) := by rw [hy_eq]
        _ = m₂ := Nat.mul_div_cancel' (hrad_dvd m₂ hm₂)
  have htarget_card : target.card = 2 ^ T.card * Nat.sqrt (X / rad) := by
    simp [target, Finset.card_product, Finset.card_powerset]
  have hk_le : k ≤ 2 ^ T.card * Nat.sqrt (X / rad) := htarget_card ▸ le_trans hk hcard_le
  have hk_sq : k ^ 2 * rad ≤ 4 ^ T.card * X := by
    calc k ^ 2 * rad
        ≤ (2 ^ T.card * Nat.sqrt (X / rad)) ^ 2 * rad :=
          Nat.mul_le_mul_right rad (Nat.pow_le_pow_left hk_le 2)
      _ = (2 ^ T.card) ^ 2 * (Nat.sqrt (X / rad) ^ 2 * rad) := by ring
      _ ≤ (2 ^ T.card) ^ 2 * (X / rad * rad) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right rad (by simpa [sq] using Nat.sqrt_le (X / rad)))
      _ ≤ (2 ^ T.card) ^ 2 * X :=
          Nat.mul_le_mul_left _ (Nat.div_mul_le_self X rad)
      _ = 4 ^ T.card * X := by
          congr 1
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
  have h4_le : p * 4 ^ T.card ≤ 16 * rad := by
    have hT_eq : T.card = (T.erase p).card + 1 := (Finset.card_erase_add_one hp).symm
    have hrad_eq : rad = p * ∏ q ∈ T.erase p, q := (Finset.mul_prod_erase T id hp).symm
    have hU_le := four_pow_card_le_four_mul_prod (U := T.erase p)
      (fun q hq => hT_prime q (Finset.mem_of_mem_erase hq))
    rw [hT_eq, hrad_eq, pow_succ]
    calc p * (4 ^ (T.erase p).card * 4) = 4 * p * 4 ^ (T.erase p).card := by ring
      _ ≤ 4 * p * (4 * ∏ q ∈ T.erase p, q) := Nat.mul_le_mul_left _ hU_le
      _ = 16 * (p * ∏ q ∈ T.erase p, q) := by ring
  have hmul : p * k ^ 2 * rad ≤ 16 * X * rad := by
    calc p * k ^ 2 * rad = p * (k ^ 2 * rad) := by ring
      _ ≤ p * (4 ^ T.card * X) := Nat.mul_le_mul_left p hk_sq
      _ = (p * 4 ^ T.card) * X := by ring
      _ ≤ (16 * rad) * X := Nat.mul_le_mul_right X h4_le
      _ = 16 * X * rad := by ring
  exact Nat.le_of_mul_le_mul_right hmul hrad_pos

private lemma sauer_shelah_one {α : Type*} [DecidableEq α] (P : Finset α)
    (F : Finset (Finset α)) (hsub : ∀ T ∈ F, T ⊆ P)
    (hno : ∀ V ⊆ P, 2 ≤ V.card → ¬ ∀ B ⊆ V, ∃ T ∈ F, T ∩ V = B) :
    F.card ≤ P.card + 1 := by
  induction P using Finset.induction_on generalizing F with
  | empty =>
    have hle : F ⊆ {∅} := by
      intro T hT
      simp [Finset.subset_empty.mp (hsub T hT)]
    calc F.card ≤ ({∅} : Finset (Finset α)).card := Finset.card_le_card hle
      _ = 1 := by simp
  | @insert a P ha ih =>
    let F0 := F.filter (fun T => a ∉ T)
    let F1 := (F.filter (fun T => a ∈ T)).image (fun T => T.erase a)
    have hF1_card : F1.card = (F.filter (fun T => a ∈ T)).card := by
      apply Finset.card_image_of_injOn
      intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      have h1 := (Finset.mem_filter.mp hT₁).2
      have h2 := (Finset.mem_filter.mp hT₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    have hcard_split : F.card = F0.card + F1.card := by
      rw [hF1_card, add_comm]
      exact (Finset.card_filter_add_card_filter_not _).symm
    have hcard_ui : F0.card + F1.card = (F0 ∪ F1).card + (F0 ∩ F1).card :=
      (Finset.card_union_add_card_inter F0 F1).symm
    have hsub_u : ∀ S ∈ F0 ∪ F1, S ⊆ P := by
      intro S hS
      rcases Finset.mem_union.mp hS with hS0 | hS1
      · obtain ⟨hSF, hna⟩ := Finset.mem_filter.mp hS0
        intro x hx
        have := hsub S hSF hx
        simp only [Finset.mem_insert] at this
        rcases this with rfl | h
        · exact (hna hx).elim
        · exact h
      · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS1
        have hTF := (Finset.mem_filter.mp hT).1
        intro x hx
        obtain ⟨hne, hxT⟩ := Finset.mem_erase.mp hx
        have := hsub T hTF hxT
        simp only [Finset.mem_insert] at this
        exact this.resolve_left hne
    have hno_u : ∀ V ⊆ P, 2 ≤ V.card → ¬ ∀ B ⊆ V, ∃ S ∈ F0 ∪ F1, S ∩ V = B := by
      intro V hVP hVc hsh
      apply hno V (Finset.Subset.trans hVP (Finset.subset_insert a P)) hVc
      intro B hBV
      obtain ⟨S, hS, hSV⟩ := hsh B hBV
      rcases Finset.mem_union.mp hS with hS0 | hS1
      · exact ⟨S, (Finset.mem_filter.mp hS0).1, hSV⟩
      · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS1
        refine ⟨T, (Finset.mem_filter.mp hT).1, ?_⟩
        ext x
        simp only [Finset.mem_inter]
        constructor
        · intro ⟨hxT, hxV⟩
          have hxa : x ≠ a := fun h => ha (hVP (h ▸ hxV))
          have : x ∈ T.erase a ∩ V := Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hxT⟩, hxV⟩
          rwa [hSV] at this
        · intro hxB
          have hxSV : x ∈ T.erase a ∩ V := hSV ▸ hxB
          obtain ⟨hxe, hxV⟩ := Finset.mem_inter.mp hxSV
          exact ⟨Finset.mem_of_mem_erase hxe, hxV⟩
    have hU_le : (F0 ∪ F1).card ≤ P.card + 1 := ih (F0 ∪ F1) hsub_u hno_u
    have hI_le : (F0 ∩ F1).card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := Finset.one_lt_card.mp hgt
      have hdiff : ∃ b, (b ∈ S₁ ∧ b ∉ S₂) ∨ (b ∈ S₂ ∧ b ∉ S₁) := by
        by_contra hall
        push Not at hall
        apply hne
        ext b
        exact ⟨fun hb => hall b |>.1 hb, fun hb => hall b |>.2 hb⟩
      have hpair : ∃ S T, S ∈ F0 ∩ F1 ∧ T ∈ F0 ∩ F1 ∧ ∃ b ∈ S, b ∉ T := by
        obtain ⟨b, hb | hb⟩ := hdiff
        · exact ⟨S₁, S₂, hS₁, hS₂, b, hb.1, hb.2⟩
        · exact ⟨S₂, S₁, hS₂, hS₁, b, hb.1, hb.2⟩
      obtain ⟨S, T, hS, hT, b, hbS, hbT⟩ := hpair
      have hS0 := Finset.mem_filter.mp (Finset.mem_inter.mp hS).1
      have hT0 := Finset.mem_filter.mp (Finset.mem_inter.mp hT).1
      have hS1 := Finset.mem_image.mp (Finset.mem_inter.mp hS).2
      have hT1 := Finset.mem_image.mp (Finset.mem_inter.mp hT).2
      obtain ⟨S', hS'F, hS'eq⟩ := hS1
      obtain ⟨T', hT'F, hT'eq⟩ := hT1
      have hS'mem := Finset.mem_filter.mp hS'F
      have hT'mem := Finset.mem_filter.mp hT'F
      have hbP : b ∈ P := hsub_u S (Finset.mem_union_left F1 (Finset.mem_inter.mp hS).1) hbS
      have hab : a ≠ b := fun h => ha (h ▸ hbP)
      have hVsub : ({a, b} : Finset α) ⊆ insert a P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact Finset.mem_insert_self a P
        · rw [hx]; exact Finset.mem_insert_of_mem hbP
      have hVcard : 2 ≤ ({a, b} : Finset α).card := by simp [hab]
      apply hno {a, b} hVsub hVcard
      intro B hB
      have htr : ∀ U : Finset α, (a ∈ U ↔ a ∈ B) → (b ∈ U ↔ b ∈ B) → U ∩ {a, b} = B := by
        intro U ea eb
        ext x
        by_cases hxa : x = a
        · subst x; simp [ea]
        by_cases hxb : x = b
        · subst x; simp [eb]
        have hxB : x ∉ B := fun hx => by simpa [hxa, hxb] using hB hx
        simp [hxa, hxb, hxB]
      by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
      · refine ⟨S', hS'mem.1, htr S' ?_ ?_⟩
        · simp [hS'mem.2, haB]
        · have : b ∈ S' := by
            have := hS'eq ▸ hbS
            exact Finset.mem_of_mem_erase this
          simp [this, hbB]
      · refine ⟨T', hT'mem.1, htr T' ?_ ?_⟩
        · simp [hT'mem.2, haB]
        · have : b ∉ T' := by
            intro h
            apply hbT
            rw [← hT'eq]
            exact Finset.mem_erase.mpr ⟨hab.symm, h⟩
          simp [this, hbB]
      · refine ⟨S, hS0.1, htr S ?_ ?_⟩
        · simp [hS0.2, haB]
        · simp [hbS, hbB]
      · refine ⟨T, hT0.1, htr T ?_ ?_⟩
        · simp [hT0.2, haB]
        · simp [hbT, hbB]
    rw [hcard_split, hcard_ui, Finset.card_insert_of_notMem ha]
    omega

private lemma sum_Icc_one_div_sq_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases M with _ | M
    · norm_num
    · have htel : ∀ n : ℕ, 1 ≤ n →
          ∑ k ∈ Finset.Icc 2 (n + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n hn ihn =>
          have hsplit : Finset.Icc 2 (n + 1 + 1) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hstep : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤
              1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := by
            have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
            rw [div_sub_div _ _ h1.ne' h2.ne']
            have hnum : (1 : ℝ) * ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * 1 = 1 := by
              push_cast; ring
            rw [hnum]
            apply one_div_le_one_div_of_le (by positivity)
            push_cast; nlinarith
          have heq_n : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [heq_n]
          linarith
      have hsplit : Finset.Icc 1 (M + 1 + 1) = insert 1 (Finset.Icc 2 (M + 1 + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hpos : (0 : ℝ) ≤ 1 / ((M + 1 + 1 : ℕ) : ℝ) := by positivity
      have htel' := htel (M + 1) (by omega)
      have hsimp : (1 : ℝ) / (1 : ℝ) ^ 2 = 1 := by norm_num
      simp only [Nat.cast_one] at *
      linarith

private lemma sum_Ioc_one_div_sq_le_one_div (M K : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Ioc M K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  by_cases hMK : K ≤ M
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  have hle : M ≤ K := by omega
  have htel : ∀ n : ℕ, M ≤ n →
      ∑ k ∈ Finset.Ioc M n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ihn =>
      have hsplit : Finset.Ioc M (n + 1) = insert (n + 1) (Finset.Ioc M n) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < M) hn)
      have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ h1.ne' h2.ne']
        have hnum : (1 : ℝ) * ((n + 1 : ℕ) : ℝ) - (n : ℝ) * 1 = 1 := by push_cast; ring
        rw [hnum]
        apply one_div_le_one_div_of_le (by positivity)
        push_cast; nlinarith
      linarith
  have hpos : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
  linarith [htel K hle]

end H2Proof

theorem OMA.solution : OMA.R_oeis_a397128_R2_H2_R1.H2 := by
  refine ⟨500, by norm_num, ?_⟩
  intro A hno X hX hA
  -- Small X: X < 16
  by_cases hX16 : X < 16
  · have hA_sub : A ⊆ Finset.Icc 1 X := fun m hm =>
      Finset.mem_Icc.mpr ⟨by have := (hA m hm).1; omega, (hA m hm).2⟩
    have hcard : (A.card : ℝ) ≤ (X : ℝ) := by
      have : A.card ≤ X := by simpa using Finset.card_le_card hA_sub
      exact_mod_cast this
    have hlog : Real.log (X : ℝ) ≤ (X : ℝ) := by
      have hpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    have hX_le : (X : ℝ) ≤ 16 := by exact_mod_cast hX16.le
    calc (A.card : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) * (X : ℝ) :=
          mul_le_mul hcard hlog hlog_nn (by positivity)
      _ ≤ 16 * (X : ℝ) := by nlinarith
      _ ≤ 500 * (X : ℝ) := by linarith
  -- Large X: 16 ≤ X
  push Not at hX16
  let K := Nat.sqrt (16 * X)
  let M := Nat.sqrt (Nat.sqrt X)
  have hM_ge2 : 2 ≤ M := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    norm_num; exact hX16
  have hM4_le : M ^ 4 ≤ X := by
    have h1 : M ^ 2 ≤ Nat.sqrt X := by simpa [sq] using Nat.sqrt_le (Nat.sqrt X)
    calc M ^ 4 = (M ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt X) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ X := by simpa [sq] using Nat.sqrt_le X
  have hM_le_K : M ≤ K := by
    apply Nat.le_sqrt'.mpr
    calc M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ X := hM4_le
      _ ≤ 16 * X := by omega
  have hX_lt_M1 : X < (M + 1) ^ 4 := by
    have h1 : Nat.sqrt X < (M + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt (Nat.sqrt X)
    have h2 : X < (Nat.sqrt X + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt X
    calc X < (Nat.sqrt X + 1) ^ 2 := h2
      _ ≤ ((M + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (M + 1) ^ 4 := by ring
  have hlogX_le_8M : Real.log (X : ℝ) ≤ 8 * (M : ℝ) := by
    have hX_le : (X : ℝ) ≤ (2 * (M : ℝ)) ^ 4 := by
      have : X ≤ (2 * M) ^ 4 := by
        calc X ≤ (M + 1) ^ 4 := hX_lt_M1.le
          _ ≤ (2 * M) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      exact_mod_cast this
    have hposX : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hpos2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    calc Real.log (X : ℝ) ≤ Real.log ((2 * (M : ℝ)) ^ 4) := Real.log_le_log hposX hX_le
      _ = 4 * Real.log (2 * (M : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 4 * (2 * (M : ℝ)) := by
          have := Real.log_le_sub_one_of_pos hpos2M
          linarith
      _ = 8 * (M : ℝ) := by ring
  have hlogX_le_2sqrt : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
    have hposX : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hsq : Real.sqrt (X : ℝ) ^ 2 = (X : ℝ) := Real.sq_sqrt hposX.le
    have hposS : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hposX
    calc Real.log (X : ℝ) = Real.log (Real.sqrt (X : ℝ) ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt (X : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt (X : ℝ) := by
          have := Real.log_le_sub_one_of_pos hposS
          linarith
  have hK_le_4sqrt : (K : ℝ) ≤ 4 * Real.sqrt (X : ℝ) := by
    have hK2 : (K : ℝ) ^ 2 ≤ 16 * (X : ℝ) := by
      exact_mod_cast (show K ^ 2 ≤ 16 * X by simpa [sq] using Nat.sqrt_le (16 * X))
    have hsq : (4 * Real.sqrt (X : ℝ)) ^ 2 = 16 * (X : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  -- Group A by primeFactors
  let supports := A.image Nat.primeFactors
  let fiber (T : Finset ℕ) := A.filter (fun m => m.primeFactors = T)
  have hfiber_le_K : ∀ T ∈ supports, (fiber T).card ≤ K := by
    intro T hT
    obtain ⟨m, hmA, rfl⟩ := Finset.mem_image.mp hT
    have hm1 : 1 < m := (hA m hmA).1
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
    have hpk := prime_mul_sq_le_sixteen_mul hA (le_refl (fiber m.primeFactors).card) hp_mem
    apply Nat.le_sqrt'.mpr
    have hp2 : 2 ≤ p := hp_prime.two_le
    nlinarith
  -- Double counting: A.card = ∑ k ∈ Icc 1 K, #{T ∈ supports : k ≤ (fiber T).card}
  have hA_eq_sum_fibers : A.card = ∑ T ∈ supports, (fiber T).card := by
    rw [Finset.card_eq_sum_card_image Nat.primeFactors A]
  have hdouble : A.card = ∑ k ∈ Finset.Icc 1 K, (supports.filter (fun T => k ≤ (fiber T).card)).card := by
    rw [hA_eq_sum_fibers]
    calc ∑ T ∈ supports, (fiber T).card
        = ∑ T ∈ supports, ∑ k ∈ Finset.Icc 1 K, (if k ≤ (fiber T).card then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [Finset.sum_boole, Nat.cast_id]
          have hset : (Finset.Icc 1 K).filter (fun k => k ≤ (fiber T).card) = Finset.Icc 1 (fiber T).card := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_Icc]
            have := hfiber_le_K T hT
            omega
          rw [hset]
          simp
      _ = ∑ k ∈ Finset.Icc 1 K, ∑ T ∈ supports, (if k ≤ (fiber T).card then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.Icc 1 K, (supports.filter (fun T => k ≤ (fiber T).card)).card := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Finset.sum_boole, Nat.cast_id]
  -- Sauer-Shelah at each level k
  have hlevel_le : ∀ k ∈ Finset.Icc 1 K,
      (supports.filter (fun T => k ≤ (fiber T).card)).card ≤ Nat.primeCounting (16 * X / k ^ 2) + 1 := by
    intro k hk
    let Bk := 16 * X / k ^ 2
    let Pk := (Finset.range (Bk + 1)).filter Nat.Prime
    let Fk := supports.filter (fun T => k ≤ (fiber T).card)
    have hsub : ∀ T ∈ Fk, T ⊆ Pk := by
      intro T hT p hp
      obtain ⟨hTsup, hkT⟩ := Finset.mem_filter.mp hT
      obtain ⟨m, hmA, rfl⟩ := Finset.mem_image.mp hTsup
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hpk := prime_mul_sq_le_sixteen_mul hA hkT hp
      have hk_pos : 0 < k ^ 2 := by
        have := (Finset.mem_Icc.mp hk).1
        positivity
      have hp_le : p ≤ Bk := (Nat.le_div_iff_mul_le hk_pos).mpr hpk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩
    have hno_Fk : ∀ V ⊆ Pk, 2 ≤ V.card → ¬ ∀ B ⊆ V, ∃ T ∈ Fk, T ∩ V = B := by
      intro V hVP hVc hsh
      have hVprime : ∀ p ∈ V, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hVP hp)).2
      apply hno V hVc hVprime
      intro B hBV
      obtain ⟨T, hTFk, hTV⟩ := hsh B hBV
      have hkT := (Finset.mem_filter.mp hTFk).2
      have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
      obtain ⟨m, hmF⟩ := Finset.card_pos.mp (lt_of_lt_of_le hk_pos hkT)
      obtain ⟨hmA, hmT⟩ := Finset.mem_filter.mp hmF
      exact ⟨m, hmA, hmT ▸ hTV⟩
    have hss := sauer_shelah_one Pk Fk hsub hno_Fk
    have hPk_card : Pk.card = Nat.primeCounting Bk := by
      simp [Pk, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    rwa [hPk_card] at hss
  have hA_le_pi : A.card ≤ (∑ k ∈ Finset.Icc 1 K, Nat.primeCounting (16 * X / k ^ 2)) + K := by
    rw [hdouble]
    calc ∑ k ∈ Finset.Icc 1 K, (supports.filter (fun T => k ≤ (fiber T).card)).card
        ≤ ∑ k ∈ Finset.Icc 1 K, (Nat.primeCounting (16 * X / k ^ 2) + 1) :=
          Finset.sum_le_sum hlevel_le
      _ = (∑ k ∈ Finset.Icc 1 K, Nat.primeCounting (16 * X / k ^ 2)) + K := by
          rw [Finset.sum_add_distrib]
          simp
  -- Split the sum at M
  have hsplit_Icc : Finset.Icc 1 K = Finset.Icc 1 M ∪ Finset.Ioc M K := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M K) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hA_split : (A.card : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 M, (Nat.primeCounting (16 * X / k ^ 2) : ℝ)) +
      (∑ k ∈ Finset.Ioc M K, (Nat.primeCounting (16 * X / k ^ 2) : ℝ)) + (K : ℝ) := by
    have h := hA_le_pi
    rw [hsplit_Icc, Finset.sum_union hdisj] at h
    exact_mod_cast h
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  -- Bound 1: k ∈ Icc 1 M
  have hsum1 : (∑ k ∈ Finset.Icc 1 M, (Nat.primeCounting (16 * X / k ^ 2) : ℝ)) * Real.log (X : ℝ)
      ≤ 288 * (X : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 1 M,
        (Nat.primeCounting (16 * X / k ^ 2) : ℝ) * Real.log (X : ℝ) ≤
          128 * (X : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) + 4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      let yk := 16 * X / k ^ 2
      have hyk_ge_real : (X : ℝ) / (k : ℝ) ^ 2 ≤ (yk : ℝ) := by
        have hk2_le_X : k ^ 2 ≤ X := by
          calc k ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hkM 2
            _ ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
            _ ≤ X := hM4_le
        have hnat : X ≤ yk * k ^ 2 := by
          have hdiv := Nat.div_add_mod (16 * X) (k ^ 2)
          have hmod := Nat.mod_lt (16 * X) (by positivity : 0 < k ^ 2)
          dsimp [yk]
          nlinarith
        exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hnat)
      have hyk_le_real : (yk : ℝ) ≤ 16 * (X : ℝ) / (k : ℝ) ^ 2 := by
        have hnat : yk * k ^ 2 ≤ 16 * X := Nat.div_mul_le_self (16 * X) (k ^ 2)
        exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hnat)
      have hyk_sq_ge_X : (X : ℝ) ≤ (yk : ℝ) ^ 2 := by
        have hk4_le_X : (k : ℝ) ^ 4 ≤ (X : ℝ) := by
          exact_mod_cast (le_trans (Nat.pow_le_pow_left hkM 4) hM4_le)
        calc (X : ℝ) = (X : ℝ) ^ 2 / (X : ℝ) := by field_simp
          _ ≤ (X : ℝ) ^ 2 / (k : ℝ) ^ 4 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hk4_le_X
          _ = ((X : ℝ) / (k : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ (yk : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hyk_ge_real 2
      have hyk_gt1 : (1 : ℝ) < (yk : ℝ) := by nlinarith [show (16 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX16]
      have hlog_sqrt_ge : Real.log (X : ℝ) / 4 ≤ Real.log (Real.sqrt (yk : ℝ)) := by
        have h4 : (X : ℝ) ≤ Real.sqrt (yk : ℝ) ^ 4 := by
          calc (X : ℝ) ≤ (yk : ℝ) ^ 2 := hyk_sq_ge_X
            _ = (Real.sqrt (yk : ℝ) ^ 2) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
            _ = Real.sqrt (yk : ℝ) ^ 4 := by ring
        have hlog4 := Real.log_le_log (by exact_mod_cast hX) h4
        rw [Real.log_pow] at hlog4
        push_cast at hlog4
        linarith
      have hlog4_le : Real.log 4 ≤ 2 := by
        have h : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h, Real.log_pow]
        push_cast
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsqrt_yk_le : Real.sqrt (yk : ℝ) ≤ 4 * Real.sqrt (X : ℝ) := by
        have hyk_le_16X : (yk : ℝ) ≤ 16 * (X : ℝ) := by
          exact_mod_cast Nat.div_le_self (16 * X) (k ^ 2)
        have hsq : (4 * Real.sqrt (X : ℝ)) ^ 2 = 16 * (X : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
        nlinarith [Real.sqrt_nonneg (yk : ℝ), Real.sqrt_nonneg (X : ℝ), Real.sq_sqrt (by positivity : 0 ≤ (yk : ℝ))]
      have hcheb := Chebyshev.pi_le_log4_mul_div (x := (yk : ℝ)) hyk_gt1
      have hfloor : ⌊(yk : ℝ)⌋₊ = yk := Nat.floor_natCast yk
      rw [hfloor] at hcheb
      have hfirst : Real.log 4 * (yk : ℝ) / Real.log (Real.sqrt (yk : ℝ)) * Real.log (X : ℝ) ≤
          128 * (X : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
        have hlog_sqrt_pos : 0 < Real.log (Real.sqrt (yk : ℝ)) := by linarith
        calc Real.log 4 * (yk : ℝ) / Real.log (Real.sqrt (yk : ℝ)) * Real.log (X : ℝ)
            ≤ 2 * (16 * (X : ℝ) / (k : ℝ) ^ 2) / (Real.log (X : ℝ) / 4) * Real.log (X : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ hlogX_pos.le
              apply div_le_div₀ (by positivity) _ (by linarith) hlog_sqrt_ge
              apply mul_le_mul hlog4_le hyk_le_real (by positivity) (by norm_num)
          _ = 128 * (X : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by field_simp; ring
      have hsecond : Real.sqrt (yk : ℝ) * Real.log (X : ℝ) ≤
          4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_yk_le hlogX_pos.le
      calc (Nat.primeCounting yk : ℝ) * Real.log (X : ℝ)
          ≤ (Real.log 4 * (yk : ℝ) / Real.log (Real.sqrt (yk : ℝ)) + Real.sqrt (yk : ℝ)) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right hcheb hlogX_pos.le
        _ = Real.log 4 * (yk : ℝ) / Real.log (Real.sqrt (yk : ℝ)) * Real.log (X : ℝ) +
            Real.sqrt (yk : ℝ) * Real.log (X : ℝ) := add_mul _ _ _
        _ ≤ 128 * (X : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) + 4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
            add_le_add hfirst hsecond
    have hM2_le_sqrt : (M : ℝ) ^ 2 ≤ Real.sqrt (X : ℝ) := by
      have hnat : M ^ 2 ≤ Nat.sqrt X := by simpa [sq] using Nat.sqrt_le (Nat.sqrt X)
      have h1 : (M : ℝ) ^ 4 ≤ (X : ℝ) := by exact_mod_cast hM4_le
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (X : ℝ)), Real.sqrt_nonneg (X : ℝ)]
    rw [Finset.sum_mul]
    calc ∑ k ∈ Finset.Icc 1 M, (Nat.primeCounting (16 * X / k ^ 2) : ℝ) * Real.log (X : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 M,
            (128 * (X : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) + 4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 128 * (X : ℝ) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2) +
          (M : ℝ) * (4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
      _ ≤ 128 * (X : ℝ) * 2 + (M : ℝ) * (4 * Real.sqrt (X : ℝ) * (8 * (M : ℝ))) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (sum_Icc_one_div_sq_le_two M) (by positivity)
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hlogX_le_8M (by positivity)
      _ = 256 * (X : ℝ) + 32 * ((M : ℝ) ^ 2 * Real.sqrt (X : ℝ)) := by ring
      _ ≤ 256 * (X : ℝ) + 32 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by
          gcongr
      _ = 288 * (X : ℝ) := by
          rw [Real.mul_self_sqrt (by positivity)]; ring
  -- Bound 2: k ∈ Ioc M K
  have hsum2 : (∑ k ∈ Finset.Ioc M K, (Nat.primeCounting (16 * X / k ^ 2) : ℝ)) * Real.log (X : ℝ)
      ≤ 128 * (X : ℝ) := by
    have hterm : ∀ k ∈ Finset.Ioc M K,
        (Nat.primeCounting (16 * X / k ^ 2) : ℝ) ≤ 16 * (X : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
      intro k hk
      have hpi_le : Nat.primeCounting (16 * X / k ^ 2) ≤ 16 * X / k ^ 2 := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        have := Finset.card_filter_le (Finset.range (16 * X / k ^ 2 + 1)) Nat.Prime
        have hnot0 : ¬ Nat.Prime 0 := by decide
        have hle_succ : ((Finset.range (16 * X / k ^ 2 + 1)).filter Nat.Prime).card ≤ 16 * X / k ^ 2 := by
          have hsub : (Finset.range (16 * X / k ^ 2 + 1)).filter Nat.Prime ⊆ (Finset.Icc 1 (16 * X / k ^ 2)) := by
            intro p hp
            obtain ⟨hpr, hpp⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_Icc.mpr ⟨hpp.one_lt.le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hpr)⟩
          simpa using Finset.card_le_card hsub
        exact hle_succ
      have hdiv_le : ((16 * X / k ^ 2 : ℕ) : ℝ) ≤ 16 * (X : ℝ) / (k : ℝ) ^ 2 := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (by omega : 0 < k)
        exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self (16 * X) (k ^ 2))
      calc (Nat.primeCounting (16 * X / k ^ 2) : ℝ)
          ≤ ((16 * X / k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hpi_le
        _ ≤ 16 * (X : ℝ) / (k : ℝ) ^ 2 := hdiv_le
        _ = 16 * (X : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by ring
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    calc (∑ k ∈ Finset.Ioc M K, (Nat.primeCounting (16 * X / k ^ 2) : ℝ)) * Real.log (X : ℝ)
        ≤ (∑ k ∈ Finset.Ioc M K, 16 * (X : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2)) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (Finset.sum_le_sum hterm) hlogX_pos.le
      _ = 16 * (X : ℝ) * (∑ k ∈ Finset.Ioc M K, (1 : ℝ) / (k : ℝ) ^ 2) * Real.log (X : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 16 * (X : ℝ) * (1 / (M : ℝ)) * (8 * (M : ℝ)) := by
          apply mul_le_mul _ hlogX_le_8M hlogX_pos.le (by positivity)
          exact mul_le_mul_of_nonneg_left (sum_Ioc_one_div_sq_le_one_div M K (by omega)) (by positivity)
      _ = 128 * (X : ℝ) := by field_simp; ring
  -- Bound 3: K * log X ≤ 8 * X
  have hsum3 : (K : ℝ) * Real.log (X : ℝ) ≤ 8 * (X : ℝ) := by
    calc (K : ℝ) * Real.log (X : ℝ)
        ≤ (4 * Real.sqrt (X : ℝ)) * (2 * Real.sqrt (X : ℝ)) :=
          mul_le_mul hK_le_4sqrt hlogX_le_2sqrt hlogX_pos.le (by positivity)
      _ = 8 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
      _ = 8 * (X : ℝ) := by rw [Real.mul_self_sqrt (by positivity)]
  -- Combine all three bounds
  calc (A.card : ℝ) * Real.log (X : ℝ)
      ≤ ((∑ k ∈ Finset.Icc 1 M, (Nat.primeCounting (16 * X / k ^ 2) : ℝ)) +
         (∑ k ∈ Finset.Ioc M K, (Nat.primeCounting (16 * X / k ^ 2) : ℝ)) + (K : ℝ)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hA_split hlogX_pos.le
    _ = (∑ k ∈ Finset.Icc 1 M, (Nat.primeCounting (16 * X / k ^ 2) : ℝ)) * Real.log (X : ℝ) +
        (∑ k ∈ Finset.Ioc M K, (Nat.primeCounting (16 * X / k ^ 2) : ℝ)) * Real.log (X : ℝ) +
        (K : ℝ) * Real.log (X : ℝ) := by ring
    _ ≤ 288 * (X : ℝ) + 128 * (X : ℝ) + 8 * (X : ℝ) := by linarith
    _ = 424 * (X : ℝ) := by ring
    _ ≤ 500 * (X : ℝ) := by linarith
