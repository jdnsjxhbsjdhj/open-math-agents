import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of Proposition 7.5 (bounded-degree subdirect product count for p = 2)
of Roney-Dougal and Tracey into:
- H1: Theorem 3.1 (initial subdirect product count when 4 * d_Q(M) <= n_i),
- H2: Theorem 4.5 (epimorphism counting bound for finite 2-groups),
- H3: Proposition 5.3(i) (normal generator bounds for transitive 2-groups),
- H4: Theorem 5.7 (existence of normal subgroup F with centralizer/commutator bound).
-/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1

private abbrev PerTabProp : Prop :=
  ∀ C : ℕ, ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (t : ℕ) (n : Fin t → ℕ),
    (∀ i, 2 ≤ n i ∧ n i < C) →
    ∀ (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))),
      (∀ i, IsPGroup 2 (G i) ∧ MulAction.IsPretransitive (G i) (Fin (n i))) →
      ∀ (U : (i j : Fin t) → i ≤ j → Subgroup (G i)),
        (∀ i j h, (U i j h).Normal) →
        (∀ i j₁ j₂ h₁ h₂, j₁ ≤ j₂ → U i j₁ h₁ ≤ U i j₂ h₂) →
        (Nat.card {H : Subgroup (∀ i : Fin t, G i) //
          (∀ i, Function.Surjective (fun h : H => h.1 i)) ∧
          ∀ i j (hij : i ≤ j) (x : G i),
            x ∈ U i j hij ↔ ∃ g ∈ H, g i = x ∧ ∀ k : Fin t, j < k → g k = 1} : ℝ) ≤
          (2 : ℝ) ^ (((∑ i : Fin t, n i : ℕ) : ℝ) ^ 2 / 16 +
            τ * ((∑ i : Fin t, n i : ℕ) : ℝ) *
              Real.logb 2 ((∑ i : Fin t, n i : ℕ) : ℝ))

private abbrev UpperTabProp : Prop :=
  ∀ C : ℕ, ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (t : ℕ) (n : Fin t → ℕ),
    (∀ i, 2 ≤ n i ∧ n i < C) →
    ∀ (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))),
      (∀ i, IsPGroup 2 (G i) ∧ MulAction.IsPretransitive (G i) (Fin (n i))) →
      (Nat.card {U : (i j : Fin t) → i ≤ j → Subgroup (G i) //
        (∀ i j h, (U i j h).Normal) ∧
        (∀ i j₁ j₂ h₁ h₂, j₁ ≤ j₂ → U i j₁ h₁ ≤ U i j₂ h₂)} : ℝ) ≤
        (2 : ℝ) ^ (κ * ((∑ i : Fin t, n i : ℕ) : ℝ) *
          Real.logb 2 ((∑ i : Fin t, n i : ℕ) : ℝ))

private abbrev SmallOrbitsProp : Prop :=
  ∀ C : ℕ, ∃ γ : ℝ, 0 ≤ γ ∧ ∀ m : ℕ,
    (Nat.card {K : Subgroup (Equiv.Perm (Fin m)) //
      IsPGroup 2 K ∧ ∀ x : Fin m, Nat.card (MulAction.orbit K x) < C} : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ))

namespace UpperTab
open Finset

private abbrev UpperTableau {t : ℕ} {n : Fin t → ℕ}
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) : Type :=
  { U : (i j : Fin t) → i ≤ j → Subgroup (G i) //
    (∀ i j h, (U i j h).Normal) ∧
    (∀ i j₁ j₂ h₁ h₂, j₁ ≤ j₂ → U i j₁ h₁ ≤ U i j₂ h₂) }

private lemma finite_subgroup {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

private lemma card_mul_two_le_of_lt {H : Type*} [Group H] [Finite H]
    {A B : Subgroup H} (hAB : A < B) :
    2 * Nat.card A ≤ Nat.card B := by
  have hdvd : Nat.card A ∣ Nat.card B := Subgroup.card_dvd_of_le hAB.le
  obtain ⟨k, hk⟩ := hdvd
  have hposA : 0 < Nat.card A := Nat.card_pos
  have hposB : 0 < Nat.card B := Nat.card_pos
  have hlt : Nat.card A < Nat.card B := by
    obtain ⟨x, hxB, hxA⟩ := SetLike.exists_of_lt hAB
    let emb : A ↪ B := ⟨fun a => ⟨a.1, hAB.le a.2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun b : B => b.1) h)⟩
    have hxNot : (⟨x, hxB⟩ : B) ∉ Set.range emb := by
      rintro ⟨⟨a, ha⟩, hax⟩
      have hax' : a = x := congrArg (fun b : B => b.1) hax
      exact hxA (hax' ▸ ha)
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype B := Fintype.ofFinite B
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
  have hk2 : 2 ≤ k := by
    by_contra hklt
    interval_cases k
    · rw [mul_zero] at hk; omega
    · rw [mul_one] at hk; omega
  calc 2 * Nat.card A = Nat.card A * 2 := mul_comm _ _
    _ ≤ Nat.card A * k := Nat.mul_le_mul_left _ hk2
    _ = Nat.card B := hk.symm

private lemma strictMono_chain_pow_le {H : Type*} [Group H] [Finite H]
    {k : ℕ} (c : Fin (k + 1) → Subgroup H) (hc : StrictMono c) :
    2 ^ k ≤ Nat.card H := by
  have hstep : ∀ r : Fin (k + 1), 2 ^ r.val ≤ Nat.card (c r) := by
    intro ⟨r, hr⟩
    induction r with
    | zero =>
      simp only [pow_zero]
      exact Nat.succ_le_of_lt Nat.card_pos
    | succ r ih =>
      have hlt : c ⟨r, by omega⟩ < c ⟨r + 1, hr⟩ := hc (by simp [Fin.lt_def])
      calc 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ, mul_comm]
        _ ≤ 2 * Nat.card (c ⟨r, by omega⟩) := Nat.mul_le_mul_left 2 (ih (by omega))
        _ ≤ Nat.card (c ⟨r + 1, hr⟩) := card_mul_two_le_of_lt hlt
  have hlast := hstep (Fin.last k)
  simp only [Fin.val_last] at hlast
  have hleH : Nat.card (c (Fin.last k)) ≤ Nat.card H := by
    let _ : Fintype (c (Fin.last k)) := Fintype.ofFinite _
    let _ : Fintype H := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact hlast.trans hleH

private lemma card_monotone_subgroup_le {H : Type*} [Group H] [Finite H]
    {t L : ℕ} (ht : 0 < t) (hL : Nat.card H < 2 ^ L) :
    Nat.card {f : Fin t → Subgroup H // Monotone f} ≤
      Nat.card (Subgroup H) * (1 + t * Nat.card (Subgroup H)) ^ L := by
  classical
  have : Finite (Subgroup H) := finite_subgroup
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (Subgroup H) := Fintype.ofFinite (Subgroup H)
  let jumps (f : {f : Fin t → Subgroup H // Monotone f}) : Finset (Fin t) :=
    Finset.univ.filter (fun j : Fin t =>
      ∃ h : 0 < j.val, f.1 ⟨j.val - 1, by omega⟩ < f.1 j)
  have hjumps_le : ∀ f : {f : Fin t → Subgroup H // Monotone f}, (jumps f).card ≤ L := by
    intro f
    let k := (jumps f).card
    let e : Fin k ↪o Fin t := (jumps f).orderEmbOfFin rfl
    have he_mem : ∀ r : Fin k, e r ∈ jumps f := fun r => Finset.orderEmbOfFin_mem (jumps f) rfl r
    let c : Fin (k + 1) → Subgroup H := fun r =>
      if hr : r.val = 0 then f.1 ⟨0, ht⟩ else f.1 (e ⟨r.val - 1, by omega⟩)
    have hc : StrictMono c := by
      intro a b hab
      have hab_val : a.val < b.val := hab
      by_cases ha : a.val = 0
      · have hb : b.val ≠ 0 := by omega
        simp only [c, dif_pos ha, dif_neg hb]
        have hmem := he_mem ⟨b.val - 1, by omega⟩
        simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨hpos, hlt⟩ := hmem
        have hle : f.1 ⟨0, ht⟩ ≤ f.1 ⟨(e ⟨b.val - 1, by omega⟩).val - 1, by omega⟩ :=
          f.2 (by simp [Fin.le_def])
        exact lt_of_le_of_lt hle hlt
      · have hb : b.val ≠ 0 := by omega
        simp only [c, dif_neg ha, dif_neg hb]
        have hab' : (⟨a.val - 1, by omega⟩ : Fin k) < ⟨b.val - 1, by omega⟩ := by
          simp [Fin.lt_def]; omega
        have he_lt : e ⟨a.val - 1, by omega⟩ < e ⟨b.val - 1, by omega⟩ := e.strictMono hab'
        have hmem := he_mem ⟨b.val - 1, by omega⟩
        simp only [jumps, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨hpos, hlt⟩ := hmem
        have hle : f.1 (e ⟨a.val - 1, by omega⟩) ≤
            f.1 ⟨(e ⟨b.val - 1, by omega⟩).val - 1, by omega⟩ := by
          apply f.2
          simp only [Fin.le_def]
          have : (e ⟨a.val - 1, by omega⟩).val < (e ⟨b.val - 1, by omega⟩).val := he_lt
          omega
        exact lt_of_le_of_lt hle hlt
    have hpow : 2 ^ k ≤ Nat.card H := strictMono_chain_pow_le c hc
    by_contra hgt
    have hgt' : L < k := not_le.mp hgt
    have : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let Code := Subgroup H × (Fin L → Option (Fin t × Subgroup H))
  let encode (f : {f : Fin t → Subgroup H // Monotone f}) : Code :=
    let e : Fin (jumps f).card ↪o Fin t := (jumps f).orderEmbOfFin rfl
    (f.1 ⟨0, ht⟩, fun r =>
      if hr : r.val < (jumps f).card then
        let j := e ⟨r.val, hr⟩
        some (j, f.1 j)
      else none)
  have henc_inj : Function.Injective encode := by
    intro f₁ f₂ heq
    have h0 : f₁.1 ⟨0, ht⟩ = f₂.1 ⟨0, ht⟩ := congrArg Prod.fst heq
    have h1 : (encode f₁).2 = (encode f₂).2 := congrArg Prod.snd heq
    have hpair : ∀ (f : {f : Fin t → Subgroup H // Monotone f}) (j : Fin t) (S : Subgroup H),
        (∃ r : Fin L, (encode f).2 r = some (j, S)) ↔ (j ∈ jumps f ∧ f.1 j = S) := by
      intro f j S
      constructor
      · rintro ⟨r, hr⟩
        dsimp only [encode] at hr
        split_ifs at hr with hlt
        injection hr with hpairEq
        have hj : ((jumps f).orderEmbOfFin rfl ⟨r.val, hlt⟩) = j := congrArg Prod.fst hpairEq
        have hS : f.1 ((jumps f).orderEmbOfFin rfl ⟨r.val, hlt⟩) = S := congrArg Prod.snd hpairEq
        exact ⟨hj ▸ Finset.orderEmbOfFin_mem (jumps f) rfl ⟨r.val, hlt⟩, hj ▸ hS⟩
      · rintro ⟨hj, rfl⟩
        let e : Fin (jumps f).card ↪o Fin t := (jumps f).orderEmbOfFin rfl
        have hmem_range : j ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hj
        obtain ⟨u, hu⟩ := hmem_range
        have huL : u.val < L := lt_of_lt_of_le u.2 (hjumps_le f)
        refine ⟨⟨u.val, huL⟩, ?_⟩
        dsimp only [encode]
        rw [dif_pos u.2]
        simp only [Option.some.injEq, Prod.mk.injEq]
        exact ⟨hu, by rw [hu]⟩
    apply Subtype.ext
    funext j
    rcases j with ⟨jv, hjv⟩
    induction jv with
    | zero => exact h0
    | succ k ih =>
      have hprev : f₁.1 ⟨k, by omega⟩ = f₂.1 ⟨k, by omega⟩ := ih (by omega)
      by_cases hjm : (⟨k + 1, hjv⟩ : Fin t) ∈ jumps f₁
      · have hex : ∃ r : Fin L, (encode f₁).2 r = some (⟨k + 1, hjv⟩, f₁.1 ⟨k + 1, hjv⟩) :=
          (hpair f₁ ⟨k + 1, hjv⟩ (f₁.1 ⟨k + 1, hjv⟩)).mpr ⟨hjm, rfl⟩
        rw [h1] at hex
        exact ((hpair f₂ ⟨k + 1, hjv⟩ (f₁.1 ⟨k + 1, hjv⟩)).mp hex).2.symm
      · have hnot2 : (⟨k + 1, hjv⟩ : Fin t) ∉ jumps f₂ := by
          intro hjm2
          have hex : ∃ r : Fin L, (encode f₂).2 r = some (⟨k + 1, hjv⟩, f₂.1 ⟨k + 1, hjv⟩) :=
            (hpair f₂ ⟨k + 1, hjv⟩ (f₂.1 ⟨k + 1, hjv⟩)).mpr ⟨hjm2, rfl⟩
          rw [← h1] at hex
          exact hjm ((hpair f₁ ⟨k + 1, hjv⟩ (f₂.1 ⟨k + 1, hjv⟩)).mp hex).1
        have heq1 : f₁.1 ⟨k + 1, hjv⟩ = f₁.1 ⟨k, by omega⟩ := by
          have hle : f₁.1 ⟨k, by omega⟩ ≤ f₁.1 ⟨k + 1, hjv⟩ := f₁.2 (by simp [Fin.le_def])
          by_contra hne
          exact hjm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨Nat.succ_pos k, lt_of_le_of_ne hle (Ne.symm hne)⟩⟩)
        have heq2 : f₂.1 ⟨k + 1, hjv⟩ = f₂.1 ⟨k, by omega⟩ := by
          have hle : f₂.1 ⟨k, by omega⟩ ≤ f₂.1 ⟨k + 1, hjv⟩ := f₂.2 (by simp [Fin.le_def])
          by_contra hne
          exact hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨Nat.succ_pos k, lt_of_le_of_ne hle (Ne.symm hne)⟩⟩)
        rw [heq1, heq2, hprev]
  calc Nat.card {f : Fin t → Subgroup H // Monotone f}
      ≤ Nat.card Code := Nat.card_le_card_of_injective encode henc_inj
    _ = Nat.card (Subgroup H) * (1 + t * Nat.card (Subgroup H)) ^ L := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
        congr 1
        rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
          ← Nat.card_eq_fintype_card, add_comm]

private lemma card_subgroup_le_two_pow_fact {d : ℕ} (G : Subgroup (Equiv.Perm (Fin d))) :
    Nat.card (Subgroup G) ≤ 2 ^ d.factorial := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hinj : Function.Injective (fun K : Subgroup G => (K : Set G)) := SetLike.coe_injective
  have hGcard : Nat.card G ≤ d.factorial := by
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card G ≤ Fintype.card (Equiv.Perm (Fin d)) :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = d.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  calc Nat.card (Subgroup G)
      ≤ Nat.card (Set G) := Nat.card_le_card_of_injective _ hinj
    _ = 2 ^ Nat.card G := by
        rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
    _ ≤ 2 ^ d.factorial := Nat.pow_le_pow_right (by decide) hGcard

private lemma card_upperTableau_le {t : ℕ} {n : Fin t → ℕ}
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) :
    Nat.card (UpperTableau G) ≤
      ∏ i : Fin t, Nat.card {f : Fin t → Subgroup (G i) // Monotone f} := by
  classical
  have : ∀ i : Fin t, Finite (Subgroup (G i)) := fun _ => finite_subgroup
  let toRows (U : UpperTableau G) : ∀ i : Fin t, {f : Fin t → Subgroup (G i) // Monotone f} :=
    fun i =>
      ⟨fun j => if h : i ≤ j then U.1 i j h else U.1 i i le_rfl, by
        intro j₁ j₂ hle
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact U.2.2 i j₁ j₂ h₁ h₂ hle
        · exact absurd (h₁.trans hle) h₂
        · exact U.2.2 i i j₂ le_rfl h₂ h₂
        · exact le_rfl⟩
  have hinj : Function.Injective toRows := by
    intro U₁ U₂ h
    apply Subtype.ext
    funext i j hij
    have hi := congrFun h i
    have hval := congrFun (congrArg Subtype.val hi) j
    simpa only [toRows, dif_pos hij] using hval
  calc Nat.card (UpperTableau G)
      ≤ Nat.card (∀ i : Fin t, {f : Fin t → Subgroup (G i) // Monotone f}) :=
        Nat.card_le_card_of_injective toRows hinj
    _ = ∏ i : Fin t, Nat.card {f : Fin t → Subgroup (G i) // Monotone f} := Nat.card_pi


theorem main_proof : UpperTabProp := by
  classical
  intro C
  let L : ℕ := C.factorial
  let κ : ℝ := ((2 * L + C.factorial * (L + 1) : ℕ) : ℝ)
  refine ⟨κ, by positivity, ?_⟩
  intro t n hn G _hG
  set m : ℕ := ∑ i : Fin t, n i
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hm0 : m = 0 := by simp [m]
    rw [hm0]
    have hle1 : Nat.card (UpperTableau G) ≤ 1 := by
      simpa using card_upperTableau_le G
    have hcast : (Nat.card (UpperTableau G) : ℝ) ≤ 1 := by exact_mod_cast hle1
    simp [hcast]
  · have hm_ge : 2 * t ≤ m := by
      calc 2 * t = ∑ _i : Fin t, 2 := by simp [mul_comm]
        _ ≤ ∑ i : Fin t, n i := Finset.sum_le_sum (fun i _ => (hn i).1)
    have hm2 : 2 ≤ m := by omega
    have htm : t ≤ m := by omega
    have hrow : ∀ i : Fin t,
        Nat.card {f : Fin t → Subgroup (G i) // Monotone f} ≤
          2 ^ (L + C.factorial * (L + 1)) * m ^ L := by
      intro i
      have hGcard : Nat.card (G i) < 2 ^ L := by
        let _ : Fintype (G i) := Fintype.ofFinite (G i)
        rw [Nat.card_eq_fintype_card]
        calc Fintype.card (G i) ≤ Fintype.card (Equiv.Perm (Fin (n i))) :=
              Fintype.card_le_of_injective Subtype.val Subtype.val_injective
          _ = (n i).factorial := by rw [Fintype.card_perm, Fintype.card_fin]
          _ ≤ C.factorial := Nat.factorial_le (hn i).2.le
          _ < 2 ^ C.factorial := Nat.lt_two_pow_self
      have hsub : Nat.card (Subgroup (G i)) ≤ 2 ^ C.factorial := by
        calc Nat.card (Subgroup (G i)) ≤ 2 ^ (n i).factorial := card_subgroup_le_two_pow_fact (G i)
          _ ≤ 2 ^ C.factorial := Nat.pow_le_pow_right (by decide) (Nat.factorial_le (hn i).2.le)
      have : Finite (Subgroup (G i)) := finite_subgroup
      have hsub_pos : 1 ≤ Nat.card (Subgroup (G i)) := Nat.succ_le_of_lt Nat.card_pos
      have h1 : 1 + t * Nat.card (Subgroup (G i)) ≤ 2 * m * 2 ^ C.factorial := by
        have htm1 : 1 ≤ t * Nat.card (Subgroup (G i)) := Nat.mul_pos ht hsub_pos
        have htm2 : t * Nat.card (Subgroup (G i)) ≤ m * 2 ^ C.factorial :=
          Nat.mul_le_mul htm hsub
        have h2 : 2 * m * 2 ^ C.factorial = m * 2 ^ C.factorial + m * 2 ^ C.factorial := by ring
        omega
      calc Nat.card {f : Fin t → Subgroup (G i) // Monotone f}
          ≤ Nat.card (Subgroup (G i)) * (1 + t * Nat.card (Subgroup (G i))) ^ L :=
            card_monotone_subgroup_le ht hGcard
        _ ≤ 2 ^ C.factorial * (2 * m * 2 ^ C.factorial) ^ L :=
            Nat.mul_le_mul hsub (Nat.pow_le_pow_left h1 L)
        _ = 2 ^ C.factorial * (2 ^ L * m ^ L * (2 ^ C.factorial) ^ L) := by
            rw [mul_pow, mul_pow]
        _ = (2 ^ L * (2 ^ C.factorial * (2 ^ C.factorial) ^ L)) * m ^ L := by ring
        _ = (2 ^ L * 2 ^ (C.factorial * (L + 1))) * m ^ L := by
            congr 1
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
        _ = 2 ^ (L + C.factorial * (L + 1)) * m ^ L := by rw [← pow_add]
    have hnat : Nat.card (UpperTableau G)
        ≤ 2 ^ ((L + C.factorial * (L + 1)) * m) * m ^ (L * m) := by
      calc Nat.card (UpperTableau G)
          ≤ ∏ i : Fin t, Nat.card {f : Fin t → Subgroup (G i) // Monotone f} :=
            card_upperTableau_le G
        _ ≤ ∏ _i : Fin t, (2 ^ (L + C.factorial * (L + 1)) * m ^ L) :=
            Finset.prod_le_prod' (fun i _ => hrow i)
        _ = (2 ^ (L + C.factorial * (L + 1)) * m ^ L) ^ t := by simp
        _ = (2 ^ (L + C.factorial * (L + 1))) ^ t * (m ^ L) ^ t := mul_pow _ _ _
        _ = 2 ^ ((L + C.factorial * (L + 1)) * t) * m ^ (L * t) := by
            rw [← pow_mul, ← pow_mul]
        _ ≤ 2 ^ ((L + C.factorial * (L + 1)) * m) * m ^ (L * m) :=
            Nat.mul_le_mul
              (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ htm))
              (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ htm))
    have hcast : (Nat.card (UpperTableau G) : ℝ) ≤
        (2 : ℝ) ^ (((L + C.factorial * (L + 1)) * m : ℕ) : ℝ) *
          ((m : ℝ) ^ (L * m)) := by
      have h1 : (Nat.card (UpperTableau G) : ℝ) ≤
          ((2 ^ ((L + C.factorial * (L + 1)) * m) * m ^ (L * m) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h1
      exact h1
    have hm0 : (0 : ℝ) < m := by positivity
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm2)
    have hmpow : (m : ℝ) ^ (L * m) = (2 : ℝ) ^ ((L : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
      have h1 : (m : ℝ) = (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hm0).symm
      conv_lhs => rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      push_cast
      ring
    calc (Nat.card (UpperTableau G) : ℝ)
        ≤ (2 : ℝ) ^ (((L + C.factorial * (L + 1)) * m : ℕ) : ℝ) *
            (2 : ℝ) ^ ((L : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          rw [← hmpow]; exact hcast
      _ = (2 : ℝ) ^ ((((L + C.factorial * (L + 1)) * m : ℕ) : ℝ) +
            (L : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ (κ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          dsimp only [κ]
          push_cast
          have hmul : (0 : ℝ) ≤ ((L : ℝ) + (C.factorial : ℝ) * ((L : ℝ) + 1)) * (m : ℝ) *
              (Real.logb 2 (m : ℝ) - 1) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hlog1)
          linarith

end UpperTab

namespace BoundedOrb

open Finset

/- Part 1: Private definitions for subdirect products and upper coordinate tableaux -/

private abbrev IsSubdirect {t : ℕ} {n : Fin t → ℕ}
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i))))
    (H : Subgroup (∀ i : Fin t, G i)) : Prop :=
  ∀ i : Fin t, Function.Surjective (fun h : H => h.1 i)

private abbrev UpperTableau {t : ℕ} {n : Fin t → ℕ}
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) : Type :=
  { U : (i j : Fin t) → i ≤ j → Subgroup (G i) //
    (∀ i j h, (U i j h).Normal) ∧
    (∀ i j₁ j₂ h₁ h₂, j₁ ≤ j₂ → U i j₁ h₁ ≤ U i j₂ h₂) }

private abbrev TableauFiber {t : ℕ} {n : Fin t → ℕ}
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) (U : UpperTableau G) : Type :=
  { H : Subgroup (∀ i : Fin t, G i) //
    (∀ i, Function.Surjective (fun h : H => h.1 i)) ∧
    ∀ i j (hij : i ≤ j) (x : G i),
      x ∈ U.1 i j hij ↔ ∃ g ∈ H, g i = x ∧ ∀ k : Fin t, j < k → g k = 1 }

private def upperTableauOf {t : ℕ} {n : Fin t → ℕ}
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i))))
    (H : Subgroup (∀ i : Fin t, G i)) (hsub : IsSubdirect G H) :
    UpperTableau G :=
  ⟨fun i j _ =>
    { carrier := {x : G i | ∃ g ∈ H, g i = x ∧ ∀ k : Fin t, j < k → g k = 1}
      one_mem' := ⟨1, H.one_mem, rfl, fun _ _ => rfl⟩
      mul_mem' := by
        rintro _ _ ⟨g₁, hg₁, rfl, h₁⟩ ⟨g₂, hg₂, rfl, h₂⟩
        exact ⟨g₁ * g₂, H.mul_mem hg₁ hg₂, rfl, fun k hk => by simp [h₁ k hk, h₂ k hk]⟩
      inv_mem' := by
        rintro _ ⟨g, hg, rfl, h₁⟩
        exact ⟨g⁻¹, H.inv_mem hg, rfl, fun k hk => by simp [h₁ k hk]⟩ },
   ⟨fun i j _ => ⟨by
      rintro x ⟨g, hg, rfl, h₁⟩ a
      obtain ⟨⟨h, hh⟩, hhi⟩ := hsub i a
      refine ⟨h * g * h⁻¹, H.mul_mem (H.mul_mem hh hg) (H.inv_mem hh), ?_, ?_⟩
      · dsimp only at hhi
        change h i * g i * (h i)⁻¹ = a * g i * a⁻¹
        rw [hhi]
      · intro k hk
        change h k * g k * (h k)⁻¹ = 1
        rw [h₁ k hk, mul_one, mul_inv_cancel]⟩,
    fun i j₁ j₂ _ _ hle x ⟨g, hg, hx, h₁⟩ =>
      ⟨g, hg, hx, fun k hk => h₁ k (lt_of_le_of_lt hle hk)⟩⟩⟩

/- Part 2: Embedding and permutation matching helpers -/

private def sigmaPermHom {t : ℕ} {n : Fin t → ℕ}
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) :
    (∀ i : Fin t, G i) →* Equiv.Perm (Σ i : Fin t, Fin (n i)) where
  toFun g := Equiv.sigmaCongrRight (fun i => (g i).1)
  map_one' := Equiv.ext fun ⟨_, _⟩ => rfl
  map_mul' _ _ := Equiv.ext fun ⟨_, _⟩ => rfl

private lemma exists_perm_comp_emb {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e₁ e₂ : α ↪ β) :
    ∃ σ : Equiv.Perm β, ∀ a : α, σ (e₁ a) = e₂ a := by
  classical
  let s₁ : Finset β := Finset.univ.map e₁
  let s₂ : Finset β := Finset.univ.map e₂
  have hs₁ : s₁.card = Fintype.card α := by simp [s₁]
  have hs₂ : s₂.card = Fintype.card α := by simp [s₂]
  have hc : Fintype.card {x : β // x ∉ s₁} = Fintype.card {x : β // x ∉ s₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_coe, hs₁, hs₂]
  let eCompl : {x : β // x ∉ s₁} ≃ {x : β // x ∉ s₂} := Fintype.equivOfCardEq hc
  let eToS₁ : α ≃ {x : β // x ∈ s₁} :=
    { toFun := fun a => ⟨e₁ a, Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
      invFun := fun x => (Finset.mem_map.mp x.2).choose
      left_inv := fun a => by
        dsimp only
        exact e₁.injective (Finset.mem_map.mp (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩ : e₁ a ∈ s₁)).choose_spec.2
      right_inv := fun x => Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2 }
  let eToS₂ : α ≃ {x : β // x ∈ s₂} :=
    { toFun := fun a => ⟨e₂ a, Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
      invFun := fun x => (Finset.mem_map.mp x.2).choose
      left_inv := fun a => by
        dsimp only
        exact e₂.injective (Finset.mem_map.mp (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩ : e₂ a ∈ s₂)).choose_spec.2
      right_inv := fun x => Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2 }
  let eRange : {x : β // x ∈ s₁} ≃ {x : β // x ∈ s₂} := eToS₁.symm.trans eToS₂
  let σ : Equiv.Perm β :=
    (Equiv.sumCompl (· ∈ s₁)).symm.trans ((Equiv.sumCongr eRange eCompl).trans
      (Equiv.sumCompl (· ∈ s₂)))
  refine ⟨σ, fun a => ?_⟩
  have hmem : e₁ a ∈ s₁ := Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
  change ((Equiv.sumCompl (· ∈ s₂)) ((Equiv.sumCongr eRange eCompl)
    ((Equiv.sumCompl (· ∈ s₁)).symm (e₁ a)))) = e₂ a
  have hsymm : (Equiv.sumCompl (· ∈ s₁)).symm (e₁ a) = Sum.inl ⟨e₁ a, hmem⟩ := by
    apply (Equiv.sumCompl (· ∈ s₁)).injective
    simp
  rw [hsymm]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  have h1 : (⟨e₁ a, hmem⟩ : {x : β // x ∈ s₁}) = eToS₁ a := rfl
  rw [h1]
  simp only [eRange, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/- Part 3: Orbit-to-subdirect parameterization and surjectivity -/

private abbrev SmallOrbits (C m : ℕ) :=
  {K : Subgroup (Equiv.Perm (Fin m)) //
    IsPGroup 2 K ∧ ∀ x : Fin m, Nat.card (MulAction.orbit K x) < C}

private abbrev DegSeq (C m t : ℕ) :=
  {n : Fin t → Fin C // (∀ i, 2 ≤ (n i).val) ∧ ∑ i : Fin t, (n i).val ≤ m}

private abbrev Trans2 (d : ℕ) :=
  {G : Subgroup (Equiv.Perm (Fin d)) // IsPGroup 2 G ∧ MulAction.IsPretransitive G (Fin d)}

private noncomputable def canonEmb {C m t : ℕ} (n : DegSeq C m t) :
    (Σ i : Fin t, Fin (n.1 i).val) ↪ Fin m :=
  let hcard : Fintype.card (Σ i : Fin t, Fin (n.1 i).val) = ∑ i : Fin t, (n.1 i).val := by
    simp
  (Fintype.equivFinOfCardEq hcard).toEmbedding.trans (Fin.castLEEmb n.2.2)

private abbrev Param (C m : ℕ) :=
  Σ (t : Fin (m + 1)) (n : DegSeq C m t.val) (_σ : Equiv.Perm (Fin m))
    (G : ∀ i : Fin t.val, Trans2 (n.1 i).val)
    (U : UpperTableau (fun i => (G i).1)),
    TableauFiber (fun i => (G i).1) U

private noncomputable def decodeParam (C m : ℕ) (p : Param C m) :
    Subgroup (Equiv.Perm (Fin m)) :=
  let ⟨_t, n, σ, G, _U, H⟩ := p
  let emb := (canonEmb n).trans σ.toEmbedding
  H.1.map ((Equiv.Perm.viaEmbeddingHom emb).comp (sigmaPermHom (fun i => (G i).1)))

private def actOnOrbit {m : ℕ} (K : Subgroup (Equiv.Perm (Fin m)))
    (q : MulAction.orbitRel.Quotient K (Fin m)) :
    K →* Equiv.Perm {x : Fin m // Quotient.mk'' x = q} where
  toFun k :=
    { toFun := fun x => ⟨k.1 x.1, (Quotient.sound' (⟨k, rfl⟩ : (MulAction.orbitRel K (Fin m)).r (k.1 x.1) x.1)).trans x.2⟩
      invFun := fun x => ⟨k.1⁻¹ x.1, (Quotient.sound' (⟨k⁻¹, rfl⟩ : (MulAction.orbitRel K (Fin m)).r (k.1⁻¹ x.1) x.1)).trans x.2⟩
      left_inv := fun x => Subtype.ext (k.1.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (k.1.apply_symm_apply x.1) }
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

private def conjAction {K α β : Type*} [Group K] (e : α ≃ β) (φ : K →* Equiv.Perm β) :
    K →* Equiv.Perm α where
  toFun k := e.symm.permCongr (φ k)
  map_one' := Equiv.ext fun a => by simp [Equiv.permCongr_apply]
  map_mul' k₁ k₂ := Equiv.ext fun a => by simp [Equiv.permCongr_apply]

private lemma exists_orbit_decomp (C m : ℕ) (K : SmallOrbits C m) :
    ∃ (t : Fin (m + 1)) (n : DegSeq C m t.val) (σ : Equiv.Perm (Fin m))
      (G : ∀ i : Fin t.val, Trans2 (n.1 i).val)
      (H : Subgroup (∀ i : Fin t.val, (G i).1)),
      IsSubdirect (fun i => (G i).1) H ∧
      H.map ((Equiv.Perm.viaEmbeddingHom ((canonEmb n).trans σ.toEmbedding)).comp
        (sigmaPermHom (fun i => (G i).1))) = K.1 := by
  classical
  rcases K with ⟨K, hKp, hKorb⟩
  let Ω := MulAction.orbitRel.Quotient K (Fin m)
  let orbSet (q : Ω) := {x : Fin m // Quotient.mk'' x = q}
  let NonTriv := {q : Ω // 2 ≤ Fintype.card (orbSet q)}
  have hOrbEq : ∀ (q : Ω) (x : orbSet q),
      Fintype.card (orbSet q) = Nat.card (MulAction.orbit K x.1) := by
    intro q x
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun y => ⟨y.1, Quotient.exact' (y.2.trans x.2.symm)⟩
        invFun := fun y => ⟨y.1, (Quotient.sound' y.2).trans x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hNonTriv_nonempty : ∀ q : NonTriv, Nonempty (orbSet q.1) := fun q =>
    Fintype.card_pos_iff.mp (by have := q.2; omega)
  let t : ℕ := Fintype.card NonTriv
  let eOrb : Fin t ≃ NonTriv := (Fintype.equivFin NonTriv).symm
  let nVal (i : Fin t) : ℕ := Fintype.card (orbSet (eOrb i).1)
  have hn2 : ∀ i : Fin t, 2 ≤ nVal i := fun i => (eOrb i).2
  have hnC : ∀ i : Fin t, nVal i < C := by
    intro i
    obtain ⟨x⟩ := hNonTriv_nonempty (eOrb i)
    rw [show nVal i = Nat.card (MulAction.orbit K x.1) from hOrbEq (eOrb i).1 x]
    exact hKorb x.1
  let eBlock (i : Fin t) : Fin (nVal i) ≃ orbSet (eOrb i).1 :=
    (Fintype.equivFin (orbSet (eOrb i).1)).symm
  let fInj : (Σ i : Fin t, Fin (nVal i)) ↪ Fin m :=
    ⟨fun z => (eBlock z.1 z.2).1, by
      rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
      dsimp only at h
      have hq₁ : Quotient.mk'' (eBlock i₁ a₁).1 = (eOrb i₁).1 := (eBlock i₁ a₁).2
      have hq₂ : Quotient.mk'' (eBlock i₂ a₂).1 = (eOrb i₂).1 := (eBlock i₂ a₂).2
      rw [h] at hq₁
      have hi : i₁ = i₂ := eOrb.injective (Subtype.ext (hq₁.symm.trans hq₂))
      subst hi
      exact congrArg (Sigma.mk i₁) ((eBlock i₁).injective (Subtype.ext h))⟩
  have hsum_le : ∑ i : Fin t, nVal i ≤ m := by
    have hcard : Fintype.card (Σ i : Fin t, Fin (nVal i)) = ∑ i : Fin t, nVal i := by simp
    rw [← hcard, ← Fintype.card_fin m]
    exact Fintype.card_le_of_injective fInj fInj.injective
  have ht_le : t ≤ m := by
    have h2t : 2 * t ≤ ∑ i : Fin t, nVal i := by
      calc 2 * t = ∑ _i : Fin t, 2 := by simp [mul_comm]
        _ ≤ ∑ i : Fin t, nVal i := Finset.sum_le_sum (fun i _ => hn2 i)
    omega
  let tFin : Fin (m + 1) := ⟨t, Nat.lt_succ_of_le ht_le⟩
  let nSeq : DegSeq C m tFin.val := ⟨fun i => ⟨nVal i, hnC i⟩, ⟨hn2, hsum_le⟩⟩
  obtain ⟨σ, hσ⟩ := exists_perm_comp_emb (canonEmb nSeq) fInj
  let actFin (i : Fin t) : K →* Equiv.Perm (Fin (nVal i)) :=
    conjAction (eBlock i) (actOnOrbit K (eOrb i).1)
  have hactFin_apply : ∀ (i : Fin t) (k : K) (a : Fin (nVal i)),
      (eBlock i (actFin i k a)).1 = k.1 (eBlock i a).1 := by
    intro i k a
    change (eBlock i ((eBlock i).symm (actOnOrbit K (eOrb i).1 k (eBlock i a)))).1 = k.1 (eBlock i a).1
    rw [Equiv.apply_symm_apply]
    rfl
  let Gfam (i : Fin t) : Trans2 (nSeq.1 i).val :=
    ⟨(actFin i).range,
     ⟨fun ⟨g, ⟨k, hk⟩⟩ => by
        obtain ⟨r, hr⟩ := hKp k
        exact ⟨r, Subtype.ext (by
          change g ^ (2 ^ r) = 1
          rw [← hk, ← map_pow, hr, map_one])⟩,
      ⟨fun a b => by
        obtain ⟨k, hk⟩ := Quotient.exact' ((eBlock i b).2.trans (eBlock i a).2.symm)
        refine ⟨⟨actFin i k, ⟨k, rfl⟩⟩, ?_⟩
        apply (eBlock i).injective
        exact Subtype.ext ((hactFin_apply i k a).trans hk)⟩⟩⟩
  let diagHom : K →* (∀ i : Fin t, (Gfam i).1) :=
    { toFun := fun k i => ⟨actFin i k, ⟨k, rfl⟩⟩
      map_one' := by funext i; exact Subtype.ext (map_one (actFin i))
      map_mul' := fun k₁ k₂ => by funext i; exact Subtype.ext (map_mul (actFin i) k₁ k₂) }
  have hsub : IsSubdirect (fun i => (Gfam i).1) diagHom.range := by
    intro i ⟨g, ⟨k, hk⟩⟩
    exact ⟨⟨diagHom k, ⟨k, rfl⟩⟩, Subtype.ext hk⟩
  refine ⟨tFin, nSeq, σ, Gfam, diagHom.range, hsub, ?_⟩
  let emb := (canonEmb nSeq).trans σ.toEmbedding
  have hemb : ∀ z : Σ i : Fin t, Fin (nVal i), emb z = fInj z := hσ
  have hcomp : ∀ k : K,
      ((Equiv.Perm.viaEmbeddingHom emb).comp (sigmaPermHom (fun i => (Gfam i).1))) (diagHom k) =
        k.1 := by
    intro k
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ Set.range emb
    · obtain ⟨⟨i, a⟩, rfl⟩ := hx
      rw [MonoidHom.comp_apply, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
      rw [hemb, hemb]
      exact hactFin_apply i k a
    · rw [MonoidHom.comp_apply, Equiv.Perm.viaEmbeddingHom_apply,
        Equiv.Perm.viaEmbedding_apply_of_notMem _ _ x hx]
      let q : Ω := Quotient.mk'' x
      have hcard_lt : Fintype.card (orbSet q) < 2 := by
        by_contra hge
        let qNT : NonTriv := ⟨q, not_lt.mp hge⟩
        let i : Fin t := eOrb.symm qNT
        have hqi : (eOrb i).1 = q := congrArg Subtype.val (eOrb.apply_symm_apply qNT)
        let xOrb : orbSet (eOrb i).1 := ⟨x, hqi.symm⟩
        let a : Fin (nVal i) := (eBlock i).symm xOrb
        have hfx : fInj ⟨i, a⟩ = x := congrArg Subtype.val ((eBlock i).apply_symm_apply xOrb)
        exact hx ⟨⟨i, a⟩, (hemb ⟨i, a⟩).trans hfx⟩
      have hkx_mem : Quotient.mk'' (k.1 x) = q :=
        Quotient.sound' (⟨k, rfl⟩ : (MulAction.orbitRel K (Fin m)).r (k.1 x) x)
      have hsubsing : Subsingleton (orbSet q) :=
        Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have heq : (⟨k.1 x, hkx_mem⟩ : orbSet q) = ⟨x, rfl⟩ := Subsingleton.elim _ _
      exact (congrArg Subtype.val heq).symm
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [hcomp k]
    exact k.2
  · intro hg
    exact ⟨diagHom ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩, hcomp ⟨g, hg⟩⟩

private lemma decodeParam_surjective (C m : ℕ) :
    ∀ K : SmallOrbits C m, ∃ p : Param C m, decodeParam C m p = K.1 := by
  intro K
  obtain ⟨t, n, σ, G, H, hsub, hEq⟩ := exists_orbit_decomp C m K
  exact ⟨⟨t, n, σ, G, upperTableauOf (fun i => (G i).1) H hsub,
    ⟨H, hsub, fun _ _ _ _ => Iff.rfl⟩⟩, hEq⟩

/- Part 4: Cardinality and real-exponent helpers -/

private lemma finite_subgroup {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

private lemma finite_trans2 (d : ℕ) : Finite (Trans2 d) := by
  have : Finite (Subgroup (Equiv.Perm (Fin d))) := finite_subgroup
  exact Subtype.finite

private lemma finite_upperTableau {t : ℕ} {n : Fin t → ℕ}
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) :
    Finite (UpperTableau G) := by
  have : ∀ i : Fin t, Finite (Subgroup (G i)) := fun _ => finite_subgroup
  exact Subtype.finite

private lemma finite_tableauFiber {t : ℕ} {n : Fin t → ℕ}
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) (U : UpperTableau G) :
    Finite (TableauFiber G U) := by
  have : Finite (Subgroup (∀ i : Fin t, G i)) := finite_subgroup
  exact Subtype.finite

private lemma card_sigma_bound {α : Type*} [Fintype α] {β : α → Type*}
    [∀ a, Finite (β a)] (B : ℝ)
    (h : ∀ a : α, (Nat.card (β a) : ℝ) ≤ B) :
    (Nat.card (Σ a : α, β a) : ℝ) ≤ (Nat.card α : ℝ) * B := by
  rw [Nat.card_sigma, Nat.cast_sum]
  calc ∑ a : α, (Nat.card (β a) : ℝ)
      ≤ ∑ _a : α, B := Finset.sum_le_sum (fun a _ => h a)
    _ = (Nat.card α : ℝ) * B := by simp [Finset.sum_const, Nat.card_eq_fintype_card]

private lemma card_subgroup_perm_le (d : ℕ) :
    Nat.card (Subgroup (Equiv.Perm (Fin d))) ≤ 2 ^ d.factorial := by
  classical
  have hinj : Function.Injective (fun H : Subgroup (Equiv.Perm (Fin d)) => (H : Set (Equiv.Perm (Fin d)))) :=
    SetLike.coe_injective
  calc Nat.card (Subgroup (Equiv.Perm (Fin d)))
      ≤ Nat.card (Set (Equiv.Perm (Fin d))) := Nat.card_le_card_of_injective _ hinj
    _ = 2 ^ Nat.card (Equiv.Perm (Fin d)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
    _ = 2 ^ d.factorial := by rw [Nat.card_perm, Nat.card_fin]

private lemma card_trans2_le {d C : ℕ} (hd : d < C) :
    Nat.card (Trans2 d) ≤ 2 ^ C.factorial := by
  have hinj : Function.Injective (fun G : Trans2 d => G.1) := Subtype.val_injective
  calc Nat.card (Trans2 d)
      ≤ Nat.card (Subgroup (Equiv.Perm (Fin d))) := Nat.card_le_card_of_injective _ hinj
    _ ≤ 2 ^ d.factorial := card_subgroup_perm_le d
    _ ≤ 2 ^ C.factorial := Nat.pow_le_pow_right (by decide) (Nat.factorial_le hd.le)

private lemma logb_two_natCast_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

private lemma mul_logb_mono {a b : ℕ} (hab : a ≤ b) :
    (a : ℝ) * Real.logb 2 (a : ℝ) ≤ (b : ℝ) * Real.logb 2 (b : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg b) (logb_two_natCast_nonneg b)
  · have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hl : Real.logb 2 (a : ℝ) ≤ Real.logb 2 (b : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) ha0 habR
    exact mul_le_mul habR hl (logb_two_natCast_nonneg a) (Nat.cast_nonneg b)

private lemma factorial_le_two_rpow_nlogn (m : ℕ) (hm : 2 ≤ m) :
    (m.factorial : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hPow : (m : ℝ) ^ m = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hm0, Real.rpow_natCast]
  rw [← hPow]
  exact_mod_cast m.factorial_le_pow

private lemma small_orbits_card_le_one (C m : ℕ) (hm : m ≤ 1) :
    Nat.card (SmallOrbits C m) ≤ 1 := by
  have : Subsingleton (Fin m) := ⟨fun x y => Fin.ext (by omega)⟩
  have : Subsingleton (Equiv.Perm (Fin m)) := ⟨fun f g => Equiv.ext fun x => Subsingleton.elim _ _⟩
  have : Subsingleton (Subgroup (Equiv.Perm (Fin m))) := ⟨fun x y => by
    ext g
    rw [Subsingleton.elim g 1]
    simp⟩
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance


theorem main_bo : UpperTabProp → PerTabProp → SmallOrbitsProp := by
  classical
  intro hTab hFib C
  obtain ⟨κ, hκ, hTabC⟩ := hTab C
  obtain ⟨τ, hτ, hFibC⟩ := hFib C
  let γ : ℝ := κ + τ + 1 + ((C + 2 + C.factorial : ℕ) : ℝ)
  have hγ : 0 ≤ γ := by dsimp only [γ]; positivity
  refine ⟨γ, hγ, ?_⟩
  intro m
  by_cases hm : 2 ≤ m
  · have hlog1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm)
    let f : Param C m → Subgroup (Equiv.Perm (Fin m)) := decodeParam C m
    let transport : SmallOrbits C m → Set.range f := fun K =>
      ⟨K.1, decodeParam_surjective C m K⟩
    have hfin_G : ∀ (t : Fin (m + 1)) (n : DegSeq C m t.val),
        Finite (∀ i : Fin t.val, Trans2 (n.1 i).val) := fun t n => by
      have : ∀ i : Fin t.val, Finite (Trans2 (n.1 i).val) := fun i => finite_trans2 (n.1 i).val
      exact Pi.finite
    have hfin_UF : ∀ (t : Fin (m + 1)) (n : DegSeq C m t.val)
        (G : ∀ i : Fin t.val, Trans2 (n.1 i).val),
        Finite (Σ U : UpperTableau (fun i => (G i).1),
          TableauFiber (fun i => (G i).1) U) := fun _ _ G => by
      have : Finite (UpperTableau (fun i => (G i).1)) := finite_upperTableau _
      have : ∀ U, Finite (TableauFiber (fun i => (G i).1) U) := fun U => finite_tableauFiber _ U
      exact inferInstance
    have hfin_GUF : ∀ (t : Fin (m + 1)) (n : DegSeq C m t.val),
        Finite (Σ (G : ∀ i : Fin t.val, Trans2 (n.1 i).val)
          (U : UpperTableau (fun i => (G i).1)),
          TableauFiber (fun i => (G i).1) U) := fun t n => by
      have := hfin_G t n
      have := hfin_UF t n
      exact inferInstance
    have hfin_SGUF : ∀ (t : Fin (m + 1)) (n : DegSeq C m t.val),
        Finite (Σ (_σ : Equiv.Perm (Fin m))
          (G : ∀ i : Fin t.val, Trans2 (n.1 i).val)
          (U : UpperTableau (fun i => (G i).1)),
          TableauFiber (fun i => (G i).1) U) := fun t n => by
      have := hfin_GUF t n
      exact inferInstance
    have hfin_NSGUF : ∀ (t : Fin (m + 1)),
        Finite (Σ (n : DegSeq C m t.val) (_σ : Equiv.Perm (Fin m))
          (G : ∀ i : Fin t.val, Trans2 (n.1 i).val)
          (U : UpperTableau (fun i => (G i).1)),
          TableauFiber (fun i => (G i).1) U) := fun t => by
      have := hfin_SGUF t
      exact inferInstance
    have hfin_Param : Finite (Param C m) := by
      have := hfin_NSGUF
      exact inferInstance
    have hcard_le_param : Nat.card (SmallOrbits C m) ≤ Nat.card (Param C m) := by
      have := hfin_Param
      calc Nat.card (SmallOrbits C m)
          ≤ Nat.card (Set.range f) :=
            Nat.card_le_card_of_injective transport
              (fun _ _ h => Subtype.ext (congrArg (fun x : Set.range f => x.val) h))
        _ ≤ Nat.card (Param C m) := Finite.card_range_le f
    have hSub_bound : ∀ (t : Fin (m + 1)) (n : DegSeq C m t.val)
        (G : ∀ i : Fin t.val, Trans2 (n.1 i).val),
        (Nat.card (Σ U : UpperTableau (fun i => (G i).1),
          TableauFiber (fun i => (G i).1) U) : ℝ) ≤
          (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + (κ + τ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
      intro t n G
      have : Finite (UpperTableau (fun i => (G i).1)) := finite_upperTableau _
      let _ : Fintype (UpperTableau (fun i => (G i).1)) := Fintype.ofFinite _
      have : ∀ U, Finite (TableauFiber (fun i => (G i).1) U) := fun U => finite_tableauFiber _ U
      let nNat : Fin t.val → ℕ := fun i => (n.1 i).val
      let m' : ℕ := ∑ i : Fin t.val, nNat i
      have hm'_le : m' ≤ m := n.2.2
      have hG_cond : ∀ i : Fin t.val,
          IsPGroup 2 (G i).1 ∧ MulAction.IsPretransitive (G i).1 (Fin (nNat i)) :=
        fun i => (G i).2
      have hn_cond : ∀ i : Fin t.val, 2 ≤ nNat i ∧ nNat i < C :=
        fun i => ⟨n.2.1 i, (n.1 i).2⟩
      have hU_bound : (Nat.card (UpperTableau (fun i => (G i).1)) : ℝ) ≤
          (2 : ℝ) ^ (κ * (m' : ℝ) * Real.logb 2 (m' : ℝ)) :=
        hTabC t.val nNat hn_cond (fun i => (G i).1) hG_cond
      have hF_bound : ∀ U : UpperTableau (fun i => (G i).1),
          (Nat.card (TableauFiber (fun i => (G i).1) U) : ℝ) ≤
            (2 : ℝ) ^ ((m' : ℝ) ^ 2 / 16 + τ * (m' : ℝ) * Real.logb 2 (m' : ℝ)) :=
        fun U => hFibC t.val nNat hn_cond (fun i => (G i).1) hG_cond U.1 U.2.1 U.2.2
      calc (Nat.card (Σ U : UpperTableau (fun i => (G i).1),
              TableauFiber (fun i => (G i).1) U) : ℝ)
          ≤ (Nat.card (UpperTableau (fun i => (G i).1)) : ℝ) *
              (2 : ℝ) ^ ((m' : ℝ) ^ 2 / 16 + τ * (m' : ℝ) * Real.logb 2 (m' : ℝ)) :=
            card_sigma_bound _ hF_bound
        _ ≤ (2 : ℝ) ^ (κ * (m' : ℝ) * Real.logb 2 (m' : ℝ)) *
              (2 : ℝ) ^ ((m' : ℝ) ^ 2 / 16 + τ * (m' : ℝ) * Real.logb 2 (m' : ℝ)) :=
            mul_le_mul_of_nonneg_right hU_bound (by positivity)
        _ = (2 : ℝ) ^ ((m' : ℝ) ^ 2 / 16 + (κ + τ) * (m' : ℝ) * Real.logb 2 (m' : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + (κ + τ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hsq : (m' : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm'_le) 2
            have hml := mul_logb_mono hm'_le
            have hmul := mul_le_mul_of_nonneg_left hml (add_nonneg hκ hτ)
            linarith
    have hG_card : ∀ (t : Fin (m + 1)) (n : DegSeq C m t.val),
        (Nat.card (∀ i : Fin t.val, Trans2 (n.1 i).val) : ℝ) ≤
          (2 : ℝ) ^ ((C.factorial : ℝ) * (m : ℝ)) := by
      intro t n
      have hnat : Nat.card (∀ i : Fin t.val, Trans2 (n.1 i).val) ≤ 2 ^ (C.factorial * m) := by
        rw [Nat.card_pi]
        calc ∏ i : Fin t.val, Nat.card (Trans2 (n.1 i).val)
            ≤ ∏ _i : Fin t.val, 2 ^ C.factorial :=
              Finset.prod_le_prod' (fun i _ => card_trans2_le (n.1 i).2)
          _ = (2 ^ C.factorial) ^ t.val := by simp
          _ = 2 ^ (C.factorial * t.val) := (pow_mul 2 C.factorial t.val).symm
          _ ≤ 2 ^ (C.factorial * m) :=
              Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp t.2))
      have hcast : (Nat.card (∀ i : Fin t.val, Trans2 (n.1 i).val) : ℝ) ≤
          ((2 ^ (C.factorial * m) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul] at hcast
      exact hcast
    have hn_card : ∀ t : Fin (m + 1),
        (Nat.card (DegSeq C m t.val) : ℝ) ≤ (2 : ℝ) ^ (((C + 1 : ℕ) : ℝ) * (m : ℝ)) := by
      intro t
      have hnat : Nat.card (DegSeq C m t.val) ≤ 2 ^ ((C + 1) * m) := by
        have hinj : Function.Injective (fun n : DegSeq C m t.val => n.1) := Subtype.val_injective
        calc Nat.card (DegSeq C m t.val)
            ≤ Nat.card (Fin t.val → Fin C) := Nat.card_le_card_of_injective _ hinj
          _ = C ^ t.val := by rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
          _ ≤ (C + 1) ^ t.val := Nat.pow_le_pow_left (Nat.le_succ C) _
          _ ≤ (C + 1) ^ m := Nat.pow_le_pow_right (Nat.succ_pos C) (Nat.lt_succ_iff.mp t.2)
          _ ≤ (2 ^ (C + 1)) ^ m := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
          _ = 2 ^ ((C + 1) * m) := (pow_mul 2 (C + 1) m).symm
      have hcast : (Nat.card (DegSeq C m t.val) : ℝ) ≤
          ((2 ^ ((C + 1) * m) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul] at hcast
      exact hcast
    have ht_card : (m + 1 : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
      have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
      have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at hcast
      exact hcast
    let Q : ℝ := (m : ℝ) ^ 2 / 16 + (κ + τ) * (m : ℝ) * Real.logb 2 (m : ℝ)
    have hL1 : ∀ (t : Fin (m + 1)) (n : DegSeq C m t.val),
        (Nat.card (Σ (G : ∀ i : Fin t.val, Trans2 (n.1 i).val)
          (U : UpperTableau (fun i => (G i).1)),
          TableauFiber (fun i => (G i).1) U) : ℝ) ≤
          (2 : ℝ) ^ ((C.factorial : ℝ) * (m : ℝ)) * (2 : ℝ) ^ Q := by
      intro t n
      have := hfin_G t n
      let _ : Fintype (∀ i : Fin t.val, Trans2 (n.1 i).val) := Fintype.ofFinite _
      have := hfin_UF t n
      exact (card_sigma_bound _ (hSub_bound t n)).trans
        (mul_le_mul_of_nonneg_right (hG_card t n) (by positivity))
    have hL2 : ∀ (t : Fin (m + 1)) (n : DegSeq C m t.val),
        (Nat.card (Σ (_σ : Equiv.Perm (Fin m))
          (G : ∀ i : Fin t.val, Trans2 (n.1 i).val)
          (U : UpperTableau (fun i => (G i).1)),
          TableauFiber (fun i => (G i).1) U) : ℝ) ≤
          (m.factorial : ℝ) * ((2 : ℝ) ^ ((C.factorial : ℝ) * (m : ℝ)) * (2 : ℝ) ^ Q) := by
      intro t n
      have : ∀ _σ : Equiv.Perm (Fin m), Finite _ := fun _ => hfin_GUF t n
      have h1 := card_sigma_bound _ (fun _σ : Equiv.Perm (Fin m) => hL1 t n)
      simpa only [Nat.card_perm, Nat.card_fin] using h1
    have hL3 : ∀ (t : Fin (m + 1)),
        (Nat.card (Σ (n : DegSeq C m t.val) (_σ : Equiv.Perm (Fin m))
          (G : ∀ i : Fin t.val, Trans2 (n.1 i).val)
          (U : UpperTableau (fun i => (G i).1)),
          TableauFiber (fun i => (G i).1) U) : ℝ) ≤
          (2 : ℝ) ^ (((C + 1 : ℕ) : ℝ) * (m : ℝ)) *
            ((m.factorial : ℝ) * ((2 : ℝ) ^ ((C.factorial : ℝ) * (m : ℝ)) * (2 : ℝ) ^ Q)) := by
      intro t
      have := hfin_SGUF t
      exact (card_sigma_bound _ (hL2 t)).trans
        (mul_le_mul_of_nonneg_right (hn_card t) (by positivity))
    have hParam_bound : (Nat.card (Param C m) : ℝ) ≤
        (m + 1 : ℝ) * (2 : ℝ) ^ (((C + 1 : ℕ) : ℝ) * (m : ℝ)) *
          (m.factorial : ℝ) * (2 : ℝ) ^ ((C.factorial : ℝ) * (m : ℝ)) * (2 : ℝ) ^ Q := by
      have := hfin_NSGUF
      have h1 := card_sigma_bound _ hL3
      have hfin : (Nat.card (Fin (m + 1)) : ℝ) = (m + 1 : ℝ) := by
        rw [Nat.card_fin]; push_cast; rfl
      rw [hfin] at h1
      linarith [h1]
    have hFinal : (Nat.card (SmallOrbits C m) : ℝ) ≤ (Nat.card (Param C m) : ℝ) := by
      exact_mod_cast hcard_le_param
    calc (Nat.card (SmallOrbits C m) : ℝ)
        ≤ (m + 1 : ℝ) * (2 : ℝ) ^ (((C + 1 : ℕ) : ℝ) * (m : ℝ)) *
            (m.factorial : ℝ) * (2 : ℝ) ^ ((C.factorial : ℝ) * (m : ℝ)) * (2 : ℝ) ^ Q :=
          hFinal.trans hParam_bound
      _ ≤ (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (((C + 1 : ℕ) : ℝ) * (m : ℝ)) *
            (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) *
            (2 : ℝ) ^ ((C.factorial : ℝ) * (m : ℝ)) * (2 : ℝ) ^ Q := by
          gcongr
          exact factorial_le_two_rpow_nlogn m hm
      _ = (2 : ℝ) ^ ((m : ℝ) + ((C + 1 : ℕ) : ℝ) * (m : ℝ) +
            (m : ℝ) * Real.logb 2 (m : ℝ) + (C.factorial : ℝ) * (m : ℝ) + Q) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          dsimp only [Q, γ]
          push_cast
          have hmul : (0 : ℝ) ≤ ((C : ℝ) + 2 + (C.factorial : ℝ)) * (m : ℝ) *
              (Real.logb 2 (m : ℝ) - 1) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hlog1)
          linarith
  · have hsmall := small_orbits_card_le_one C m (by omega)
    refine (show (Nat.card (SmallOrbits C m) : ℝ) ≤ 1 by exact_mod_cast hsmall).trans ?_
    have hLog : Real.logb 2 (m : ℝ) = 0 := by
      have h : m = 0 ∨ m = 1 := by omega
      rcases h with rfl | rfl <;> simp
    rw [hLog, mul_zero, add_zero]
    exact Real.one_le_rpow (by norm_num) (by positivity)

end BoundedOrb

/-- Theorem 3.1 of Roney-Dougal and Tracey (p = 2, d = 1/4): subdirect products of
bounded-order 2-groups whose normal subgroups are normally generated by at most n_i / 4 elements. -/
def H1 : Prop :=
  ∀ C : ℕ, ∃ c₇ : ℝ, 0 ≤ c₇ ∧ ∀ (t : ℕ) (n : Fin t → ℕ),
    (∀ i, 2 ≤ n i ∧ n i < C) →
    ∀ (Q : Fin t → Type) [∀ i, Group (Q i)] [∀ i, Finite (Q i)],
      (∀ i, IsPGroup 2 (Q i)) →
      (∀ i, Nat.card (Q i) ≤ 2 ^ (n i)) →
      (∀ i (M : Subgroup (Q i)), M.Normal →
        ∃ S : Finset (Q i), (S : Set (Q i)) ⊆ (M : Set (Q i)) ∧
          4 * S.card ≤ n i ∧ Subgroup.normalClosure (S : Set (Q i)) = M) →
      (Nat.card {H : Subgroup (∀ i : Fin t, Q i) //
        ∀ i, Function.Surjective (fun h : H => h.1 i)} : ℝ) ≤
        (2 : ℝ) ^ (((∑ i : Fin t, n i : ℕ) : ℝ) ^ 2 / 16 +
          c₇ * ((∑ i : Fin t, n i : ℕ) : ℝ) *
            Real.logb 2 ((∑ i : Fin t, n i : ℕ) : ℝ))

/-- Theorem 4.5 of Roney-Dougal and Tracey (p = 2): counting epimorphisms from a
subgroup A of R x P (projecting onto P) to a bounded-order 2-group Q. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ (c₇a : ℝ) (c₆ : ℕ), 1 ≤ c₇a ∧
    ∀ (r s : ℕ) (R : Fin r → Type) [∀ i, Group (R i)] [∀ i, Finite (R i)]
      (P : Fin s → Type) [∀ j, Group (P j)] [∀ j, Finite (P j)]
      (Q : Type) [Group Q] [Finite Q],
      (∀ i, IsPGroup 2 (R i) ∧ Nat.card (R i) ≤ 2 ^ k) →
      (∀ j, IsPGroup 2 (P j) ∧ Nat.card (P j) ≤ 2 ^ k) →
      IsPGroup 2 Q → Nat.card Q ≤ 2 ^ k →
      ∀ (A : Subgroup ((∀ i : Fin r, R i) × (∀ j : Fin s, P j))),
        Function.Surjective (fun a : A => a.1.2) →
        ∀ (F : Subgroup Q), F.Normal →
        ∀ (dA dN : ℕ),
          (∃ S : Finset A, S.card ≤ dA ∧ Subgroup.closure (S : Set A) = ⊤) →
          (∀ (K : Subgroup A), K.Normal →
            K ≤ commutator A ⊓ ((MonoidHom.snd (∀ i : Fin r, R i) (∀ j : Fin s, P j)).comp A.subtype).ker →
            ∃ S : Finset A, (S : Set A) ⊆ (K : Set A) ∧ S.card ≤ dN ∧ Subgroup.normalClosure (S : Set A) = K) →
          (Nat.card { φ : A →* Q // Function.Surjective φ } : ℝ) ≤
            c₇a * ((max 1 dA : ℕ) : ℝ) ^ c₆ *
              ((Nat.card (Subgroup.centralizer (F : Set Q)) : ℝ) ^ dA) *
              ((Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q) : ℝ) ^ dN)

/-- Proposition 5.3(i) of Roney-Dougal and Tracey: normal generator bounds for
transitive 2-groups of degree n >= 2. -/
def H3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (G : Subgroup (Equiv.Perm (Fin n))),
      IsPGroup 2 G → MulAction.IsPretransitive G (Fin n) →
      ∀ (E : Subgroup G), E.Normal →
        ∃ S : Finset G, (S : Set G) ⊆ (E : Set G) ∧ Subgroup.normalClosure (S : Set G) = E ∧
          2 * S.card ≤ n ∧
          (E ≠ ⊤ → 8 * S.card ≤ 3 * n) ∧
          (E ≠ ⊤ → (n = 8 → ∃ T : Finset G, Subgroup.normalClosure (T : Set G) = ⊤ ∧ 4 * T.card ≤ n + 4) →
            16 * S.card ≤ 5 * n) ∧
          (E ≠ ⊤ → (∃ T : Finset G, Subgroup.normalClosure (T : Set G) = ⊤ ∧ 4 * T.card ≤ n + 4) →
            4 * S.card ≤ n) ∧
          (E ≤ commutator G → 4 * S.card ≤ n)

/-- Theorem 5.7 of Roney-Dougal and Tracey: existence of a normal subgroup F of a
non-abelian quotient Q = G / N of an excessive transitive 2-group G with small
centralizer and commutator. -/
def H4 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G : Subgroup (Equiv.Perm (Fin n))),
      IsPGroup 2 G → MulAction.IsPretransitive G (Fin n) →
      (∀ T : Finset G, Subgroup.normalClosure (T : Set G) = ⊤ → n < 4 * T.card) →
      ∀ (N : Subgroup G) [N.Normal],
        commutator (G ⧸ N) ≠ ⊥ →
        (n = 8 → (∀ T : Finset G, Subgroup.normalClosure (T : Set G) = ⊤ → n + 4 < 4 * T.card) →
          ∃ F : Subgroup (G ⧸ N), F.Normal ∧
            Nat.card (Subgroup.centralizer (F : Set (G ⧸ N))) ≤ 2 ^ (n / 4) ∧
            Nat.card (⁅F, (⊤ : Subgroup (G ⧸ N))⁆ : Subgroup (G ⧸ N)) *
              (Nat.card (Subgroup.centralizer (F : Set (G ⧸ N)))) ^ 3 ≤ 2 ^ (n / 2)) ∧
        ((∃ T : Finset G, Subgroup.normalClosure (T : Set G) = ⊤ ∧ 4 * T.card ≤ n + 4) →
          (∀ T : Finset (G ⧸ N), Subgroup.normalClosure (T : Set (G ⧸ N)) = ⊤ → n < 4 * T.card) →
          ∃ F : Subgroup (G ⧸ N), F.Normal ∧
            Nat.card (Subgroup.centralizer (F : Set (G ⧸ N))) ≤ 2 ^ (n / 4) ∧
            Nat.card (⁅F, (⊤ : Subgroup (G ⧸ N))⁆ : Subgroup (G ⧸ N)) *
              Nat.card (Subgroup.centralizer (F : Set (G ⧸ N))) ≤ 2 ^ (n / 2)) ∧
        ((∀ T : Finset G, Subgroup.normalClosure (T : Set G) = ⊤ → n + 4 < 4 * T.card) →
          ∃ F : Subgroup (G ⧸ N), F.Normal ∧
            Nat.card (Subgroup.centralizer (F : Set (G ⧸ N))) ≤ 2 ^ (n / 4) ∧
            (Nat.card (⁅F, (⊤ : Subgroup (G ⧸ N))⁆ : Subgroup (G ⧸ N))) ^ 4 *
              (Nat.card (Subgroup.centralizer (F : Set (G ⧸ N)))) ^ 5 ≤ 2 ^ (2 * n))

namespace Prop74Fiber

open Finset

/-! ### Private dNormal and internal hypothesis abbreviations -/

/-- Minimum number of normal generators of a subgroup M inside G. -/
private noncomputable def dNormal (G : Type*) [Group G] (M : Subgroup G) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset G, (S : Set G) ⊆ (M : Set G) ∧ S.card = k ∧
    Subgroup.normalClosure (S : Set G) = M }

private abbrev H1Aux : Prop :=
  ∀ C : ℕ, ∃ c₇ : ℝ, 0 ≤ c₇ ∧ ∀ (t : ℕ) (n : Fin t → ℕ),
    (∀ i, 2 ≤ n i ∧ n i < C) →
    ∀ (Q : Fin t → Type) [∀ i, Group (Q i)] [∀ i, Finite (Q i)],
      (∀ i, IsPGroup 2 (Q i)) →
      (∀ i, Nat.card (Q i) ≤ 2 ^ (n i)) →
      (∀ i (M : Subgroup (Q i)), M.Normal → 4 * dNormal (Q i) M ≤ n i) →
      (Nat.card {H : Subgroup (∀ i : Fin t, Q i) //
        ∀ i, Function.Surjective (fun h : H => h.1 i)} : ℝ) ≤
        (2 : ℝ) ^ (((∑ i : Fin t, n i : ℕ) : ℝ) ^ 2 / 16 +
          c₇ * ((∑ i : Fin t, n i : ℕ) : ℝ) *
            Real.logb 2 ((∑ i : Fin t, n i : ℕ) : ℝ))

private abbrev H2Aux : Prop :=
  ∀ k : ℕ, ∃ (c₇a : ℝ) (c₆ : ℕ), 1 ≤ c₇a ∧
    ∀ (r s : ℕ) (R : Fin r → Type) [∀ i, Group (R i)] [∀ i, Finite (R i)]
      (P : Fin s → Type) [∀ j, Group (P j)] [∀ j, Finite (P j)]
      (Q : Type) [Group Q] [Finite Q],
      (∀ i, IsPGroup 2 (R i) ∧ Nat.card (R i) ≤ 2 ^ k) →
      (∀ j, IsPGroup 2 (P j) ∧ Nat.card (P j) ≤ 2 ^ k) →
      IsPGroup 2 Q → Nat.card Q ≤ 2 ^ k →
      ∀ (A : Subgroup ((∀ i : Fin r, R i) × (∀ j : Fin s, P j))),
        Function.Surjective (fun a : A => a.1.2) →
        ∀ (F : Subgroup Q), F.Normal →
        ∀ (dN : ℕ),
          (∀ (K : Subgroup A), K.Normal →
            K ≤ commutator A ⊓ ((MonoidHom.snd (∀ i : Fin r, R i) (∀ j : Fin s, P j)).comp A.subtype).ker →
            dNormal A K ≤ dN) →
          (Nat.card { φ : A →* Q // Function.Surjective φ } : ℝ) ≤
            c₇a * ((max 1 (dNormal A ⊤) : ℕ) : ℝ) ^ c₆ *
              ((Nat.card (Subgroup.centralizer (F : Set Q)) : ℝ) ^ (dNormal A ⊤)) *
              ((Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q) : ℝ) ^ dN)

private abbrev H3Aux : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (G : Subgroup (Equiv.Perm (Fin n))),
      IsPGroup 2 G → MulAction.IsPretransitive G (Fin n) →
      ∀ (E : Subgroup G), E.Normal →
        2 * dNormal G E ≤ n ∧
        (E ≠ ⊤ → 8 * dNormal G E ≤ 3 * n) ∧
        (E ≠ ⊤ → ¬ (n = 8 ∧ n + 4 < 4 * dNormal G ⊤) → 16 * dNormal G E ≤ 5 * n) ∧
        (E ≠ ⊤ → 4 * dNormal G ⊤ ≤ n + 4 → 4 * dNormal G E ≤ n) ∧
        (E ≤ commutator G → 4 * dNormal G E ≤ n)

private abbrev H4Aux : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ (G : Subgroup (Equiv.Perm (Fin n))),
      IsPGroup 2 G → MulAction.IsPretransitive G (Fin n) →
      n < 4 * dNormal G ⊤ →
      ∀ (N : Subgroup G) [N.Normal],
        commutator (G ⧸ N) ≠ ⊥ →
        (n = 8 → n + 4 < 4 * dNormal G ⊤ →
          ∃ F : Subgroup (G ⧸ N), F.Normal ∧
            Nat.card (Subgroup.centralizer (F : Set (G ⧸ N))) ≤ 2 ^ (n / 4) ∧
            Nat.card (⁅F, (⊤ : Subgroup (G ⧸ N))⁆ : Subgroup (G ⧸ N)) *
              (Nat.card (Subgroup.centralizer (F : Set (G ⧸ N)))) ^ 3 ≤ 2 ^ (n / 2)) ∧
        (4 * dNormal G ⊤ ≤ n + 4 → n < 4 * dNormal (G ⧸ N) ⊤ →
          ∃ F : Subgroup (G ⧸ N), F.Normal ∧
            Nat.card (Subgroup.centralizer (F : Set (G ⧸ N))) ≤ 2 ^ (n / 4) ∧
            Nat.card (⁅F, (⊤ : Subgroup (G ⧸ N))⁆ : Subgroup (G ⧸ N)) *
              Nat.card (Subgroup.centralizer (F : Set (G ⧸ N))) ≤ 2 ^ (n / 2)) ∧
        (n + 4 < 4 * dNormal G ⊤ →
          ∃ F : Subgroup (G ⧸ N), F.Normal ∧
            Nat.card (Subgroup.centralizer (F : Set (G ⧸ N))) ≤ 2 ^ (n / 4) ∧
            (Nat.card (⁅F, (⊤ : Subgroup (G ⧸ N))⁆ : Subgroup (G ⧸ N))) ^ 4 *
              (Nat.card (Subgroup.centralizer (F : Set (G ⧸ N)))) ^ 5 ≤ 2 ^ (2 * n))

/-! ### Part 1: Basic properties of dNormal and finite 2-groups -/

private lemma finite_subgroup {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

private lemma finite_monoidHom {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A →* B) :=
  Finite.of_injective (fun φ : A →* B => (φ : A → B)) DFunLike.coe_injective

private lemma dNormal_bot {G : Type*} [Group G] : dNormal G ⊥ = 0 := by
  unfold dNormal
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨∅, by simp, rfl, ?_⟩
  simp

private lemma dNormal_le_of_finset {G : Type*} [Group G] {M : Subgroup G}
    {S : Finset G} (hsub : (S : Set G) ⊆ (M : Set G))
    (hgen : Subgroup.normalClosure (S : Set G) = M) :
    dNormal G M ≤ S.card :=
  Nat.sInf_le ⟨S, hsub, rfl, hgen⟩

private lemma exists_finset_dNormal {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] :
    ∃ S : Finset G, (S : Set G) ⊆ (M : Set G) ∧ S.card = dNormal G M ∧
      Subgroup.normalClosure (S : Set G) = M := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hne : { k : ℕ | ∃ S : Finset G, (S : Set G) ⊆ (M : Set G) ∧ S.card = k ∧
      Subgroup.normalClosure (S : Set G) = M }.Nonempty := by
    refine ⟨(Finset.univ.filter (· ∈ M)).card, Finset.univ.filter (· ∈ M), ?_, rfl, ?_⟩
    · intro x hx
      simpa using hx
    · apply le_antisymm
      · apply Subgroup.normalClosure_le_normal
        intro x hx
        simpa using hx
      · intro x hx
        exact Subgroup.subset_normalClosure (by simpa using hx)
  exact Nat.sInf_mem hne

private lemma normalClosure_map_of_surjective {G Q : Type*} [Group G] [Group Q]
    (φ : G →* Q) (hφ : Function.Surjective φ) (s : Set G) :
    (Subgroup.normalClosure s).map φ = Subgroup.normalClosure (φ '' s) := by
  apply le_antisymm
  · exact Subgroup.map_normalClosure_le s φ
  · haveI : ((Subgroup.normalClosure s).map φ).Normal := Subgroup.Normal.map inferInstance φ hφ
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Subgroup.subset_normalClosure hx, rfl⟩

private lemma dNormal_map_le {G Q : Type*} [Group G] [Group Q] [Finite G]
    (φ : G →* Q) (hφ : Function.Surjective φ) (M : Subgroup G) [M.Normal] :
    dNormal Q (M.map φ) ≤ dNormal G M := by
  classical
  obtain ⟨S, hsub, hcard, hgen⟩ := exists_finset_dNormal M
  have hsub' : ((S.image φ : Finset Q) : Set Q) ⊆ (M.map φ : Set Q) := by
    rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hsub hx, rfl⟩
  have hgen' : Subgroup.normalClosure ((S.image φ : Finset Q) : Set Q) = M.map φ := by
    rw [Finset.coe_image, ← normalClosure_map_of_surjective φ hφ, hgen]
  exact (dNormal_le_of_finset hsub' hgen').trans (Finset.card_image_le.trans hcard.le)

private lemma dNormal_congr {G Q : Type*} [Group G] [Group Q] [Finite G]
    (e : G ≃* Q) (M : Subgroup G) [M.Normal] :
    dNormal Q (M.map e.toMonoidHom) = dNormal G M := by
  haveI : Finite Q := Finite.of_equiv G e.toEquiv
  haveI : (M.map e.toMonoidHom).Normal := Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  apply le_antisymm
  · exact dNormal_map_le e.toMonoidHom e.surjective M
  · have h := dNormal_map_le e.symm.toMonoidHom e.symm.surjective (M.map e.toMonoidHom)
    have heq : (M.map e.toMonoidHom).map e.symm.toMonoidHom = M := by
      ext x
      simp [Subgroup.mem_map]
    rwa [heq] at h

private lemma dNormal_le_of_quotient {G S : Type*} [Group G] [Group S] [Finite G]
    (E K : Subgroup G) [E.Normal] [K.Normal]
    (π : G →* S) (hπ : Function.Surjective π) (hker : π.ker = K) :
    dNormal G E ≤ dNormal G (E ⊓ K) + dNormal S (E.map π) := by
  classical
  haveI : Finite S := Finite.of_surjective π hπ
  haveI : (E ⊓ K).Normal := Subgroup.normal_inf_normal E K
  haveI : (E.map π).Normal := Subgroup.Normal.map inferInstance π hπ
  obtain ⟨T₁, hT₁sub, hT₁card, hT₁gen⟩ := exists_finset_dNormal (E ⊓ K)
  obtain ⟨T₂, hT₂sub, hT₂card, hT₂gen⟩ := exists_finset_dNormal (E.map π)
  let lift : S → G := fun s =>
    if hs : s ∈ (E.map π : Subgroup S) then hs.choose else 1
  have hlift_mem : ∀ s ∈ (E.map π : Subgroup S), lift s ∈ E := by
    intro s hs
    simp only [lift, dif_pos hs]
    exact hs.choose_spec.1
  have hlift_map : ∀ s ∈ (E.map π : Subgroup S), π (lift s) = s := by
    intro s hs
    simp only [lift, dif_pos hs]
    exact hs.choose_spec.2
  let T : Finset G := T₁ ∪ T₂.image lift
  have hTsub : (T : Set G) ⊆ (E : Set G) := by
    intro g hg
    simp only [T, Finset.coe_union, Finset.coe_image, Set.mem_union, Finset.mem_coe,
      Set.mem_image] at hg
    rcases hg with hg₁ | ⟨s, hs, rfl⟩
    · exact (hT₁sub hg₁).1
    · exact hlift_mem s (hT₂sub hs)
  have hTgen : Subgroup.normalClosure (T : Set G) = E := by
    let L : Subgroup G := Subgroup.normalClosure (T : Set G)
    change L = E
    apply le_antisymm (Subgroup.normalClosure_le_normal hTsub)
    have hEK_le_L : E ⊓ K ≤ L := by
      rw [← hT₁gen]
      apply Subgroup.normalClosure_le_normal
      intro g hg
      exact Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_union_left _ hg))
    haveI : (L.map π).Normal := Subgroup.Normal.map inferInstance π hπ
    have hEmap_le : E.map π ≤ L.map π := by
      rw [← hT₂gen]
      apply Subgroup.normalClosure_le_normal
      intro s hs
      refine ⟨lift s, Subgroup.subset_normalClosure ?_, hlift_map s (hT₂sub hs)⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem lift hs))
    intro g hg
    have hmem : π g ∈ L.map π := hEmap_le ⟨g, hg, rfl⟩
    obtain ⟨l, hl, hlg⟩ := hmem
    have hgl_ker : l⁻¹ * g ∈ K := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hlg, inv_mul_cancel]
    have hgl_E : l⁻¹ * g ∈ E := E.mul_mem (E.inv_mem (Subgroup.normalClosure_le_normal hTsub hl)) hg
    have hgl_L : l⁻¹ * g ∈ L := hEK_le_L ⟨hgl_E, hgl_ker⟩
    simpa [mul_assoc] using L.mul_mem hl hgl_L
  have hcard : T.card ≤ dNormal G (E ⊓ K) + dNormal S (E.map π) := by
    calc T.card ≤ T₁.card + (T₂.image lift).card := Finset.card_union_le _ _
      _ ≤ T₁.card + T₂.card := Nat.add_le_add_left Finset.card_image_le _
      _ = dNormal G (E ⊓ K) + dNormal S (E.map π) := by rw [hT₁card, hT₂card]
  exact (dNormal_le_of_finset hTsub hTgen).trans hcard

private lemma closure_eq_top_of_normalClosure_eq_top
    {H : Type*} [Group H] [Finite H] (hH : IsPGroup 2 H)
    {S : Set H} (hnc : Subgroup.normalClosure S = ⊤) :
    Subgroup.closure S = ⊤ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fintype H := Fintype.ofFinite H
  by_contra hne
  let K : Subgroup H := Subgroup.closure S
  let cand : Finset (Subgroup H) :=
    Finset.univ.filter (fun M : Subgroup H => K ≤ M ∧ M ≠ ⊤)
  have hKmem : K ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, hne⟩
  obtain ⟨M, hMmem, hMmax⟩ :=
    Finset.exists_max_image cand (fun M => Fintype.card M) ⟨K, hKmem⟩
  simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hMmem
  rcases hMmem with ⟨hKM, hMtop⟩
  have : Group.IsNilpotent H := hH.isNilpotent
  have hncCond : NormalizerCondition H := Group.normalizerCondition_of_isNilpotent
  have hMltTop : M < ⊤ := lt_top_iff_ne_top.mpr hMtop
  have hMltNorm : M < Subgroup.normalizer (M : Set H) := hncCond M hMltTop
  have hNormTop : Subgroup.normalizer (M : Set H) = ⊤ := by
    by_contra hnt
    have hNormMem : Subgroup.normalizer (M : Set H) ∈ cand := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hKM.trans Subgroup.le_normalizer, hnt⟩
    have hcardLe : Fintype.card (Subgroup.normalizer (M : Set H)) ≤ Fintype.card M :=
      hMmax (Subgroup.normalizer (M : Set H)) hNormMem
    obtain ⟨x, hxNorm, hxM⟩ := SetLike.exists_of_lt hMltNorm
    let emb : M ↪ Subgroup.normalizer (M : Set H) :=
      ⟨fun y => ⟨y.1, Subgroup.le_normalizer y.2⟩,
       fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hxNot : (⟨x, hxNorm⟩ : Subgroup.normalizer (M : Set H)) ∉ Set.range emb := by
      rintro ⟨⟨y, hy⟩, hyx⟩
      have hyx' : y = x := congrArg Subtype.val hyx
      exact hxM (hyx' ▸ hy)
    have hcardLt : Fintype.card M < Fintype.card (Subgroup.normalizer (M : Set H)) :=
      Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
    omega
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp hNormTop
  have hncLeM : Subgroup.normalClosure S ≤ M :=
    Subgroup.normalClosure_le_normal (Subgroup.subset_closure.trans hKM)
  rw [hnc] at hncLeM
  exact hMtop (top_le_iff.mp hncLeM)

private lemma card_hom_le_pow_dNormal {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (hA : IsPGroup 2 A) :
    Nat.card (A →* B) ≤ (Nat.card B) ^ (dNormal A ⊤) := by
  classical
  obtain ⟨S, _, hScard, hSnc⟩ := exists_finset_dNormal (⊤ : Subgroup A)
  have hScl : Subgroup.closure (S : Set A) = ⊤ :=
    closure_eq_top_of_normalClosure_eq_top hA hSnc
  let eval : (A →* B) → (S → B) := fun φ s => φ s.1
  have hinj : Function.Injective eval := by
    intro φ₁ φ₂ h
    apply MonoidHom.eq_of_eqOn_dense (s := (S : Set A)) hScl
    intro x hx
    exact congrFun h ⟨x, hx⟩
  haveI : Finite (A →* B) := finite_monoidHom
  calc Nat.card (A →* B)
      ≤ Nat.card (S → B) := Nat.card_le_card_of_injective eval hinj
    _ = (Nat.card B) ^ S.card := by
        rw [Nat.card_fun, show Nat.card ↥S = S.card by rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
    _ = (Nat.card B) ^ (dNormal A ⊤) := by rw [hScard]

private lemma dNormal_top_le_of_card_two_pow {G : Type*} [Group G] [Finite G] :
    ∀ k : ℕ, Nat.card G = 2 ^ k → dNormal G ⊤ ≤ k := by
  intro k
  induction k generalizing G with
  | zero =>
    intro hG
    have hsub : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
    have htop : (⊤ : Subgroup G) = ⊥ := by
      ext x; simp [Subsingleton.elim x 1]
    rw [htop, dNormal_bot]
  | succ k ih =>
    intro hG
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    have h2 : IsPGroup 2 G := IsPGroup.of_card hG
    have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [hG]; exact Nat.one_lt_pow (Nat.succ_ne_zero k) (by decide))
    haveI := h2.center_nontrivial
    obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center G)
    have hz_ne : (z : G) ≠ 1 := fun h => hz1 (Subtype.ext h)
    obtain ⟨r, hr⟩ := h2 (z : G)
    have hr_pos : 1 ≤ orderOf (z : G) := Nat.one_le_iff_ne_zero.mpr (orderOf_pos _).ne'
    have hord_dvd : orderOf (z : G) ∣ 2 ^ r := orderOf_dvd_of_pow_eq_one hr
    obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
    have he_pos : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      rw [he0, pow_zero] at he
      exact hz_ne (orderOf_eq_one_iff.mp he)
    let w : G := (z : G) ^ (2 ^ (e - 1))
    have hw_ord : orderOf w = 2 := by
      dsimp only [w]
      rw [orderOf_pow' _ (by positivity), he]
      have hsub : 2 ^ e = 2 ^ (e - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel he_pos]
      rw [hsub, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
    have hw_center : w ∈ Subgroup.center G := Subgroup.pow_mem (Subgroup.center G) z.2 _
    let Z : Subgroup G := Subgroup.zpowers w
    have hZ_center : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hw_center
    haveI : Z.Normal := ⟨fun x hx g => by
      have := Subgroup.mem_center_iff.mp (hZ_center hx) g
      rwa [this, mul_inv_cancel_right]⟩
    have hZcard : Nat.card Z = 2 := by
      rw [Nat.card_zpowers, hw_ord]
    have hQcard : Nat.card (G ⧸ Z) = 2 ^ k := by
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
      rw [hG, hZcard, pow_succ] at hlag
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hlag.symm
    have h1 := dNormal_le_of_quotient (⊤ : Subgroup G) Z (QuotientGroup.mk' Z)
      (QuotientGroup.mk'_surjective Z) (QuotientGroup.ker_mk' Z)
    have hZle : dNormal G (⊤ ⊓ Z) ≤ 1 := by
      rw [top_inf_eq]
      refine (dNormal_le_of_finset (S := {w}) ?_ ?_).trans (by simp)
      · intro x hx
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
        subst hx
        exact Subgroup.mem_zpowers w
      · apply le_antisymm
        · exact Subgroup.normalClosure_le_normal (by simp [Z])
        · dsimp only [Z]
          rw [Subgroup.zpowers_eq_closure, Finset.coe_singleton]
          exact (Subgroup.closure_le (Subgroup.normalClosure ({w} : Set G))).mpr
            Subgroup.subset_normalClosure
    have hQtop : (⊤ : Subgroup G).map (QuotientGroup.mk' Z) = ⊤ :=
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective Z)
    rw [hQtop] at h1
    have hih := ih hQcard
    omega

private lemma isPGroup_pi {ι : Type*} [Finite ι] {Q : ι → Type*} [∀ i, Group (Q i)]
    (hQ : ∀ i, IsPGroup 2 (Q i)) : IsPGroup 2 (∀ i, Q i) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  intro g
  choose r hr using fun i => hQ i (g i)
  refine ⟨Finset.univ.sup r, ?_⟩
  funext i
  have hle : r i ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ i)
  have hmul : 2 ^ (Finset.univ.sup r) = 2 ^ (r i) * 2 ^ (Finset.univ.sup r - r i) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  change (g i) ^ (2 ^ (Finset.univ.sup r)) = 1
  rw [hmul, pow_mul, hr i, one_pow]

private lemma isPGroup_prod {A B : Type*} [Group A] [Group B]
    (hA : IsPGroup 2 A) (hB : IsPGroup 2 B) : IsPGroup 2 (A × B) := by
  intro ⟨a, b⟩
  obtain ⟨r₁, hr₁⟩ := hA a
  obtain ⟨r₂, hr₂⟩ := hB b
  refine ⟨max r₁ r₂, ?_⟩
  ext
  · change a ^ (2 ^ max r₁ r₂) = 1
    have h : 2 ^ max r₁ r₂ = 2 ^ r₁ * 2 ^ (max r₁ r₂ - r₁) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_left _ _)]
    rw [h, pow_mul, hr₁, one_pow]
  · change b ^ (2 ^ max r₁ r₂) = 1
    have h : 2 ^ max r₁ r₂ = 2 ^ r₂ * 2 ^ (max r₁ r₂ - r₂) := by
      rw [← pow_add, Nat.add_sub_of_le (le_max_right _ _)]
    rw [h, pow_mul, hr₂, one_pow]

private lemma isPGroup_quotient {G : Type*} [Group G] (hG : IsPGroup 2 G)
    (N : Subgroup G) [N.Normal] : IsPGroup 2 (G ⧸ N) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  obtain ⟨r, hr⟩ := hG g
  refine ⟨r, ?_⟩
  rw [← map_pow (QuotientGroup.mk' N), hr, map_one]

private lemma isPGroup_subgroup {G : Type*} [Group G] (hG : IsPGroup 2 G)
    (H : Subgroup G) : IsPGroup 2 H := by
  intro ⟨x, hx⟩
  obtain ⟨r, hr⟩ := hG x
  exact ⟨r, Subtype.ext hr⟩

private lemma dNormal_subdirect_le_sum :
    ∀ (t : ℕ) (Q : Fin t → Type) [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
      (H : Subgroup (∀ i : Fin t, Q i))
      (hsub : ∀ i : Fin t, Function.Surjective (fun h : H => h.1 i))
      (M : Subgroup H) [M.Normal]
      (B : Fin t → ℕ)
      (hB : ∀ i : Fin t, ∀ (Mi : Subgroup (Q i)), Mi.Normal →
        (∀ x : Q i, x ∈ Mi ↔ ∃ g : H, g ∈ M ∧ g.1 i = x ∧ ∀ k : Fin t, i < k → g.1 k = 1) →
        dNormal (Q i) Mi ≤ B i),
      dNormal H M ≤ ∑ i : Fin t, B i := by
  intro t
  induction t with
  | zero =>
    intro Q _ _ H _ M _ B _
    have hsubH : Subsingleton H := ⟨fun a b => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    have hM : M = ⊥ := by ext x; simp [Subsingleton.elim x 1]
    rw [hM, dNormal_bot]
    simp
  | succ t ih =>
    intro Q _ _ H hsub M _ B hB
    let πTail : H →* (∀ i : Fin t, Q i.succ) :=
      { toFun := fun h i => h.1 i.succ
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let H' : Subgroup (∀ i : Fin t, Q i.succ) := πTail.range
    let π : H →* H' := πTail.rangeRestrict
    have hπ : Function.Surjective π := πTail.rangeRestrict_surjective
    have hsub' : ∀ i : Fin t, Function.Surjective (fun h : H' => h.1 i) := by
      intro i q
      obtain ⟨h, hh⟩ := hsub i.succ q
      exact ⟨π h, hh⟩
    let K : Subgroup H := π.ker
    have hker : π.ker = K := rfl
    haveI : K.Normal := π.normal_ker
    have hstep := dNormal_le_of_quotient M K π hπ hker
    -- Define slice M0 in Q 0
    let M0 : Subgroup (Q 0) :=
      { carrier := {x : Q 0 | ∃ g : H, g ∈ M ∧ g.1 0 = x ∧ ∀ k : Fin (t + 1), 0 < k → g.1 k = 1}
        one_mem' := ⟨1, M.one_mem, rfl, fun _ _ => rfl⟩
        mul_mem' := by
          rintro _ _ ⟨g₁, hg₁, rfl, h₁⟩ ⟨g₂, hg₂, rfl, h₂⟩
          exact ⟨g₁ * g₂, M.mul_mem hg₁ hg₂, rfl, fun k hk => by simp [h₁ k hk, h₂ k hk]⟩
        inv_mem' := by
          rintro _ ⟨g, hg, rfl, h₁⟩
          exact ⟨g⁻¹, M.inv_mem hg, rfl, fun k hk => by simp [h₁ k hk]⟩ }
    haveI hM0norm : M0.Normal := ⟨by
      rintro x ⟨g, hg, rfl, h₁⟩ a
      obtain ⟨h, hh⟩ := hsub 0 a
      dsimp only at hh
      refine ⟨h * g * h⁻¹, Subgroup.Normal.conj_mem inferInstance g hg h, ?_, ?_⟩
      · change h.1 0 * g.1 0 * (h.1 0)⁻¹ = a * g.1 0 * a⁻¹
        rw [hh]
      · intro k hk
        change h.1 k * g.1 k * (h.1 k)⁻¹ = 1
        rw [h₁ k hk, mul_one, mul_inv_cancel]⟩
    have hM0_le : dNormal H (M ⊓ K) ≤ dNormal (Q 0) M0 := by
      classical
      obtain ⟨S0, hS0sub, hS0card, hS0gen⟩ := exists_finset_dNormal M0
      let lift0 : Q 0 → H := fun x =>
        if hx : x ∈ M0 then hx.choose else 1
      have hlift0_mem : ∀ x (hx : x ∈ M0), lift0 x ∈ M ⊓ K := by
        intro x hx
        simp only [lift0, dif_pos hx]
        refine ⟨hx.choose_spec.1, ?_⟩
        change π hx.choose = 1
        apply Subtype.ext
        funext i
        exact hx.choose_spec.2.2 i.succ (Fin.succ_pos i)
      have hlift0_0 : ∀ x (hx : x ∈ M0), (lift0 x).1 0 = x := by
        intro x hx
        simp only [lift0, dif_pos hx]
        exact hx.choose_spec.2.1
      let S : Finset H := S0.image lift0
      have hSsub : (S : Set H) ⊆ (M ⊓ K : Subgroup H) := by
        intro g hg
        simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hg
        obtain ⟨x, hx, rfl⟩ := hg
        exact hlift0_mem x (hS0sub hx)
      have hSgen : Subgroup.normalClosure (S : Set H) = M ⊓ K := by
        apply le_antisymm (Subgroup.normalClosure_le_normal hSsub)
        let L : Subgroup H := Subgroup.normalClosure (S : Set H)
        let L0 : Subgroup (Q 0) :=
          { carrier := {x : Q 0 | ∃ g : H, g ∈ L ∧ g.1 0 = x ∧ ∀ k : Fin (t + 1), 0 < k → g.1 k = 1}
            one_mem' := ⟨1, L.one_mem, rfl, fun _ _ => rfl⟩
            mul_mem' := by
              rintro _ _ ⟨g₁, hg₁, rfl, h₁⟩ ⟨g₂, hg₂, rfl, h₂⟩
              exact ⟨g₁ * g₂, L.mul_mem hg₁ hg₂, rfl, fun k hk => by simp [h₁ k hk, h₂ k hk]⟩
            inv_mem' := by
              rintro _ ⟨g, hg, rfl, h₁⟩
              exact ⟨g⁻¹, L.inv_mem hg, rfl, fun k hk => by simp [h₁ k hk]⟩ }
        haveI : L0.Normal := ⟨by
          rintro x ⟨g, hg, rfl, h₁⟩ a
          obtain ⟨h, hh⟩ := hsub 0 a
          dsimp only at hh
          refine ⟨h * g * h⁻¹, Subgroup.Normal.conj_mem inferInstance g hg h, ?_, ?_⟩
          · change h.1 0 * g.1 0 * (h.1 0)⁻¹ = a * g.1 0 * a⁻¹
            rw [hh]
          · intro k hk
            change h.1 k * g.1 k * (h.1 k)⁻¹ = 1
            rw [h₁ k hk, mul_one, mul_inv_cancel]⟩
        have hM0_le_L0 : M0 ≤ L0 := by
          rw [← hS0gen]
          apply Subgroup.normalClosure_le_normal
          intro x hx
          refine ⟨lift0 x, Subgroup.subset_normalClosure ?_, hlift0_0 x (hS0sub hx), ?_⟩
          · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem lift0 hx)
          · intro k hk
            have hK : lift0 x ∈ K := (hlift0_mem x (hS0sub hx)).2
            have hk_eq : k = (k.pred (Fin.pos_iff_ne_zero.mp hk)).succ := (Fin.succ_pred k _).symm
            rw [hk_eq]
            exact congrFun (congrArg Subtype.val hK) _
        intro g ⟨hgM, hgK⟩
        have hg_tail : ∀ k : Fin (t + 1), 0 < k → g.1 k = 1 := by
          intro k hk
          have hk_eq : k = (k.pred (Fin.pos_iff_ne_zero.mp hk)).succ := (Fin.succ_pred k _).symm
          rw [hk_eq]
          exact congrFun (congrArg Subtype.val hgK) _
        have hg0 : g.1 0 ∈ M0 := ⟨g, hgM, rfl, hg_tail⟩
        obtain ⟨g', hg'L, hg'0, hg'tail⟩ := hM0_le_L0 hg0
        have heq : g' = g := by
          apply Subtype.ext
          funext k
          by_cases hk0 : k = 0
          · subst hk0; exact hg'0
          · have hkpos : 0 < k := Fin.pos_iff_ne_zero.mpr hk0
            rw [hg'tail k hkpos, hg_tail k hkpos]
        rwa [← heq]
      exact (dNormal_le_of_finset hSsub hSgen).trans (Finset.card_image_le.trans hS0card.le)
    have hB0 : dNormal (Q 0) M0 ≤ B 0 := hB 0 M0 hM0norm (fun _ => Iff.rfl)
    haveI : (M.map π).Normal := Subgroup.Normal.map inferInstance π hπ
    have hTail : dNormal H' (M.map π) ≤ ∑ i : Fin t, B i.succ := by
      apply ih (fun i => Q i.succ) H' hsub' (M.map π) (fun i => B i.succ)
      intro i Mi hMinorm hMi
      apply hB i.succ Mi hMinorm
      intro x
      rw [hMi x]
      constructor
      · rintro ⟨g', ⟨g, hgM, rfl⟩, hgx, hgtail⟩
        refine ⟨g, hgM, hgx, fun k hk => ?_⟩
        have hk0 : k ≠ 0 := by
          intro h0; subst h0; exact not_lt_zero hk
        have hpred : i < k.pred hk0 := by
          have : i.succ < (k.pred hk0).succ := by simpa [Fin.succ_pred] using hk
          exact Fin.succ_lt_succ_iff.mp this
        have hgt := hgtail (k.pred hk0) hpred
        change g.1 (k.pred hk0).succ = 1 at hgt
        rwa [Fin.succ_pred] at hgt
      · rintro ⟨g, hgM, hgx, hgtail⟩
        refine ⟨π g, ⟨g, hgM, rfl⟩, hgx, fun k hk => ?_⟩
        exact hgtail k.succ (Fin.succ_lt_succ_iff.mpr hk)
    rw [Fin.sum_univ_succ]
    omega

/-! ### Part 2: Abelianization bound for transitive 2-groups (Kovacs-Praeger for p = 2) -/

private lemma card_perm_orbit_two_pow {α : Type*} [Fintype α] [Nonempty α]
    (G : Subgroup (Equiv.Perm α)) (h2 : IsPGroup 2 G) (ht : MulAction.IsPretransitive G α) :
    ∃ k : ℕ, Fintype.card α = 2 ^ k := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  have horb : Nat.card (MulAction.orbit G x) = Fintype.card α := by
    rw [Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun y => y.1
        invFun := fun y => ⟨y, MulAction.exists_smul_eq G x y⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hdvd : Nat.card (MulAction.orbit G x) ∣ Nat.card G := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G x)
    have heq : Nat.card (G ⧸ MulAction.stabilizer G x) = Nat.card (MulAction.orbit G x) :=
      Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x).symm
    rw [heq] at hmul
    exact ⟨Nat.card (MulAction.stabilizer G x), hmul⟩
  obtain ⟨a, ha⟩ := h2.exists_card_eq
  rw [horb, ha] at hdvd
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨k, hk⟩

private lemma exists_central_involution_fpf {α : Type*} [Fintype α]
    (hcard : 2 ≤ Fintype.card α)
    (G : Subgroup (Equiv.Perm α)) (h2 : IsPGroup 2 G) (ht : MulAction.IsPretransitive G α) :
    ∃ w : G, w ∈ Subgroup.center G ∧ w * w = 1 ∧ ∀ x : α, w.1 x ≠ x := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hntα : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne α
  obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G x₀ y₀
  have hntG : Nontrivial G := ⟨⟨g₀, 1, fun h => hxy (by rw [← hg₀, h]; rfl)⟩⟩
  haveI := h2.center_nontrivial
  obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center G)
  have hz_ne : (z : G) ≠ 1 := fun h => hz1 (Subtype.ext h)
  obtain ⟨r, hr⟩ := h2 (z : G)
  have hord_dvd : orderOf (z : G) ∣ 2 ^ r := orderOf_dvd_of_pow_eq_one hr
  obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at he
    exact hz_ne (orderOf_eq_one_iff.mp he)
  let w : G := (z : G) ^ (2 ^ (e - 1))
  have hw_ord : orderOf w = 2 := by
    dsimp only [w]
    rw [orderOf_pow' _ (by positivity), he]
    have hsub : 2 ^ e = 2 ^ (e - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel he_pos]
    rw [hsub, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
  have hw_ne : w ≠ 1 := fun h => by rw [h, orderOf_one] at hw_ord; omega
  have hw_sq : w * w = 1 := by
    have h1 := pow_orderOf_eq_one w
    rw [hw_ord, pow_two] at h1
    exact h1
  have hw_center : w ∈ Subgroup.center G := Subgroup.pow_mem (Subgroup.center G) z.2 _
  refine ⟨w, hw_center, hw_sq, fun x hx => hw_ne ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  have hcomm : w * g = g * w := (Subgroup.mem_center_iff.mp hw_center g).symm
  change (w * g).1 x = g.1 x
  rw [hcomm]
  change g.1 (w.1 x) = g.1 x
  rw [hx]

private lemma card_quotient_involution_fpf {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) (hsq : σ * σ = 1) (hfpf : ∀ x : α, σ x ≠ x) :
    2 * Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) α) = Fintype.card α := by
  classical
  let Z : Subgroup (Equiv.Perm α) := Subgroup.zpowers σ
  have hinv : ∀ x : α, σ (σ x) = x := fun x => by
    have := Equiv.ext_iff.mp hsq x
    simpa using this
  have horb2 : ∀ x : α, Fintype.card {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} = 2 := by
    intro x
    let e : Bool ≃ {y : α // Quotient.mk'' y = (Quotient.mk'' x : MulAction.orbitRel.Quotient Z α)} :=
      { toFun := fun b => if b then ⟨σ x, Quotient.sound' ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩⟩
                          else ⟨x, rfl⟩
        invFun := fun y => decide (y.1 = σ x)
        left_inv := fun b => by
          cases b
          · simp [Ne.symm (hfpf x)]
          · simp
        right_inv := fun ⟨y, hy⟩ => by
          obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact' hy
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          have hpow : σ ^ k = 1 ∨ σ ^ k = σ := by
            have h2 : σ ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hsq
            have hdiv : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
            have hmod : σ ^ k = σ ^ (k % 2) := by
              conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2, one_zpow, one_mul]
            rw [hmod]
            have hlt := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < 2)
            have hge := Int.emod_nonneg k (by omega : (2 : ℤ) ≠ 0)
            have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
            rcases hcases with h0 | h1
            · left; simp [h0]
            · right; simp [h1]
          rcases hpow with h1 | h1
          · have hyx : y = x := by
              have : (1 : Equiv.Perm α) x = y := by simpa [h1] using hgx
              exact this.symm
            subst hyx
            apply Subtype.ext
            simp [Ne.symm (hfpf y)]
          · have hyx : y = σ x := by
              have : σ x = y := by simpa [h1] using hgx
              exact this.symm
            subst hyx
            apply Subtype.ext
            simp }
    simpa using (Fintype.card_congr e).symm
  have hsum : ∑ q : MulAction.orbitRel.Quotient Z α,
      Fintype.card {y : α // Quotient.mk'' y = q} = Fintype.card α := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun p => p.2.1
        invFun := fun y => ⟨Quotient.mk'' y, ⟨y, rfl⟩⟩
        left_inv := fun ⟨q, ⟨y, hy⟩⟩ => by subst hy; rfl
        right_inv := fun _ => rfl }
  have hconst : ∀ q : MulAction.orbitRel.Quotient Z α,
      Fintype.card {y : α // Quotient.mk'' y = q} = 2 := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact horb2 x
  rw [Finset.sum_congr rfl (fun q _ => hconst q)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [Nat.card_eq_fintype_card, mul_comm]
  exact hsum

private lemma card_ab_le_two_pow_half_aux :
    ∀ (m : ℕ) (α : Type) [Fintype α], Fintype.card α = m → 2 ≤ m →
      ∀ (G : Subgroup (Equiv.Perm α)),
        IsPGroup 2 G → MulAction.IsPretransitive G α →
        Nat.card (G ⧸ commutator G) ≤ 2 ^ (m / 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro α _ hcard hm G h2 ht
    classical
    by_cases hm2 : m = 2
    · subst hm2
      have hG_le : Nat.card G ≤ 2 := by
        calc Nat.card G ≤ Nat.card (Equiv.Perm α) :=
              Nat.card_le_card_of_injective G.subtype G.subtype_injective
          _ = (Fintype.card α).factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card]
          _ = 2 := by rw [hcard]; decide
      calc Nat.card (G ⧸ commutator G) ≤ Nat.card G :=
            Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
        _ ≤ 2 ^ (2 / 2) := by simpa using hG_le
    · have hm_gt2 : 2 < m := by omega
      obtain ⟨w, hw_center, hw_sq, hw_fpf⟩ := exists_central_involution_fpf (hcard ▸ hm) G h2 ht
      let Z : Subgroup (Equiv.Perm α) := Subgroup.zpowers w.1
      let Orb := MulAction.orbitRel.Quotient Z α
      have hcardOrb : 2 * Fintype.card Orb = m := by
        rw [← Nat.card_eq_fintype_card, ← hcard]
        exact card_quotient_involution_fpf w.1 (congrArg Subtype.val hw_sq) hw_fpf
      have hOrb_lt : Fintype.card Orb < m := by omega
      have hOrb_ge2 : 2 ≤ Fintype.card Orb := by
        haveI : Nonempty α := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨k, hk⟩ := card_perm_orbit_two_pow G h2 ht
        rw [hcard] at hk
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> omega
        have : 4 ≤ m := by
          rw [hk]
          exact (show 2 ^ 2 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) hk2)
        omega
      -- Action of G on Orb
      have hw_comm : ∀ (g : G) (x : α), g.1 (w.1 x) = w.1 (g.1 x) := by
        intro g x
        have hc : g * w = w * g := Subgroup.mem_center_iff.mp hw_center g
        exact Equiv.ext_iff.mp (congrArg Subtype.val hc) x
      have hresp : ∀ (g : G) (x y : α), (MulAction.orbitRel Z α).r x y →
          (MulAction.orbitRel Z α).r (g.1 x) (g.1 y) := by
        rintro g x y ⟨⟨z, hz⟩, hzy⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        refine ⟨⟨w.1 ^ k, Subgroup.zpow_mem_zpowers w.1 k⟩, ?_⟩
        have hpow_comm : ∀ (k : ℤ) (a : α), g.1 ((w.1 ^ k) a) = (w.1 ^ k) (g.1 a) := by
          intro k a
          have hc : g * w ^ k = w ^ k * g :=
            Subgroup.mem_center_iff.mp (Subgroup.zpow_mem (Subgroup.center G) hw_center k) g
          exact Equiv.ext_iff.mp (congrArg Subtype.val hc) a
        change (w.1 ^ k) (g.1 y) = g.1 x
        rw [← hpow_comm]
        exact congrArg g.1 hzy
      let actFun (g : G) : Orb → Orb :=
        Quotient.map' g.1 (fun _ _ h => hresp g _ _ h)
      let φ : G →* Equiv.Perm Orb :=
        { toFun := fun g =>
            { toFun := actFun g
              invFun := actFun g⁻¹
              left_inv := fun q => by
                obtain ⟨x, rfl⟩ := Quotient.exists_rep q
                change Quotient.mk'' (g⁻¹.1 (g.1 x)) = Quotient.mk'' x
                simp
              right_inv := fun q => by
                obtain ⟨x, rfl⟩ := Quotient.exists_rep q
                change Quotient.mk'' (g.1 (g⁻¹.1 x)) = Quotient.mk'' x
                simp }
          map_one' := Equiv.ext fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl
          map_mul' := fun g₁ g₂ => Equiv.ext fun q => by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl }
      let S : Subgroup (Equiv.Perm Orb) := φ.range
      have hS2 : IsPGroup 2 S := by
        intro s
        obtain ⟨g, hg⟩ := s.2
        obtain ⟨r, hr⟩ := h2 g
        exact ⟨r, Subtype.ext (by change s.1 ^ (2 ^ r) = 1; rw [← hg, ← map_pow, hr, map_one])⟩
      have hSt : MulAction.IsPretransitive S Orb := ⟨fun q₁ q₂ => by
        obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₁ x₂
        change g.1 x₁ = x₂ at hg
        refine ⟨⟨φ g, ⟨g, rfl⟩⟩, ?_⟩
        change Quotient.mk'' (g.1 x₁) = Quotient.mk'' x₂
        rw [hg]⟩
      have hS_ab : Nat.card (S ⧸ commutator S) ≤ 2 ^ (Fintype.card Orb / 2) :=
        ih (Fintype.card Orb) hOrb_lt Orb rfl hOrb_ge2 S hS2 hSt
      -- Kernel K = φ.ker
      let K : Subgroup G := φ.ker
      haveI : K.Normal := φ.normal_ker
      -- K is abelian and embeds G-equivariantly into Orb → Multiplicative (ZMod 2)
      let rep : Orb → α := fun q => (Quotient.exists_rep q).choose
      have hrep : ∀ q : Orb, Quotient.mk'' (rep q) = q := fun q => (Quotient.exists_rep q).choose_spec
      have hw_inv : ∀ x : α, w.1 (w.1 x) = x := fun x => by
        simpa using Equiv.ext_iff.mp (congrArg Subtype.val hw_sq) x
      have hK_act : ∀ (k : K) (x : α), k.1.1 x = x ∨ k.1.1 x = w.1 x := by
        intro k x
        have hq : Quotient.mk'' (k.1.1 x) = (Quotient.mk'' x : Orb) :=
          Equiv.ext_iff.mp k.2 (Quotient.mk'' x)
        obtain ⟨⟨z, hz⟩, hzx⟩ := Quotient.exact' hq
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have h2z : w.1 ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact congrArg Subtype.val hw_sq
        have hmod : w.1 ^ j = w.1 ^ (j % 2) := by
          have hdiv := Int.mul_ediv_add_emod j 2; conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2z, one_zpow, one_mul]
        have hzx' : (w.1 ^ j) x = k.1.1 x := hzx
        rw [hmod] at hzx'
        have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < 2)
        have hge := Int.emod_nonneg j (by omega : (2 : ℤ) ≠ 0)
        have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases hcases with h0 | h1
        · left; simpa [h0] using hzx'.symm
        · right; simpa [h1] using hzx'.symm
      have hK_swap : ∀ (k : K) (x : α), (k.1.1 (w.1 x) = w.1 x ↔ k.1.1 x = x) := by
        intro k x
        rw [hw_comm k.1 x]
        exact ⟨fun h => w.1.injective h, fun h => congrArg w.1 h⟩
      let bit (k : K) (q : Orb) : Bool := decide (k.1.1 (rep q) ≠ rep q)
      have hbit_apply : ∀ (k : K) (q : Orb),
          k.1.1 (rep q) = if bit k q then w.1 (rep q) else rep q := by
        intro k q
        rcases hK_act k (rep q) with h | h
        · simp [bit, h]
        · simp [bit, h, hw_fpf (rep q)]
      have hbit_mul : ∀ (k₁ k₂ : K) (q : Orb), bit (k₁ * k₂) q = xor (bit k₁ q) (bit k₂ q) := by
        intro k₁ k₂ q
        have h1 := hbit_apply k₁ q
        have h2 := hbit_apply k₂ q
        have h12 : (k₁ * k₂).1.1 (rep q) = k₁.1.1 (k₂.1.1 (rep q)) := rfl
        cases hb2 : bit k₂ q <;> cases hb1 : bit k₁ q <;>
          simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · simp [bit, h12, h2, h1]
        · simp [bit, h12, h2, h1, hw_fpf (rep q)]
        · have : k₁.1.1 (w.1 (rep q)) = w.1 (rep q) := (hK_swap k₁ (rep q)).mpr h1
          simp [bit, h12, h2, this, hw_fpf (rep q)]
        · have : k₁.1.1 (w.1 (rep q)) = rep q := by
            rw [hw_comm k₁.1 (rep q), h1, hw_inv]
          simp [bit, h12, h2, this]
      have hbit_inj : Function.Injective bit := by
        intro k₁ k₂ h
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
        let q : Orb := Quotient.mk'' x
        have hq : Quotient.mk'' x = Quotient.mk'' (rep q) := (hrep q).symm
        obtain ⟨⟨z, hz⟩, hzx⟩ := Quotient.exact' hq
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have h2z : w.1 ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact congrArg Subtype.val hw_sq
        have hmod : w.1 ^ j = w.1 ^ (j % 2) := by
          have hdiv := Int.mul_ediv_add_emod j 2; conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2z, one_zpow, one_mul]
        have hzx' : (w.1 ^ j) (rep q) = x := hzx
        rw [hmod] at hzx'
        have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < 2)
        have hge := Int.emod_nonneg j (by omega : (2 : ℤ) ≠ 0)
        have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
        have heq_rep : k₁.1.1 (rep q) = k₂.1.1 (rep q) := by
          rw [hbit_apply, hbit_apply, congrFun h q]
        rcases hcases with h0 | h1
        · have hxr : x = rep q := by simpa [h0] using hzx'.symm
          rw [hxr, heq_rep]
        · have hxr : x = w.1 (rep q) := by simpa [h1] using hzx'.symm
          rw [hxr, hw_comm k₁.1, hw_comm k₂.1, heq_rep]
      have hK_comm : ∀ k₁ k₂ : K, k₁ * k₂ = k₂ * k₁ := by
        intro k₁ k₂
        apply hbit_inj
        funext q
        rw [hbit_mul, hbit_mul, Bool.xor_comm]
      have hbit_conj : ∀ (g : G) (k : K) (q : Orb),
          bit ⟨g * k.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance k.1 k.2 g⟩ (φ g q) = bit k q := by
        intro g k q
        have hsame : Quotient.mk'' (g.1 (rep q)) = (φ g q : Orb) := by
          conv_rhs => rw [← hrep q]
          rfl
        have hsame' : Quotient.mk'' (g.1 (rep q)) = Quotient.mk'' (rep (φ g q)) :=
          hsame.trans (hrep (φ g q)).symm
        obtain ⟨⟨z, hz⟩, hzx⟩ := Quotient.exact' hsame'
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have h2z : w.1 ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact congrArg Subtype.val hw_sq
        have hmod : w.1 ^ j = w.1 ^ (j % 2) := by
          have hdiv := Int.mul_ediv_add_emod j 2; conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2z, one_zpow, one_mul]
        have hzx' : (w.1 ^ j) (rep (φ g q)) = g.1 (rep q) := hzx
        rw [hmod] at hzx'
        have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < 2)
        have hge := Int.emod_nonneg j (by omega : (2 : ℤ) ≠ 0)
        have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
        let kc : K := ⟨g * k.1 * g⁻¹, Subgroup.Normal.conj_mem inferInstance k.1 k.2 g⟩
        have h1 : kc.1.1 (g.1 (rep q)) = g.1 (k.1.1 (rep q)) := by
          change (g.1 (k.1.1 (g⁻¹.1 (g.1 (rep q))))) = g.1 (k.1.1 (rep q))
          simp
        have hiff : kc.1.1 (g.1 (rep q)) = g.1 (rep q) ↔ k.1.1 (rep q) = rep q := by
          rw [h1]
          exact g.1.injective.eq_iff
        rcases hcases with h0 | h1'
        · have heq : g.1 (rep q) = rep (φ g q) := by simpa [h0] using hzx'.symm
          simp only [bit, decide_eq_decide]
          rw [← heq]
          exact not_congr hiff
        · have heq : g.1 (rep q) = w.1 (rep (φ g q)) := by simpa [h1'] using hzx'.symm
          have hiff2 : kc.1.1 (rep (φ g q)) = rep (φ g q) ↔ kc.1.1 (w.1 (rep (φ g q))) = w.1 (rep (φ g q)) :=
            (hK_swap kc (rep (φ g q))).symm
          rw [← heq] at hiff2
          simp only [bit, decide_eq_decide]
          exact not_congr (hiff2.trans hiff)
      -- Pick central involution s of S on Orb and lift to g₀ ∈ G
      obtain ⟨s, _, hs_sq, hs_fpf⟩ := exists_central_involution_fpf hOrb_ge2 S hS2 hSt
      obtain ⟨g₀, hg₀⟩ := s.2
      let T : K →* K :=
        { toFun := fun k => ⟨g₀ * k.1 * g₀⁻¹ * k.1⁻¹,
            K.mul_mem (Subgroup.Normal.conj_mem inferInstance k.1 k.2 g₀) (K.inv_mem k.2)⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun k₁ k₂ => by
            let c₁ : K := ⟨g₀ * k₁.1 * g₀⁻¹, Subgroup.Normal.conj_mem inferInstance k₁.1 k₁.2 g₀⟩
            let c₂ : K := ⟨g₀ * k₂.1 * g₀⁻¹, Subgroup.Normal.conj_mem inferInstance k₂.1 k₂.2 g₀⟩
            have hc2k1 : c₂.1 * k₁.1⁻¹ = k₁.1⁻¹ * c₂.1 := congrArg Subtype.val (hK_comm c₂ k₁⁻¹)
            have hk_comm : k₁.1 * k₂.1 = k₂.1 * k₁.1 := congrArg Subtype.val (hK_comm k₁ k₂)
            apply Subtype.ext
            change g₀ * (k₁.1 * k₂.1) * g₀⁻¹ * (k₁.1 * k₂.1)⁻¹ =
              (g₀ * k₁.1 * g₀⁻¹ * k₁.1⁻¹) * (g₀ * k₂.1 * g₀⁻¹ * k₂.1⁻¹)
            have hconj : g₀ * (k₁.1 * k₂.1) * g₀⁻¹ = c₁.1 * c₂.1 := by
              change g₀ * (k₁.1 * k₂.1) * g₀⁻¹ = (g₀ * k₁.1 * g₀⁻¹) * (g₀ * k₂.1 * g₀⁻¹)
              group
            rw [hconj, hk_comm, mul_inv_rev]
            calc (c₁.1 * c₂.1) * (k₁.1⁻¹ * k₂.1⁻¹)
                = c₁.1 * (c₂.1 * k₁.1⁻¹) * k₂.1⁻¹ := by group
              _ = c₁.1 * (k₁.1⁻¹ * c₂.1) * k₂.1⁻¹ := by rw [hc2k1]
              _ = (c₁.1 * k₁.1⁻¹) * (c₂.1 * k₂.1⁻¹) := by group }
      -- Bound |T.ker| ≤ 2 ^ (|Orb| / 2)
      let Zs : Subgroup (Equiv.Perm Orb) := Subgroup.zpowers s.1
      let Ωs := MulAction.orbitRel.Quotient Zs Orb
      have hcardΩs : 2 * Nat.card Ωs = Fintype.card Orb :=
        card_quotient_involution_fpf s.1 (congrArg Subtype.val hs_sq) hs_fpf
      let fKer : T.ker → (Ωs → Bool) := fun k o => bit k.1 (Quotient.exists_rep o).choose
      have hfKer_inj : Function.Injective fKer := by
        intro k₁ k₂ h
        apply Subtype.ext
        apply hbit_inj
        funext q
        have hfixed : ∀ (k : T.ker) (q : Orb), bit k.1 (s.1 q) = bit k.1 q := by
          intro k q
          have hk0 : g₀ * k.1.1 * g₀⁻¹ = k.1.1 := by
            have := congrArg Subtype.val k.2
            exact mul_inv_eq_one.mp this
          have h1 := hbit_conj g₀ k.1 q
          rw [hg₀] at h1
          have heqk : (⟨g₀ * k.1.1 * g₀⁻¹, Subgroup.Normal.conj_mem inferInstance k.1.1 k.1.2 g₀⟩ : K) = k.1 :=
            Subtype.ext hk0
          rw [heqk] at h1
          exact h1
        let o : Ωs := Quotient.mk'' q
        let r : Orb := (Quotient.exists_rep o).choose
        have hr : Quotient.mk'' r = o := (Quotient.exists_rep o).choose_spec
        have hqr : Quotient.mk'' q = Quotient.mk'' r := hr.symm
        obtain ⟨⟨z, hz⟩, hzr⟩ := Quotient.exact' hqr
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        have h2s : s.1 ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact congrArg Subtype.val hs_sq
        have hmod : s.1 ^ j = s.1 ^ (j % 2) := by
          have hdiv := Int.mul_ediv_add_emod j 2; conv_lhs => rw [← hdiv, zpow_add, zpow_mul, h2s, one_zpow, one_mul]
        have hzr' : (s.1 ^ j) r = q := hzr
        rw [hmod] at hzr'
        have hlt := Int.emod_lt_of_pos j (by omega : (0 : ℤ) < 2)
        have hge := Int.emod_nonneg j (by omega : (2 : ℤ) ≠ 0)
        have hcases : j % 2 = 0 ∨ j % 2 = 1 := by omega
        have heqo : bit k₁.1 r = bit k₂.1 r := congrFun h o
        rcases hcases with h0 | h1
        · have hqr' : q = r := by simpa [h0] using hzr'.symm
          rw [hqr', heqo]
        · have hqr' : q = s.1 r := by simpa [h1] using hzr'.symm
          rw [hqr', hfixed k₁ r, hfixed k₂ r, heqo]
      have hTker_le : Nat.card T.ker ≤ 2 ^ (Fintype.card Orb / 2) := by
        calc Nat.card T.ker ≤ Nat.card (Ωs → Bool) := Nat.card_le_card_of_injective fKer hfKer_inj
          _ = 2 ^ Nat.card Ωs := by
              rw [Nat.card_fun, show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]
          _ = 2 ^ (Fintype.card Orb / 2) := by congr 1; omega
      -- Now relate |G / G'| to |S / S'| * |K / T.range|
      let ψ : (G ⧸ commutator G) →* (S ⧸ commutator S) :=
        QuotientGroup.map (commutator G) (commutator S) φ.rangeRestrict (by
          rw [← Subgroup.map_le_iff_le_comap]
          unfold commutator
          rw [Subgroup.map_commutator]
          exact Subgroup.commutator_mono le_top le_top)
      have hψ_surj : Function.Surjective ψ := by
        intro y
        obtain ⟨s', rfl⟩ := QuotientGroup.mk'_surjective (commutator S) y
        obtain ⟨g, rfl⟩ := φ.rangeRestrict_surjective s'
        exact ⟨QuotientGroup.mk' (commutator G) g, rfl⟩
      have hlag1 : Nat.card (G ⧸ commutator G) = Nat.card (S ⧸ commutator S) * Nat.card ψ.ker := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
        have h2 : Nat.card ((G ⧸ commutator G) ⧸ ψ.ker) = Nat.card (S ⧸ commutator S) :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
        rw [h2] at h1
        exact h1
      -- Map K / T.range surjectively onto ψ.ker
      haveI : T.range.Normal := ⟨fun x hx g => by
        rw [hK_comm g x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
      have hTrange_le : T.range.map K.subtype ≤ commutator G := by
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g₀) (Subgroup.mem_top k.1)
      let θ : (K ⧸ T.range) →* (G ⧸ commutator G) :=
        QuotientGroup.lift T.range ((QuotientGroup.mk' (commutator G)).comp K.subtype) (by
          intro k hk
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
          change QuotientGroup.mk k.1 = (1 : G ⧸ commutator G)
          rw [QuotientGroup.eq_one_iff]
          exact hTrange_le ⟨k, hk, rfl⟩)
      have hker_sub : ψ.ker ≤ θ.range := by
        intro q hq
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) q
        have hφg : φ.rangeRestrict g ∈ commutator S := by
          rw [MonoidHom.mem_ker] at hq
          exact (QuotientGroup.eq_one_iff _).mp hq
        have hmap_comm : (commutator G).map φ.rangeRestrict = commutator S := by
          unfold commutator
          rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ φ.rangeRestrict_surjective]
        rw [← hmap_comm] at hφg
        obtain ⟨c, hc, hcg⟩ := hφg
        have hcg_ker : g * c⁻¹ ∈ K := by
          rw [MonoidHom.mem_ker]
          have : φ.rangeRestrict (g * c⁻¹) = 1 := by
            rw [map_mul, map_inv, hcg, mul_inv_cancel]
          exact congrArg Subtype.val this
        refine ⟨QuotientGroup.mk' T.range ⟨g * c⁻¹, hcg_ker⟩, ?_⟩
        change QuotientGroup.mk' (commutator G) (g * c⁻¹) = QuotientGroup.mk' (commutator G) g
        have hc1 : QuotientGroup.mk' (commutator G) c = 1 := (QuotientGroup.eq_one_iff _).mpr hc
        rw [map_mul, map_inv, hc1, inv_one, mul_one]
      have hψker_le : Nat.card ψ.ker ≤ Nat.card (K ⧸ T.range) := by
        have h1 : Nat.card ψ.ker ≤ Nat.card θ.range :=
          Nat.card_le_card_of_injective (Subgroup.inclusion hker_sub) (Subgroup.inclusion_injective _)
        have h2 : Nat.card θ.range ≤ Nat.card (K ⧸ T.range) :=
          Nat.card_le_card_of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
        exact h1.trans h2
      have hKT_eq : Nat.card (K ⧸ T.range) = Nat.card T.ker := by
        have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup T.range
        have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup T.ker
        have h3 : Nat.card (K ⧸ T.ker) = Nat.card T.range :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange T).toEquiv
        rw [h3] at h2
        have hpos : 0 < Nat.card T.range := Nat.card_pos
        nlinarith
      calc Nat.card (G ⧸ commutator G)
          = Nat.card (S ⧸ commutator S) * Nat.card ψ.ker := hlag1
        _ ≤ 2 ^ (Fintype.card Orb / 2) * Nat.card T.ker := by
            rw [← hKT_eq]
            exact Nat.mul_le_mul hS_ab hψker_le
        _ ≤ 2 ^ (Fintype.card Orb / 2) * 2 ^ (Fintype.card Orb / 2) :=
            Nat.mul_le_mul_left _ hTker_le
        _ = 2 ^ (Fintype.card Orb / 2 + Fintype.card Orb / 2) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by decide) (by omega)

private lemma card_ab_le_two_pow_half (n : ℕ) (hn : 2 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) (h2 : IsPGroup 2 G)
    (ht : MulAction.IsPretransitive G (Fin n)) :
    Nat.card (G ⧸ commutator G) ≤ 2 ^ (n / 2) :=
  card_ab_le_two_pow_half_aux n (Fin n) (Fintype.card_fin n) hn G h2 ht

/-! ### Part 3: Subgroup count of a finite 2-group of order 2^ℓ -/

private def gbinom : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | ℓ + 1, k + 1 => gbinom ℓ k + 2 ^ (k + 1) * gbinom ℓ (k + 1)

private def qProd (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (2 ^ (i + 1) - 1)

private def qNum (ℓ k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (2 ^ (ℓ - k + i + 1) - 1)

private lemma qProd_pos (k : ℕ) : 0 < qProd k := by
  unfold qProd
  apply Finset.prod_pos
  intro i _
  have : 2 ≤ 2 ^ (i + 1) := Nat.le_self_pow (Nat.succ_ne_zero i) 2
  omega

private lemma gbinom_eq_zero_of_lt {ℓ k : ℕ} (h : ℓ < k) : gbinom ℓ k = 0 := by
  induction ℓ generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ ℓ ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [gbinom, ih (by omega : ℓ < k), ih (by omega : ℓ < k + 1), mul_zero, add_zero]

private lemma gbinom_mul_qProd : ∀ (ℓ k : ℕ), k ≤ ℓ → gbinom ℓ k * qProd k = qNum ℓ k := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0; simp [gbinom, qProd, qNum]
  | succ ℓ ih =>
    intro k hk
    cases k with
    | zero => simp [gbinom, qProd, qNum]
    | succ k =>
      by_cases hle : k + 1 ≤ ℓ
      · have hqP : qProd (k + 1) = qProd k * (2 ^ (k + 1) - 1) := by
          simp [qProd, Finset.prod_range_succ]
        have hqN1 : qNum (ℓ + 1) (k + 1) = qNum ℓ k * (2 ^ (ℓ + 1) - 1) := by
          unfold qNum
          rw [Finset.prod_range_succ]
          have heq1 : ℓ + 1 - (k + 1) = ℓ - k := by omega
          have heq2 : ℓ - k + k + 1 = ℓ + 1 := by omega
          simp [heq1, heq2]
        have hqN2 : qNum ℓ (k + 1) = (2 ^ (ℓ - k) - 1) * qNum ℓ k := by
          unfold qNum
          rw [Finset.prod_range_succ']
          have heq1 : ℓ - (k + 1) + 0 + 1 = ℓ - k := by omega
          rw [heq1, mul_comm]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          have heq2 : ℓ - (k + 1) + (i + 1) + 1 = ℓ - k + i + 1 := by omega
          rw [heq2]
        have hstep : gbinom (ℓ + 1) (k + 1) * qProd (k + 1) =
            gbinom ℓ k * qProd k * (2 ^ (k + 1) - 1) +
            2 ^ (k + 1) * (gbinom ℓ (k + 1) * qProd (k + 1)) := by
          simp only [gbinom, add_mul]
          rw [hqP]
          ring
        rw [hstep, ih k (by omega), ih (k + 1) hle, hqN2, hqN1]
        have hpow : 2 ^ (k + 1) * 2 ^ (ℓ - k) = 2 ^ (ℓ + 1) := by
          rw [← pow_add]; congr 1; omega
        have hge1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
        have hge2 : 1 ≤ 2 ^ (ℓ - k) := Nat.one_le_pow _ _ (by decide)
        have hge3 : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_pow _ _ (by decide)
        zify [hge1, hge2, hge3]
        have hpowZ : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (ℓ - k) = (2 : ℤ) ^ (ℓ + 1) := by
          exact_mod_cast hpow
        nlinarith
      · have hkeq : k = ℓ := by omega
        subst k
        have hz : gbinom ℓ (ℓ + 1) = 0 := gbinom_eq_zero_of_lt (by omega)
        simp only [gbinom, hz, mul_zero, add_zero]
        have hqP : qProd (ℓ + 1) = qProd ℓ * (2 ^ (ℓ + 1) - 1) := by
          simp [qProd, Finset.prod_range_succ]
        have hqN : qNum (ℓ + 1) (ℓ + 1) = qNum ℓ ℓ * (2 ^ (ℓ + 1) - 1) := by
          unfold qNum
          rw [Finset.prod_range_succ]
          simp
        rw [hqP, ← mul_assoc, ih ℓ le_rfl, hqN]

private lemma two_pow_prod_le_four_qProd (k : ℕ) :
    ∏ i ∈ Finset.range k, (2 ^ (i + 1)) ≤ 4 * qProd k := by
  cases k with
  | zero => simp [qProd]
  | succ k =>
    have hreal : (1 : ℝ) / 4 + 1 / (2 : ℝ) ^ (k + 2) ≤
        ∏ i ∈ Finset.range (k + 1), (1 - 1 / (2 : ℝ) ^ (i + 1)) := by
      induction k with
      | zero => norm_num [Finset.prod_range_succ]
      | succ k ih =>
        rw [Finset.prod_range_succ]
        have hfactor : (0 : ℝ) ≤ 1 - 1 / (2 : ℝ) ^ (k + 2) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
          rw [sub_nonneg, div_le_one (by positivity)]
          exact this
        have hmul := mul_le_mul_of_nonneg_right ih hfactor
        refine le_trans ?_ hmul
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
        have hge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hpow : (2 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (k + 2) := by ring
        rw [hpow]
        field_simp
        nlinarith
    have hpos : (0 : ℝ) < ∏ i ∈ Finset.range (k + 1), ((2 : ℝ) ^ (i + 1)) := by
      apply Finset.prod_pos; intro i _; positivity
    have h14 : (1 : ℝ) / 4 ≤ ∏ i ∈ Finset.range (k + 1), (1 - 1 / (2 : ℝ) ^ (i + 1)) := by
      have : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 2) := by positivity
      linarith
    have hprod_eq : (∏ i ∈ Finset.range (k + 1), ((2 : ℝ) ^ (i + 1))) *
        (∏ i ∈ Finset.range (k + 1), (1 - 1 / (2 : ℝ) ^ (i + 1))) = (qProd (k + 1) : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      unfold qProd
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i _
      have hge1 : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hne : (2 : ℝ) ^ (i + 1) ≠ 0 := by positivity
      field_simp
    have hleR : ((∏ i ∈ Finset.range (k + 1), (2 ^ (i + 1)) : ℕ) : ℝ) ≤
        ((4 * qProd (k + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      have hmul := mul_le_mul_of_nonneg_left h14 hpos.le
      rw [hprod_eq] at hmul
      linarith
    exact_mod_cast hleR

private lemma gbinom_le_four_mul_pow (ℓ k : ℕ) (hk : k ≤ ℓ) :
    gbinom ℓ k ≤ 4 * 2 ^ (k * (ℓ - k)) := by
  have h1 := gbinom_mul_qProd ℓ k hk
  have h2 : qNum ℓ k ≤ 2 ^ (k * (ℓ - k)) * ∏ i ∈ Finset.range k, (2 ^ (i + 1)) := by
    calc qNum ℓ k ≤ ∏ i ∈ Finset.range k, (2 ^ (ℓ - k + i + 1)) := by
          apply Finset.prod_le_prod'
          intro i _
          exact Nat.sub_le _ _
      _ = ∏ i ∈ Finset.range k, (2 ^ (ℓ - k) * 2 ^ (i + 1)) := by
          apply Finset.prod_congr rfl
          intro i _
          rw [← pow_add, add_assoc]
      _ = (∏ _i ∈ Finset.range k, 2 ^ (ℓ - k)) * ∏ i ∈ Finset.range k, 2 ^ (i + 1) :=
          Finset.prod_mul_distrib
      _ = 2 ^ (k * (ℓ - k)) * ∏ i ∈ Finset.range k, 2 ^ (i + 1) := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm (ℓ - k) k]
  have h3 := two_pow_prod_le_four_qProd k
  have h4 : gbinom ℓ k * qProd k ≤ (4 * 2 ^ (k * (ℓ - k))) * qProd k := by
    calc gbinom ℓ k * qProd k = qNum ℓ k := h1
      _ ≤ 2 ^ (k * (ℓ - k)) * ∏ i ∈ Finset.range k, (2 ^ (i + 1)) := h2
      _ ≤ 2 ^ (k * (ℓ - k)) * (4 * qProd k) := Nat.mul_le_mul_left _ h3
      _ = (4 * 2 ^ (k * (ℓ - k))) * qProd k := by ring
  exact Nat.le_of_mul_le_mul_right h4 (qProd_pos k)

private lemma card_subgroups_of_order_le_gbinom :
    ∀ (ℓ : ℕ) (G : Type*) [Group G] [Finite G],
      Nat.card G = 2 ^ ℓ → ∀ k : ℕ,
        Nat.card { H : Subgroup G // Nat.card H = 2 ^ k } ≤ gbinom ℓ k := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro G _ _ hG k
    have hsub : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by omega)
    cases k with
    | zero =>
      have : Subsingleton (Subgroup G) := ⟨fun A B => by
        ext x; simp [Subsingleton.elim x 1]⟩
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    | succ k =>
      have hemp : IsEmpty { H : Subgroup G // Nat.card H = 2 ^ (k + 1) } := ⟨fun ⟨H, hH⟩ => by
        have hle : Nat.card H ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
        have h2 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
        omega⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
      exact Nat.zero_le _
  | succ ℓ ih =>
    intro G _ _ hG k
    classical
    cases k with
    | zero =>
      have : Subsingleton { H : Subgroup G // Nat.card H = 2 ^ 0 } := ⟨fun ⟨A, hA⟩ ⟨B, hB⟩ => by
        apply Subtype.ext
        have hAs : Subsingleton A := Finite.card_le_one_iff_subsingleton.mp (by simpa using hA.le)
        have hBs : Subsingleton B := Finite.card_le_one_iff_subsingleton.mp (by simpa using hB.le)
        ext x
        constructor
        · intro hx
          have : (⟨x, hx⟩ : A) = 1 := Subsingleton.elim _ _
          have hx1 : x = 1 := congrArg Subtype.val this
          rw [hx1]; exact B.one_mem
        · intro hx
          have : (⟨x, hx⟩ : B) = 1 := Subsingleton.elim _ _
          have hx1 : x = 1 := congrArg Subtype.val this
          rw [hx1]; exact A.one_mem⟩
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    | succ k =>
      haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
      have h2 : IsPGroup 2 G := IsPGroup.of_card hG
      have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
        rw [hG]; exact Nat.one_lt_pow (Nat.succ_ne_zero ℓ) (by decide))
      haveI := h2.center_nontrivial
      obtain ⟨z, hz1⟩ := exists_ne (1 : Subgroup.center G)
      have hz_ne : (z : G) ≠ 1 := fun h => hz1 (Subtype.ext h)
      obtain ⟨r, hr⟩ := h2 (z : G)
      obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hr)
      have he_pos : 1 ≤ e := by
        by_contra h0
        have he0 : e = 0 := by omega
        rw [he0, pow_zero] at he
        exact hz_ne (orderOf_eq_one_iff.mp he)
      let w : G := (z : G) ^ (2 ^ (e - 1))
      have hw_ord : orderOf w = 2 := by
        dsimp only [w]
        rw [orderOf_pow' _ (by positivity), he]
        have hsub : 2 ^ e = 2 ^ (e - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel he_pos]
        rw [hsub, Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (by positivity)]
      have hw_center : w ∈ Subgroup.center G := Subgroup.pow_mem (Subgroup.center G) z.2 _
      let Z : Subgroup G := Subgroup.zpowers w
      have hZ_center : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hw_center
      haveI : Z.Normal := ⟨fun x hx g => by
        have := Subgroup.mem_center_iff.mp (hZ_center hx) g
        rwa [this, mul_inv_cancel_right]⟩
      have hZcard : Nat.card Z = 2 := by rw [Nat.card_zpowers, hw_ord]
      have hQcard : Nat.card (G ⧸ Z) = 2 ^ ℓ := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
        rw [hG, hZcard, pow_succ] at hlag
        exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hlag.symm
      let π := QuotientGroup.mk' Z
      let S := { H : Subgroup G // Nat.card H = 2 ^ (k + 1) }
      let S₁ := { H : S // Z ≤ H.1 }
      let S₂ := { H : S // ¬ Z ≤ H.1 }
      have hsplit : Nat.card S = Nat.card S₁ + Nat.card S₂ := by
        haveI : Finite (Subgroup G) := finite_subgroup
        let e : S ≃ S₁ ⊕ S₂ :=
          { toFun := fun H => if h : Z ≤ H.1 then Sum.inl ⟨H, h⟩ else Sum.inr ⟨H, h⟩
            invFun := fun x => x.elim Subtype.val Subtype.val
            left_inv := fun H => by dsimp only; split_ifs <;> rfl
            right_inv := fun x => by
              cases x with
              | inl a => simp [a.2]
              | inr b => simp [b.2] }
        rw [Nat.card_congr e, Nat.card_sum]
      -- Bound |S₁| ≤ gbinom ℓ k
      have hS1 : Nat.card S₁ ≤ gbinom ℓ k := by
        let f₁ : S₁ → { K : Subgroup (G ⧸ Z) // Nat.card K = 2 ^ k } := fun ⟨⟨H, hH⟩, hZH⟩ =>
          ⟨H.map π, by
            let πH : H →* H.map π :=
              { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
                map_one' := Subtype.ext (map_one π)
                map_mul' := fun _ _ => Subtype.ext (map_mul π _ _) }
            have hsurj : Function.Surjective πH := by
              rintro ⟨_, x, hx, rfl⟩
              exact ⟨⟨x, hx⟩, rfl⟩
            have hker : Nat.card πH.ker = 2 := by
              let eZ : Z ≃ πH.ker :=
                { toFun := fun z => ⟨⟨z.1, hZH z.2⟩, by
                    rw [MonoidHom.mem_ker]
                    apply Subtype.ext
                    exact (QuotientGroup.eq_one_iff _).mpr z.2⟩
                  invFun := fun x => ⟨x.1.1, by
                    have hx1 : π x.1.1 = 1 := congrArg Subtype.val x.2
                    exact (QuotientGroup.eq_one_iff _).mp hx1⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [← Nat.card_congr eZ, hZcard]
            have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup πH.ker
            have hq : Nat.card (H ⧸ πH.ker) = Nat.card (H.map π) :=
              Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πH hsurj).toEquiv
            rw [hq, hH, hker, pow_succ] at hlag
            exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hlag.symm⟩
        have hf1_inj : Function.Injective f₁ := by
          intro ⟨⟨H₁, _⟩, h1⟩ ⟨⟨H₂, _⟩, h2⟩ heq
          apply Subtype.ext; apply Subtype.ext
          have hm : H₁.map π = H₂.map π := congrArg Subtype.val heq
          have hc := congrArg (Subgroup.comap π) hm
          rw [Subgroup.comap_map_eq_self (by rwa [QuotientGroup.ker_mk']),
              Subgroup.comap_map_eq_self (by rwa [QuotientGroup.ker_mk'])] at hc
          exact hc
        exact (Nat.card_le_card_of_injective f₁ hf1_inj).trans (ih (G ⧸ Z) hQcard k)
      -- Bound |S₂| ≤ 2^(k+1) * gbinom ℓ (k + 1)
      have hS2 : Nat.card S₂ ≤ 2 ^ (k + 1) * gbinom ℓ (k + 1) := by
        let T := { K : Subgroup (G ⧸ Z) // Nat.card K = 2 ^ (k + 1) }
        have hdisj : ∀ (H : S₂), H.1.1 ⊓ Z = ⊥ := by
          intro ⟨⟨H, _⟩, hnZ⟩
          by_contra hne
          have hcard_inf : Nat.card (H ⊓ Z : Subgroup G) ∣ 2 := by
            rw [← hZcard]
            exact Subgroup.card_subgroup_dvd_card ((H ⊓ Z).subgroupOf Z) |> fun h => by
              have heq : Nat.card ((H ⊓ Z).subgroupOf Z) = Nat.card (H ⊓ Z : Subgroup G) :=
                Nat.card_congr
                  { toFun := fun x => ⟨x.1.1, x.2⟩
                    invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
              rwa [heq] at h
          have hgt1 : 1 < Nat.card (H ⊓ Z : Subgroup G) := by
            by_contra hle
            have hsub : Subsingleton (H ⊓ Z : Subgroup G) :=
              Finite.card_le_one_iff_subsingleton.mp (by omega)
            apply hne
            ext x
            constructor
            · intro hx
              have : (⟨x, hx⟩ : (H ⊓ Z : Subgroup G)) = 1 := Subsingleton.elim _ _
              exact congrArg Subtype.val this
            · intro hx; rw [Subgroup.mem_bot.mp hx]; exact (H ⊓ Z).one_mem
          have heq2 : Nat.card (H ⊓ Z : Subgroup G) = 2 := by
            rcases (Nat.dvd_prime Nat.prime_two).mp hcard_inf with h1 | h2'
            · omega
            · exact h2'
          have hZleH : Z ≤ H := by
            have hle : (H ⊓ Z).subgroupOf Z ≤ ⊤ := le_top
            have hcard_eq : Nat.card ((H ⊓ Z).subgroupOf Z) = Nat.card Z := by
              rw [hZcard]
              have heq : Nat.card ((H ⊓ Z).subgroupOf Z) = Nat.card (H ⊓ Z : Subgroup G) :=
                Nat.card_congr
                  { toFun := fun x => ⟨x.1.1, x.2⟩
                    invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
              rw [heq, heq2]
            have htop := Subgroup.eq_top_of_card_eq ((H ⊓ Z).subgroupOf Z) hcard_eq
            intro z hz
            have : (⟨z, hz⟩ : Z) ∈ (H ⊓ Z).subgroupOf Z := htop ▸ Subgroup.mem_top _
            exact this.1
          exact hnZ hZleH
        let proj : S₂ → T := fun H =>
          ⟨H.1.1.map π, by
            let πH : H.1.1 →* H.1.1.map π :=
              { toFun := fun x => ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
                map_one' := Subtype.ext (map_one π)
                map_mul' := fun _ _ => Subtype.ext (map_mul π _ _) }
            have hinj : Function.Injective πH := by
              intro ⟨a, ha⟩ ⟨b, hb⟩ hab
              have hEq : π a = π b := congrArg Subtype.val hab
              have hz : a⁻¹ * b ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
                change π (a⁻¹ * b) = 1
                rw [map_mul, map_inv, hEq, inv_mul_cancel])
              have hmem : a⁻¹ * b ∈ H.1.1 ⊓ Z := ⟨H.1.1.mul_mem (H.1.1.inv_mem ha) hb, hz⟩
              rw [hdisj H] at hmem
              exact Subtype.ext (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hmem))
            have hsurj : Function.Surjective πH := by
              rintro ⟨_, x, hx, rfl⟩
              exact ⟨⟨x, hx⟩, rfl⟩
            have hbij : Function.Bijective πH := ⟨hinj, hsurj⟩
            rw [← Nat.card_congr (Equiv.ofBijective πH hbij), H.1.2]⟩
        haveI : Finite (Subgroup G) := finite_subgroup
        haveI : Finite (Subgroup (G ⧸ Z)) := finite_subgroup
        let _ : Fintype T := Fintype.ofFinite T
        have hfib_le : ∀ K : T, Nat.card { H : S₂ // proj H = K } ≤ 2 ^ (k + 1) := by
          intro K
          by_cases hne : Nonempty { H : S₂ // proj H = K }
          · obtain ⟨H₀⟩ := hne
            have hH₀_2 : IsPGroup 2 H₀.1.1.1 := isPGroup_subgroup h2 H₀.1.1.1
            have hH₀_d : dNormal H₀.1.1.1 ⊤ ≤ k + 1 := dNormal_top_le_of_card_two_pow (k + 1) H₀.1.1.2
            have hex : ∀ (H : { H : S₂ // proj H = K }) (x : H₀.1.1.1),
                ∃! z : Z, x.1 * z.1 ∈ H.1.1.1 := by
              intro H x
              have hK0 : K.1 = H₀.1.1.1.map π := congrArg Subtype.val H₀.2.symm
              have hKH : K.1 = H.1.1.1.map π := congrArg Subtype.val H.2.symm
              have hxK : π x.1 ∈ H.1.1.1.map π := by
                rw [← hKH, hK0]
                exact ⟨x.1, x.2, rfl⟩
              obtain ⟨y, hyH, hxy⟩ := hxK
              have hz : x.1⁻¹ * y ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
                change π (x.1⁻¹ * y) = 1
                rw [map_mul, map_inv, hxy, inv_mul_cancel])
              refine ⟨⟨x.1⁻¹ * y, hz⟩, by simpa [mul_assoc] using hyH, ?_⟩
              rintro ⟨z', hz'⟩ hxz'
              apply Subtype.ext
              have hdiv : (x.1⁻¹ * y)⁻¹ * z' ∈ H.1.1.1 ⊓ Z := by
                refine ⟨?_, Z.mul_mem (Z.inv_mem hz) hz'⟩
                have h1 : (x.1 * (x.1⁻¹ * y))⁻¹ * (x.1 * z') ∈ H.1.1.1 :=
                  H.1.1.1.mul_mem (H.1.1.1.inv_mem (by simpa [mul_assoc] using hyH)) hxz'
                simpa [mul_assoc] using h1
              rw [hdisj H.1] at hdiv
              exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hdiv)).symm
            let toHom : { H : S₂ // proj H = K } → (H₀.1.1.1 →* Z) := fun H =>
              { toFun := fun x => (hex H x).choose
                map_one' := by
                  apply ((hex H 1).unique (hex H 1).choose_spec.1)
                  simp
                map_mul' := fun x₁ x₂ => by
                  apply ((hex H (x₁ * x₂)).unique (hex H (x₁ * x₂)).choose_spec.1)
                  have h1 : x₁.1 * ((hex H x₁).choose : G) ∈ H.1.1.1 := (hex H x₁).choose_spec.1
                  have h2' : x₂.1 * ((hex H x₂).choose : G) ∈ H.1.1.1 := (hex H x₂).choose_spec.1
                  have hprod := H.1.1.1.mul_mem h1 h2'
                  have hcomm : ((hex H x₁).choose : G) * x₂.1 = x₂.1 * ((hex H x₁).choose : G) :=
                    (Subgroup.mem_center_iff.mp (hZ_center (hex H x₁).choose.2) x₂.1).symm
                  change (x₁.1 * x₂.1) * (((hex H x₁).choose : G) * ((hex H x₂).choose : G)) ∈ H.1.1.1
                  have heq : (x₁.1 * x₂.1) * (((hex H x₁).choose : G) * ((hex H x₂).choose : G)) =
                      (x₁.1 * ((hex H x₁).choose : G)) * (x₂.1 * ((hex H x₂).choose : G)) := by
                    calc (x₁.1 * x₂.1) * (((hex H x₁).choose : G) * ((hex H x₂).choose : G))
                        = x₁.1 * (x₂.1 * ((hex H x₁).choose : G)) * ((hex H x₂).choose : G) := by group
                      _ = x₁.1 * (((hex H x₁).choose : G) * x₂.1) * ((hex H x₂).choose : G) := by rw [← hcomm]
                      _ = (x₁.1 * ((hex H x₁).choose : G)) * (x₂.1 * ((hex H x₂).choose : G)) := by group
                  rwa [heq] }
            have htoHom_inj : Function.Injective toHom := by
              intro H₁ H₂ heq
              apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
              ext y
              have hmem_iff : ∀ (H : { H : S₂ // proj H = K }),
                  y ∈ H.1.1.1 ↔ ∃ x : H₀.1.1.1, y = x.1 * (toHom H x).1 := by
                intro H
                constructor
                · intro hy
                  have hK0 : K.1 = H₀.1.1.1.map π := congrArg Subtype.val H₀.2.symm
                  have hKH : K.1 = H.1.1.1.map π := congrArg Subtype.val H.2.symm
                  have hyK : π y ∈ H₀.1.1.1.map π := by rw [← hK0, hKH]; exact ⟨y, hy, rfl⟩
                  obtain ⟨x, hxH₀, hxy⟩ := hyK
                  have hz : x⁻¹ * y ∈ Z := (QuotientGroup.eq_one_iff _).mp (by
                    change π (x⁻¹ * y) = 1
                    rw [map_mul, map_inv, hxy, inv_mul_cancel])
                  have huniq : (⟨x⁻¹ * y, hz⟩ : Z) = toHom H ⟨x, hxH₀⟩ :=
                    (hex H ⟨x, hxH₀⟩).unique (by simpa [mul_assoc] using hy) (hex H ⟨x, hxH₀⟩).choose_spec.1
                  refine ⟨⟨x, hxH₀⟩, ?_⟩
                  rw [← huniq]
                  simp
                · rintro ⟨x, rfl⟩
                  exact (hex H x).choose_spec.1
              rw [hmem_iff H₁, hmem_iff H₂, heq]
            haveI : Finite (H₀.1.1.1 →* Z) := finite_monoidHom
            calc Nat.card { H : S₂ // proj H = K }
                ≤ Nat.card (H₀.1.1.1 →* Z) := Nat.card_le_card_of_injective toHom htoHom_inj
              _ ≤ (Nat.card Z) ^ (dNormal H₀.1.1.1 ⊤) := card_hom_le_pow_dNormal hH₀_2
              _ = 2 ^ (dNormal H₀.1.1.1 ⊤) := by rw [hZcard]
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) hH₀_d
          · have hemp : IsEmpty { H : S₂ // proj H = K } := not_nonempty_iff.mp hne
            rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
            exact Nat.zero_le _
        have hsum : Nat.card S₂ = ∑ K : T, Nat.card { H : S₂ // proj H = K } := by
          let e : S₂ ≃ Σ K : T, { H : S₂ // proj H = K } :=
            { toFun := fun H => ⟨proj H, ⟨H, rfl⟩⟩
              invFun := fun p => p.2.1
              left_inv := fun _ => rfl
              right_inv := fun ⟨K, ⟨H, hHK⟩⟩ => by subst hHK; rfl }
          rw [Nat.card_congr e, Nat.card_sigma]
        calc Nat.card S₂ = ∑ K : T, Nat.card { H : S₂ // proj H = K } := hsum
          _ ≤ ∑ _K : T, 2 ^ (k + 1) := Finset.sum_le_sum (fun K _ => hfib_le K)
          _ = Nat.card T * 2 ^ (k + 1) := by simp [Finset.sum_const, Nat.card_eq_fintype_card]
          _ = 2 ^ (k + 1) * Nat.card T := mul_comm _ _
          _ ≤ 2 ^ (k + 1) * gbinom ℓ (k + 1) := Nat.mul_le_mul_left _ (ih (G ⧸ Z) hQcard (k + 1))
      calc Nat.card S = Nat.card S₁ + Nat.card S₂ := hsplit
        _ ≤ gbinom ℓ k + 2 ^ (k + 1) * gbinom ℓ (k + 1) := Nat.add_le_add hS1 hS2
        _ = gbinom (ℓ + 1) (k + 1) := rfl

private lemma card_subgroup_two_group_le {G : Type*} [Group G] [Finite G]
    (h2 : IsPGroup 2 G) (ℓ : ℕ) (hG : Nat.card G ≤ 2 ^ ℓ) :
    (Nat.card (Subgroup G) : ℝ) ≤ (4 * ((ℓ + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (((ℓ : ℝ) ^ 2) / 4) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  haveI : Finite (Subgroup G) := finite_subgroup
  obtain ⟨e, he⟩ := h2.exists_card_eq
  have he_le : e ≤ ℓ := by
    have : 2 ^ e ≤ 2 ^ ℓ := he ▸ hG
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
  let deg (H : Subgroup G) : Fin (e + 1) :=
    let hd : Nat.card H ∣ 2 ^ e := he ▸ Subgroup.card_subgroup_dvd_card H
    let k := ((Nat.dvd_prime_pow Nat.prime_two).mp hd).choose
    ⟨k, Nat.lt_succ_of_le ((Nat.dvd_prime_pow Nat.prime_two).mp hd).choose_spec.1⟩
  have hdeg : ∀ H : Subgroup G, Nat.card H = 2 ^ (deg H).val := fun H =>
    ((Nat.dvd_prime_pow Nat.prime_two).mp (he ▸ Subgroup.card_subgroup_dvd_card H)).choose_spec.2
  have hsum : Nat.card (Subgroup G) ≤
      ∑ k : Fin (e + 1), Nat.card { H : Subgroup G // Nat.card H = 2 ^ k.val } := by
    let f : Subgroup G → Σ k : Fin (e + 1), { H : Subgroup G // Nat.card H = 2 ^ k.val } :=
      fun H => ⟨deg H, ⟨H, hdeg H⟩⟩
    have hinj : Function.Injective f := fun H₁ H₂ h =>
      congrArg (fun p : Σ k : Fin (e + 1), { H : Subgroup G // Nat.card H = 2 ^ k.val } => p.2.1) h
    rw [← Nat.card_sigma]
    exact Nat.card_le_card_of_injective f hinj
  have hcast : (Nat.card (Subgroup G) : ℝ) ≤
      ∑ k : Fin (e + 1), (Nat.card { H : Subgroup G // Nat.card H = 2 ^ k.val } : ℝ) := by
    exact_mod_cast hsum
  have hterm : ∀ k : Fin (e + 1),
      (Nat.card { H : Subgroup G // Nat.card H = 2 ^ k.val } : ℝ) ≤
        4 * (2 : ℝ) ^ (((ℓ : ℝ) ^ 2) / 4) := by
    intro k
    have hk_le : k.val ≤ e := Nat.lt_succ_iff.mp k.2
    have hnat : Nat.card { H : Subgroup G // Nat.card H = 2 ^ k.val } ≤ 4 * 2 ^ (k.val * (e - k.val)) :=
      (card_subgroups_of_order_le_gbinom e G he k.val).trans (gbinom_le_four_mul_pow e k.val hk_le)
    have hR : (Nat.card { H : Subgroup G // Nat.card H = 2 ^ k.val } : ℝ) ≤
        4 * (2 : ℝ) ^ ((k.val * (e - k.val) : ℕ) : ℝ) := by
      have h1 : (Nat.card { H : Subgroup G // Nat.card H = 2 ^ k.val } : ℝ) ≤
          ((4 * 2 ^ (k.val * (e - k.val)) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h1
      exact h1
    refine hR.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by norm_num))
    have hke : (k.val : ℝ) + ((e - k.val : ℕ) : ℝ) = (e : ℝ) := by exact_mod_cast Nat.add_sub_of_le hk_le
    have heR : (e : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast he_le
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hdiff0 : (0 : ℝ) ≤ ((e - k.val : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_mul]
    nlinarith [sq_nonneg ((k.val : ℝ) - ((e - k.val : ℕ) : ℝ))]
  calc (Nat.card (Subgroup G) : ℝ)
      ≤ ∑ k : Fin (e + 1), (Nat.card { H : Subgroup G // Nat.card H = 2 ^ k.val } : ℝ) := hcast
    _ ≤ ∑ _k : Fin (e + 1), (4 * (2 : ℝ) ^ (((ℓ : ℝ) ^ 2) / 4)) :=
        Finset.sum_le_sum (fun k _ => hterm k)
    _ = ((e + 1 : ℕ) : ℝ) * (4 * (2 : ℝ) ^ (((ℓ : ℝ) ^ 2) / 4)) := by simp [Finset.sum_const]
    _ ≤ ((ℓ + 1 : ℕ) : ℝ) * (4 * (2 : ℝ) ^ (((ℓ : ℝ) ^ 2) / 4)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.add_le_add_right he_le 1
    _ = (4 * ((ℓ + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (((ℓ : ℝ) ^ 2) / 4) := by ring

/-! ### Part 4: Goursat's Lemma (abelian split and trivial-kernel epimorphism count) -/

private lemma card_goursat_abelian {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (hAcomm : ∀ x y : A, x * y = y * x) (hB2 : IsPGroup 2 B)
    (S : Set (Subgroup B)) (dB : ℕ)
    (hdB : ∀ L ∈ S, dNormal L ⊤ ≤ dB) :
    Nat.card { K : Subgroup (A × B) // K.map (MonoidHom.snd A B) ∈ S } ≤
      Nat.card (Subgroup A) * Nat.card S * (Nat.card A) ^ dB := by
  classical
  haveI : Finite (Subgroup A) := finite_subgroup
  haveI : Finite (Subgroup B) := finite_subgroup
  let _ : Fintype (Subgroup A) := Fintype.ofFinite _
  let _ : Fintype S := Fintype.ofFinite _
  let normalA : ∀ H : Subgroup A, H.Normal := fun H => ⟨fun x hx g => by
    rw [hAcomm g x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
  let Target := Σ (H : Subgroup A) (L : S), (L.1 →* (A ⧸ H))
  let encode : { K : Subgroup (A × B) // K.map (MonoidHom.snd A B) ∈ S } → Target := fun K =>
    let H : Subgroup A := K.1.comap (MonoidHom.inl A B)
    letI : H.Normal := normalA H
    let L : S := ⟨K.1.map (MonoidHom.snd A B), K.2⟩
    let φ : L.1 →* (A ⧸ H) :=
      { toFun := fun b =>
          let ex : ∃ a : A, (a, b.1) ∈ K.1 := by
            obtain ⟨⟨a, b'⟩, hab, hbb⟩ := b.2
            change b' = b.1 at hbb; subst hbb; exact ⟨a, hab⟩
          QuotientGroup.mk' H ex.choose
        map_one' := by
          have ex : ∃ a : A, (a, (1 : B)) ∈ K.1 := ⟨1, K.1.one_mem⟩
          change (ex.choose : A ⧸ H) = 1
          rw [QuotientGroup.eq_one_iff]
          exact ex.choose_spec
        map_mul' := fun b₁ b₂ => by
          have ex₁ : ∃ a : A, (a, b₁.1) ∈ K.1 := by
            obtain ⟨⟨a, b'⟩, hab, hbb⟩ := b₁.2; change b' = b₁.1 at hbb; subst hbb; exact ⟨a, hab⟩
          have ex₂ : ∃ a : A, (a, b₂.1) ∈ K.1 := by
            obtain ⟨⟨a, b'⟩, hab, hbb⟩ := b₂.2; change b' = b₂.1 at hbb; subst hbb; exact ⟨a, hab⟩
          have ex₁₂ : ∃ a : A, (a, (b₁ * b₂).1) ∈ K.1 := by
            obtain ⟨⟨a, b'⟩, hab, hbb⟩ := (b₁ * b₂).2; change b' = (b₁ * b₂).1 at hbb; subst hbb; exact ⟨a, hab⟩
          change (ex₁₂.choose : A ⧸ H) = (ex₁.choose : A ⧸ H) * (ex₂.choose : A ⧸ H)
          rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
          have h12 : (ex₁.choose * ex₂.choose, (b₁ * b₂).1) ∈ K.1 :=
            K.1.mul_mem ex₁.choose_spec ex₂.choose_spec
          have hmem : (ex₁₂.choose⁻¹ * (ex₁.choose * ex₂.choose), (1 : B)) ∈ K.1 := by
            have := K.1.mul_mem (K.1.inv_mem ex₁₂.choose_spec) h12
            simpa using this
          exact hmem }
    ⟨H, L, φ⟩
  have henc_inj : Function.Injective encode := by
    intro K₁ K₂ heq
    have hchar : ∀ (K : { K : Subgroup (A × B) // K.map (MonoidHom.snd A B) ∈ S }) (p : A × B),
        p ∈ K.1 ↔ ∃ hb : p.2 ∈ (encode K).2.1.1,
          (letI : (encode K).1.Normal := normalA (encode K).1
           QuotientGroup.mk' (encode K).1 p.1 = (encode K).2.2 ⟨p.2, hb⟩) := by
      intro K ⟨a, b⟩
      let H := K.1.comap (MonoidHom.inl A B)
      letI : H.Normal := normalA H
      constructor
      · intro hab
        have hb : b ∈ K.1.map (MonoidHom.snd A B) := ⟨(a, b), hab, rfl⟩
        refine ⟨hb, ?_⟩
        have ex : ∃ a' : A, (a', b) ∈ K.1 := ⟨a, hab⟩
        change (a : A ⧸ H) = (ex.choose : A ⧸ H)
        rw [QuotientGroup.eq]
        have hmem := K.1.mul_mem (K.1.inv_mem hab) ex.choose_spec
        simpa [H] using hmem
      · rintro ⟨hb, hq⟩
        have ex : ∃ a' : A, (a', b) ∈ K.1 := by
          obtain ⟨⟨a', b'⟩, hab', hbb'⟩ := hb; change b' = b at hbb'; subst hbb'; exact ⟨a', hab'⟩
        change (a : A ⧸ H) = (ex.choose : A ⧸ H) at hq
        have hmem : a⁻¹ * ex.choose ∈ H := QuotientGroup.eq.mp hq
        have hmem' : (ex.choose⁻¹ * a, (1 : B)) ∈ K.1 := by
          have := K.1.inv_mem hmem
          simpa [H] using this
        have hprod := K.1.mul_mem ex.choose_spec hmem'
        simpa [mul_assoc] using hprod
    apply Subtype.ext
    ext p
    rw [hchar K₁ p, hchar K₂ p, heq]
  haveI : ∀ H : Subgroup A, ∀ L : S, letI : H.Normal := normalA H; Finite (L.1 →* (A ⧸ H)) :=
    fun H L => by letI : H.Normal := normalA H; exact finite_monoidHom
  haveI : ∀ H : Subgroup A, letI : H.Normal := normalA H; Finite (Σ L : S, (L.1 →* (A ⧸ H))) :=
    fun H => by letI : H.Normal := normalA H; exact inferInstance
  haveI : Finite Target := inferInstance
  have hcard_target : Nat.card Target ≤ Nat.card (Subgroup A) * Nat.card S * (Nat.card A) ^ dB := by
    have hfib : ∀ (H : Subgroup A) (L : S),
        letI : H.Normal := normalA H
        Nat.card (L.1 →* (A ⧸ H)) ≤ (Nat.card A) ^ dB := by
      intro H L
      letI : H.Normal := normalA H
      have hL2 : IsPGroup 2 L.1 := isPGroup_subgroup hB2 L.1
      calc Nat.card (L.1 →* (A ⧸ H))
          ≤ (Nat.card (A ⧸ H)) ^ (dNormal L.1 ⊤) := card_hom_le_pow_dNormal hL2
        _ ≤ (Nat.card A) ^ (dNormal L.1 ⊤) :=
            Nat.pow_le_pow_left (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective H)) _
        _ ≤ (Nat.card A) ^ dB :=
            Nat.pow_le_pow_right Nat.card_pos (hdB L.1 L.2)
    have h1 : ∀ H : Subgroup A,
        letI : H.Normal := normalA H
        Nat.card (Σ L : S, (L.1 →* (A ⧸ H))) ≤ Nat.card S * (Nat.card A) ^ dB := by
      intro H
      letI : H.Normal := normalA H
      rw [Nat.card_sigma]
      calc ∑ L : S, Nat.card (L.1 →* (A ⧸ H))
          ≤ ∑ _L : S, (Nat.card A) ^ dB := Finset.sum_le_sum (fun L _ => hfib H L)
        _ = Nat.card S * (Nat.card A) ^ dB := by simp [Finset.sum_const, Nat.card_eq_fintype_card]
    rw [Nat.card_sigma]
    calc ∑ H : Subgroup A, (letI : H.Normal := normalA H; Nat.card (Σ L : S, (L.1 →* (A ⧸ H))))
        ≤ ∑ _H : Subgroup A, (Nat.card S * (Nat.card A) ^ dB) := Finset.sum_le_sum (fun H _ => h1 H)
      _ = Nat.card (Subgroup A) * (Nat.card S * (Nat.card A) ^ dB) := by
          simp [Finset.sum_const, Nat.card_eq_fintype_card]
      _ = Nat.card (Subgroup A) * Nat.card S * (Nat.card A) ^ dB := by ring
  exact (Nat.card_le_card_of_injective encode henc_inj).trans hcard_target

private lemma card_goursat_ker_bot {Q₁ A : Type*} [Group Q₁] [Group A] [Finite Q₁] [Finite A] :
    Nat.card { K : Subgroup (Q₁ × A) //
      Function.Surjective (fun k : K => k.1.1) ∧
      Function.Surjective (fun k : K => k.1.2) ∧
      ∀ q : Q₁, (q, (1 : A)) ∈ K → q = 1 } ≤
      Nat.card { φ : A →* Q₁ // Function.Surjective φ } := by
  classical
  have hex : ∀ (K : { K : Subgroup (Q₁ × A) //
      Function.Surjective (fun k : K => k.1.1) ∧
      Function.Surjective (fun k : K => k.1.2) ∧
      ∀ q : Q₁, (q, (1 : A)) ∈ K → q = 1 }) (a : A), ∃! q : Q₁, (q, a) ∈ K.1 := by
    rintro ⟨K, h1, h2, hker⟩ a
    obtain ⟨⟨⟨q, a'⟩, hmem⟩, ha'⟩ := h2 a
    change a' = a at ha'
    subst ha'
    refine ⟨q, hmem, ?_⟩
    intro q' hmem'
    have hdiv : (q' * q⁻¹, (1 : A)) ∈ K := by
      simpa using K.mul_mem hmem' (K.inv_mem hmem)
    exact mul_inv_eq_one.mp (hker _ hdiv)
  let toEpi : { K : Subgroup (Q₁ × A) //
      Function.Surjective (fun k : K => k.1.1) ∧
      Function.Surjective (fun k : K => k.1.2) ∧
      ∀ q : Q₁, (q, (1 : A)) ∈ K → q = 1 } →
      { φ : A →* Q₁ // Function.Surjective φ } := fun K =>
    ⟨{ toFun := fun a => (hex K a).choose
       map_one' := ((hex K 1).unique (hex K 1).choose_spec.1 K.1.one_mem)
       map_mul' := fun a₁ a₂ =>
         ((hex K (a₁ * a₂)).unique (hex K (a₁ * a₂)).choose_spec.1
           (K.1.mul_mem (hex K a₁).choose_spec.1 (hex K a₂).choose_spec.1)) },
     fun q => by
       obtain ⟨⟨⟨q', a⟩, hmem⟩, hq'⟩ := K.2.1 q
       change q' = q at hq'
       subst hq'
       exact ⟨a, ((hex K a).unique (hex K a).choose_spec.1 hmem)⟩⟩
  have hinj : Function.Injective toEpi := by
    intro K₁ K₂ heq
    apply Subtype.ext
    ext ⟨q, a⟩
    have hchar : ∀ (K : { K : Subgroup (Q₁ × A) //
        Function.Surjective (fun k : K => k.1.1) ∧
        Function.Surjective (fun k : K => k.1.2) ∧
        ∀ q : Q₁, (q, (1 : A)) ∈ K → q = 1 }),
        (q, a) ∈ K.1 ↔ (toEpi K).1 a = q := by
      intro K
      constructor
      · intro hqa
        have h1' : (((toEpi K).1 a) * q⁻¹, (1 : A)) ∈ K.1 := by
          have hch : ((toEpi K).1 a, a) ∈ K.1 := (hex K a).choose_spec.1
          simpa using K.1.mul_mem hch (K.1.inv_mem hqa)
        exact mul_inv_eq_one.mp (K.2.2.2 _ h1')
      · intro hq
        rw [← hq]
        exact (hex K a).choose_spec.1
    rw [hchar K₁, hchar K₂, heq]
  haveI : Finite (A →* Q₁) := finite_monoidHom
  exact Nat.card_le_card_of_injective toEpi hinj

/-! ### Part 5: Symmetric normal subgroup chains (NormChain) -/

private abbrev NormSub (Q : Type*) [Group Q] := { N : Subgroup Q // N.Normal }

private abbrev NormChain (Q : Type*) [Group Q] (k : ℕ) :=
  { f : Fin k → Subgroup Q // (∀ i, (f i).Normal) ∧ Monotone f }

private lemma finite_normSub {Q : Type*} [Group Q] [Finite Q] : Finite (NormSub Q) := by
  haveI : Finite (Subgroup Q) := finite_subgroup
  exact Subtype.finite

private lemma finite_normChain {Q : Type*} [Group Q] [Finite Q] (k : ℕ) : Finite (NormChain Q k) := by
  haveI : Finite (Subgroup Q) := finite_subgroup
  exact Subtype.finite

private lemma normChain_pos {Q : Type*} [Group Q] [Finite Q] (k : ℕ) :
    1 ≤ Nat.card (NormChain Q k) := by
  haveI : Finite (NormChain Q k) := finite_normChain k
  haveI : Nonempty (NormChain Q k) := ⟨⟨fun _ => ⊥, ⟨fun _ => Subgroup.normal_bot, fun _ _ _ => le_rfl⟩⟩⟩
  exact Nat.card_pos

private lemma sum_normChain_quotient (Q : Type*) [Group Q] [Finite Q]
    [Fintype (NormSub Q)] (k : ℕ) :
    ∑ N : NormSub Q,
      (letI : N.1.Normal := N.2; Nat.card (NormChain (Q ⧸ N.1) k)) =
      Nat.card (NormChain Q (k + 1)) := by
  classical
  haveI : ∀ N : NormSub Q, Finite (letI : N.1.Normal := N.2; NormChain (Q ⧸ N.1) k) := fun N => by
    letI : N.1.Normal := N.2
    exact finite_normChain k
  rw [← Nat.card_sigma]
  refine Nat.card_congr
    { toFun := fun ⟨⟨N, hN⟩, ⟨g, hgNorm, hgMono⟩⟩ =>
        letI : N.Normal := hN
        let π := QuotientGroup.mk' N
        ⟨Fin.cons N (fun i => (g i).comap π),
         ⟨fun i => by
            refine Fin.cases hN (fun j => ?_) i
            exact Subgroup.Normal.comap (hgNorm j) π,
          fun i j => by
            refine Fin.cases ?_ (fun i' => ?_) i
            · refine Fin.cases (fun _ => le_rfl) (fun j' _ => ?_) j
              intro x hx
              change x ∈ N at hx
              change π x ∈ g j'
              have h1 : π x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
              rw [h1]
              exact (g j').one_mem
            · refine Fin.cases (fun h => by exfalso; exact Fin.not_lt_zero _ (lt_of_lt_of_le (Fin.succ_pos i') h))
                (fun j' h => ?_) j
              have hle : i' ≤ j' := Fin.succ_le_succ_iff.mp h
              exact Subgroup.comap_mono (hgMono hle)⟩⟩
      invFun := fun ⟨f, hfNorm, hfMono⟩ =>
        let N : NormSub Q := ⟨f 0, hfNorm 0⟩
        letI : N.1.Normal := N.2
        let π := QuotientGroup.mk' N.1
        ⟨N, ⟨fun i => (f i.succ).map π,
          ⟨fun i => by
            haveI : (f i.succ).Normal := hfNorm i.succ
            exact Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective N.1),
           fun i j hij => Subgroup.map_mono (hfMono (Fin.succ_le_succ_iff.mpr hij))⟩⟩⟩
      left_inv := fun ⟨⟨N, hN⟩, ⟨g, hgNorm, hgMono⟩⟩ => by
        letI : N.Normal := hN
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Subtype.ext
        funext i
        exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) (g i)
      right_inv := fun ⟨f, hfNorm, hfMono⟩ => by
        apply Subtype.ext
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        letI : (f 0).Normal := hfNorm 0
        have hle : (QuotientGroup.mk' (f 0)).ker ≤ f j.succ := by
          rw [QuotientGroup.ker_mk']
          exact hfMono (Fin.zero_le _)
        exact Subgroup.comap_map_eq_self hle }

private lemma normChain_card_le (Q : Type*) [Group Q] [Finite Q]
    (C t : ℕ) (hQ : Nat.card Q ≤ 2 ^ C) (ht : 1 ≤ t) :
    Nat.card (NormChain Q (t + 1)) ≤
      (2 ^ (2 ^ C)) ^ (C + 1) * (2 * t) ^ C := by
  classical
  haveI : Finite (Subgroup Q) := finite_subgroup
  have hSub_le : Nat.card (Subgroup Q) ≤ 2 ^ (2 ^ C) := by
    calc Nat.card (Subgroup Q) ≤ Nat.card (Set Q) :=
          Nat.card_le_card_of_injective (fun H : Subgroup Q => (H : Set Q)) SetLike.coe_injective
      _ = 2 ^ Nat.card Q := by
          let _ : Fintype Q := Fintype.ofFinite Q
          rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]
      _ ≤ 2 ^ (2 ^ C) := Nat.pow_le_pow_right (by decide) hQ
  -- Bound number of strict jumps in any monotone chain by C
  have hjumps_le : ∀ f : NormChain Q (t + 1),
      (Finset.univ.filter (fun j : Fin t => f.1 j.castSucc ≠ f.1 j.succ)).card ≤ C := by
    intro ⟨f, _, hfMono⟩
    let J := Finset.univ.filter (fun j : Fin t => f j.castSucc ≠ f j.succ)
    have hpow : ∀ k : ℕ, (hk : k ≤ t) →
        2 ^ (J.filter (fun j : Fin t => j.val < k)).card ≤ Nat.card (f ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.card_empty, pow_zero]
        exact Nat.card_pos
      | succ k ih =>
        intro hk
        have hk' : k ≤ t := Nat.le_of_succ_le hk
        let j₀ : Fin t := ⟨k, hk⟩
        have hstep_le : f j₀.castSucc ≤ f j₀.succ := hfMono (Fin.castSucc_le_succ j₀)
        have hfilt : J.filter (fun j : Fin t => j.val < k + 1) =
            if j₀ ∈ J then insert j₀ (J.filter (fun j : Fin t => j.val < k))
            else J.filter (fun j : Fin t => j.val < k) := by
          ext j
          simp only [Finset.mem_filter]
          split_ifs with hj0
          · simp only [Finset.mem_insert, Finset.mem_filter]
            constructor
            · rintro ⟨hjJ, hlt⟩
              by_cases heq : j = j₀
              · left; exact heq
              · right; refine ⟨hjJ, ?_⟩
                have : j.val ≠ k := fun h => heq (Fin.ext h)
                omega
            · rintro (rfl | ⟨hjJ, hlt⟩)
              · exact ⟨hj0, Nat.lt_succ_self k⟩
              · exact ⟨hjJ, Nat.lt_succ_of_lt hlt⟩
          · simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hjJ, hlt⟩
              refine ⟨hjJ, ?_⟩
              have hne : j ≠ j₀ := fun h => hj0 (h ▸ hjJ)
              have : j.val ≠ k := fun h => hne (Fin.ext h)
              omega
            · rintro ⟨hjJ, hlt⟩
              exact ⟨hjJ, Nat.lt_succ_of_lt hlt⟩
        rw [hfilt]
        split_ifs with hj0
        · have hnotmem : j₀ ∉ J.filter (fun j : Fin t => j.val < k) := by
            simp [j₀]
          rw [Finset.card_insert_of_notMem hnotmem, pow_succ]
          have hne : f j₀.castSucc ≠ f j₀.succ := (Finset.mem_filter.mp hj0).2
          have hsub : (f j₀.castSucc).subgroupOf (f j₀.succ) ≠ ⊤ := by
            intro htop
            apply hne
            apply le_antisymm hstep_le
            intro x hx
            have : (⟨x, hx⟩ : f j₀.succ) ∈ (f j₀.castSucc).subgroupOf (f j₀.succ) :=
              htop ▸ Subgroup.mem_top _
            exact this
          have hcard_eq : Nat.card ((f j₀.castSucc).subgroupOf (f j₀.succ)) = Nat.card (f j₀.castSucc) :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1.1, x.2⟩
                invFun := fun x => ⟨⟨x.1, hstep_le x.2⟩, x.2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup ((f j₀.castSucc).subgroupOf (f j₀.succ))
          have hidx_ge2 : 2 ≤ Nat.card ((f j₀.succ) ⧸ (f j₀.castSucc).subgroupOf (f j₀.succ)) := by
            have hnt : Nontrivial ((f j₀.succ) ⧸ (f j₀.castSucc).subgroupOf (f j₀.succ)) := by
              by_contra hnot
              rw [not_nontrivial_iff_subsingleton] at hnot
              apply hsub
              ext x
              simp only [Subgroup.mem_top, iff_true]
              have : (QuotientGroup.mk x : (f j₀.succ) ⧸ (f j₀.castSucc).subgroupOf (f j₀.succ)) = 1 :=
                Subsingleton.elim _ _
              exact (QuotientGroup.eq_one_iff _).mp this
            exact Finite.one_lt_card_iff_nontrivial.mpr hnt
          rw [hcard_eq] at hlag
          have h2le : 2 * Nat.card (f j₀.castSucc) ≤ Nat.card (f j₀.succ) := by
            rw [hlag]; exact Nat.mul_le_mul_right _ hidx_ge2
          have hih := ih hk'
          calc 2 ^ (J.filter (fun j : Fin t => j.val < k)).card * 2
              ≤ Nat.card (f ⟨k, Nat.lt_succ_of_le hk'⟩) * 2 := Nat.mul_le_mul_right 2 hih
            _ = 2 * Nat.card (f j₀.castSucc) := by rw [mul_comm]; rfl
            _ ≤ Nat.card (f ⟨k + 1, Nat.lt_succ_of_le hk⟩) := h2le
        · have hle_card : Nat.card (f j₀.castSucc) ≤ Nat.card (f j₀.succ) :=
            Nat.card_le_card_of_injective (Subgroup.inclusion hstep_le) (Subgroup.inclusion_injective _)
          exact (ih hk').trans hle_card
    have hfull : J.filter (fun j : Fin t => j.val < t) = J := by
      ext j; simp [j.2]
    have h1 := hpow t le_rfl
    rw [hfull] at h1
    have h2 : Nat.card (f ⟨t, Nat.lt_succ_self t⟩) ≤ 2 ^ C :=
      (Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _)).trans hQ
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)
  -- Encode each NormChain into Subgroup Q × (Fin C → Option (Fin t × Subgroup Q))
  let encode : NormChain Q (t + 1) → Subgroup Q × (Fin C → Option (Fin t × Subgroup Q)) := fun f =>
    let J := Finset.univ.filter (fun j : Fin t => f.1 j.castSucc ≠ f.1 j.succ)
    (f.1 0, fun r =>
      if hr : r.val < J.card then
        let j := J.orderEmbOfFin rfl ⟨r.val, hr⟩
        some (j, f.1 j.succ)
      else none)
  have henc_inj : Function.Injective encode := by
    intro f₁ f₂ heq
    have h0 : f₁.1 0 = f₂.1 0 := congrArg Prod.fst heq
    have hfun : (encode f₁).2 = (encode f₂).2 := congrArg Prod.snd heq
    let J₁ := Finset.univ.filter (fun j : Fin t => f₁.1 j.castSucc ≠ f₁.1 j.succ)
    let J₂ := Finset.univ.filter (fun j : Fin t => f₂.1 j.castSucc ≠ f₂.1 j.succ)
    have hmem_pair : ∀ (j : Fin t) (H : Subgroup Q),
        (j ∈ J₁ ∧ f₁.1 j.succ = H) ↔ (j ∈ J₂ ∧ f₂.1 j.succ = H) := by
      intro j H
      have hiff : ∀ (f : NormChain Q (t + 1)),
          (j ∈ Finset.univ.filter (fun j : Fin t => f.1 j.castSucc ≠ f.1 j.succ) ∧ f.1 j.succ = H) ↔
            ∃ r : Fin C, (encode f).2 r = some (j, H) := by
        intro f
        let J := Finset.univ.filter (fun j : Fin t => f.1 j.castSucc ≠ f.1 j.succ)
        change (j ∈ J ∧ f.1 j.succ = H) ↔ ∃ r : Fin C, (encode f).2 r = some (j, H)
        constructor
        · rintro ⟨hjJ, hH⟩
          have hmem_range : j ∈ Set.range (J.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin]
            exact hjJ
          obtain ⟨idx, hidx⟩ := hmem_range
          have hltC : idx.val < C := lt_of_lt_of_le idx.2 (hjumps_le f)
          refine ⟨⟨idx.val, hltC⟩, ?_⟩
          dsimp only [encode]
          rw [dif_pos idx.2]
          congr 1
          exact Prod.ext hidx (by rw [hidx]; exact hH)
        · rintro ⟨r, hr⟩
          dsimp only [encode] at hr
          by_cases hlt : r.val < J.card
          · rw [dif_pos hlt] at hr
            have hpair := Option.some.inj hr
            have hj : J.orderEmbOfFin rfl ⟨r.val, hlt⟩ = j := congrArg Prod.fst hpair
            have hH : f.1 (J.orderEmbOfFin rfl ⟨r.val, hlt⟩).succ = H := congrArg Prod.snd hpair
            refine ⟨?_, ?_⟩
            · rw [← hj]; exact Finset.orderEmbOfFin_mem J rfl _
            · exact hj ▸ hH
          · rw [dif_neg hlt] at hr
            cases hr
      rw [hiff f₁, hiff f₂, hfun]
    apply Subtype.ext
    funext k
    rcases k with ⟨k, hk⟩
    induction k with
    | zero => exact h0
    | succ k ih =>
      let j : Fin t := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have hprev : f₁.1 j.castSucc = f₂.1 j.castSucc := ih (Nat.lt_of_succ_lt hk)
      by_cases hj1 : j ∈ J₁
      · have hj2 := (hmem_pair j (f₁.1 j.succ)).mp ⟨hj1, rfl⟩
        exact hj2.2.symm
      · have heq1 : f₁.1 j.castSucc = f₁.1 j.succ := by
          by_contra hne
          exact hj1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        have hj2 : j ∉ J₂ := fun h => hj1 ((hmem_pair j (f₂.1 j.succ)).mpr ⟨h, rfl⟩).1
        have heq2 : f₂.1 j.castSucc = f₂.1 j.succ := by
          by_contra hne
          exact hj2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        change f₁.1 j.succ = f₂.1 j.succ
        rw [← heq1, ← heq2, hprev]
  have hopt_le : Nat.card (Option (Fin t × Subgroup Q)) ≤ 2 * t * Nat.card (Subgroup Q) := by
    have hpos : 1 ≤ t * Nat.card (Subgroup Q) :=
      Nat.mul_pos ht (by have : Nonempty (Subgroup Q) := ⟨⊥⟩; exact Nat.card_pos)
    let _ : Fintype (Subgroup Q) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_prod, Nat.card_fin]
    have hmul : 2 * t * Nat.card (Subgroup Q) = t * Nat.card (Subgroup Q) + t * Nat.card (Subgroup Q) := by ring
    omega
  calc Nat.card (NormChain Q (t + 1))
      ≤ Nat.card (Subgroup Q × (Fin C → Option (Fin t × Subgroup Q))) :=
        Nat.card_le_card_of_injective encode henc_inj
    _ = Nat.card (Subgroup Q) * (Nat.card (Option (Fin t × Subgroup Q))) ^ C := by
        rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    _ ≤ Nat.card (Subgroup Q) * (2 * t * Nat.card (Subgroup Q)) ^ C :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hopt_le C)
    _ = (Nat.card (Subgroup Q)) ^ (C + 1) * (2 * t) ^ C := by
        rw [mul_pow, pow_succ]; ring
    _ ≤ (2 ^ (2 ^ C)) ^ (C + 1) * (2 * t) ^ C :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hSub_le (C + 1))

/-! ### Part 6: Proposition 7.4 inductive proof and main theorem -/

private abbrev SliceFiber {t : ℕ} {n : Fin t → ℕ}
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i))))
    (N : ∀ i : Fin t, Subgroup (G i)) :=
  { H : Subgroup (∀ i : Fin t, G i) //
    (∀ i, Function.Surjective (fun h : H => h.1 i)) ∧
    ∀ i (x : G i), x ∈ N i ↔ ∃ h ∈ H, h i = x ∧ ∀ k : Fin t, k ≠ i → h k = 1 }

private lemma perm_two_group_card_le (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    (h2 : IsPGroup 2 G) : Nat.card G ≤ 2 ^ n := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨P, hGP⟩ := h2.exists_le_sylow
  have hle : Nat.card G ≤ Nat.card (P : Subgroup (Equiv.Perm (Fin n))) :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hGP) (Subgroup.inclusion_injective _)
  have hPcard : Nat.card (P : Subgroup (Equiv.Perm (Fin n))) =
      2 ^ (n.factorial).factorization 2 := by
    simpa only [Nat.card_perm, Nat.card_fin] using P.card_eq_multiplicity
  refine hle.trans ?_
  rw [hPcard]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.factorization_def n.factorial (by decide)]
  have hfac := sub_one_mul_padicValNat_factorial (p := 2) n
  have h1 : padicValNat 2 n.factorial = n - (Nat.digits 2 n).sum := by simpa using hfac
  rw [h1]
  exact Nat.sub_le n _

private lemma logb_two_natCast_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

private lemma mul_logb_mono {a b : ℕ} (hab : a ≤ b) :
    (a : ℝ) * Real.logb 2 (a : ℝ) ≤ (b : ℝ) * Real.logb 2 (b : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg b) (logb_two_natCast_nonneg b)
  · have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hl : Real.logb 2 (a : ℝ) ≤ Real.logb 2 (b : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) ha0 habR
    exact mul_le_mul habR hl (logb_two_natCast_nonneg a) (Nat.cast_nonneg b)

private lemma four_dvd_of_nonabelian_trans2 {n : ℕ} (hn : 2 ≤ n)
    (G : Subgroup (Equiv.Perm (Fin n))) (h2 : IsPGroup 2 G)
    (ht : MulAction.IsPretransitive G (Fin n))
    (N : Subgroup G) [N.Normal] (hnonab : commutator (G ⧸ N) ≠ ⊥) :
    4 ≤ n ∧ 4 ∣ n := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k, hk⟩ := card_perm_orbit_two_pow G h2 ht
  rw [Fintype.card_fin] at hk
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · omega
    · have hn2 : n = 2 := by simpa using hk
      subst hn2
      have hG_le : Nat.card G ≤ 2 := by
        calc Nat.card G ≤ Nat.card (Equiv.Perm (Fin 2)) :=
              Nat.card_le_card_of_injective G.subtype G.subtype_injective
          _ = 2 := by rw [Nat.card_perm, Nat.card_fin]; decide
      have hQ_le : Nat.card (G ⧸ N) ≤ 2 :=
        (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N)).trans hG_le
      have hcomm : ∀ x y : G ⧸ N, x * y = y * x := by
        intro x y
        by_cases hx : x = 1
        · subst hx; simp
        · by_cases hy : y = 1
          · subst hy; simp
          · have hxy : x = y := by
              by_contra hne
              haveI : Fintype (G ⧸ N) := Fintype.ofFinite _
              have h3 : 3 ≤ Fintype.card (G ⧸ N) := by
                have hsub : ({1, x, y} : Finset (G ⧸ N)).card ≤ Fintype.card (G ⧸ N) :=
                  Finset.card_le_univ _
                have hc : ({1, x, y} : Finset (G ⧸ N)).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
                  · simp [hne]
                  · simp [Ne.symm hx, Ne.symm hy]
                omega
              rw [Nat.card_eq_fintype_card] at hQ_le
              omega
            rw [hxy]
      have hbot : commutator (G ⧸ N) = ⊥ := by
        rw [commutator_eq_bot_iff_center_eq_top]
        ext x
        simp only [Subgroup.mem_top, iff_true, Subgroup.mem_center_iff]
        intro g
        exact hcomm g x
      exact hnonab hbot
  rw [hk]
  have h4dvd : 4 ∣ 2 ^ k := by
    have : 2 ^ k = 4 * 2 ^ (k - 2) := by
      calc 2 ^ k = 2 ^ (2 + (k - 2)) := by congr 1; omega
        _ = 4 * 2 ^ (k - 2) := by rw [pow_add]; norm_num
    exact ⟨2 ^ (k - 2), this⟩
  exact ⟨Nat.le_of_dvd (by positivity) h4dvd, h4dvd⟩

private lemma eqRec_apply {β : Type*} {Q : β → Type*} {b₁ b₂ : β} (h : b₁ = b₂) (f : ∀ b, Q b) :
    (h ▸ f b₁ : Q b₂) = f b₂ := by
  cases h; rfl

private def piReindex {α β : Type*} (e : α ≃ β) (Q : β → Type*) [∀ b, Group (Q b)] :
    (∀ b, Q b) ≃* (∀ a, Q (e a)) :=
  { toFun := fun f a => f (e a)
    invFun := fun g b => (e.apply_symm_apply b) ▸ g (e.symm b)
    left_inv := fun f => funext fun b => eqRec_apply (e.apply_symm_apply b) f
    right_inv := fun g => funext fun a => by
      dsimp only
      have h : e.symm (e a) = a := e.symm_apply_apply a
      have h' : ∀ (a' : α) (ha : a' = a) (heq : e a' = e a), (heq ▸ g a' : Q (e a)) = g a := by
        rintro _ rfl _; rfl
      exact h' (e.symm (e a)) h (e.apply_symm_apply (e a))
    map_mul' := fun _ _ => rfl }

private noncomputable def piSplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι)
    (Q : ι → Type*) [∀ i, Group (Q i)] :
    (∀ i : ι, Q i) ≃* ((∀ j : Fin I.card, Q (I.equivFin.symm j).1) ×
      (∀ j : Fin (Iᶜ : Finset ι).card, Q ((Iᶜ : Finset ι).equivFin.symm j).1)) :=
  { toFun := fun f =>
      (fun j => f (I.equivFin.symm j).1, fun j => f ((Iᶜ : Finset ι).equivFin.symm j).1)
    invFun := fun p i =>
      if hi : i ∈ I then
        (show (I.equivFin.symm (I.equivFin ⟨i, hi⟩)).1 = i from
          congrArg Subtype.val (I.equivFin.symm_apply_apply ⟨i, hi⟩)) ▸
            p.1 (I.equivFin ⟨i, hi⟩)
      else
        (show ((Iᶜ : Finset ι).equivFin.symm ((Iᶜ : Finset ι).equivFin ⟨i, Finset.mem_compl.mpr hi⟩)).1 = i from
          congrArg Subtype.val ((Iᶜ : Finset ι).equivFin.symm_apply_apply ⟨i, Finset.mem_compl.mpr hi⟩)) ▸
            p.2 ((Iᶜ : Finset ι).equivFin ⟨i, Finset.mem_compl.mpr hi⟩)
    left_inv := fun f => funext fun i => by
      dsimp only
      split_ifs with hi
      · exact eqRec_apply _ f
      · exact eqRec_apply _ f
    right_inv := fun ⟨p₁, p₂⟩ => by
      apply Prod.ext
      · funext j
        dsimp only
        rw [dif_pos (I.equivFin.symm j).2]
        have h := I.equivFin.apply_symm_apply j
        have hgen : ∀ (j' : Fin I.card) (hj : j' = j)
            (heq : (I.equivFin.symm j').1 = (I.equivFin.symm j).1),
            (heq ▸ p₁ j' : Q (I.equivFin.symm j).1) = p₁ j := by rintro _ rfl _; rfl
        exact hgen _ h _
      · funext j
        dsimp only
        have hnot : ((Iᶜ : Finset ι).equivFin.symm j).1 ∉ I :=
          Finset.mem_compl.mp ((Iᶜ : Finset ι).equivFin.symm j).2
        rw [dif_neg hnot]
        have h := (Iᶜ : Finset ι).equivFin.apply_symm_apply j
        have hgen : ∀ (j' : Fin (Iᶜ : Finset ι).card) (hj : j' = j)
            (heq : ((Iᶜ : Finset ι).equivFin.symm j').1 = ((Iᶜ : Finset ι).equivFin.symm j).1),
            (heq ▸ p₂ j' : Q ((Iᶜ : Finset ι).equivFin.symm j).1) = p₂ j := by rintro _ rfl _; rfl
        exact hgen _ h _
    map_mul' := fun _ _ => rfl }

private noncomputable def ordEquivDisj {ι : Type*} [DecidableEq ι] (I₁ I₂ : Finset ι)
    (hcompl : ∀ i, i ∈ I₁ ↔ i ∉ I₂) :
    Fin (I₁.card + I₂.card) ≃ ι :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr I₁.equivFin.symm I₂.equivFin.symm)).trans
    { toFun := fun x => x.elim Subtype.val Subtype.val
      invFun := fun j => if hj : j ∈ I₁ then Sum.inl ⟨j, hj⟩
        else Sum.inr ⟨j, of_not_not (mt (hcompl j).mpr hj)⟩
      left_inv := fun x => by
        cases x with
        | inl a => simp [a.2]
        | inr b =>
          have hnot : b.1 ∉ I₁ := mt (hcompl _).mp (not_not.mpr b.2)
          simp [hnot]
      right_inv := fun j => by dsimp only; split_ifs <;> rfl }

private noncomputable def piSplitDisj {ι : Type*} [DecidableEq ι] (I₁ I₂ : Finset ι)
    (hcompl : ∀ i, i ∈ I₁ ↔ i ∉ I₂)
    (Q : ι → Type*) [∀ i, Group (Q i)] :
    (∀ i : ι, Q i) ≃* ((∀ j : Fin I₁.card, Q (I₁.equivFin.symm j).1) ×
      (∀ j : Fin I₂.card, Q (I₂.equivFin.symm j).1)) :=
  { toFun := fun f =>
      (fun j => f (I₁.equivFin.symm j).1, fun j => f (I₂.equivFin.symm j).1)
    invFun := fun p i =>
      if hi : i ∈ I₁ then
        (show (I₁.equivFin.symm (I₁.equivFin ⟨i, hi⟩)).1 = i from
          congrArg Subtype.val (I₁.equivFin.symm_apply_apply ⟨i, hi⟩)) ▸
            p.1 (I₁.equivFin ⟨i, hi⟩)
      else
        (show (I₂.equivFin.symm (I₂.equivFin ⟨i, of_not_not (mt (hcompl i).mpr hi)⟩)).1 = i from
          congrArg Subtype.val (I₂.equivFin.symm_apply_apply ⟨i, of_not_not (mt (hcompl i).mpr hi)⟩)) ▸
            p.2 (I₂.equivFin ⟨i, of_not_not (mt (hcompl i).mpr hi)⟩)
    left_inv := fun f => funext fun i => by
      dsimp only
      split_ifs with hi
      · exact eqRec_apply _ f
      · exact eqRec_apply _ f
    right_inv := fun ⟨p₁, p₂⟩ => by
      apply Prod.ext
      · funext j
        dsimp only
        rw [dif_pos (I₁.equivFin.symm j).2]
        have h := I₁.equivFin.apply_symm_apply j
        have hgen : ∀ (j' : Fin I₁.card) (hj : j' = j)
            (heq : (I₁.equivFin.symm j').1 = (I₁.equivFin.symm j).1),
            (heq ▸ p₁ j' : Q (I₁.equivFin.symm j).1) = p₁ j := by rintro _ rfl _; rfl
        exact hgen _ h _
      · funext j
        dsimp only
        have hnot : (I₂.equivFin.symm j).1 ∉ I₁ :=
          mt (hcompl _).mp (not_not.mpr (I₂.equivFin.symm j).2)
        rw [dif_neg hnot]
        have h := I₂.equivFin.apply_symm_apply j
        have hgen : ∀ (j' : Fin I₂.card) (hj : j' = j)
            (heq : (I₂.equivFin.symm j').1 = (I₂.equivFin.symm j).1),
            (heq ▸ p₂ j' : Q (I₂.equivFin.symm j).1) = p₂ j := by rintro _ rfl _; rfl
        exact hgen _ h _
    map_mul' := fun _ _ => rfl }

private lemma projQ_ker_le_sliceFiber {T : ℕ} {n : Fin T → ℕ}
    {G : ∀ i : Fin T, Subgroup (Equiv.Perm (Fin (n i)))}
    {N : ∀ i : Fin T, Subgroup (G i)} [∀ i, (N i).Normal]
    (H : SliceFiber G N) :
    (MonoidHom.mk' (fun g : (∀ i : Fin T, G i) => fun i : Fin T => QuotientGroup.mk' (N i) (g i))
      (fun _ _ => by funext i; exact map_mul _ _ _)).ker ≤ H.1 := by
  classical
  intro g hg
  have hgi : ∀ i : Fin T, g i ∈ N i := fun i =>
    (QuotientGroup.eq_one_iff _).mp (congrFun hg i)
  have hfact : ∀ (s : Finset (Fin T)),
      (fun i => if i ∈ s then g i else (1 : G i)) ∈ H.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : (fun i : Fin T => if i ∈ (∅ : Finset (Fin T)) then g i else (1 : G i)) = 1 := by
        funext i; simp
      rw [h1]; exact H.1.one_mem
    | insert a s ha ihs =>
      obtain ⟨haH, haMem, ha_a, ha_rest⟩ := (H.2.2 a (g a)).mp (hgi a)
      have heq : (fun i => if i ∈ insert a s then g i else (1 : G i)) =
          haH * (fun i => if i ∈ s then g i else (1 : G i)) := by
        funext i
        by_cases hia : i = a
        · subst hia
          simp [ha, ha_a]
        · simp only [Finset.mem_insert, hia, false_or, Pi.mul_apply, ha_rest i hia, one_mul]
      rw [heq]
      exact H.1.mul_mem haMem ihs
  have hfull : (fun i => if i ∈ (Finset.univ : Finset (Fin T)) then g i else (1 : G i)) = g := by
    funext i; simp
  rw [← hfull]
  exact hfact Finset.univ

private lemma sliceFiber_caseI
    {C : ℕ} {c₇ c₈ : ℝ} (hc₇ : 0 ≤ c₇) (hc₇_le : c₇ ≤ c₈) (h2_le : (2 : ℝ) ≤ c₈)
    (hInit : ∀ (t : ℕ) (n : Fin t → ℕ), (∀ i, 2 ≤ n i ∧ n i < C) →
      ∀ (Q : Fin t → Type) [∀ i, Group (Q i)] [∀ i, Finite (Q i)],
        (∀ i, IsPGroup 2 (Q i)) →
        (∀ i, Nat.card (Q i) ≤ 2 ^ (n i)) →
        (∀ i (M : Subgroup (Q i)), M.Normal → 4 * dNormal (Q i) M ≤ n i) →
        (Nat.card {H : Subgroup (∀ i : Fin t, Q i) //
          ∀ i, Function.Surjective (fun h : H => h.1 i)} : ℝ) ≤
          (2 : ℝ) ^ (((∑ i : Fin t, n i : ℕ) : ℝ) ^ 2 / 16 +
            c₇ * ((∑ i : Fin t, n i : ℕ) : ℝ) *
              Real.logb 2 ((∑ i : Fin t, n i : ℕ) : ℝ)))
    {T : ℕ} (n : Fin T → ℕ) (hn : ∀ i, 2 ≤ n i ∧ n i < C)
    (G : ∀ i : Fin T, Subgroup (Equiv.Perm (Fin (n i))))
    (hG : ∀ i, IsPGroup 2 (G i) ∧ MulAction.IsPretransitive (G i) (Fin (n i)))
    (N : ∀ i : Fin T, Subgroup (G i)) [∀ i, (N i).Normal]
    (hCaseI : ¬ ∃ i : Fin T, commutator (G i ⧸ N i) ≠ ⊥ ∧
      ∃ M : Subgroup (G i ⧸ N i), M.Normal ∧ n i < 4 * dNormal (G i ⧸ N i) M) :
    (Nat.card (SliceFiber G N) : ℝ) ≤
      (2 : ℝ) ^ (((∑ i : Fin T, n i : ℕ) : ℝ) ^ 2 / 16 +
        c₈ * ((∑ i : Fin T, n i : ℕ) : ℝ) * Real.logb 2 ((∑ i : Fin T, n i : ℕ) : ℝ)) *
      (∏ i : Fin T, (Nat.card (NormChain (G i ⧸ N i) T) : ℝ)) := by
  classical
  let Q : Fin T → Type := fun i => G i ⧸ N i
  let m : ℕ := ∑ i : Fin T, n i
  let projQ : (∀ i : Fin T, G i) →* (∀ i : Fin T, Q i) :=
    MonoidHom.mk' (fun g i => QuotientGroup.mk' (N i) (g i))
      (fun _ _ => by funext i; exact map_mul _ _ _)
  have hN_le_H : ∀ H : SliceFiber G N, projQ.ker ≤ H.1 := fun H => projQ_ker_le_sliceFiber H
  have hQ_2 : ∀ i : Fin T, IsPGroup 2 (Q i) := fun i => isPGroup_quotient (hG i).1 (N i)
  have hQ_card_le : ∀ i : Fin T, Nat.card (Q i) ≤ 2 ^ (n i) := fun i =>
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (N i))).trans
      (perm_two_group_card_le (n i) (G i) (hG i).1)
  have hΦ_ge1 : (1 : ℝ) ≤ ∏ i : Fin T, (Nat.card (NormChain (Q i) T) : ℝ) := by
    apply Finset.one_le_prod
    intro i _
    exact_mod_cast normChain_pos (Q := Q i) T
  let I₁ : Finset (Fin T) :=
    Finset.univ.filter (fun i => ∃ M : Subgroup (Q i), M.Normal ∧ n i < 4 * dNormal (Q i) M)
  let I₂ : Finset (Fin T) := I₁ᶜ
  have hI1_ab : ∀ i ∈ I₁, commutator (Q i) = ⊥ := by
    intro i hi
    by_contra hne
    exact hCaseI ⟨i, hne, (Finset.mem_filter.mp hi).2⟩
  have hI2_d : ∀ i ∈ I₂, ∀ (M : Subgroup (Q i)), M.Normal → 4 * dNormal (Q i) M ≤ n i := by
    intro i hi M hMnorm
    by_contra hgt
    have hi1 : i ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, M, hMnorm, by omega⟩
    exact (Finset.mem_compl.mp hi) hi1
  let d₁ : ℕ := ∑ i ∈ I₁, n i
  let d₂ : ℕ := ∑ i ∈ I₂, n i
  have hd_sum : d₁ + d₂ = m := Finset.sum_add_sum_compl I₁ n
  let r₁ : ℕ := I₁.card
  let r₂ : ℕ := I₂.card
  let e₁ : Fin r₁ ≃ I₁ := I₁.equivFin.symm
  let e₂ : Fin r₂ ≃ I₂ := I₂.equivFin.symm
  let A := ∀ j : Fin r₁, Q (e₁ j).1
  let B := ∀ j : Fin r₂, Q (e₂ j).1
  let splitQ : (∀ i : Fin T, Q i) ≃* (A × B) := piSplitEquiv I₁ Q
  let SubdirB : Set (Subgroup B) :=
    { L : Subgroup B | ∀ j : Fin r₂, Function.Surjective (fun l : L => l.1 j) }
  let toPair : SliceFiber G N → { K : Subgroup (A × B) // K.map (MonoidHom.snd A B) ∈ SubdirB } :=
    fun H =>
      ⟨(H.1.map projQ).map splitQ.toMonoidHom, by
        intro j q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (N (e₂ j).1) q
        obtain ⟨⟨h, hhH⟩, hhj⟩ := H.2.1 (e₂ j).1 x
        dsimp only at hhj
        refine ⟨⟨(splitQ (projQ h)).2, ⟨splitQ (projQ h), ⟨projQ h, ⟨h, hhH, rfl⟩, rfl⟩, rfl⟩⟩, ?_⟩
        change QuotientGroup.mk' (N (e₂ j).1) (h (e₂ j).1) = QuotientGroup.mk' (N (e₂ j).1) x
        rw [hhj]⟩
  have htoPair_inj : Function.Injective toPair := by
    intro H₁ H₂ heq
    apply Subtype.ext
    have hm1 : (H₁.1.map projQ).map splitQ.toMonoidHom = (H₂.1.map projQ).map splitQ.toMonoidHom :=
      congrArg Subtype.val heq
    have hm2 : H₁.1.map projQ = H₂.1.map projQ := by
      ext q
      have h1 : splitQ q ∈ (H₁.1.map projQ).map splitQ.toMonoidHom ↔
          splitQ q ∈ (H₂.1.map projQ).map splitQ.toMonoidHom := by rw [hm1]
      simpa [Subgroup.mem_map, splitQ.injective.eq_iff] using h1
    have hm3 := congrArg (Subgroup.comap projQ) hm2
    rw [Subgroup.comap_map_eq_self (hN_le_H H₁), Subgroup.comap_map_eq_self (hN_le_H H₂)] at hm3
    exact hm3
  have hA_comm : ∀ x y : A, x * y = y * x := by
    intro x y
    funext j
    have hbot := hI1_ab (e₁ j).1 (e₁ j).2
    rw [commutator_eq_bot_iff_center_eq_top] at hbot
    have hy : y j ∈ Subgroup.center (Q (e₁ j).1) := hbot ▸ Subgroup.mem_top _
    exact Subgroup.mem_center_iff.mp hy (x j)
  have hA_2 : IsPGroup 2 A := isPGroup_pi (fun j => hQ_2 (e₁ j).1)
  have hB_2 : IsPGroup 2 B := isPGroup_pi (fun j => hQ_2 (e₂ j).1)
  have hA_card : Nat.card A ≤ 2 ^ (d₁ / 2) := by
    have h2dvd : ∀ i ∈ I₁, 2 ∣ n i := fun i _ => by
      haveI : Nonempty (Fin (n i)) := ⟨⟨0, Nat.lt_of_lt_of_le (by decide) (hn i).1⟩⟩
      obtain ⟨k, hk⟩ := card_perm_orbit_two_pow (G i) (hG i).1 (hG i).2
      rw [Fintype.card_fin] at hk
      have hk1 : 1 ≤ k := by
        by_contra h0; have : k = 0 := by omega
        subst this; have := (hn i).1; omega
      rw [hk]
      exact dvd_pow_self 2 (by omega)
    have hQab : ∀ j : Fin r₁, Nat.card (Q (e₁ j).1) ≤ 2 ^ (n (e₁ j).1 / 2) := by
      intro j
      let i := (e₁ j).1
      have hbot : commutator (Q i) = ⊥ := hI1_ab i (e₁ j).2
      have hcomm_le : commutator (G i) ≤ N i := by
        have hmap : (commutator (G i)).map (QuotientGroup.mk' (N i)) = commutator (Q i) := by
          unfold commutator
          rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (N i))]
        intro g hg
        have h1 : QuotientGroup.mk' (N i) g ∈ commutator (Q i) := by
          rw [← hmap]; exact ⟨g, hg, rfl⟩
        rw [hbot] at h1
        have h1' : QuotientGroup.mk g = (1 : Q i) := Subgroup.mem_bot.mp h1
        exact (QuotientGroup.eq_one_iff _).mp h1'
      let ψ : (G i ⧸ commutator (G i)) →* Q i :=
        QuotientGroup.lift (commutator (G i)) (QuotientGroup.mk' (N i)) (fun g hg => by
          rw [MonoidHom.mem_ker]
          change QuotientGroup.mk g = (1 : Q i)
          exact (QuotientGroup.eq_one_iff _).mpr (hcomm_le hg))
      have hψ_surj : Function.Surjective ψ := by
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (N i) q
        exact ⟨QuotientGroup.mk' (commutator (G i)) g, rfl⟩
      exact (Nat.card_le_card_of_surjective ψ hψ_surj).trans
        (card_ab_le_two_pow_half (n i) (hn i).1 (G i) (hG i).1 (hG i).2)
    have hsum_half : ∑ j : Fin r₁, n (e₁ j).1 / 2 = d₁ / 2 := by
      have h1 : ∑ j : Fin r₁, n (e₁ j).1 / 2 = ∑ i ∈ I₁, n i / 2 := by
        rw [← Finset.sum_attach I₁ (fun i => n i / 2)]
        exact Equiv.sum_comp e₁ (fun x : I₁ => n x.1 / 2)
      rw [h1]
      have hmul : 2 * (∑ i ∈ I₁, n i / 2) = d₁ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i hi => Nat.mul_div_cancel' (h2dvd i hi))
      omega
    rw [Nat.card_pi, ← hsum_half, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun j _ => hQab j)
  have hdB : ∀ L ∈ SubdirB, dNormal L ⊤ ≤ d₂ / 4 := by
    intro L hL
    let Bfn : Fin r₂ → ℕ := fun j => n (e₂ j).1 / 4
    have h1 : dNormal L ⊤ ≤ ∑ j : Fin r₂, Bfn j := by
      apply dNormal_subdirect_le_sum r₂ (fun j => Q (e₂ j).1) L hL ⊤ Bfn
      intro j Mj hMjnorm _
      have h4le := hI2_d (e₂ j).1 (e₂ j).2 Mj hMjnorm
      dsimp only [Bfn]; omega
    have hsum_le : ∑ j : Fin r₂, Bfn j ≤ d₂ / 4 := by
      have hmul : 4 * (∑ j : Fin r₂, Bfn j) ≤ d₂ := by
        dsimp only [Bfn]
        rw [Finset.mul_sum]
        have hsum_eq : ∑ j : Fin r₂, n (e₂ j).1 = d₂ := by
          dsimp only [d₂]
          rw [← Finset.sum_attach I₂ n]
          exact Equiv.sum_comp e₂ (fun x : I₂ => n x.1)
        rw [← hsum_eq]
        exact Finset.sum_le_sum (fun j _ => Nat.mul_div_le _ _)
      omega
    exact h1.trans hsum_le
  have hGoursat_R : (Nat.card (SliceFiber G N) : ℝ) ≤
      (Nat.card (Subgroup A) : ℝ) * (Nat.card SubdirB : ℝ) *
        ((Nat.card A : ℝ) ^ (d₂ / 4)) := by
    have hGoursat : Nat.card (SliceFiber G N) ≤
        Nat.card (Subgroup A) * Nat.card SubdirB * (Nat.card A) ^ (d₂ / 4) :=
      (Nat.card_le_card_of_injective toPair htoPair_inj).trans
        (card_goursat_abelian hA_comm hB_2 SubdirB (d₂ / 4) hdB)
    exact_mod_cast hGoursat
  have hSubA_R : (Nat.card (Subgroup A) : ℝ) ≤
      (2 : ℝ) ^ (((d₁ : ℝ) ^ 2) / 16 + 2 * (d₁ : ℝ) * Real.logb 2 (d₁ : ℝ)) := by
    by_cases hd1_0 : d₁ = 0
    · have hA1 : Nat.card A ≤ 1 := by simpa [hd1_0] using hA_card
      have hsubA : Subsingleton A := Finite.card_le_one_iff_subsingleton.mp hA1
      have hsubSub : Subsingleton (Subgroup A) := ⟨fun X Y => by
        ext x; simp [Subsingleton.elim x 1]⟩
      have hcard1 : (Nat.card (Subgroup A) : ℝ) ≤ 1 := by
        exact_mod_cast Finite.card_le_one_iff_subsingleton.mpr hsubSub
      simpa [hd1_0] using hcard1
    · have hd1_ge2 : 2 ≤ d₁ := by
        have hne : I₁.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact hd1_0 (by simp [d₁, hemp])
        obtain ⟨i, hi⟩ := hne
        have := (hn i).1
        have hle : n i ≤ d₁ := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi
        omega
      have hbase := card_subgroup_two_group_le hA_2 (d₁ / 2) hA_card
      have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (show 0 < d₁ by omega)
      have hlogd1 : (1 : ℝ) ≤ Real.logb 2 (d₁ : ℝ) := by
        rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hd1_ge2)
      have hhalf : ((d₁ / 2 : ℕ) : ℝ) ≤ (d₁ : ℝ) / 2 := by
        have : 2 * (d₁ / 2) ≤ d₁ := Nat.mul_div_le d₁ 2
        have hR : 2 * ((d₁ / 2 : ℕ) : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast this
        linarith
      have hpref : 4 * (((d₁ / 2 + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (2 + Real.logb 2 (d₁ : ℝ)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_logb (by norm_num) (by norm_num) hd1_pos]
        have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [h22]
        push_cast
        have hd1_ge2R : (2 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd1_ge2
        nlinarith
      have hsq : (((d₁ / 2 : ℕ) : ℝ) ^ 2) / 4 ≤ ((d₁ : ℝ) ^ 2) / 16 := by
        have h0 : (0 : ℝ) ≤ ((d₁ / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc (Nat.card (Subgroup A) : ℝ)
          ≤ (4 * (((d₁ / 2 + 1 : ℕ) : ℝ))) * (2 : ℝ) ^ ((((d₁ / 2 : ℕ) : ℝ) ^ 2) / 4) := hbase
        _ ≤ (2 : ℝ) ^ (2 + Real.logb 2 (d₁ : ℝ)) * (2 : ℝ) ^ (((d₁ : ℝ) ^ 2) / 16) :=
            mul_le_mul hpref (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsq)
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (((d₁ : ℝ) ^ 2) / 16 + (2 + Real.logb 2 (d₁ : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (((d₁ : ℝ) ^ 2) / 16 + 2 * (d₁ : ℝ) * Real.logb 2 (d₁ : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have hd1_ge2R : (2 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd1_ge2
            nlinarith
  have hSubdirB_R : (Nat.card SubdirB : ℝ) ≤
      (2 : ℝ) ^ (((d₂ : ℝ) ^ 2) / 16 + c₇ * (d₂ : ℝ) * Real.logb 2 (d₂ : ℝ)) := by
    have hsum2 : ∑ j : Fin r₂, n (e₂ j).1 = d₂ := by
      dsimp only [d₂]
      rw [← Finset.sum_attach I₂ n]
      exact Equiv.sum_comp e₂ (fun x : I₂ => n x.1)
    have h1 := hInit r₂ (fun j => n (e₂ j).1) (fun j => hn (e₂ j).1)
      (fun j => Q (e₂ j).1) (fun j => hQ_2 (e₂ j).1) (fun j => hQ_card_le (e₂ j).1)
      (fun j M hM => hI2_d (e₂ j).1 (e₂ j).2 M hM)
    have hcard_eq : Nat.card SubdirB =
        Nat.card {H : Subgroup (∀ j : Fin r₂, Q (e₂ j).1) // ∀ j, Function.Surjective (fun h : H => h.1 j)} :=
      Nat.card_congr (Equiv.refl _)
    rw [hcard_eq]
    simpa only [hsum2] using h1
  have hHom_R : ((Nat.card A : ℝ) ^ (d₂ / 4)) ≤ (2 : ℝ) ^ (((d₁ : ℝ) * (d₂ : ℝ)) / 8) := by
    have h1 : (Nat.card A : ℝ) ≤ (2 : ℝ) ^ (d₁ / 2) := by exact_mod_cast hA_card
    have h2' : (Nat.card A : ℝ) ^ (d₂ / 4) ≤ ((2 : ℝ) ^ (d₁ / 2)) ^ (d₂ / 4) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _
    have h3' : ((2 : ℝ) ^ (d₁ / 2)) ^ (d₂ / 4) = (2 : ℝ) ^ (((d₁ / 2 * (d₂ / 4) : ℕ) : ℝ)) := by
      rw [← pow_mul, Real.rpow_natCast]
    refine h2'.trans (h3' ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hnat1 : 2 * (d₁ / 2) ≤ d₁ := Nat.mul_div_le d₁ 2
    have hnat2 : 4 * (d₂ / 4) ≤ d₂ := Nat.mul_div_le d₂ 4
    have hR1 : 2 * ((d₁ / 2 : ℕ) : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hnat1
    have hR2 : 4 * ((d₂ / 4 : ℕ) : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hnat2
    rw [Nat.cast_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) (d₁ / 2), Nat.cast_nonneg (α := ℝ) (d₂ / 4)]
  have hmain_I : (Nat.card (SliceFiber G N) : ℝ) ≤
      (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
    calc (Nat.card (SliceFiber G N) : ℝ)
        ≤ (Nat.card (Subgroup A) : ℝ) * (Nat.card SubdirB : ℝ) * ((Nat.card A : ℝ) ^ (d₂ / 4)) :=
          hGoursat_R
      _ ≤ (2 : ℝ) ^ (((d₁ : ℝ) ^ 2) / 16 + 2 * (d₁ : ℝ) * Real.logb 2 (d₁ : ℝ)) *
            (2 : ℝ) ^ (((d₂ : ℝ) ^ 2) / 16 + c₇ * (d₂ : ℝ) * Real.logb 2 (d₂ : ℝ)) *
            (2 : ℝ) ^ (((d₁ : ℝ) * (d₂ : ℝ)) / 8) :=
          mul_le_mul (mul_le_mul hSubA_R hSubdirB_R (by positivity) (by positivity))
            hHom_R (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((((d₁ : ℝ) ^ 2) / 16 + ((d₂ : ℝ) ^ 2) / 16 + ((d₁ : ℝ) * (d₂ : ℝ)) / 8) +
            (2 * (d₁ : ℝ) * Real.logb 2 (d₁ : ℝ) + c₇ * (d₂ : ℝ) * Real.logb 2 (d₂ : ℝ))) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hdR : (d₁ : ℝ) + (d₂ : ℝ) = (m : ℝ) := by exact_mod_cast hd_sum
          have hq : ((d₁ : ℝ) ^ 2) / 16 + ((d₂ : ℝ) ^ 2) / 16 + ((d₁ : ℝ) * (d₂ : ℝ)) / 8 =
              ((m : ℝ) ^ 2) / 16 := by nlinarith
          have hml1 : (d₁ : ℝ) * Real.logb 2 (d₁ : ℝ) ≤ (d₁ : ℝ) * Real.logb 2 (m : ℝ) := by
            rcases Nat.eq_zero_or_pos d₁ with hd0 | hdpos
            · simp [hd0]
            · exact mul_le_mul_of_nonneg_left
                (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hdpos)
                  (by linarith [Nat.cast_nonneg (α := ℝ) d₂]))
                (Nat.cast_nonneg _)
          have hml2 : (d₂ : ℝ) * Real.logb 2 (d₂ : ℝ) ≤ (d₂ : ℝ) * Real.logb 2 (m : ℝ) := by
            rcases Nat.eq_zero_or_pos d₂ with hd0 | hdpos
            · simp [hd0]
            · exact mul_le_mul_of_nonneg_left
                (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hdpos)
                  (by linarith [Nat.cast_nonneg (α := ℝ) d₁]))
                (Nat.cast_nonneg _)
          have hlogm0 : 0 ≤ Real.logb 2 (m : ℝ) := logb_two_natCast_nonneg m
          have hterm1 : 2 * (d₁ : ℝ) * Real.logb 2 (d₁ : ℝ) ≤ c₈ * (d₁ : ℝ) * Real.logb 2 (m : ℝ) := by
            have h1 : 2 * ((d₁ : ℝ) * Real.logb 2 (d₁ : ℝ)) ≤ 2 * ((d₁ : ℝ) * Real.logb 2 (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hml1 (by norm_num)
            have h2 : 2 * ((d₁ : ℝ) * Real.logb 2 (m : ℝ)) ≤ c₈ * ((d₁ : ℝ) * Real.logb 2 (m : ℝ)) :=
              mul_le_mul_of_nonneg_right h2_le (mul_nonneg (Nat.cast_nonneg _) hlogm0)
            linarith
          have hterm2 : c₇ * (d₂ : ℝ) * Real.logb 2 (d₂ : ℝ) ≤ c₈ * (d₂ : ℝ) * Real.logb 2 (m : ℝ) := by
            have h1 : c₇ * ((d₂ : ℝ) * Real.logb 2 (d₂ : ℝ)) ≤ c₇ * ((d₂ : ℝ) * Real.logb 2 (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hml2 hc₇
            have h2 : c₇ * ((d₂ : ℝ) * Real.logb 2 (m : ℝ)) ≤ c₈ * ((d₂ : ℝ) * Real.logb 2 (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hc₇_le (mul_nonneg (Nat.cast_nonneg _) hlogm0)
            linarith
          have hsum_term : c₈ * (d₁ : ℝ) * Real.logb 2 (m : ℝ) + c₈ * (d₂ : ℝ) * Real.logb 2 (m : ℝ) =
              c₈ * (m : ℝ) * Real.logb 2 (m : ℝ) := by rw [← hdR]; ring
          linarith
  calc (Nat.card (SliceFiber G N) : ℝ)
      ≤ (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) * 1 := by
        simpa using hmain_I
    _ ≤ (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
          (∏ i : Fin T, (Nat.card (NormChain (Q i) T) : ℝ)) :=
        mul_le_mul_of_nonneg_left hΦ_ge1 (by positivity)

private lemma sliceFiber_caseII_fiber_le_epi {t : ℕ} {n : Fin (t + 2) → ℕ}
    {G : ∀ i : Fin (t + 2), Subgroup (Equiv.Perm (Fin (n i)))}
    {N : ∀ i : Fin (t + 2), Subgroup (G i)} [∀ i, (N i).Normal]
    (i₀ : Fin (t + 2))
    (L : Subgroup (∀ j : Fin (t + 1), G (i₀.succAbove j)))
    (hL_N : ∀ j (x : G (i₀.succAbove j)), x ∈ N (i₀.succAbove j) →
      ∃ l ∈ L, l j = x ∧ ∀ k : Fin (t + 1), k ≠ j → l k = 1) :
    let πRest : (∀ i : Fin (t + 2), G i) →* (∀ j : Fin (t + 1), G (i₀.succAbove j)) :=
      { toFun := fun g j => g (i₀.succAbove j), map_one' := rfl, map_mul' := fun _ _ => rfl }
    let projQ' : (∀ j : Fin (t + 1), G (i₀.succAbove j)) →*
        (∀ j : Fin (t + 1), G (i₀.succAbove j) ⧸ N (i₀.succAbove j)) :=
      MonoidHom.mk' (fun g j => QuotientGroup.mk' (N (i₀.succAbove j)) (g j))
        (fun _ _ => by funext j; exact map_mul _ _ _)
    Nat.card { H : SliceFiber G N // H.1.map πRest = L } ≤
      Nat.card { φ : (L.map projQ') →* (G i₀ ⧸ N i₀) // Function.Surjective φ } := by
  classical
  intro πRest projQ'
  let rest := fun j : Fin (t + 1) => i₀.succAbove j
  let Q : Fin (t + 2) → Type := fun i => G i ⧸ N i
  let Q' : Fin (t + 1) → Type := fun j => Q (rest j)
  let projQ : (∀ i : Fin (t + 2), G i) →* (∀ i : Fin (t + 2), Q i) :=
    MonoidHom.mk' (fun g i => QuotientGroup.mk' (N i) (g i))
      (fun _ _ => by funext i; exact map_mul _ _ _)
  have hN_le_H : ∀ H : SliceFiber G N, projQ.ker ≤ H.1 := fun H => projQ_ker_le_sliceFiber H
  let A : Subgroup (∀ j : Fin (t + 1), Q' j) := L.map projQ'
  let toGoursat : { H : SliceFiber G N // H.1.map πRest = L } →
      { K : Subgroup (Q i₀ × A) //
        Function.Surjective (fun k : K => k.1.1) ∧
        Function.Surjective (fun k : K => k.1.2) ∧
        ∀ q : Q i₀, (q, (1 : A)) ∈ K → q = 1 } := fun ⟨H, hHL⟩ =>
    let K : Subgroup (Q i₀ × A) :=
      { carrier := { p | ∃ h ∈ H.1, QuotientGroup.mk' (N i₀) (h i₀) = p.1 ∧
          projQ' (πRest h) = p.2.1 }
        one_mem' := ⟨1, H.1.one_mem, map_one _, map_one _⟩
        mul_mem' := by
          rintro _ _ ⟨h₁, hh₁, h1a, h1b⟩ ⟨h₂, hh₂, h2a, h2b⟩
          exact ⟨h₁ * h₂, H.1.mul_mem hh₁ hh₂, by simp [map_mul, h1a, h2a],
            by simp [map_mul, h1b, h2b]⟩
        inv_mem' := by
          rintro _ ⟨h, hh, ha, hb⟩
          exact ⟨h⁻¹, H.1.inv_mem hh, by simp [map_inv, ha], by simp [map_inv, hb]⟩ }
    ⟨K,
     ⟨fun q => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (N i₀) q
        obtain ⟨⟨h, hhH⟩, hhi⟩ := H.2.1 i₀ x
        dsimp only at hhi
        have ha : projQ' (πRest h) ∈ A := ⟨πRest h, hHL ▸ ⟨h, hhH, rfl⟩, rfl⟩
        exact ⟨⟨(QuotientGroup.mk' (N i₀) x, ⟨projQ' (πRest h), ha⟩),
          ⟨h, hhH, by dsimp only; rw [hhi], rfl⟩⟩, rfl⟩,
      fun b => by
        rcases b with ⟨a, ⟨l, hlL, hla⟩⟩
        rw [← hHL] at hlL
        obtain ⟨h, hhH, hhl⟩ := hlL
        have hla' : projQ' (πRest h) = a := by rw [hhl, hla]
        exact ⟨⟨(QuotientGroup.mk' (N i₀) (h i₀), ⟨a, ⟨l, hHL ▸ ⟨h, hhH, hhl⟩, hla⟩⟩),
          ⟨h, hhH, rfl, hla'⟩⟩, rfl⟩,
      fun q hmem => by
        rcases hmem with ⟨h, hhH, hhq, hh1⟩
        dsimp only at hhq hh1
        have hrest_N : ∀ j : Fin (t + 1), h (rest j) ∈ N (rest j) := fun j =>
          (QuotientGroup.eq_one_iff _).mp (congrFun hh1 j)
        let gCorr : ∀ i : Fin (t + 2), G i := fun i =>
          if hi : i = i₀ then 1 else h i
        have hgCorr_ker : gCorr ∈ projQ.ker := by
          funext i
          change QuotientGroup.mk' (N i) (gCorr i) = 1
          by_cases hi : i = i₀
          · simp [gCorr, hi]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            simp only [gCorr, dif_neg hi]
            exact (QuotientGroup.eq_one_iff _).mpr (hrest_N j)
        have hgCorr_H : gCorr ∈ H.1 := hN_le_H H hgCorr_ker
        have hprod_H : h * gCorr⁻¹ ∈ H.1 := H.1.mul_mem hhH (H.1.inv_mem hgCorr_H)
        have hprod_i0 : (h * gCorr⁻¹) i₀ = h i₀ := by simp [gCorr]
        have hprod_rest : ∀ k : Fin (t + 2), k ≠ i₀ → (h * gCorr⁻¹) k = 1 := by
          intro k hk; simp [gCorr, hk]
        have hhi0_N : h i₀ ∈ N i₀ := (H.2.2 i₀ (h i₀)).mpr ⟨h * gCorr⁻¹, hprod_H, hprod_i0, hprod_rest⟩
        rw [← hhq]
        change QuotientGroup.mk (h i₀) = (1 : Q i₀)
        exact (QuotientGroup.eq_one_iff _).mpr hhi0_N⟩⟩
  have htoG_inj : Function.Injective toGoursat := by
    intro ⟨H₁, hHL₁⟩ ⟨H₂, hHL₂⟩ heq
    apply Subtype.ext; apply Subtype.ext
    have hKeq : (toGoursat ⟨H₁, hHL₁⟩).1 = (toGoursat ⟨H₂, hHL₂⟩).1 := congrArg Subtype.val heq
    ext g
    have hchar : ∀ (H : { H : SliceFiber G N // H.1.map πRest = L }),
        g ∈ H.1.1 ↔ ∃ ha : projQ' (πRest g) ∈ A,
          (QuotientGroup.mk' (N i₀) (g i₀), ⟨projQ' (πRest g), ha⟩) ∈ (toGoursat H).1 := by
      intro H
      constructor
      · intro hg
        have ha : projQ' (πRest g) ∈ A := ⟨πRest g, H.2 ▸ ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨ha, g, hg, rfl, rfl⟩
      · rintro ⟨_, h, hhH, hhi, hhr⟩
        dsimp only at hhi hhr
        have hker : h⁻¹ * g ∈ projQ.ker := by
          funext i
          change QuotientGroup.mk' (N i) ((h⁻¹ * g) i) = 1
          by_cases hi : i = i₀
          · rw [hi]
            change QuotientGroup.mk' (N i₀) ((h i₀)⁻¹ * g i₀) = 1
            rw [map_mul, map_inv, hhi, inv_mul_cancel]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            have hj : QuotientGroup.mk' (N (rest j)) (h (rest j)) =
                QuotientGroup.mk' (N (rest j)) (g (rest j)) := congrFun hhr j
            change QuotientGroup.mk' (N (rest j)) ((h (rest j))⁻¹ * g (rest j)) = 1
            rw [map_mul, map_inv, hj, inv_mul_cancel]
        have hkerH : h⁻¹ * g ∈ H.1.1 := hN_le_H H.1 hker
        simpa [mul_assoc] using H.1.1.mul_mem hhH hkerH
    rw [hchar ⟨H₁, hHL₁⟩, hchar ⟨H₂, hHL₂⟩, hKeq]
  exact (Nat.card_le_card_of_injective toGoursat htoG_inj).trans card_goursat_ker_bot

private lemma caseII_exp_ineq (a b dJ dJc dP m' n₀ lC lK dA dN : ℝ)
    (hdJ : 0 ≤ dJ) (hdJc : 0 ≤ dJc) (hdP : 0 ≤ dP)
    (hm' : dJ + dJc + dP = m')
    (hlC0 : 0 ≤ lC) (hlK0 : 0 ≤ lK)
    (hlC : lC ≤ n₀ / 4)
    (hdN : dN ≤ dJ / 4)
    (hdA : dA ≤ a * dJ + (dJc + dP) / 2)
    (ha : a ≤ b / 4)
    (hCK : lK + b * lC ≤ n₀ / 2) :
    dA * lC + dN * lK ≤ n₀ * m' / 8 := by
  have h1 : dA * lC ≤ (a * dJ + (dJc + dP) / 2) * lC :=
    mul_le_mul_of_nonneg_right hdA hlC0
  have h2 : dN * lK ≤ (dJ / 4) * lK :=
    mul_le_mul_of_nonneg_right hdN hlK0
  have hJlC : 0 ≤ dJ * lC := mul_nonneg hdJ hlC0
  have h3 : a * dJ * lC ≤ (b / 4) * dJ * lC := by nlinarith
  have h4 : (dJ / 4) * (lK + b * lC) ≤ (dJ / 4) * (n₀ / 2) := by nlinarith
  have h5 : ((dJc + dP) / 2) * lC ≤ ((dJc + dP) / 2) * (n₀ / 4) := by nlinarith
  have h6 : (dJ / 4) * (n₀ / 2) + ((dJc + dP) / 2) * (n₀ / 4) = n₀ * m' / 8 := by
    rw [← hm']; ring
  linarith

private lemma caseII_epi_finish {C r s m' n₀ dN c₆ : ℕ} {c₇a c₈ : ℝ}
    (hc₇a : 1 ≤ c₇a) (hc₈_ge : Real.logb 2 c₇a + (c₆ : ℝ) ≤ c₈)
    (hm'_ge2 : 2 ≤ m')
    {R : Fin r → Type} [∀ i, Group (R i)] [∀ i, Finite (R i)]
    {P : Fin s → Type} [∀ j, Group (P j)] [∀ j, Finite (P j)]
    {Q₀ : Type} [Group Q₀] [Finite Q₀]
    (hR : ∀ i, IsPGroup 2 (R i) ∧ Nat.card (R i) ≤ 2 ^ C)
    (hP : ∀ j, IsPGroup 2 (P j) ∧ Nat.card (P j) ≤ 2 ^ C)
    (hQ₀2 : IsPGroup 2 Q₀) (hQ₀C : Nat.card Q₀ ≤ 2 ^ C)
    (hEpi : ∀ (r s : ℕ) (R : Fin r → Type) [∀ i, Group (R i)] [∀ i, Finite (R i)]
      (P : Fin s → Type) [∀ j, Group (P j)] [∀ j, Finite (P j)]
      (Q : Type) [Group Q] [Finite Q],
      (∀ i, IsPGroup 2 (R i) ∧ Nat.card (R i) ≤ 2 ^ C) →
      (∀ j, IsPGroup 2 (P j) ∧ Nat.card (P j) ≤ 2 ^ C) →
      IsPGroup 2 Q → Nat.card Q ≤ 2 ^ C →
      ∀ (A : Subgroup ((∀ i : Fin r, R i) × (∀ j : Fin s, P j))),
        Function.Surjective (fun a : A => a.1.2) →
        ∀ (F : Subgroup Q), F.Normal →
        ∀ (dN : ℕ),
          (∀ (K : Subgroup A), K.Normal →
            K ≤ commutator A ⊓ ((MonoidHom.snd (∀ i : Fin r, R i) (∀ j : Fin s, P j)).comp A.subtype).ker →
            dNormal A K ≤ dN) →
          (Nat.card { φ : A →* Q // Function.Surjective φ } : ℝ) ≤
            c₇a * ((max 1 (dNormal A ⊤) : ℕ) : ℝ) ^ c₆ *
              ((Nat.card (Subgroup.centralizer (F : Set Q)) : ℝ) ^ (dNormal A ⊤)) *
              ((Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q) : ℝ) ^ dN))
    (A : Subgroup ((∀ i : Fin r, R i) × (∀ j : Fin s, P j)))
    (hAsurj : Function.Surjective (fun a : A => a.1.2))
    (hdA_le_m' : max 1 (dNormal A ⊤) ≤ m')
    (hdN : ∀ (K : Subgroup A), K.Normal →
      K ≤ commutator A ⊓ ((MonoidHom.snd (∀ i : Fin r, R i) (∀ j : Fin s, P j)).comp A.subtype).ker →
      dNormal A K ≤ dN)
    (F : Subgroup Q₀) (hFnorm : F.Normal)
    (hexp : (dNormal A ⊤ : ℝ) * Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set Q₀)) : ℝ) +
      (dN : ℝ) * Real.logb 2 (Nat.card (⁅F, (⊤ : Subgroup Q₀)⁆ : Subgroup Q₀) : ℝ) ≤
      ((n₀ : ℝ) * (m' : ℝ)) / 8) :
    (Nat.card { φ : A →* Q₀ // Function.Surjective φ } : ℝ) ≤
      (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ) + ((n₀ : ℝ) * (m' : ℝ)) / 8) := by
  have hbase := hEpi r s R P Q₀ hR hP hQ₀2 hQ₀C A hAsurj F hFnorm dN hdN
  have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
  have hlogm'1 : (1 : ℝ) ≤ Real.logb 2 (m' : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm'_ge2)
  have hc7a_pos : (0 : ℝ) < c₇a := by linarith
  have hC_pos : (0 : ℝ) < (Nat.card (Subgroup.centralizer (F : Set Q₀)) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := Subgroup.centralizer (F : Set Q₀)))
  have hK_pos : (0 : ℝ) < (Nat.card (⁅F, (⊤ : Subgroup Q₀)⁆ : Subgroup Q₀) : ℝ) := by
    exact_mod_cast (Nat.card_pos (α := (⁅F, (⊤ : Subgroup Q₀)⁆ : Subgroup Q₀)))
  have hpre : c₇a * ((max 1 (dNormal A ⊤) : ℕ) : ℝ) ^ c₆ ≤
      (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ)) := by
    have h1 : ((max 1 (dNormal A ⊤) : ℕ) : ℝ) ^ c₆ ≤ (m' : ℝ) ^ c₆ :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdA_le_m') c₆
    have h2' : c₇a * (m' : ℝ) ^ c₆ =
        (2 : ℝ) ^ (Real.logb 2 c₇a + (c₆ : ℝ) * Real.logb 2 (m' : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num) (by norm_num) hc7a_pos,
        mul_comm (c₆ : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hm'pos, Real.rpow_natCast]
    have hlog_c7a : 0 ≤ Real.logb 2 c₇a := Real.logb_nonneg (by norm_num) hc₇a
    calc c₇a * ((max 1 (dNormal A ⊤) : ℕ) : ℝ) ^ c₆
        ≤ c₇a * (m' : ℝ) ^ c₆ := mul_le_mul_of_nonneg_left h1 hc7a_pos.le
      _ = (2 : ℝ) ^ (Real.logb 2 c₇a + (c₆ : ℝ) * Real.logb 2 (m' : ℝ)) := h2'
      _ ≤ (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
  have hpowC : ((Nat.card (Subgroup.centralizer (F : Set Q₀)) : ℝ) ^ (dNormal A ⊤)) =
      (2 : ℝ) ^ ((dNormal A ⊤ : ℝ) *
        Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set Q₀)) : ℝ)) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hC_pos, Real.rpow_natCast]
  have hpowK : ((Nat.card (⁅F, (⊤ : Subgroup Q₀)⁆ : Subgroup Q₀) : ℝ) ^ dN) =
      (2 : ℝ) ^ ((dN : ℝ) *
        Real.logb 2 (Nat.card (⁅F, (⊤ : Subgroup Q₀)⁆ : Subgroup Q₀) : ℝ)) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hK_pos, Real.rpow_natCast]
  calc (Nat.card { φ : A →* Q₀ // Function.Surjective φ } : ℝ)
      ≤ (c₇a * ((max 1 (dNormal A ⊤) : ℕ) : ℝ) ^ c₆) *
          ((Nat.card (Subgroup.centralizer (F : Set Q₀)) : ℝ) ^ (dNormal A ⊤)) *
          ((Nat.card (⁅F, (⊤ : Subgroup Q₀)⁆ : Subgroup Q₀) : ℝ) ^ dN) := hbase
    _ ≤ (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ)) *
          (2 : ℝ) ^ ((dNormal A ⊤ : ℝ) *
            Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set Q₀)) : ℝ)) *
          (2 : ℝ) ^ ((dN : ℝ) *
            Real.logb 2 (Nat.card (⁅F, (⊤ : Subgroup Q₀)⁆ : Subgroup Q₀) : ℝ)) := by
        rw [← hpowC, ← hpowK]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpre (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ) +
          ((dNormal A ⊤ : ℝ) *
            Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set Q₀)) : ℝ) +
          (dN : ℝ) *
            Real.logb 2 (Nat.card (⁅F, (⊤ : Subgroup Q₀)⁆ : Subgroup Q₀) : ℝ))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_assoc]
    _ ≤ (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ) + ((n₀ : ℝ) * (m' : ℝ)) / 8) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

private lemma logb_pow_prod_le {a b p q e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ p * b ^ q ≤ 2 ^ e) :
    (p : ℝ) * Real.logb 2 (a : ℝ) + (q : ℝ) * Real.logb 2 (b : ℝ) ≤ (e : ℝ) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hR : (a : ℝ) ^ p * (b : ℝ) ^ q ≤ (2 : ℝ) ^ e := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hR
  rw [Real.logb_mul (pow_pos haR p).ne' (pow_pos hbR q).ne',
    Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hl
  exact hl

private lemma sliceFiber_caseII_choose_F
    {C t r s m' : ℕ} {c₇a c₈ : ℝ} {c₆ : ℕ} (hc₇a : 1 ≤ c₇a)
    (hc₈_ge : Real.logb 2 c₇a + (c₆ : ℝ) ≤ c₈)
    (hm'_ge2 : 2 ≤ m')
    {n : Fin (t + 2) → ℕ} (hn : ∀ i, 2 ≤ n i ∧ n i < C)
    {G : ∀ i : Fin (t + 2), Subgroup (Equiv.Perm (Fin (n i)))}
    (hG : ∀ i, IsPGroup 2 (G i) ∧ MulAction.IsPretransitive (G i) (Fin (n i)))
    {N : ∀ i : Fin (t + 2), Subgroup (G i)} [∀ i, (N i).Normal]
    (i₀ : Fin (t + 2))
    (hn0_ge4 : 4 ≤ n i₀) (hn0_dvd4 : 4 ∣ n i₀)
    (hQ0_nonab : commutator (G i₀ ⧸ N i₀) ≠ ⊥)
    (hG0_exc : n i₀ < 4 * dNormal (G i₀) ⊤)
    (M₀ : Subgroup (G i₀ ⧸ N i₀)) (hM₀norm : M₀.Normal)
    (hM₀d : n i₀ < 4 * dNormal (G i₀ ⧸ N i₀) M₀)
    (hCaseSel :
      (n i₀ = 8 ∧ n i₀ + 4 < 4 * dNormal (G i₀) ⊤) ∨
      (n i₀ + 4 < 4 * dNormal (G i₀) ⊤ ∧
        ∀ j : Fin (t + 2),
          (commutator (G j ⧸ N j) ≠ ⊥ ∧ ∃ M : Subgroup (G j ⧸ N j), M.Normal ∧ n j < 4 * dNormal (G j ⧸ N j) M) →
          ¬ (n j = 8 ∧ n j + 4 < 4 * dNormal (G j) ⊤)) ∨
      (4 * dNormal (G i₀) ⊤ ≤ n i₀ + 4 ∧
        ∀ j : Fin (t + 2),
          (commutator (G j ⧸ N j) ≠ ⊥ ∧ ∃ M : Subgroup (G j ⧸ N j), M.Normal ∧ n j < 4 * dNormal (G j ⧸ N j) M) →
          4 * dNormal (G j) ⊤ ≤ n j + 4))
    {R : Fin r → Type} [∀ i, Group (R i)] [∀ i, Finite (R i)]
    {P : Fin s → Type} [∀ j, Group (P j)] [∀ j, Finite (P j)]
    (hR : ∀ i, IsPGroup 2 (R i) ∧ Nat.card (R i) ≤ 2 ^ C)
    (hP : ∀ j, IsPGroup 2 (P j) ∧ Nat.card (P j) ≤ 2 ^ C)
    (hQ0_2 : IsPGroup 2 (G i₀ ⧸ N i₀)) (hQ0_leC : Nat.card (G i₀ ⧸ N i₀) ≤ 2 ^ C)
    (hEpi : ∀ (r s : ℕ) (R : Fin r → Type) [∀ i, Group (R i)] [∀ i, Finite (R i)]
      (P : Fin s → Type) [∀ j, Group (P j)] [∀ j, Finite (P j)]
      (Q : Type) [Group Q] [Finite Q],
      (∀ i, IsPGroup 2 (R i) ∧ Nat.card (R i) ≤ 2 ^ C) →
      (∀ j, IsPGroup 2 (P j) ∧ Nat.card (P j) ≤ 2 ^ C) →
      IsPGroup 2 Q → Nat.card Q ≤ 2 ^ C →
      ∀ (A : Subgroup ((∀ i : Fin r, R i) × (∀ j : Fin s, P j))),
        Function.Surjective (fun a : A => a.1.2) →
        ∀ (F : Subgroup Q), F.Normal →
        ∀ (dN : ℕ),
          (∀ (K : Subgroup A), K.Normal →
            K ≤ commutator A ⊓ ((MonoidHom.snd (∀ i : Fin r, R i) (∀ j : Fin s, P j)).comp A.subtype).ker →
            dNormal A K ≤ dN) →
          (Nat.card { φ : A →* Q // Function.Surjective φ } : ℝ) ≤
            c₇a * ((max 1 (dNormal A ⊤) : ℕ) : ℝ) ^ c₆ *
              ((Nat.card (Subgroup.centralizer (F : Set Q)) : ℝ) ^ (dNormal A ⊤)) *
              ((Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q) : ℝ) ^ dN))
    (h3 : H3Aux) (h4 : H4Aux)
    (A_RP : Subgroup ((∀ i : Fin r, R i) × (∀ j : Fin s, P j)))
    (hA_RP_surj : Function.Surjective (fun a : A_RP => a.1.2))
    (J : Finset (Fin (t + 1)))
    (hJ_nonab : ∀ j ∈ J, commutator (G (i₀.succAbove j) ⧸ N (i₀.succAbove j)) ≠ ⊥)
    (dJ dJc dP : ℕ) (hsum_parts : dJ + dJc + dP = m')
    (hdA_le_m' : max 1 (dNormal A_RP ⊤) ≤ m')
    (hdN_bound : ∀ (K : Subgroup A_RP), K.Normal →
      K ≤ commutator A_RP ⊓
        ((MonoidHom.snd (∀ i : Fin r, R i) (∀ j : Fin s, P j)).comp A_RP.subtype).ker →
      dNormal A_RP K ≤ dJ / 4)
    (hdA_bound_general : ∀ (fNum fDen : ℕ), 0 < fDen →
      (∀ j ∈ J, ∀ (Mk : Subgroup (G (i₀.succAbove j) ⧸ N (i₀.succAbove j))),
        Mk.Normal → Mk ≠ ⊤ → fDen * dNormal (G (i₀.succAbove j) ⧸ N (i₀.succAbove j)) Mk ≤ fNum * n (i₀.succAbove j)) →
      (dNormal A_RP ⊤ : ℝ) ≤ ((fNum : ℝ) / (fDen : ℝ)) * (dJ : ℝ) + ((dJc : ℝ) + (dP : ℝ)) / 2) :
    (Nat.card { φ : A_RP →* (G i₀ ⧸ N i₀) // Function.Surjective φ } : ℝ) ≤
      (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ) + ((n i₀ : ℝ) * (m' : ℝ)) / 8) := by
  let rest := fun j : Fin (t + 1) => i₀.succAbove j
  let Q : Fin (t + 2) → Type := fun i => G i ⧸ N i
  let Bad (i : Fin (t + 2)) : Prop :=
    commutator (Q i) ≠ ⊥ ∧ ∃ M : Subgroup (Q i), M.Normal ∧ n i < 4 * dNormal (Q i) M
  have hdJ_div : ((dJ / 4 : ℕ) : ℝ) ≤ (dJ : ℝ) / 4 := by
    have hR : ((dJ / 4 : ℕ) : ℝ) * 4 ≤ (dJ : ℝ) := by exact_mod_cast Nat.div_mul_le_self dJ 4
    linarith
  have hm'R : (dJ : ℝ) + (dJc : ℝ) + (dP : ℝ) = (m' : ℝ) := by exact_mod_cast hsum_parts
  have hn0_div4 : ((n i₀ / 4 : ℕ) : ℝ) = (n i₀ : ℝ) / 4 := by
    have hR : 4 * ((n i₀ / 4 : ℕ) : ℝ) = (n i₀ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hn0_dvd4
    linarith
  have hn0_div2 : ((n i₀ / 2 : ℕ) : ℝ) = (n i₀ : ℝ) / 2 := by
    have h2dvd : 2 ∣ n i₀ := dvd_trans (by decide : 2 ∣ 4) hn0_dvd4
    have hR : 2 * ((n i₀ / 2 : ℕ) : ℝ) = (n i₀ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' h2dvd
    linarith
  have hH4_all := h4 (n i₀) hn0_ge4 (G i₀) (hG i₀).1 (hG i₀).2 hG0_exc (N i₀) hQ0_nonab
  rcases hCaseSel with ⟨h8, hex2⟩ | ⟨hex2, hnoIIa⟩ | ⟨hex1, hnoIIb⟩
  · obtain ⟨F, hFnorm, hC_le, hCK_le⟩ := hH4_all.1 h8 hex2
    refine caseII_epi_finish hc₇a hc₈_ge hm'_ge2 hR hP hQ0_2 hQ0_leC
      hEpi A_RP hA_RP_surj hdA_le_m' hdN_bound F hFnorm ?_
    have hC_pos : 0 < Nat.card (Subgroup.centralizer (F : Set (Q i₀))) := Nat.card_pos
    have hK_pos : 0 < Nat.card (⁅F, (⊤ : Subgroup (Q i₀))⁆ : Subgroup (Q i₀)) := Nat.card_pos
    have hlogC : Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set (Q i₀))) : ℝ) ≤ (n i₀ : ℝ) / 4 := by
      have h1 := logb_pow_prod_le (p := 1) (q := 0) hC_pos hK_pos (by simpa using hC_le)
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero] at h1
      linarith
    have hlogCK : Real.logb 2 (Nat.card (⁅F, (⊤ : Subgroup (Q i₀))⁆ : Subgroup (Q i₀)) : ℝ) +
        3 * Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set (Q i₀))) : ℝ) ≤ (n i₀ : ℝ) / 2 := by
      have h1 := logb_pow_prod_le (p := 1) (q := 3) hK_pos hC_pos (by simpa using hCK_le)
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1
      linarith
    have hdA := hdA_bound_general 3 8 (by decide) (fun j _ Mk hMknorm hMkne => by
      let πj := QuotientGroup.mk' (N (rest j))
      let E : Subgroup (G (rest j)) := Mk.comap πj
      haveI : E.Normal := Subgroup.Normal.comap hMknorm πj
      have hE_map : E.map πj = Mk :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (N (rest j))) Mk
      have hEne : E ≠ ⊤ := fun htop => hMkne (by
        rw [← hE_map, htop, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (N (rest j)))])
      have hdle : dNormal (G (i₀.succAbove j) ⧸ N (i₀.succAbove j)) Mk ≤ dNormal (G (i₀.succAbove j)) E := by
        rw [← hE_map]; exact dNormal_map_le πj (QuotientGroup.mk'_surjective (N (rest j))) E
      have h3b := (h3 (n (i₀.succAbove j)) (hn (i₀.succAbove j)).1 (G (i₀.succAbove j))
        (hG (i₀.succAbove j)).1 (hG (i₀.succAbove j)).2 E inferInstance).2.1 hEne
      omega)
    exact caseII_exp_ineq (3 / 8) 3 dJ dJc dP m' (n i₀) _ _ _ _
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm'R
      (logb_two_natCast_nonneg _) (logb_two_natCast_nonneg _) hlogC hdJ_div
      (by simpa using hdA) (by norm_num) hlogCK
  · obtain ⟨F, hFnorm, hC_le, hCK_le⟩ := hH4_all.2.2 hex2
    refine caseII_epi_finish hc₇a hc₈_ge hm'_ge2 hR hP hQ0_2 hQ0_leC
      hEpi A_RP hA_RP_surj hdA_le_m' hdN_bound F hFnorm ?_
    have hC_pos : 0 < Nat.card (Subgroup.centralizer (F : Set (Q i₀))) := Nat.card_pos
    have hK_pos : 0 < Nat.card (⁅F, (⊤ : Subgroup (Q i₀))⁆ : Subgroup (Q i₀)) := Nat.card_pos
    have hlogC : Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set (Q i₀))) : ℝ) ≤ (n i₀ : ℝ) / 4 := by
      have h1 := logb_pow_prod_le (p := 1) (q := 0) hC_pos hK_pos (by simpa using hC_le)
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero] at h1
      linarith
    have hlogCK : Real.logb 2 (Nat.card (⁅F, (⊤ : Subgroup (Q i₀))⁆ : Subgroup (Q i₀)) : ℝ) +
        (5 / 4) * Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set (Q i₀))) : ℝ) ≤ (n i₀ : ℝ) / 2 := by
      have h1 := logb_pow_prod_le (p := 4) (q := 5) hK_pos hC_pos hCK_le
      push_cast at h1
      linarith
    have hdA := hdA_bound_general 5 16 (by decide) (fun j hj Mk hMknorm hMkne => by
      by_cases hBadj : Bad (rest j)
      · have hnot8 : ¬ (n (rest j) = 8 ∧ n (rest j) + 4 < 4 * dNormal (G (rest j)) ⊤) := hnoIIa (rest j) hBadj
        let πj := QuotientGroup.mk' (N (rest j))
        let E : Subgroup (G (rest j)) := Mk.comap πj
        haveI : E.Normal := Subgroup.Normal.comap hMknorm πj
        have hE_map : E.map πj = Mk :=
          Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (N (rest j))) Mk
        have hEne : E ≠ ⊤ := fun htop => hMkne (by
          rw [← hE_map, htop, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (N (rest j)))])
        have hdle : dNormal (G (i₀.succAbove j) ⧸ N (i₀.succAbove j)) Mk ≤ dNormal (G (i₀.succAbove j)) E := by
          rw [← hE_map]; exact dNormal_map_le πj (QuotientGroup.mk'_surjective (N (rest j))) E
        have h3b := (h3 (n (i₀.succAbove j)) (hn (i₀.succAbove j)).1 (G (i₀.succAbove j))
          (hG (i₀.succAbove j)).1 (hG (i₀.succAbove j)).2 E inferInstance).2.2.1 hEne hnot8
        omega
      · have hQnonab : commutator (Q (rest j)) ≠ ⊥ := hJ_nonab j hj
        have h4le : 4 * dNormal (G (i₀.succAbove j) ⧸ N (i₀.succAbove j)) Mk ≤ n (i₀.succAbove j) := by
          by_contra hgt
          exact hBadj ⟨hQnonab, Mk, hMknorm, by dsimp only [Q, rest]; omega⟩
        omega)
    exact caseII_exp_ineq (5 / 16) (5 / 4) dJ dJc dP m' (n i₀) _ _ _ _
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm'R
      (logb_two_natCast_nonneg _) (logb_two_natCast_nonneg _) hlogC hdJ_div
      (by simpa using hdA) (by norm_num) hlogCK
  · have hQ0_d : n i₀ < 4 * dNormal (G i₀ ⧸ N i₀) ⊤ := by
      let π₀ := QuotientGroup.mk' (N i₀)
      let M0pre : Subgroup (G i₀) := M₀.comap π₀
      haveI : M0pre.Normal := Subgroup.Normal.comap hM₀norm π₀
      have hmap : M0pre.map π₀ = M₀ :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (N i₀)) M₀
      have hdle : dNormal (G i₀ ⧸ N i₀) M₀ ≤ dNormal (G i₀) M0pre := by
        rw [← hmap]; exact dNormal_map_le π₀ (QuotientGroup.mk'_surjective (N i₀)) M0pre
      have hM0top : M0pre = ⊤ := by
        by_contra hne
        have := (h3 (n i₀) (hn i₀).1 (G i₀) (hG i₀).1 (hG i₀).2 M0pre inferInstance).2.2.2.1 hne hex1
        omega
      have hM₀top : M₀ = ⊤ := by
        rw [← hmap, hM0top, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (N i₀))]
      rwa [← hM₀top]
    obtain ⟨F, hFnorm, hC_le, hCK_le⟩ := hH4_all.2.1 hex1 hQ0_d
    refine caseII_epi_finish hc₇a hc₈_ge hm'_ge2 hR hP hQ0_2 hQ0_leC
      hEpi A_RP hA_RP_surj hdA_le_m' hdN_bound F hFnorm ?_
    have hC_pos : 0 < Nat.card (Subgroup.centralizer (F : Set (Q i₀))) := Nat.card_pos
    have hK_pos : 0 < Nat.card (⁅F, (⊤ : Subgroup (Q i₀))⁆ : Subgroup (Q i₀)) := Nat.card_pos
    have hlogC : Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set (Q i₀))) : ℝ) ≤ (n i₀ : ℝ) / 4 := by
      have h1 := logb_pow_prod_le (p := 1) (q := 0) hC_pos hK_pos (by simpa using hC_le)
      simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero] at h1
      linarith
    have hlogCK : Real.logb 2 (Nat.card (⁅F, (⊤ : Subgroup (Q i₀))⁆ : Subgroup (Q i₀)) : ℝ) +
        1 * Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set (Q i₀))) : ℝ) ≤ (n i₀ : ℝ) / 2 := by
      have h1 := logb_pow_prod_le (p := 1) (q := 1) hK_pos hC_pos (by simpa using hCK_le)
      simp only [Nat.cast_one, one_mul] at h1
      linarith
    have hdA := hdA_bound_general 1 4 (by decide) (fun j hj Mk hMknorm hMkne => by
      by_cases hBadj : Bad (rest j)
      · have hle4 : 4 * dNormal (G (rest j)) ⊤ ≤ n (rest j) + 4 := hnoIIb (rest j) hBadj
        let πj := QuotientGroup.mk' (N (rest j))
        let E : Subgroup (G (rest j)) := Mk.comap πj
        haveI : E.Normal := Subgroup.Normal.comap hMknorm πj
        have hE_map : E.map πj = Mk :=
          Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (N (rest j))) Mk
        have hEne : E ≠ ⊤ := fun htop => hMkne (by
          rw [← hE_map, htop, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (N (rest j)))])
        have hdle : dNormal (G (i₀.succAbove j) ⧸ N (i₀.succAbove j)) Mk ≤ dNormal (G (i₀.succAbove j)) E := by
          rw [← hE_map]; exact dNormal_map_le πj (QuotientGroup.mk'_surjective (N (rest j))) E
        have h3b := (h3 (n (i₀.succAbove j)) (hn (i₀.succAbove j)).1 (G (i₀.succAbove j))
          (hG (i₀.succAbove j)).1 (hG (i₀.succAbove j)).2 E inferInstance).2.2.2.1 hEne hle4
        omega
      · have hQnonab : commutator (Q (rest j)) ≠ ⊥ := hJ_nonab j hj
        have h4le : 4 * dNormal (G (i₀.succAbove j) ⧸ N (i₀.succAbove j)) Mk ≤ n (i₀.succAbove j) := by
          by_contra hgt
          exact hBadj ⟨hQnonab, Mk, hMknorm, by dsimp only [Q, rest]; omega⟩
        omega)
    exact caseII_exp_ineq (1 / 4) 1 dJ dJc dP m' (n i₀) _ _ _ _
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm'R
      (logb_two_natCast_nonneg _) (logb_two_natCast_nonneg _) hlogC hdJ_div
      (by simpa using hdA) (by norm_num) hlogCK

private lemma caseII_hdN_bound
    {C t r s : ℕ}
    {n' : Fin (t + 1) → ℕ} (hn' : ∀ j, 2 ≤ n' j ∧ n' j < C)
    {G' : ∀ j : Fin (t + 1), Subgroup (Equiv.Perm (Fin (n' j)))}
    (hG' : ∀ j, IsPGroup 2 (G' j) ∧ MulAction.IsPretransitive (G' j) (Fin (n' j)))
    {N' : ∀ j : Fin (t + 1), Subgroup (G' j)} [∀ j, (N' j).Normal]
    (h3 : H3Aux)
    (IP : Finset (Fin (t + 1))) (J : Finset (Fin (t + 1)))
    (hJ_eq : ∀ j, j ∈ J ↔ j ∉ IP ∧ commutator (G' j ⧸ N' j) ≠ ⊥)
    (h4dJ : ∀ j ∈ J, 4 ∣ n' j)
    (eOrd : Fin (r + s) ≃ Fin (t + 1))
    {R_fam : Fin r → Type} [∀ i, Group (R_fam i)] [∀ i, Finite (R_fam i)]
    {P_fam : Fin s → Type} [∀ j, Group (P_fam j)] [∀ j, Finite (P_fam j)]
    (A_ord : Subgroup (∀ k : Fin (r + s), G' (eOrd k) ⧸ N' (eOrd k)))
    (hA_ord_sub : ∀ k : Fin (r + s), Function.Surjective (fun a : A_ord => a.1 k))
    (A_RP : Subgroup ((∀ i : Fin r, R_fam i) × (∀ j : Fin s, P_fam j)))
    (eRP_ord : A_RP ≃* A_ord)
    (hP_zero : ∀ (a_rp : A_RP) (k : Fin (r + s)), eOrd k ∈ IP → a_rp.1.2 = 1 → (eRP_ord a_rp).1 k = 1)
    (K : Subgroup A_RP) (hKnorm : K.Normal)
    (hKle : K ≤ commutator A_RP ⊓
      ((MonoidHom.snd (∀ i : Fin r, R_fam i) (∀ j : Fin s, P_fam j)).comp A_RP.subtype).ker) :
    dNormal A_RP K ≤ (∑ j ∈ J, n' j) / 4 := by
  classical
  let Q' : Fin (t + 1) → Type := fun j => G' j ⧸ N' j
  let K_ord : Subgroup A_ord := K.map eRP_ord.toMonoidHom
  haveI : K_ord.Normal := Subgroup.Normal.map hKnorm eRP_ord.toMonoidHom eRP_ord.surjective
  rw [← dNormal_congr eRP_ord K]
  let B : Fin (r + s) → ℕ := fun k => if eOrd k ∈ J then n' (eOrd k) / 4 else 0
  have hBsum : ∑ k : Fin (r + s), B k = (∑ j ∈ J, n' j) / 4 := by
    have h1 : ∑ k : Fin (r + s), B k = ∑ j : Fin (t + 1), if j ∈ J then n' j / 4 else 0 :=
      Equiv.sum_comp eOrd (fun j => if j ∈ J then n' j / 4 else 0)
    rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (· ∈ J) = J := by ext j; simp
    rw [hfilt]
    have hmul : 4 * (∑ j ∈ J, n' j / 4) = ∑ j ∈ J, n' j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j hj => Nat.mul_div_cancel' (h4dJ j hj))
    omega
  rw [← hBsum]
  apply dNormal_subdirect_le_sum (r + s) (fun k => Q' (eOrd k)) A_ord hA_ord_sub K_ord B
  intro k Mk hMknorm hMk
  by_cases hkJ : eOrd k ∈ J
  · simp only [B, if_pos hkJ]
    have hMk_comm : Mk ≤ commutator (Q' (eOrd k)) := by
      intro x hx
      obtain ⟨a_ord, haK, hax, _⟩ := (hMk x).mp hx
      obtain ⟨a_rp, ha_rpK, ha_eq⟩ := haK
      have ha_comm : a_rp ∈ commutator A_RP := (hKle ha_rpK).1
      have ha_ord_comm : a_ord ∈ commutator A_ord := by
        rw [← ha_eq]
        have : (commutator A_RP).map eRP_ord.toMonoidHom = commutator A_ord := by
          unfold commutator
          rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ eRP_ord.surjective]
        rw [← this]
        exact ⟨a_rp, ha_comm, rfl⟩
      let πk : A_ord →* Q' (eOrd k) :=
        { toFun := fun a => a.1 k, map_one' := rfl, map_mul' := fun _ _ => rfl }
      have hmap : (commutator A_ord).map πk = commutator (Q' (eOrd k)) := by
        unfold commutator
        rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ (hA_ord_sub k)]
      rw [← hax, ← hmap]
      exact ⟨a_ord, ha_ord_comm, rfl⟩
    let j := eOrd k
    let πj := QuotientGroup.mk' (N' j)
    let E : Subgroup (G' j) := Mk.comap πj ⊓ commutator (G' j)
    haveI : (Mk.comap πj).Normal := Subgroup.Normal.comap hMknorm πj
    haveI : E.Normal := Subgroup.normal_inf_normal _ _
    have hE_map : E.map πj = Mk := by
      apply le_antisymm
      · rintro _ ⟨g, ⟨hgM, _⟩, rfl⟩; exact hgM
      · intro q hq
        have hqc : q ∈ commutator (Q' j) := hMk_comm hq
        have hmc : (commutator (G' j)).map πj = commutator (Q' j) := by
          unfold commutator
          rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (N' j))]
        rw [← hmc] at hqc
        obtain ⟨g, hgcomm, hgq⟩ := hqc
        exact ⟨g, ⟨by change πj g ∈ Mk; rwa [hgq], hgcomm⟩, hgq⟩
    have hdle : dNormal (Q' (eOrd k)) Mk ≤ dNormal (G' j) E := by
      rw [← hE_map]; exact dNormal_map_le πj (QuotientGroup.mk'_surjective (N' j)) E
    have hH3 : 4 * dNormal (G' j) E ≤ n' (eOrd k) :=
      (h3 (n' j) (hn' j).1 (G' j) (hG' j).1 (hG' j).2 E inferInstance).2.2.2.2 inf_le_right
    omega
  · simp only [B, if_neg hkJ]
    have hMk_bot : Mk = ⊥ := by
      ext x
      simp only [Subgroup.mem_bot]
      constructor
      · intro hx
        obtain ⟨a_ord, haK, hax, _⟩ := (hMk x).mp hx
        obtain ⟨a_rp, ha_rpK, ha_eq⟩ := haK
        by_cases hkIP : eOrd k ∈ IP
        · have hkerP : a_rp.1.2 = 1 := (hKle ha_rpK).2
          have h1 : (eRP_ord a_rp).1 k = 1 := hP_zero a_rp k hkIP hkerP
          rw [← hax, ← ha_eq]
          exact h1
        · have hcomm_bot : commutator (Q' (eOrd k)) = ⊥ := by
            by_contra hne
            exact hkJ ((hJ_eq (eOrd k)).mpr ⟨hkIP, hne⟩)
          have ha_comm : a_rp ∈ commutator A_RP := (hKle ha_rpK).1
          have ha_ord_comm : a_ord ∈ commutator A_ord := by
            rw [← ha_eq]
            have : (commutator A_RP).map eRP_ord.toMonoidHom = commutator A_ord := by
              unfold commutator
              rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ eRP_ord.surjective]
            rw [← this]
            exact ⟨a_rp, ha_comm, rfl⟩
          let πk : A_ord →* Q' (eOrd k) :=
            { toFun := fun a => a.1 k, map_one' := rfl, map_mul' := fun _ _ => rfl }
          have hmap : (commutator A_ord).map πk = commutator (Q' (eOrd k)) := by
            unfold commutator
            rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ (hA_ord_sub k)]
          have hx_in : x ∈ commutator (Q' (eOrd k)) := by
            rw [← hax, ← hmap]; exact ⟨a_ord, ha_ord_comm, rfl⟩
          rw [hcomm_bot] at hx_in
          exact Subgroup.mem_bot.mp hx_in
      · intro hx; rw [hx]; exact Mk.one_mem
    rw [hMk_bot, dNormal_bot]

private lemma caseII_hdA_bound
    {C t r s : ℕ}
    {n' : Fin (t + 1) → ℕ} (hn' : ∀ j, 2 ≤ n' j ∧ n' j < C)
    {G' : ∀ j : Fin (t + 1), Subgroup (Equiv.Perm (Fin (n' j)))}
    (hG' : ∀ j, IsPGroup 2 (G' j) ∧ MulAction.IsPretransitive (G' j) (Fin (n' j)))
    {N' : ∀ j : Fin (t + 1), Subgroup (G' j)} [∀ j, (N' j).Normal]
    (h3 : H3Aux)
    (IP J Jc : Finset (Fin (t + 1)))
    (hnotJ : Finset.univ.filter (· ∉ J) = Jc ∪ IP)
    (hdisj_JcIP : Disjoint Jc IP)
    (eOrd : Fin (r + s) ≃ Fin (t + 1))
    (hJ_lt : ∀ k : Fin (r + s), eOrd k ∈ J → k.val < r)
    (A_ord : Subgroup (∀ k : Fin (r + s), G' (eOrd k) ⧸ N' (eOrd k)))
    (hA_ord_sub : ∀ k : Fin (r + s), Function.Surjective (fun a : A_ord => a.1 k))
    (hProper_IR : ∀ (k : Fin (r + s)), k.val < r →
      ∀ (Mk : Subgroup (G' (eOrd k) ⧸ N' (eOrd k))),
        (∀ x, x ∈ Mk ↔ ∃ a : A_ord, a.1 k = x ∧ ∀ l : Fin (r + s), k < l → a.1 l = 1) →
        Mk ≠ ⊤)
    (fNum fDen : ℕ) (hfDen : 0 < fDen)
    (hJbound : ∀ j ∈ J, ∀ (Mk : Subgroup (G' j ⧸ N' j)),
      Mk.Normal → Mk ≠ ⊤ → fDen * dNormal (G' j ⧸ N' j) Mk ≤ fNum * n' j) :
    (dNormal A_ord ⊤ : ℝ) ≤
      ((fNum : ℝ) / (fDen : ℝ)) * ((∑ j ∈ J, n' j : ℕ) : ℝ) +
        (((∑ j ∈ Jc, n' j : ℕ) : ℝ) + ((∑ j ∈ IP, n' j : ℕ) : ℝ)) / 2 := by
  classical
  let Q' : Fin (t + 1) → Type := fun j => G' j ⧸ N' j
  let B : Fin (r + s) → ℕ := fun k =>
    if eOrd k ∈ J then (fNum * n' (eOrd k)) / fDen else n' (eOrd k) / 2
  have hd_nat : dNormal A_ord ⊤ ≤ ∑ k : Fin (r + s), B k := by
    apply dNormal_subdirect_le_sum (r + s) (fun k => Q' (eOrd k)) A_ord hA_ord_sub ⊤ B
    intro k Mk hMknorm hMk
    by_cases hkJ : eOrd k ∈ J
    · simp only [B, if_pos hkJ]
      have hMk_ne : Mk ≠ ⊤ := hProper_IR k (hJ_lt k hkJ) Mk (fun x => by
        rw [hMk x]; simp only [Subgroup.mem_top, true_and]; exact Iff.rfl)
      have hJb : dNormal (Q' (eOrd k)) Mk * fDen ≤ fNum * n' (eOrd k) := by
        rw [mul_comm]; exact hJbound (eOrd k) hkJ Mk hMknorm hMk_ne
      exact (Nat.le_div_iff_mul_le hfDen).mpr hJb
    · simp only [B, if_neg hkJ]
      let j := eOrd k
      let πj := QuotientGroup.mk' (N' j)
      let E : Subgroup (G' j) := Mk.comap πj
      haveI : E.Normal := Subgroup.Normal.comap hMknorm πj
      have hE_map : E.map πj = Mk :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (N' j)) Mk
      have hdle : dNormal (Q' (eOrd k)) Mk ≤ dNormal (G' j) E := by
        rw [← hE_map]; exact dNormal_map_le πj (QuotientGroup.mk'_surjective (N' j)) E
      have hH3 : 2 * dNormal (G' j) E ≤ n' (eOrd k) :=
        (h3 (n' j) (hn' j).1 (G' j) (hG' j).1 (hG' j).2 E inferInstance).1
      omega
  have hcast : (dNormal A_ord ⊤ : ℝ) ≤ ∑ k : Fin (r + s), (B k : ℝ) := by exact_mod_cast hd_nat
  have hterm : ∀ k : Fin (r + s), (B k : ℝ) ≤
      if eOrd k ∈ J then ((fNum : ℝ) / (fDen : ℝ)) * (n' (eOrd k) : ℝ)
      else (n' (eOrd k) : ℝ) / 2 := by
    intro k
    by_cases hkJ : eOrd k ∈ J
    · simp only [B, if_pos hkJ]
      have hfDenR : (0 : ℝ) < (fDen : ℝ) := by exact_mod_cast hfDen
      have hdiv : (((fNum * n' (eOrd k)) / fDen : ℕ) : ℝ) * (fDen : ℝ) ≤
          (fNum : ℝ) * (n' (eOrd k) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (fNum * n' (eOrd k)) fDen
      rw [div_mul_eq_mul_div, le_div_iff₀ hfDenR]
      exact hdiv
    · simp only [B, if_neg hkJ]
      have hR : ((n' (eOrd k) / 2 : ℕ) : ℝ) * 2 ≤ (n' (eOrd k) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (n' (eOrd k)) 2
      linarith
  have hsum_le : ∑ k : Fin (r + s), (B k : ℝ) ≤
      ((fNum : ℝ) / (fDen : ℝ)) * ((∑ j ∈ J, n' j : ℕ) : ℝ) +
        (((∑ j ∈ Jc, n' j : ℕ) : ℝ) + ((∑ j ∈ IP, n' j : ℕ) : ℝ)) / 2 := by
    calc ∑ k : Fin (r + s), (B k : ℝ)
        ≤ ∑ k : Fin (r + s), (if eOrd k ∈ J then ((fNum : ℝ) / (fDen : ℝ)) * (n' (eOrd k) : ℝ)
            else (n' (eOrd k) : ℝ) / 2) := Finset.sum_le_sum (fun k _ => hterm k)
      _ = ∑ j : Fin (t + 1), (if j ∈ J then ((fNum : ℝ) / (fDen : ℝ)) * (n' j : ℝ)
            else (n' j : ℝ) / 2) :=
          Equiv.sum_comp eOrd (fun j => if j ∈ J then ((fNum : ℝ) / (fDen : ℝ)) * (n' j : ℝ) else (n' j : ℝ) / 2)
      _ = ((fNum : ℝ) / (fDen : ℝ)) * ((∑ j ∈ J, n' j : ℕ) : ℝ) +
            (((∑ j ∈ Jc, n' j : ℕ) : ℝ) + ((∑ j ∈ IP, n' j : ℕ) : ℝ)) / 2 := by
          rw [Finset.sum_ite]
          have hJfilt : Finset.univ.filter (· ∈ J) = J := by ext j; simp
          rw [hJfilt, hnotJ, Finset.sum_union hdisj_JcIP, ← Finset.mul_sum, ← Finset.sum_div,
            ← Finset.sum_div]
          push_cast
          ring
  exact hcast.trans hsum_le

private lemma sliceFiber_caseII_epi_bound
    {C : ℕ} {c₇a c₈ : ℝ} {c₆ : ℕ} (hc₇a : 1 ≤ c₇a)
    (hc₈_ge : Real.logb 2 c₇a + (c₆ : ℝ) ≤ c₈)
    (hEpi : ∀ (r s : ℕ) (R : Fin r → Type) [∀ i, Group (R i)] [∀ i, Finite (R i)]
      (P : Fin s → Type) [∀ j, Group (P j)] [∀ j, Finite (P j)]
      (Q : Type) [Group Q] [Finite Q],
      (∀ i, IsPGroup 2 (R i) ∧ Nat.card (R i) ≤ 2 ^ C) →
      (∀ j, IsPGroup 2 (P j) ∧ Nat.card (P j) ≤ 2 ^ C) →
      IsPGroup 2 Q → Nat.card Q ≤ 2 ^ C →
      ∀ (A : Subgroup ((∀ i : Fin r, R i) × (∀ j : Fin s, P j))),
        Function.Surjective (fun a : A => a.1.2) →
        ∀ (F : Subgroup Q), F.Normal →
        ∀ (dN : ℕ),
          (∀ (K : Subgroup A), K.Normal →
            K ≤ commutator A ⊓ ((MonoidHom.snd (∀ i : Fin r, R i) (∀ j : Fin s, P j)).comp A.subtype).ker →
            dNormal A K ≤ dN) →
          (Nat.card { φ : A →* Q // Function.Surjective φ } : ℝ) ≤
            c₇a * ((max 1 (dNormal A ⊤) : ℕ) : ℝ) ^ c₆ *
              ((Nat.card (Subgroup.centralizer (F : Set Q)) : ℝ) ^ (dNormal A ⊤)) *
              ((Nat.card (⁅F, (⊤ : Subgroup Q)⁆ : Subgroup Q) : ℝ) ^ dN))
    (h3 : H3Aux) (h4 : H4Aux)
    {t : ℕ} (n : Fin (t + 2) → ℕ) (hn : ∀ i, 2 ≤ n i ∧ n i < C)
    (G : ∀ i : Fin (t + 2), Subgroup (Equiv.Perm (Fin (n i))))
    (hG : ∀ i, IsPGroup 2 (G i) ∧ MulAction.IsPretransitive (G i) (Fin (n i)))
    (N : ∀ i : Fin (t + 2), Subgroup (G i)) [∀ i, (N i).Normal]
    (i₀ : Fin (t + 2))
    (hQ0_nonab : commutator (G i₀ ⧸ N i₀) ≠ ⊥)
    (M₀ : Subgroup (G i₀ ⧸ N i₀)) (hM₀norm : M₀.Normal)
    (hM₀d : n i₀ < 4 * dNormal (G i₀ ⧸ N i₀) M₀)
    (hCaseSel :
      (n i₀ = 8 ∧ n i₀ + 4 < 4 * dNormal (G i₀) ⊤) ∨
      (n i₀ + 4 < 4 * dNormal (G i₀) ⊤ ∧
        ∀ j : Fin (t + 2),
          (commutator (G j ⧸ N j) ≠ ⊥ ∧ ∃ M : Subgroup (G j ⧸ N j), M.Normal ∧ n j < 4 * dNormal (G j ⧸ N j) M) →
          ¬ (n j = 8 ∧ n j + 4 < 4 * dNormal (G j) ⊤)) ∨
      (4 * dNormal (G i₀) ⊤ ≤ n i₀ + 4 ∧
        ∀ j : Fin (t + 2),
          (commutator (G j ⧸ N j) ≠ ⊥ ∧ ∃ M : Subgroup (G j ⧸ N j), M.Normal ∧ n j < 4 * dNormal (G j ⧸ N j) M) →
          4 * dNormal (G j) ⊤ ≤ n j + 4))
    (A : Subgroup (∀ j : Fin (t + 1), G (i₀.succAbove j) ⧸ N (i₀.succAbove j)))
    (hA_sub : ∀ j : Fin (t + 1), Function.Surjective (fun a : A => a.1 j)) :
    (Nat.card { φ : A →* (G i₀ ⧸ N i₀) // Function.Surjective φ } : ℝ) ≤
      (2 : ℝ) ^ (c₈ * Real.logb 2 ((∑ j : Fin (t + 1), n (i₀.succAbove j) : ℕ) : ℝ) +
        ((n i₀ : ℝ) * ((∑ j : Fin (t + 1), n (i₀.succAbove j) : ℕ) : ℝ)) / 8) := by
  classical
  let rest := fun j : Fin (t + 1) => i₀.succAbove j
  let n' : Fin (t + 1) → ℕ := fun j => n (rest j)
  let G' : ∀ j : Fin (t + 1), Subgroup (Equiv.Perm (Fin (n' j))) := fun j => G (rest j)
  let N' : ∀ j : Fin (t + 1), Subgroup (G' j) := fun j => N (rest j)
  let Q : Fin (t + 2) → Type := fun i => G i ⧸ N i
  let Q' : Fin (t + 1) → Type := fun j => Q (rest j)
  let m' : ℕ := ∑ j : Fin (t + 1), n' j
  let Bad (i : Fin (t + 2)) : Prop :=
    commutator (Q i) ≠ ⊥ ∧ ∃ M : Subgroup (Q i), M.Normal ∧ n i < 4 * dNormal (Q i) M
  have hQ_2 : ∀ i : Fin (t + 2), IsPGroup 2 (Q i) := fun i => isPGroup_quotient (hG i).1 (N i)
  have hQ_card_le : ∀ i : Fin (t + 2), Nat.card (Q i) ≤ 2 ^ (n i) := fun i =>
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (N i))).trans
      (perm_two_group_card_le (n i) (G i) (hG i).1)
  obtain ⟨hn0_ge4, hn0_dvd4⟩ :=
    four_dvd_of_nonabelian_trans2 (hn i₀).1 (G i₀) (hG i₀).1 (hG i₀).2 (N i₀) hQ0_nonab
  have hG0_exc : n i₀ < 4 * dNormal (G i₀) ⊤ := by
    let π₀ := QuotientGroup.mk' (N i₀)
    let M0pre : Subgroup (G i₀) := M₀.comap π₀
    haveI : M0pre.Normal := Subgroup.Normal.comap hM₀norm π₀
    have hmap : M0pre.map π₀ = M₀ :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (N i₀)) M₀
    have hdle : dNormal (G i₀ ⧸ N i₀) M₀ ≤ dNormal (G i₀) M0pre := by
      rw [← hmap]; exact dNormal_map_le π₀ (QuotientGroup.mk'_surjective (N i₀)) M0pre
    by_contra hle
    have hle4 : 4 * dNormal (G i₀) ⊤ ≤ n i₀ + 4 := by omega
    by_cases htop : M0pre = ⊤
    · rw [htop] at hdle; omega
    · have := (h3 (n i₀) (hn i₀).1 (G i₀) (hG i₀).1 (hG i₀).2 M0pre inferInstance).2.2.2.1 htop hle4
      omega
  have hm'_ge2 : 2 ≤ m' := by
    have h0 : 2 ≤ n' 0 := (hn (rest 0)).1
    have hle : n' 0 ≤ m' := Finset.single_le_sum (f := n') (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    omega
  -- Pick a maximal projecting subset IP ⊆ Fin (t + 1) for A
  let ProjSets : Finset (Finset (Fin (t + 1))) :=
    Finset.univ.filter (fun I => Function.Surjective (fun a : A => fun j : I => a.1 j.1))
  have hemp_mem : (∅ : Finset (Fin (t + 1))) ∈ ProjSets := by
    simp only [ProjSets, Finset.mem_filter, Finset.mem_univ, true_and]
    intro f
    exact ⟨1, funext fun j => (Finset.notMem_empty j.1 j.2).elim⟩
  obtain ⟨IP, hIP_mem, hIP_max⟩ :=
    Finset.exists_max_image ProjSets Finset.card ⟨∅, hemp_mem⟩
  have hIP_surj : Function.Surjective (fun a : A => fun j : IP => a.1 j.1) :=
    (Finset.mem_filter.mp hIP_mem).2
  let IR : Finset (Fin (t + 1)) := IPᶜ
  let r : ℕ := IR.card
  let s : ℕ := IP.card
  have hIR_compl : IRᶜ = IP := compl_compl IP
  let eR : Fin r ≃ IR := IR.equivFin.symm
  let eP : Fin s ≃ IP := IP.equivFin.symm
  let eOrd : Fin (r + s) ≃ Fin (t + 1) :=
    ordEquivDisj IR IP (fun j => Finset.mem_compl)
  let R_fam (i : Fin r) : Type := Q' (eR i).1
  let P_fam (j : Fin s) : Type := Q' (eP j).1
  let ordEquiv : (∀ j : Fin (t + 1), Q' j) ≃* (∀ k : Fin (r + s), Q' (eOrd k)) :=
    piReindex eOrd Q'
  let splitEquiv : (∀ j : Fin (t + 1), Q' j) ≃*
      ((∀ i : Fin r, R_fam i) × (∀ j : Fin s, P_fam j)) :=
    piSplitDisj IR IP (fun j => Finset.mem_compl) Q'
  let A_ord : Subgroup (∀ k : Fin (r + s), Q' (eOrd k)) := A.map ordEquiv.toMonoidHom
  let A_RP : Subgroup ((∀ i : Fin r, R_fam i) × (∀ j : Fin s, P_fam j)) :=
    A.map splitEquiv.toMonoidHom
  let hA_ord_equiv : A ≃* A_ord := A.equivMapOfInjective ordEquiv.toMonoidHom ordEquiv.injective
  let hA_equiv : A ≃* A_RP := A.equivMapOfInjective splitEquiv.toMonoidHom splitEquiv.injective
  have hA_ord_sub : ∀ k : Fin (r + s), Function.Surjective (fun a : A_ord => a.1 k) := by
    intro k q
    obtain ⟨a, ha⟩ := hA_sub (eOrd k) q
    exact ⟨hA_ord_equiv a, ha⟩
  have hA_RP_surj : Function.Surjective (fun a : A_RP => a.1.2) := by
    intro p
    let pIP : ∀ j : IP, Q' j.1 := fun j =>
      (congrArg Subtype.val (eP.apply_symm_apply j)) ▸ (p (eP.symm j) : Q' (eP (eP.symm j)).1)
    obtain ⟨a, ha⟩ := hIP_surj pIP
    refine ⟨hA_equiv a, ?_⟩
    funext j
    have ha' : a.1 (eP j).1 = pIP (eP j) := congrFun ha (eP j)
    have hval : (hA_equiv a).1.2 j = a.1 (eP j).1 := rfl
    change (hA_equiv a).1.2 j = p j
    rw [hval, ha']
    dsimp only [pIP]
    have h1 := eP.symm_apply_apply j
    have h2 : ∀ (j' : Fin s) (hj : j' = j) (heq : (eP j').1 = (eP j).1),
        (heq ▸ (p j' : Q' (eP j').1) : Q' (eP j).1) = p j := by rintro _ rfl _; rfl
    exact h2 (eP.symm (eP j)) h1 (congrArg Subtype.val (eP.apply_symm_apply (eP j)))
  have hProper_IR : ∀ (k : Fin (r + s)), k.val < r →
      ∀ (Mk : Subgroup (Q' (eOrd k))),
        (∀ x, x ∈ Mk ↔ ∃ a : A_ord, a.1 k = x ∧ ∀ l : Fin (r + s), k < l → a.1 l = 1) →
        Mk ≠ ⊤ := by
    intro k hk Mk hMk htop
    have hk_IR : eOrd k ∈ IR := by
      dsimp only [eOrd, ordEquivDisj]
      have hfin : finSumFinEquiv.symm k = Sum.inl ⟨k.val, hk⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_left]
      rw [Equiv.trans_apply, Equiv.trans_apply, hfin]
      exact (IR.equivFin.symm ⟨k.val, hk⟩).2
    have hk_notIP : eOrd k ∉ IP := by simpa [IR] using hk_IR
    let IP' := insert (eOrd k) IP
    have hIP'_surj : Function.Surjective (fun a : A => fun j : IP' => a.1 j.1) := by
      intro target
      obtain ⟨a₁, ha₁⟩ := hIP_surj (fun j => target ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
      let x : Q' (eOrd k) := target ⟨eOrd k, Finset.mem_insert_self _ _⟩ * (a₁.1 (eOrd k))⁻¹
      have hxMk : x ∈ Mk := htop ▸ Subgroup.mem_top x
      obtain ⟨a₂ord, ha₂k, ha₂tail⟩ := (hMk x).mp hxMk
      let a₂ : A := hA_ord_equiv.symm a₂ord
      have ha₂_eq : ∀ l : Fin (r + s), a₂.1 (eOrd l) = a₂ord.1 l := fun l => by
        have := congrFun (congrArg Subtype.val (hA_ord_equiv.apply_symm_apply a₂ord)) l
        exact this
      refine ⟨a₂ * a₁, ?_⟩
      funext ⟨j, hj⟩
      by_cases hjk : j = eOrd k
      · subst hjk
        change a₂.1 (eOrd k) * a₁.1 (eOrd k) = target ⟨eOrd k, hj⟩
        rw [ha₂_eq k, ha₂k]
        simp [x]
      · have hjIP : j ∈ IP := (Finset.mem_insert.mp hj).resolve_left hjk
        change a₂.1 j * a₁.1 j = target ⟨j, hj⟩
        have hl_gt : k < eOrd.symm j := by
          have hge : r ≤ (eOrd.symm j).val := by
            by_contra hlt
            have hlt' : (eOrd.symm j).val < r := by omega
            have hjIR : j ∈ IR := by
              let k' := eOrd.symm j
              have hk'eq : eOrd k' = j := eOrd.apply_symm_apply j
              rw [← hk'eq]
              have hfin : finSumFinEquiv.symm k' = Sum.inl ⟨k'.val, hlt'⟩ := by
                apply finSumFinEquiv.injective
                simp [finSumFinEquiv_apply_left]
              dsimp only [eOrd, ordEquivDisj]
              rw [Equiv.trans_apply, Equiv.trans_apply, hfin]
              exact (IR.equivFin.symm ⟨k'.val, hlt'⟩).2
            exact (by simpa [IR] using hjIR : j ∉ IP) hjIP
          exact Fin.lt_def.mpr (lt_of_lt_of_le hk hge)
        have h2_1 : a₂.1 j = 1 := by
          have h1 := ha₂_eq (eOrd.symm j)
          rw [ha₂tail (eOrd.symm j) hl_gt] at h1
          have happ := eOrd.apply_symm_apply j
          have hgen : ∀ (j' : Fin (t + 1)) (h : j' = j), a₂.1 j' = 1 → a₂.1 j = 1 := by
            rintro _ rfl h'; exact h'
          exact hgen (eOrd (eOrd.symm j)) happ h1
        rw [h2_1, one_mul]
        exact congrFun ha₁ ⟨j, hjIP⟩
    have hIP'_mem : IP' ∈ ProjSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIP'_surj⟩
    have hcard_le := hIP_max IP' hIP'_mem
    rw [Finset.card_insert_of_notMem hk_notIP] at hcard_le
    omega
  let J : Finset (Fin (t + 1)) := IR.filter (fun j => commutator (Q' j) ≠ ⊥)
  let Jc : Finset (Fin (t + 1)) := IR.filter (fun j => commutator (Q' j) = ⊥)
  let dJ : ℕ := ∑ j ∈ J, n' j
  let dJc : ℕ := ∑ j ∈ Jc, n' j
  let dP : ℕ := ∑ j ∈ IP, n' j
  have hsum_parts : dJ + dJc + dP = m' := by
    have h1 : dJc + dJ = ∑ j ∈ IR, n' j :=
      Finset.sum_filter_add_sum_filter_not IR (fun j => commutator (Q' j) = ⊥) n'
    have h2 : (∑ j ∈ IR, n' j) + dP = m' := by
      dsimp only [dP, IR, m']
      rw [add_comm, Finset.sum_add_sum_compl]
    omega
  have h4dJ : ∀ j ∈ J, 4 ∣ n' j := fun j hj =>
    (four_dvd_of_nonabelian_trans2 (hn (rest j)).1 (G' j) (hG (rest j)).1 (hG (rest j)).2
      (N' j) (Finset.mem_filter.mp hj).2).2
  let eRP_ord : A_RP ≃* A_ord := hA_equiv.symm.trans hA_ord_equiv
  have hdN_bound : ∀ (K : Subgroup A_RP), K.Normal →
      K ≤ commutator A_RP ⊓
        ((MonoidHom.snd (∀ i : Fin r, R_fam i) (∀ j : Fin s, P_fam j)).comp A_RP.subtype).ker →
      dNormal A_RP K ≤ dJ / 4 := by
    intro K hKnorm hKle
    refine caseII_hdN_bound (r := r) (s := s) (n' := n') (G' := G') (N' := N')
      (R_fam := R_fam) (P_fam := P_fam)
      (fun j => hn (rest j)) (fun j => hG (rest j)) h3 IP J
      (fun j => by simp only [J, IR, Finset.mem_filter, Finset.mem_compl]; exact Iff.rfl) h4dJ eOrd
      A_ord hA_ord_sub A_RP eRP_ord (fun a_rp k hkIP hkerP => ?_) K hKnorm hKle
    let a_orig : A := hA_equiv.symm a_rp
    have ha_rp_eq : hA_equiv a_orig = a_rp := hA_equiv.apply_symm_apply a_rp
    have h1 : (eRP_ord a_rp).1 k = a_orig.1 (eOrd k) := rfl
    have h2 : a_rp.1.2 (eP.symm ⟨eOrd k, hkIP⟩) = a_orig.1 (eP (eP.symm ⟨eOrd k, hkIP⟩)).1 := by
      rw [← ha_rp_eq]; rfl
    have h3' : a_orig.1 (eP (eP.symm ⟨eOrd k, hkIP⟩)).1 = 1 := by
      rw [← h2, hkerP]; rfl
    have h4' : (eP (eP.symm ⟨eOrd k, hkIP⟩)).1 = eOrd k :=
      congrArg Subtype.val (eP.apply_symm_apply ⟨eOrd k, hkIP⟩)
    have hgen : ∀ (j' : Fin (t + 1)) (h : j' = eOrd k), a_orig.1 j' = 1 → a_orig.1 (eOrd k) = 1 := by
      rintro _ rfl h'; exact h'
    rw [h1]
    exact hgen _ h4' h3'
  have hdA_bound_general : ∀ (fNum fDen : ℕ), 0 < fDen →
      (∀ j ∈ J, ∀ (Mk : Subgroup (Q' j)), Mk.Normal → Mk ≠ ⊤ → fDen * dNormal (Q' j) Mk ≤ fNum * n' j) →
      (dNormal A_RP ⊤ : ℝ) ≤ ((fNum : ℝ) / (fDen : ℝ)) * (dJ : ℝ) + ((dJc : ℝ) + (dP : ℝ)) / 2 := by
    intro fNum fDen hfDen hJbound
    have hdEq : dNormal A_RP ⊤ = dNormal A_ord ⊤ := by
      have htop : (⊤ : Subgroup A_RP).map eRP_ord.toMonoidHom = ⊤ :=
        Subgroup.map_top_of_surjective _ eRP_ord.surjective
      rw [← htop, dNormal_congr eRP_ord ⊤]
    rw [hdEq]
    have hnotJ : Finset.univ.filter (· ∉ J) = Jc ∪ IP := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        J, Jc, IR, Finset.mem_compl]
      tauto
    have hdisj_JcIP : Disjoint Jc IP := by
      rw [Finset.disjoint_left]
      intro j hjJc hjIP
      have hjIR : j ∈ IR := (Finset.mem_filter.mp hjJc).1
      exact (by simpa [IR] using hjIR : j ∉ IP) hjIP
    have hJ_lt : ∀ k : Fin (r + s), eOrd k ∈ J → k.val < r := by
      intro k hkJ
      have hjIR : eOrd k ∈ IR := (Finset.mem_filter.mp hkJ).1
      by_contra hge
      have hge' : r ≤ k.val := by omega
      have hfin : finSumFinEquiv.symm k = Sum.inr ⟨k.val - r, by omega⟩ := by
        apply finSumFinEquiv.injective
        simp [finSumFinEquiv_apply_right, Nat.add_sub_of_le hge']
      have hjIP : eOrd k ∈ IP := by
        dsimp only [eOrd, ordEquivDisj]
        rw [Equiv.trans_apply, Equiv.trans_apply, hfin]
        exact (IP.equivFin.symm ⟨k.val - r, by omega⟩).2
      exact (by simpa [IR] using hjIR : eOrd k ∉ IP) hjIP
    exact caseII_hdA_bound (r := r) (s := s) (n' := n') (G' := G') (N' := N')
      (fun j => hn (rest j)) (fun j => hG (rest j)) h3 IP J Jc
      hnotJ hdisj_JcIP eOrd hJ_lt A_ord hA_ord_sub hProper_IR fNum fDen hfDen hJbound
  have hdA_le_m' : max 1 (dNormal A_RP ⊤) ≤ m' := by
    have h1 := hdA_bound_general 1 2 (by decide) (fun j _ Mk hMknorm _ => by
      let πj := QuotientGroup.mk' (N' j)
      let E : Subgroup (G' j) := Mk.comap πj
      haveI : E.Normal := Subgroup.Normal.comap hMknorm πj
      have hE_map : E.map πj = Mk :=
        Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (N' j)) Mk
      have hdle : dNormal (Q' j) Mk ≤ dNormal (G' j) E := by
        rw [← hE_map]; exact dNormal_map_le πj (QuotientGroup.mk'_surjective (N' j)) E
      have := (h3 (n' j) (hn (rest j)).1 (G' j) (hG (rest j)).1 (hG (rest j)).2 E inferInstance).1
      omega)
    have hdA_le : (dNormal A_RP ⊤ : ℝ) ≤ (m' : ℝ) := by
      have hm'R : (dJ : ℝ) + (dJc : ℝ) + (dP : ℝ) = (m' : ℝ) := by exact_mod_cast hsum_parts
      linarith [Nat.cast_nonneg (α := ℝ) m']
    have hdA_nat : dNormal A_RP ⊤ ≤ m' := by exact_mod_cast hdA_le
    exact max_le (by omega) hdA_nat
  have hQ0_leC : Nat.card (Q i₀) ≤ 2 ^ C :=
    (hQ_card_le i₀).trans (Nat.pow_le_pow_right (by decide) (hn i₀).2.le)
  have hR_cond : ∀ i : Fin r, IsPGroup 2 (R_fam i) ∧ Nat.card (R_fam i) ≤ 2 ^ C := fun i =>
    ⟨hQ_2 (rest (eR i).1), (hQ_card_le (rest (eR i).1)).trans
      (Nat.pow_le_pow_right (by decide) (hn (rest (eR i).1)).2.le)⟩
  have hP_cond : ∀ j : Fin s, IsPGroup 2 (P_fam j) ∧ Nat.card (P_fam j) ≤ 2 ^ C := fun j =>
    ⟨hQ_2 (rest (eP j).1), (hQ_card_le (rest (eP j).1)).trans
      (Nat.pow_le_pow_right (by decide) (hn (rest (eP j).1)).2.le)⟩
  have hEpi_bound : (Nat.card { φ : A_RP →* Q i₀ // Function.Surjective φ } : ℝ) ≤
      (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ) + ((n i₀ : ℝ) * (m' : ℝ)) / 8) :=
    sliceFiber_caseII_choose_F hc₇a hc₈_ge hm'_ge2 hn hG i₀ hn0_ge4 hn0_dvd4 hQ0_nonab
      hG0_exc M₀ hM₀norm hM₀d hCaseSel hR_cond hP_cond (hQ_2 i₀) hQ0_leC hEpi h3 h4
      A_RP hA_RP_surj J (fun j hj => (Finset.mem_filter.mp hj).2)
      dJ dJc dP hsum_parts hdA_le_m' hdN_bound hdA_bound_general
  have hEpi_eq : Nat.card { φ : A →* Q i₀ // Function.Surjective φ } =
      Nat.card { φ : A_RP →* Q i₀ // Function.Surjective φ } :=
    Nat.card_congr
      { toFun := fun ⟨φ, hφ⟩ => ⟨φ.comp hA_equiv.symm.toMonoidHom, hφ.comp hA_equiv.symm.surjective⟩
        invFun := fun ⟨ψ, hψ⟩ => ⟨ψ.comp hA_equiv.toMonoidHom, hψ.comp hA_equiv.surjective⟩
        left_inv := fun ⟨φ, _⟩ => Subtype.ext (by ext x; simp)
        right_inv := fun ⟨ψ, _⟩ => Subtype.ext (by ext x; simp) }
  rw [hEpi_eq]
  exact hEpi_bound

private lemma sliceFiber_caseII_lset_bound
    {C t : ℕ} {c₈ : ℝ}
    (ih : ∀ (n : Fin (t + 1) → ℕ), (∀ i, 2 ≤ n i ∧ n i < C) →
      ∀ (G : ∀ i : Fin (t + 1), Subgroup (Equiv.Perm (Fin (n i)))),
        (∀ i, IsPGroup 2 (G i) ∧ MulAction.IsPretransitive (G i) (Fin (n i))) →
        ∀ (N : ∀ i : Fin (t + 1), Subgroup (G i)) (hN : ∀ i, (N i).Normal),
          (Nat.card (SliceFiber G N) : ℝ) ≤
            (2 : ℝ) ^ (((∑ i : Fin (t + 1), n i : ℕ) : ℝ) ^ 2 / 16 +
              c₈ * ((∑ i : Fin (t + 1), n i : ℕ) : ℝ) * Real.logb 2 ((∑ i : Fin (t + 1), n i : ℕ) : ℝ)) *
            (∏ i : Fin (t + 1), (letI : (N i).Normal := hN i
              (Nat.card (NormChain (G i ⧸ N i) (t + 1)) : ℝ))))
    (n' : Fin (t + 1) → ℕ) (hn' : ∀ j, 2 ≤ n' j ∧ n' j < C)
    (G' : ∀ j : Fin (t + 1), Subgroup (Equiv.Perm (Fin (n' j))))
    (hG' : ∀ j, IsPGroup 2 (G' j) ∧ MulAction.IsPretransitive (G' j) (Fin (n' j)))
    (N' : ∀ j : Fin (t + 1), Subgroup (G' j)) [∀ j, (N' j).Normal] :
    (Nat.card { L : Subgroup (∀ j : Fin (t + 1), G' j) //
      (∀ j, Function.Surjective (fun l : L => l.1 j)) ∧
      ∀ j (x : G' j), x ∈ N' j → ∃ l ∈ L, l j = x ∧ ∀ k : Fin (t + 1), k ≠ j → l k = 1 } : ℝ) ≤
      (2 : ℝ) ^ (((∑ j : Fin (t + 1), n' j : ℕ) : ℝ) ^ 2 / 16 +
        c₈ * ((∑ j : Fin (t + 1), n' j : ℕ) : ℝ) * Real.logb 2 ((∑ j : Fin (t + 1), n' j : ℕ) : ℝ)) *
      (∏ j : Fin (t + 1), (Nat.card (NormChain (G' j ⧸ N' j) (t + 2)) : ℝ)) := by
  classical
  let Q' : Fin (t + 1) → Type := fun j => G' j ⧸ N' j
  let m' : ℕ := ∑ j : Fin (t + 1), n' j
  let LSet := { L : Subgroup (∀ j : Fin (t + 1), G' j) //
    (∀ j, Function.Surjective (fun l : L => l.1 j)) ∧
    ∀ j (x : G' j), x ∈ N' j → ∃ l ∈ L, l j = x ∧ ∀ k : Fin (t + 1), k ≠ j → l k = 1 }
  let MChoice := ∀ j : Fin (t + 1), NormSub (Q' j)
  haveI : ∀ j : Fin (t + 1), Finite (NormSub (Q' j)) := fun _ => finite_normSub
  let _ : ∀ j : Fin (t + 1), Fintype (NormSub (Q' j)) := fun _ => Fintype.ofFinite _
  let toSlice (L : LSet) (j : Fin (t + 1)) : Subgroup (G' j) :=
    { carrier := { x : G' j | ∃ l ∈ L.1, l j = x ∧ ∀ k : Fin (t + 1), k ≠ j → l k = 1 }
      one_mem' := ⟨1, L.1.one_mem, rfl, fun _ _ => rfl⟩
      mul_mem' := by
        rintro _ _ ⟨l₁, hl₁, rfl, h₁⟩ ⟨l₂, hl₂, rfl, h₂⟩
        exact ⟨l₁ * l₂, L.1.mul_mem hl₁ hl₂, rfl, fun k hk => by simp [h₁ k hk, h₂ k hk]⟩
      inv_mem' := by
        rintro _ ⟨l, hl, rfl, h₁⟩
        exact ⟨l⁻¹, L.1.inv_mem hl, rfl, fun k hk => by simp [h₁ k hk]⟩ }
  have htoSlice_norm : ∀ (L : LSet) (j : Fin (t + 1)), (toSlice L j).Normal := by
    intro L j
    refine ⟨?_⟩
    rintro x ⟨l, hl, rfl, h₁⟩ a
    obtain ⟨⟨g, hgL⟩, hgj⟩ := L.2.1 j a
    dsimp only at hgj
    refine ⟨g * l * g⁻¹, L.1.mul_mem (L.1.mul_mem hgL hl) (L.1.inv_mem hgL), ?_, ?_⟩
    · change g j * l j * (g j)⁻¹ = a * l j * a⁻¹; rw [hgj]
    · intro k hk; change g k * l k * (g k)⁻¹ = 1; rw [h₁ k hk, mul_one, mul_inv_cancel]
  have htoSlice_ge : ∀ (L : LSet) (j : Fin (t + 1)), N' j ≤ toSlice L j :=
    fun L j x hx => L.2.2 j x hx
  let liftM (M : MChoice) (j : Fin (t + 1)) : Subgroup (G' j) :=
    (M j).1.comap (QuotientGroup.mk' (N' j))
  have hliftM_norm : ∀ (M : MChoice) (j : Fin (t + 1)), (liftM M j).Normal := fun M j =>
    Subgroup.Normal.comap (M j).2 (QuotientGroup.mk' (N' j))
  let classify : LSet → Σ M : MChoice, SliceFiber G' (liftM M) := fun L =>
    let M : MChoice := fun j =>
      ⟨(toSlice L j).map (QuotientGroup.mk' (N' j)),
        Subgroup.Normal.map (htoSlice_norm L j) _ (QuotientGroup.mk'_surjective (N' j))⟩
    ⟨M, ⟨L.1, L.2.1, fun j x => by
      have hEq : liftM M j = toSlice L j := by
        dsimp only [liftM, M]
        exact Subgroup.comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact htoSlice_ge L j)
      rw [hEq]; rfl⟩⟩
  have hcl_inj : Function.Injective classify := fun L₁ L₂ heq =>
    Subtype.ext (congrArg (fun p : Σ M : MChoice, SliceFiber G' (liftM M) => p.2.1) heq)
  haveI : Finite (Subgroup (∀ j : Fin (t + 1), G' j)) := finite_subgroup
  have hLcard_nat : Nat.card LSet ≤ ∑ M : MChoice, Nat.card (SliceFiber G' (liftM M)) := by
    rw [← Nat.card_sigma]
    exact Nat.card_le_card_of_injective classify hcl_inj
  have hLcard_R : (Nat.card LSet : ℝ) ≤ ∑ M : MChoice, (Nat.card (SliceFiber G' (liftM M)) : ℝ) := by
    exact_mod_cast hLcard_nat
  have hquot_chain : ∀ (M : MChoice) (j : Fin (t + 1)),
      letI : (liftM M j).Normal := hliftM_norm M j
      letI : (M j).1.Normal := (M j).2
      Nat.card (NormChain (G' j ⧸ liftM M j) (t + 1)) =
        Nat.card (NormChain (Q' j ⧸ (M j).1) (t + 1)) := by
    intro M j
    letI : (liftM M j).Normal := hliftM_norm M j
    letI : (M j).1.Normal := (M j).2
    let φ : G' j →* (Q' j ⧸ (M j).1) :=
      (QuotientGroup.mk' (M j).1).comp (QuotientGroup.mk' (N' j))
    have hφ_surj : Function.Surjective φ :=
      (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
    have hφ_ker : φ.ker = liftM M j := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
      change QuotientGroup.mk (QuotientGroup.mk' (N' j) x) = (1 : Q' j ⧸ (M j).1) ↔ _
      rw [QuotientGroup.eq_one_iff]
      rfl
    let e : (G' j ⧸ liftM M j) ≃* (Q' j ⧸ (M j).1) :=
      (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
    exact Nat.card_congr
      { toFun := fun ⟨f, hfn, hfm⟩ => ⟨fun k => (f k).map e.toMonoidHom,
          ⟨fun k => Subgroup.Normal.map (hfn k) e.toMonoidHom e.surjective,
           fun a b hab => Subgroup.map_mono (hfm hab)⟩⟩
        invFun := fun ⟨f, hfn, hfm⟩ => ⟨fun k => (f k).map e.symm.toMonoidHom,
          ⟨fun k => Subgroup.Normal.map (hfn k) e.symm.toMonoidHom e.symm.surjective,
           fun a b hab => Subgroup.map_mono (hfm hab)⟩⟩
        left_inv := fun ⟨f, _, _⟩ => Subtype.ext (funext fun k => by ext x; simp [Subgroup.mem_map])
        right_inv := fun ⟨f, _, _⟩ => Subtype.ext (funext fun k => by ext x; simp [Subgroup.mem_map]) }
  calc (Nat.card LSet : ℝ)
      ≤ ∑ M : MChoice, (Nat.card (SliceFiber G' (liftM M)) : ℝ) := hLcard_R
    _ ≤ ∑ M : MChoice,
          (2 : ℝ) ^ (((m' : ℝ) ^ 2) / 16 + c₈ * (m' : ℝ) * Real.logb 2 (m' : ℝ)) *
          (∏ j : Fin (t + 1), (letI : (M j).1.Normal := (M j).2
            (Nat.card (NormChain (Q' j ⧸ (M j).1) (t + 1)) : ℝ))) := by
        apply Finset.sum_le_sum
        intro M _
        have hih := ih n' hn' G' hG' (liftM M) (hliftM_norm M)
        refine hih.trans (le_of_eq ?_)
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        exact_mod_cast hquot_chain M j
    _ = (2 : ℝ) ^ (((m' : ℝ) ^ 2) / 16 + c₈ * (m' : ℝ) * Real.logb 2 (m' : ℝ)) *
          ∑ M : MChoice, ∏ j : Fin (t + 1), (letI : (M j).1.Normal := (M j).2
            (Nat.card (NormChain (Q' j ⧸ (M j).1) (t + 1)) : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = (2 : ℝ) ^ (((m' : ℝ) ^ 2) / 16 + c₈ * (m' : ℝ) * Real.logb 2 (m' : ℝ)) *
          ∏ j : Fin (t + 1), ∑ Mj : NormSub (Q' j), (letI : Mj.1.Normal := Mj.2
            (Nat.card (NormChain (Q' j ⧸ Mj.1) (t + 1)) : ℝ)) := by
        congr 1
        exact (Fintype.prod_sum (fun (j : Fin (t + 1)) (Mj : NormSub (Q' j)) =>
          (letI : Mj.1.Normal := Mj.2; (Nat.card (NormChain (Q' j ⧸ Mj.1) (t + 1)) : ℝ)))).symm
    _ = (2 : ℝ) ^ (((m' : ℝ) ^ 2) / 16 + c₈ * (m' : ℝ) * Real.logb 2 (m' : ℝ)) *
          ∏ j : Fin (t + 1), (Nat.card (NormChain (Q' j) (t + 2)) : ℝ) := by
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        exact_mod_cast sum_normChain_quotient (Q' j) (t + 1)

private lemma sliceFiber_inductive_bound
    (h1 : H1Aux) (h2 : H2Aux) (h3 : H3Aux) (h4 : H4Aux) (C : ℕ) :
    ∃ c₈ : ℝ, 0 ≤ c₈ ∧
      ∀ (t : ℕ) (n : Fin t → ℕ), (∀ i, 2 ≤ n i ∧ n i < C) →
        ∀ (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))),
          (∀ i, IsPGroup 2 (G i) ∧ MulAction.IsPretransitive (G i) (Fin (n i))) →
          ∀ (N : ∀ i : Fin t, Subgroup (G i)) (hN : ∀ i, (N i).Normal),
            (Nat.card (SliceFiber G N) : ℝ) ≤
              (2 : ℝ) ^ (((∑ i : Fin t, n i : ℕ) : ℝ) ^ 2 / 16 +
                c₈ * ((∑ i : Fin t, n i : ℕ) : ℝ) * Real.logb 2 ((∑ i : Fin t, n i : ℕ) : ℝ)) *
              (∏ i : Fin t, (letI : (N i).Normal := hN i
                (Nat.card (NormChain (G i ⧸ N i) t) : ℝ))) := by
  classical
  obtain ⟨c₇, hc₇, hInit⟩ := h1 C
  obtain ⟨c₇a, c₆, hc₇a, hEpi⟩ := h2 C
  let c₈ : ℝ := c₇ + 2 + Real.logb 2 c₇a + (c₆ : ℝ)
  have hlog_c7a : 0 ≤ Real.logb 2 c₇a := Real.logb_nonneg (by norm_num) hc₇a
  have hc₈ : 0 ≤ c₈ := by dsimp only [c₈]; positivity
  refine ⟨c₈, hc₈, ?_⟩
  intro t
  induction t with
  | zero =>
    intro n _ G _ N _
    have hsub : Subsingleton (SliceFiber G N) := ⟨fun ⟨A, _⟩ ⟨B, _⟩ => by
      apply Subtype.ext; ext g
      have h1' : g = 1 := funext fun i => Fin.elim0 i
      rw [h1']; simp⟩
    have hcard : Nat.card (SliceFiber G N) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
    have hR : (Nat.card (SliceFiber G N) : ℝ) ≤ 1 := by exact_mod_cast hcard
    simpa using hR
  | succ t ih =>
    intro n hn G hG N hN
    letI : ∀ i, (N i).Normal := hN
    let Q : Fin (t + 1) → Type := fun i => G i ⧸ N i
    let m : ℕ := ∑ i : Fin (t + 1), n i
    have hm_ge2 : 2 ≤ m := by
      have h0 := (hn 0).1
      have hle : n 0 ≤ m := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
      omega
    have hΦ_ge1 : (1 : ℝ) ≤ ∏ i : Fin (t + 1), (Nat.card (NormChain (Q i) (t + 1)) : ℝ) := by
      apply Finset.one_le_prod
      intro i _
      exact_mod_cast normChain_pos (Q := Q i) (t + 1)
    cases t with
    | zero =>
      have hsub : Subsingleton (SliceFiber G N) := ⟨fun ⟨A, hAs, _⟩ ⟨B, hBs, _⟩ => by
        apply Subtype.ext
        have htop : ∀ (X : Subgroup (∀ i : Fin 1, G i)),
            (∀ i, Function.Surjective (fun h : X => h.1 i)) → X = ⊤ := by
          intro X hXs; ext x; simp only [Subgroup.mem_top, iff_true]
          obtain ⟨⟨h, hhX⟩, hh0⟩ := hXs 0 (x 0)
          have hEq : h = x := funext fun i => by rw [Fin.eq_zero i]; exact hh0
          exact hEq ▸ hhX
        exact (htop A hAs).trans (htop B hBs).symm⟩
      have hcard : (Nat.card (SliceFiber G N) : ℝ) ≤ 1 := by
        exact_mod_cast Finite.card_le_one_iff_subsingleton.mpr hsub
      have hlogm0 : 0 ≤ Real.logb 2 (m : ℝ) := logb_two_natCast_nonneg m
      have hrpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      calc (Nat.card (SliceFiber G N) : ℝ) ≤ 1 := hcard
        _ = 1 * 1 := by ring
        _ ≤ _ := mul_le_mul hrpow_ge1 hΦ_ge1 (by norm_num) (by positivity)
    | succ t =>
      let T := t + 2
      let Bad (i : Fin T) : Prop :=
        commutator (Q i) ≠ ⊥ ∧ ∃ M : Subgroup (Q i), M.Normal ∧ n i < 4 * dNormal (Q i) M
      by_cases hCaseII : ∃ i : Fin T, Bad i
      · have hi0_ex : ∃ i₀ : Fin T, Bad i₀ ∧
            ((n i₀ = 8 ∧ n i₀ + 4 < 4 * dNormal (G i₀) ⊤) ∨
             (n i₀ + 4 < 4 * dNormal (G i₀) ⊤ ∧
               ∀ j : Fin T, Bad j → ¬ (n j = 8 ∧ n j + 4 < 4 * dNormal (G j) ⊤)) ∨
             (4 * dNormal (G i₀) ⊤ ≤ n i₀ + 4 ∧
               ∀ j : Fin T, Bad j → 4 * dNormal (G j) ⊤ ≤ n j + 4)) := by
          by_cases hIIa : ∃ i : Fin T, Bad i ∧ n i = 8 ∧ n i + 4 < 4 * dNormal (G i) ⊤
          · obtain ⟨i₀, hb, h8, hex2⟩ := hIIa
            exact ⟨i₀, hb, Or.inl ⟨h8, hex2⟩⟩
          · by_cases hIIb : ∃ i : Fin T, Bad i ∧ n i + 4 < 4 * dNormal (G i) ⊤
            · obtain ⟨i₀, hb, hex2⟩ := hIIb
              exact ⟨i₀, hb, Or.inr (Or.inl ⟨hex2, fun j hbj h => hIIa ⟨j, hbj, h⟩⟩)⟩
            · obtain ⟨i₀, hb⟩ := hCaseII
              have hnot2 : ∀ j : Fin T, Bad j → 4 * dNormal (G j) ⊤ ≤ n j + 4 := by
                intro j hbj; by_contra hgt; exact hIIb ⟨j, hbj, by omega⟩
              exact ⟨i₀, hb, Or.inr (Or.inr ⟨hnot2 i₀ hb, hnot2⟩)⟩
        obtain ⟨i₀, ⟨hQ0_nonab, M₀, hM₀norm, hM₀d⟩, hCaseSel⟩ := hi0_ex
        obtain ⟨hn0_ge4, _⟩ :=
          four_dvd_of_nonabelian_trans2 (hn i₀).1 (G i₀) (hG i₀).1 (hG i₀).2 (N i₀) hQ0_nonab
        let rest : Fin (t + 1) → Fin T := fun j => i₀.succAbove j
        have hrest_inj : Function.Injective rest := Fin.succAbove_right_injective
        let n' : Fin (t + 1) → ℕ := fun j => n (rest j)
        let G' : ∀ j : Fin (t + 1), Subgroup (Equiv.Perm (Fin (n' j))) := fun j => G (rest j)
        let N' : ∀ j : Fin (t + 1), Subgroup (G' j) := fun j => N (rest j)
        let Q' : Fin (t + 1) → Type := fun j => Q (rest j)
        let m' : ℕ := ∑ j : Fin (t + 1), n' j
        have hm_split : n i₀ + m' = m := (Fin.sum_univ_succAbove n i₀).symm
        have hm'_ge2 : 2 ≤ m' := by
          have h0 : 2 ≤ n' 0 := (hn (rest 0)).1
          have hle : n' 0 ≤ m' := Finset.single_le_sum (f := n') (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
          omega
        let πRest : (∀ i : Fin T, G i) →* (∀ j : Fin (t + 1), G' j) :=
          { toFun := fun g j => g (rest j), map_one' := rfl, map_mul' := fun _ _ => rfl }
        let LSet := { L : Subgroup (∀ j : Fin (t + 1), G' j) //
          (∀ j, Function.Surjective (fun l : L => l.1 j)) ∧
          ∀ j (x : G' j), x ∈ N' j → ∃ l ∈ L, l j = x ∧ ∀ k : Fin (t + 1), k ≠ j → l k = 1 }
        have hproj_mem : ∀ H : SliceFiber G N,
            (∀ j, Function.Surjective (fun l : H.1.map πRest => l.1 j)) ∧
            ∀ j (x : G' j), x ∈ N' j → ∃ l ∈ H.1.map πRest, l j = x ∧ ∀ k : Fin (t + 1), k ≠ j → l k = 1 := by
          intro H
          refine ⟨fun j y => ?_, fun j x hx => ?_⟩
          · obtain ⟨⟨h, hhH⟩, hhj⟩ := H.2.1 (rest j) y
            exact ⟨⟨πRest h, ⟨h, hhH, rfl⟩⟩, hhj⟩
          · obtain ⟨h, hhH, hhj, hhrest⟩ := (H.2.2 (rest j) x).mp hx
            refine ⟨πRest h, ⟨h, hhH, rfl⟩, hhj, fun k hkj => ?_⟩
            exact hhrest (rest k) (fun hEq => hkj (hrest_inj hEq))
        have hFibL_bound : ∀ L : LSet,
            (Nat.card { H : SliceFiber G N // H.1.map πRest = L.1 } : ℝ) ≤
              (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ) + ((n i₀ : ℝ) * (m' : ℝ)) / 8) := by
          intro L
          let projQ' : (∀ j : Fin (t + 1), G' j) →* (∀ j : Fin (t + 1), Q' j) :=
            MonoidHom.mk' (fun g j => QuotientGroup.mk' (N' j) (g j))
              (fun _ _ => by funext j; exact map_mul _ _ _)
          have h1 := sliceFiber_caseII_fiber_le_epi i₀ L.1 L.2.2
          have hA_sub : ∀ j : Fin (t + 1), Function.Surjective (fun a : L.1.map projQ' => a.1 j) := by
            intro j q
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (N' j) q
            obtain ⟨⟨l, hlL⟩, hlj⟩ := L.2.1 j x
            dsimp only at hlj
            refine ⟨⟨projQ' l, ⟨l, hlL, rfl⟩⟩, ?_⟩
            change QuotientGroup.mk' (N' j) (l j) = QuotientGroup.mk' (N' j) x
            rw [hlj]
          have hc8_ge : Real.logb 2 c₇a + (c₆ : ℝ) ≤ c₈ := by
            change Real.logb 2 c₇a + (c₆ : ℝ) ≤ c₇ + 2 + Real.logb 2 c₇a + (c₆ : ℝ); linarith
          have h2 := sliceFiber_caseII_epi_bound hc₇a hc8_ge hEpi h3 h4
            n hn G hG N i₀ hQ0_nonab M₀ hM₀norm hM₀d hCaseSel (L.1.map projQ') hA_sub
          exact (by exact_mod_cast h1 : _ ≤ (Nat.card { φ : L.1.map projQ' →* Q i₀ // Function.Surjective φ } : ℝ)).trans h2
        have hLSet_bound := sliceFiber_caseII_lset_bound ih n' (fun j => hn (rest j))
          G' (fun j => hG (rest j)) N'
        haveI : Finite (Subgroup (∀ i : Fin T, G i)) := finite_subgroup
        haveI : Finite (Subgroup (∀ j : Fin (t + 1), G' j)) := finite_subgroup
        let _ : Fintype LSet := Fintype.ofFinite _
        have htotal_nat : Nat.card (SliceFiber G N) =
            ∑ L : LSet, Nat.card { H : SliceFiber G N // H.1.map πRest = L.1 } := by
          let e : SliceFiber G N ≃ Σ L : LSet, { H : SliceFiber G N // H.1.map πRest = L.1 } :=
            { toFun := fun H => ⟨⟨H.1.map πRest, hproj_mem H⟩, ⟨H, rfl⟩⟩
              invFun := fun p => p.2.1
              left_inv := fun _ => rfl
              right_inv := fun ⟨L, ⟨H, hHL⟩⟩ => by
                refine Sigma.ext (Subtype.ext hHL) ?_
                cases L; dsimp only at hHL; subst hHL; rfl }
          rw [Nat.card_congr e, Nat.card_sigma]
        have htotal_R : (Nat.card (SliceFiber G N) : ℝ) ≤
            (Nat.card LSet : ℝ) *
              (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ) + ((n i₀ : ℝ) * (m' : ℝ)) / 8) := by
          rw [htotal_nat, Nat.cast_sum]
          calc ∑ L : LSet, (Nat.card { H : SliceFiber G N // H.1.map πRest = L.1 } : ℝ)
              ≤ ∑ _L : LSet, (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ) + ((n i₀ : ℝ) * (m' : ℝ)) / 8) :=
                Finset.sum_le_sum (fun L _ => hFibL_bound L)
            _ = (Nat.card LSet : ℝ) * _ := by simp [Finset.sum_const, Nat.card_eq_fintype_card]
        have hprod_le : (∏ j : Fin (t + 1), (Nat.card (NormChain (Q' j) T) : ℝ)) ≤
            ∏ i : Fin T, (Nat.card (NormChain (Q i) T) : ℝ) := by
          have hsplitP : ∏ i : Fin T, (Nat.card (NormChain (Q i) T) : ℝ) =
              (Nat.card (NormChain (Q i₀) T) : ℝ) *
                ∏ j : Fin (t + 1), (Nat.card (NormChain (Q' j) T) : ℝ) :=
            Fin.prod_univ_succAbove (fun i => (Nat.card (NormChain (Q i) T) : ℝ)) i₀
          rw [hsplitP]
          have hge1 : (1 : ℝ) ≤ (Nat.card (NormChain (Q i₀) T) : ℝ) := by
            exact_mod_cast normChain_pos (Q := Q i₀) T
          have hpos : (0 : ℝ) ≤ ∏ j : Fin (t + 1), (Nat.card (NormChain (Q' j) T) : ℝ) := by
            apply Finset.prod_nonneg; intro j _; positivity
          nlinarith
        calc (Nat.card (SliceFiber G N) : ℝ)
            ≤ (Nat.card LSet : ℝ) *
                (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ) + ((n i₀ : ℝ) * (m' : ℝ)) / 8) := htotal_R
          _ ≤ ((2 : ℝ) ^ (((m' : ℝ) ^ 2) / 16 + c₈ * (m' : ℝ) * Real.logb 2 (m' : ℝ)) *
                (∏ j : Fin (t + 1), (Nat.card (NormChain (Q' j) T) : ℝ))) *
                (2 : ℝ) ^ (c₈ * Real.logb 2 (m' : ℝ) + ((n i₀ : ℝ) * (m' : ℝ)) / 8) :=
              mul_le_mul_of_nonneg_right hLSet_bound (by positivity)
          _ = (2 : ℝ) ^ ((((m' : ℝ) ^ 2) / 16 + ((n i₀ : ℝ) * (m' : ℝ)) / 8) +
                c₈ * ((m' : ℝ) + 1) * Real.logb 2 (m' : ℝ)) *
                (∏ j : Fin (t + 1), (Nat.card (NormChain (Q' j) T) : ℝ)) := by
              rw [mul_right_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 2; ring
          _ ≤ (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
                (∏ i : Fin T, (Nat.card (NormChain (Q i) T) : ℝ)) := by
              apply mul_le_mul _ hprod_le (by
                apply Finset.prod_nonneg; intro j _; positivity) (by positivity)
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              have hmR : (n i₀ : ℝ) + (m' : ℝ) = (m : ℝ) := by exact_mod_cast hm_split
              have hn0R : (4 : ℝ) ≤ (n i₀ : ℝ) := by exact_mod_cast hn0_ge4
              have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
              have hlog_le : Real.logb 2 (m' : ℝ) ≤ Real.logb 2 (m : ℝ) :=
                Real.logb_le_logb_of_le (by norm_num) hm'pos (by linarith)
              have h1 : ((m' : ℝ) ^ 2) / 16 + ((n i₀ : ℝ) * (m' : ℝ)) / 8 ≤ ((m : ℝ) ^ 2) / 16 := by
                nlinarith [sq_nonneg (n i₀ : ℝ)]
              have h2' : c₈ * ((m' : ℝ) + 1) * Real.logb 2 (m' : ℝ) ≤
                  c₈ * (m : ℝ) * Real.logb 2 (m : ℝ) := by
                have hmp : (m' : ℝ) + 1 ≤ (m : ℝ) := by linarith
                have hmul := mul_le_mul hmp hlog_le (logb_two_natCast_nonneg m') (by linarith)
                have := mul_le_mul_of_nonneg_left hmul hc₈
                linarith
              linarith
      · exact sliceFiber_caseI hc₇ (by change c₇ ≤ c₇ + 2 + Real.logb 2 c₇a + (c₆ : ℝ); linarith)
          (by change (2 : ℝ) ≤ c₇ + 2 + Real.logb 2 c₇a + (c₆ : ℝ); linarith)
          hInit n hn G hG N hCaseII

theorem main_fiber : H1 → H2 → H3 → H4 → PerTabProp := by
  classical
  intro h1 h2 h3 h4 C
  have h1' : H1Aux := by
    intro C'
    obtain ⟨c₇, hc₇, hInit⟩ := h1 C'
    refine ⟨c₇, hc₇, fun t n hn Q _ _ hQ2 hQcard hQd => hInit t n hn Q hQ2 hQcard fun i M hM => ?_⟩
    haveI : M.Normal := hM
    obtain ⟨S, hSsub, hScard, hSgen⟩ := exists_finset_dNormal M
    exact ⟨S, hSsub, hScard ▸ hQd i M hM, hSgen⟩
  have h2' : H2Aux := by
    intro k
    obtain ⟨c₇a, c₆, hc₇a, hEpi⟩ := h2 k
    refine ⟨c₇a, c₆, hc₇a, fun r s R _ _ P _ _ Q _ _ hR hP hQ2 hQcard A hAsurj F hF dN hdN => ?_⟩
    have hA2 : IsPGroup 2 A :=
      isPGroup_subgroup (isPGroup_prod (isPGroup_pi (fun i => (hR i).1)) (isPGroup_pi (fun j => (hP j).1))) A
    obtain ⟨SA, _, hSAcard, hSAgen⟩ := exists_finset_dNormal (⊤ : Subgroup A)
    have hSAcl : Subgroup.closure (SA : Set A) = ⊤ :=
      closure_eq_top_of_normalClosure_eq_top hA2 hSAgen
    exact hEpi r s R P Q hR hP hQ2 hQcard A hAsurj F hF (dNormal A ⊤) dN
      ⟨SA, hSAcard.le, hSAcl⟩ (fun K hK hKle => by
        haveI : K.Normal := hK
        obtain ⟨SK, hSKsub, hSKcard, hSKgen⟩ := exists_finset_dNormal K
        exact ⟨SK, hSKsub, hSKcard ▸ hdN K hK hKle, hSKgen⟩)
  have h3' : H3Aux := by
    intro n hn G hG2 hGt E hEnorm
    obtain ⟨S, hSsub, hSgen, h1s, h2s, h3s, h4s, h5s⟩ := h3 n hn G hG2 hGt E hEnorm
    have hd : dNormal G E ≤ S.card := dNormal_le_of_finset hSsub hSgen
    refine ⟨by omega, fun hne => by have := h2s hne; omega, fun hne hnot8 => ?_, fun hne hle4 => ?_,
      fun hcomm => by have := h5s hcomm; omega⟩
    · have h3s' : 16 * S.card ≤ 5 * n := h3s hne (fun h8 => by
        have hle4 : 4 * dNormal G ⊤ ≤ n + 4 := by
          by_contra hgt; exact hnot8 ⟨h8, by omega⟩
        obtain ⟨T, _, hTcard, hTgen⟩ := exists_finset_dNormal (⊤ : Subgroup G)
        exact ⟨T, hTgen, hTcard ▸ hle4⟩)
      omega
    · obtain ⟨T, _, hTcard, hTgen⟩ := exists_finset_dNormal (⊤ : Subgroup G)
      have h4s' : 4 * S.card ≤ n := h4s hne ⟨T, hTgen, hTcard ▸ hle4⟩
      omega
  have h4' : H4Aux := by
    intro n hn G hG2 hGt hGexc N hNnorm hQnonab
    have hGexc' : ∀ T : Finset G, Subgroup.normalClosure (T : Set G) = ⊤ → n < 4 * T.card := by
      intro T hT
      have := dNormal_le_of_finset (M := (⊤ : Subgroup G)) (by intro _ _; trivial) hT
      omega
    obtain ⟨ha, hb, hc⟩ := h4 n hn G hG2 hGt hGexc' N hQnonab
    refine ⟨fun h8 hex2 => ha h8 (fun T hT => by
        have := dNormal_le_of_finset (M := (⊤ : Subgroup G)) (by intro _ _; trivial) hT
        omega),
      fun hle4 hQd => ?_,
      fun hex2 => hc (fun T hT => by
        have := dNormal_le_of_finset (M := (⊤ : Subgroup G)) (by intro _ _; trivial) hT
        omega)⟩
    obtain ⟨T, _, hTcard, hTgen⟩ := exists_finset_dNormal (⊤ : Subgroup G)
    exact hb ⟨T, hTgen, hTcard ▸ hle4⟩ (fun T' hT' => by
      have := dNormal_le_of_finset (M := (⊤ : Subgroup (G ⧸ N))) (by intro _ _; trivial) hT'
      omega)
  obtain ⟨c₈, hc₈, hInd⟩ := sliceFiber_inductive_bound h1' h2' h3' h4' C
  let K : ℕ := 2 ^ C * (C + 1) + C
  let τ : ℝ := c₈ + (K : ℝ)
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  refine ⟨τ, hτ, ?_⟩
  intro t n hn G hG U _ _
  let m : ℕ := ∑ i : Fin t, n i
  -- Step 1: Fiber of U injects into all subdirect products of ∏ i, G i
  let Subdir := { H : Subgroup (∀ i : Fin t, G i) //
    ∀ i, Function.Surjective (fun h : H => h.1 i) }
  have hU_le : Nat.card {H : Subgroup (∀ i : Fin t, G i) //
      (∀ i, Function.Surjective (fun h : H => h.1 i)) ∧
      ∀ i j (hij : i ≤ j) (x : G i),
        x ∈ U i j hij ↔ ∃ g ∈ H, g i = x ∧ ∀ k : Fin t, j < k → g k = 1} ≤ Nat.card Subdir :=
    Nat.card_le_card_of_injective
      (fun H : {H : Subgroup (∀ i : Fin t, G i) //
        (∀ i, Function.Surjective (fun h : H => h.1 i)) ∧
        ∀ i j (hij : i ≤ j) (x : G i),
          x ∈ U i j hij ↔ ∃ g ∈ H, g i = x ∧ ∀ k : Fin t, j < k → g k = 1} => (⟨H.1, H.2.1⟩ : Subdir))
      (fun _ _ h => Subtype.ext (congrArg (fun x : Subdir => x.1) h))
  -- Step 2: Handle t = 0 and t = 1 directly
  by_cases ht : t ≤ 1
  · have hsub : Subsingleton Subdir := ⟨fun ⟨A, hAs⟩ ⟨B, hBs⟩ => by
      apply Subtype.ext
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
      · ext g; have : g = 1 := funext fun i => Fin.elim0 i; rw [this]; simp
      · have htop : ∀ (X : Subgroup (∀ i : Fin 1, G i)),
            (∀ i, Function.Surjective (fun h : X => h.1 i)) → X = ⊤ := by
          intro X hXs
          ext g; simp only [Subgroup.mem_top, iff_true]
          obtain ⟨⟨h, hhX⟩, hh0⟩ := hXs 0 (g 0)
          have hEq : h = g := funext fun i => by rw [Fin.eq_zero i]; exact hh0
          exact hEq ▸ hhX
        exact (htop A hAs).trans (htop B hBs).symm⟩
    have hcard1 : (Nat.card Subdir : ℝ) ≤ 1 := by
      exact_mod_cast Finite.card_le_one_iff_subsingleton.mpr hsub
    have hU_R : (Nat.card {H : Subgroup (∀ i : Fin t, G i) //
        (∀ i, Function.Surjective (fun h : H => h.1 i)) ∧
        ∀ i j (hij : i ≤ j) (x : G i),
          x ∈ U i j hij ↔ ∃ g ∈ H, g i = x ∧ ∀ k : Fin t, j < k → g k = 1} : ℝ) ≤ 1 :=
      (by exact_mod_cast hU_le : _ ≤ (Nat.card Subdir : ℝ)).trans hcard1
    refine hU_R.trans (Real.one_le_rpow (by norm_num) ?_)
    have := logb_two_natCast_nonneg m
    positivity
  · -- Step 3: t ≥ 2, partition Subdir by coordinate intersections N_i = H ∩ G_i
    have ht2 : 2 ≤ t := by omega
    have hm_ge2t : 2 * t ≤ m := by
      calc 2 * t = ∑ _i : Fin t, 2 := by simp [mul_comm]
        _ ≤ ∑ i : Fin t, n i := Finset.sum_le_sum (fun i _ => (hn i).1)
    have hm_ge4 : 4 ≤ m := by omega
    have hlogm1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ≤ m by omega))
    let NChoice := ∀ i : Fin t, NormSub (G i)
    haveI : ∀ i : Fin t, Finite (NormSub (G i)) := fun i => finite_normSub
    let _ : ∀ i : Fin t, Fintype (NormSub (G i)) := fun i => Fintype.ofFinite _
    let toSlice (H : Subdir) (i : Fin t) : Subgroup (G i) :=
      { carrier := { x : G i | ∃ h ∈ H.1, h i = x ∧ ∀ k : Fin t, k ≠ i → h k = 1 }
        one_mem' := ⟨1, H.1.one_mem, rfl, fun _ _ => rfl⟩
        mul_mem' := by
          rintro _ _ ⟨h₁, hh₁, rfl, h1'⟩ ⟨h₂, hh₂, rfl, h2'⟩
          exact ⟨h₁ * h₂, H.1.mul_mem hh₁ hh₂, rfl, fun k hk => by simp [h1' k hk, h2' k hk]⟩
        inv_mem' := by
          rintro _ ⟨h, hh, rfl, h1'⟩
          exact ⟨h⁻¹, H.1.inv_mem hh, rfl, fun k hk => by simp [h1' k hk]⟩ }
    have htoSlice_norm : ∀ (H : Subdir) (i : Fin t), (toSlice H i).Normal := by
      intro H i
      refine ⟨?_⟩
      rintro x ⟨h, hh, rfl, h1'⟩ a
      obtain ⟨⟨g, hgH⟩, hgi⟩ := H.2 i a
      dsimp only at hgi
      refine ⟨g * h * g⁻¹, H.1.mul_mem (H.1.mul_mem hgH hh) (H.1.inv_mem hgH), ?_, ?_⟩
      · change g i * h i * (g i)⁻¹ = a * h i * a⁻¹; rw [hgi]
      · intro k hk; change g k * h k * (g k)⁻¹ = 1; rw [h1' k hk, mul_one, mul_inv_cancel]
    let classify : Subdir → Σ N : NChoice, SliceFiber G (fun i => (N i).1) := fun H =>
      ⟨fun i => ⟨toSlice H i, htoSlice_norm H i⟩, ⟨H.1, H.2, fun _ _ => Iff.rfl⟩⟩
    have hcl_inj : Function.Injective classify := fun H₁ H₂ heq =>
      Subtype.ext (congrArg (fun p : Σ N : NChoice, SliceFiber G (fun i => (N i).1) => p.2.1) heq)
    haveI : Finite (Subgroup (∀ i : Fin t, G i)) := finite_subgroup
    have hSub_nat : Nat.card Subdir ≤ ∑ N : NChoice, Nat.card (SliceFiber G (fun i => (N i).1)) := by
      rw [← Nat.card_sigma]
      exact Nat.card_le_card_of_injective classify hcl_inj
    have hSub_R : (Nat.card Subdir : ℝ) ≤
        (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
          ∏ i : Fin t, (Nat.card (NormChain (G i) (t + 1)) : ℝ) := by
      calc (Nat.card Subdir : ℝ)
          ≤ ∑ N : NChoice, (Nat.card (SliceFiber G (fun i => (N i).1)) : ℝ) := by exact_mod_cast hSub_nat
        _ ≤ ∑ N : NChoice,
              (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
              (∏ i : Fin t, (letI : (N i).1.Normal := (N i).2
                (Nat.card (NormChain (G i ⧸ (N i).1) t) : ℝ))) :=
            Finset.sum_le_sum (fun N _ => hInd t n hn G hG (fun i => (N i).1) (fun i => (N i).2))
        _ = (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
              ∑ N : NChoice, ∏ i : Fin t, (letI : (N i).1.Normal := (N i).2
                (Nat.card (NormChain (G i ⧸ (N i).1) t) : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
              ∏ i : Fin t, ∑ Ni : NormSub (G i), (letI : Ni.1.Normal := Ni.2
                (Nat.card (NormChain (G i ⧸ Ni.1) t) : ℝ)) := by
            congr 1
            exact (Fintype.prod_sum (fun (i : Fin t) (Ni : NormSub (G i)) =>
              (letI : Ni.1.Normal := Ni.2; (Nat.card (NormChain (G i ⧸ Ni.1) t) : ℝ)))).symm
        _ = (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
              ∏ i : Fin t, (Nat.card (NormChain (G i) (t + 1)) : ℝ) := by
            congr 1
            apply Finset.prod_congr rfl
            intro i _
            exact_mod_cast sum_normChain_quotient (G i) t
    -- Bound each factor NormChain (G i) (t + 1) ≤ 2 ^ (K * logb 2 m)
    have hfactor : ∀ i : Fin t, (Nat.card (NormChain (G i) (t + 1)) : ℝ) ≤
        (2 : ℝ) ^ ((K : ℝ) * Real.logb 2 (m : ℝ)) := by
      intro i
      have hGi_le : Nat.card (G i) ≤ 2 ^ C :=
        (perm_two_group_card_le (n i) (G i) (hG i).1).trans
          (Nat.pow_le_pow_right (by decide) (hn i).2.le)
      have hnat := normChain_card_le (G i) C t hGi_le (by omega)
      have hnat2 : Nat.card (NormChain (G i) (t + 1)) ≤ 2 ^ (2 ^ C * (C + 1)) * m ^ C := by
        refine hnat.trans ?_
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_ge2t C)
      have hR : (Nat.card (NormChain (G i) (t + 1)) : ℝ) ≤
          (2 : ℝ) ^ ((2 ^ C * (C + 1) : ℕ) : ℝ) * (m : ℝ) ^ C := by
        have h1' : (Nat.card (NormChain (G i) (t + 1)) : ℝ) ≤
            ((2 ^ (2 ^ C * (C + 1)) * m ^ C : ℕ) : ℝ) := by exact_mod_cast hnat2
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_pow] at h1'
        exact h1'
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hmC : (m : ℝ) ^ C = (2 : ℝ) ^ ((C : ℝ) * Real.logb 2 (m : ℝ)) := by
        rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hm_pos, Real.rpow_natCast]
      rw [hmC, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hR
      refine hR.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      dsimp only [K]
      have hpos : (0 : ℝ) ≤ ((2 ^ C * (C + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hKcast : ((2 ^ C * (C + 1) + C : ℕ) : ℝ) = ((2 ^ C * (C + 1) : ℕ) : ℝ) + (C : ℝ) := by
        push_cast; ring
      rw [hKcast]
      nlinarith
    have hprod_bound : (∏ i : Fin t, (Nat.card (NormChain (G i) (t + 1)) : ℝ)) ≤
        (2 : ℝ) ^ ((K : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
      calc ∏ i : Fin t, (Nat.card (NormChain (G i) (t + 1)) : ℝ)
          ≤ ∏ _i : Fin t, (2 : ℝ) ^ ((K : ℝ) * Real.logb 2 (m : ℝ)) :=
            Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hfactor i)
        _ = ((2 : ℝ) ^ ((K : ℝ) * Real.logb 2 (m : ℝ))) ^ t := by simp
        _ = (2 : ℝ) ^ ((t : ℝ) * ((K : ℝ) * Real.logb 2 (m : ℝ))) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        _ ≤ (2 : ℝ) ^ ((K : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have ht_le_m : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show t ≤ m by omega)
            have hKlog : 0 ≤ (K : ℝ) * Real.logb 2 (m : ℝ) := by positivity
            nlinarith
    calc (Nat.card {H : Subgroup (∀ i : Fin t, G i) //
            (∀ i, Function.Surjective (fun h : H => h.1 i)) ∧
            ∀ i j (hij : i ≤ j) (x : G i),
              x ∈ U i j hij ↔ ∃ g ∈ H, g i = x ∧ ∀ k : Fin t, j < k → g k = 1} : ℝ)
        ≤ (Nat.card Subdir : ℝ) := by exact_mod_cast hU_le
      _ ≤ (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
            ∏ i : Fin t, (Nat.card (NormChain (G i) (t + 1)) : ℝ) := hSub_R
      _ ≤ (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + c₈ * (m : ℝ) * Real.logb 2 (m : ℝ)) *
            (2 : ℝ) ^ ((K : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_bound (by positivity)
      _ = (2 : ℝ) ^ (((m : ℝ) ^ 2) / 16 + τ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; dsimp only [τ]; ring


end Prop74Fiber

private theorem bounded_orbit_count : H1 → H2 → H3 → H4 →
    ∀ C : ℕ, ∃ τ : ℝ, 0 ≤ τ ∧ ∀ m : ℕ, 2 ≤ m →
      (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) //
          IsPGroup 2 P ∧ ∀ x : Fin m, Nat.card (MulAction.orbit P x) < C} : ℝ) ≤
        (2 : ℝ) ^ (Real.logb 2 (2 : ℝ) * (m : ℝ) ^ 2 / (4 * (2 : ℝ) ^ 2) +
          τ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  intro h1 h2 h3 h4 C
  have hFib : PerTabProp := Prop74Fiber.main_fiber h1 h2 h3 h4
  have hSmall : SmallOrbitsProp := BoundedOrb.main_bo UpperTab.main_proof hFib
  obtain ⟨τ, hτ, hbound⟩ := hSmall C
  refine ⟨τ, hτ, fun m _ => ?_⟩
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have heq : Real.logb 2 (2 : ℝ) * (m : ℝ) ^ 2 / (4 * (2 : ℝ) ^ 2) +
      τ * (m : ℝ) * Real.logb 2 (m : ℝ) =
      (m : ℝ) ^ 2 / 16 + τ * (m : ℝ) * Real.logb 2 (m : ℝ) := by
    rw [hlog2]; ring
  rw [heq]
  exact hbound m

private theorem bridge_isPGroup_pi {p t : ℕ} (hp : p.Prime) (n : Fin t → ℕ)
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) (hG : ∀ i, IsPGroup p (G i)) :
    IsPGroup p (∀ i : Fin t, ↥(G i)) := by
  have : Fact p.Prime := ⟨hp⟩
  choose k hk using fun i => (IsPGroup.iff_card.mp (hG i))
  apply IsPGroup.of_card (n := ∑ i, k i)
  rw [Nat.card_pi, Finset.prod_congr rfl (fun i _ => hk i), Finset.prod_pow_eq_pow_sum]

/-- The product of the factors, acting on the disjoint union of their points. -/
private noncomputable def bridgeHom {t : ℕ} (n : Fin t → ℕ)
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) :
    (∀ i : Fin t, ↥(G i)) →* Equiv.Perm (Fin (∑ i, n i)) :=
  { toFun := fun f => finSigmaFinEquiv.permCongr (Equiv.sigmaCongrRight fun i => (f i).1)
    map_one' := by ext x; simp [Equiv.permCongr_apply]
    map_mul' := fun f g => by
      apply Equiv.ext
      intro x
      simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
      rfl }

private theorem bridgeHom_apply {t : ℕ} (n : Fin t → ℕ)
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) (f : ∀ i : Fin t, ↥(G i))
    (i : Fin t) (a : Fin (n i)) :
    bridgeHom n G f (finSigmaFinEquiv ⟨i, a⟩) = finSigmaFinEquiv ⟨i, (f i).1 a⟩ := by
  change finSigmaFinEquiv.permCongr (Equiv.sigmaCongrRight fun i => (f i).1) _ = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem bridgeHom_injective {t : ℕ} (n : Fin t → ℕ)
    (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))) :
    Function.Injective (bridgeHom n G) := by
  intro f g h
  funext i
  apply Subtype.ext
  apply Equiv.ext
  intro a
  have h1 := congrArg (fun q : Equiv.Perm (Fin (∑ i, n i)) => q (finSigmaFinEquiv ⟨i, a⟩)) h
  simp only [bridgeHom_apply] at h1
  exact eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective h1)).2

/-- A count of the p-subgroups with bounded orbits bounds the count of subgroups of a
product of p-groups of bounded degree. -/
private theorem subdirect_of_bounded_orbit {p : ℕ} (hp : p.Prime) (C : ℕ)
    (h : ∃ τ : ℝ, 0 ≤ τ ∧ ∀ m : ℕ, 2 ≤ m →
      (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) //
          IsPGroup p P ∧ ∀ x : Fin m, Nat.card (MulAction.orbit P x) < C} : ℝ) ≤
        (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) +
          τ * (m : ℝ) * Real.logb 2 (m : ℝ))) :
    ∃ τ : ℝ, 0 ≤ τ ∧
    ∀ (t : ℕ) (n : Fin t → ℕ)
      (G : ∀ i : Fin t, Subgroup (Equiv.Perm (Fin (n i)))),
      (∀ i, p ≤ n i ∧ n i < C) →
      (∀ i, IsPGroup p (G i)) →
      (∀ i, MulAction.IsPretransitive (G i) (Fin (n i))) →
      let m := ∑ i : Fin t, n i
      (Nat.card {H : Subgroup (∀ i : Fin t, ↥(G i)) //
          ∀ i : Fin t, H.map (Pi.evalMonoidHom (fun j => ↥(G j)) i) = ⊤} : ℝ) ≤
        (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) +
          τ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  classical
  obtain ⟨τ, hτ, hcount⟩ := h
  refine ⟨τ, hτ, ?_⟩
  intro t n G hn hG _ m
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hm : m = 0 := by simp [m]
    have hsub : Subsingleton (Subgroup (∀ i : Fin 0, ↥(G i))) :=
      ⟨fun A B => by
        ext x
        rw [Subsingleton.elim x 1]
        exact ⟨fun _ => B.one_mem, fun _ => A.one_mem⟩⟩
    have hle : Nat.card {H : Subgroup (∀ i : Fin 0, ↥(G i)) //
        ∀ i : Fin 0, H.map (Pi.evalMonoidHom (fun j => ↥(G j)) i) = ⊤} ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    rw [hm]
    simp [hle]
  · have hm : 2 ≤ m := by
      have h1 : n ⟨0, ht⟩ ≤ m :=
        Finset.single_le_sum (f := n) (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
      exact (hp.two_le.trans (hn ⟨0, ht⟩).1).trans h1
    refine le_trans ?_ (hcount m hm)
    have hpi := bridge_isPGroup_pi hp n G hG
    have horb : ∀ (H : Subgroup (∀ i : Fin t, ↥(G i))) (x : Fin m),
        Nat.card (MulAction.orbit (H.map (bridgeHom n G)) x) < C := by
      intro H x
      obtain ⟨⟨i, a⟩, rfl⟩ := (finSigmaFinEquiv (n := n)).surjective x
      refine lt_of_le_of_lt ?_ (hn i).2
      have hsub : MulAction.orbit (H.map (bridgeHom n G)) (finSigmaFinEquiv ⟨i, a⟩) ⊆
          Set.range (fun b : Fin (n i) => (finSigmaFinEquiv ⟨i, b⟩ : Fin (∑ i, n i))) := by
        rintro _ ⟨⟨_, f, _, rfl⟩, rfl⟩
        exact ⟨(f i).1 a, (bridgeHom_apply n G f i a).symm⟩
      calc _ ≤ Nat.card (Set.range
              (fun b : Fin (n i) => (finSigmaFinEquiv ⟨i, b⟩ : Fin (∑ i, n i)))) :=
            Nat.card_mono (Set.toFinite _) hsub
        _ ≤ Nat.card (Fin (n i)) := Finite.card_range_le _
        _ = n i := Nat.card_fin _
    let e : {H : Subgroup (∀ i : Fin t, ↥(G i)) //
        ∀ i : Fin t, H.map (Pi.evalMonoidHom (fun j => ↥(G j)) i) = ⊤} →
        {P : Subgroup (Equiv.Perm (Fin m)) //
          IsPGroup p P ∧ ∀ x : Fin m, Nat.card (MulAction.orbit P x) < C} :=
      fun H => ⟨H.1.map (bridgeHom n G), (hpi.to_subgroup H.1).map _, horb H.1⟩
    have he : Function.Injective e := by
      intro A B hAB
      exact Subtype.ext
        (Subgroup.map_injective (bridgeHom_injective n G) (congrArg Subtype.val hAB))
    exact_mod_cast Nat.card_le_card_of_injective e he

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2.H4 := by
  intro h1 h2 h3 h4 C
  refine subdirect_of_bounded_orbit Nat.prime_two C ?_
  have h := bounded_orbit_count h1 h2 h3 h4 C
  simpa only [Nat.cast_ofNat] using h

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R2_H4_R1
