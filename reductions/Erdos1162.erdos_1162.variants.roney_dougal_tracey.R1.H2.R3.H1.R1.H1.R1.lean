import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R3.H1.R1.H1`
(bounded-orbit nilpotent subgroup count in `S_n`) into two independent hypotheses:
* `H1`: `n^2 / 16` upper bound on 3-subgroups of `S_m` (`m >= 3`).
* `H2`: Proposition 7.4 of Roney-Dougal and Tracey (per-tableau subdirect product
  fiber bound for bounded-degree transitive 2-groups).

Inside this reduction file we prove:
1. The uniform `n^2 / 16` upper bound on `p`-subgroups of `S_m` for all primes `p >= 5`
   via a central-quotient recurrence (`N_k(Q) <= 2^e * p^(k*(e-k))`) and Legendre's bound.
2. Upper coordinate tableau enumeration (`UpperTab`) and bounded-orbit 2-group reduction
   (`BoundedOrb`) from `H2`.
3. Bounded-orbit nilpotent covering and orbit-preserving Sylow degree splitting,
   combining `p >= 5`, `p = 3` (`H1`), and bounded-orbit `p = 2` (from `H2`).
-/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1

/-- Relaxed `n^2 / 16` upper bound on 3-subgroups of `S_m` for all `m >= 3`. -/
def H1 : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ ∀ m : ℕ, 3 ≤ m →
    (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ))

/-- Proposition 7.4 (per-tableau fiber bound): upper bound on the number of subdirect
products of bounded-degree transitive 2-groups sharing a fixed upper coordinate tableau. -/
def H2 : Prop :=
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

namespace PGeFive
open Finset

private lemma card_hom_le_pow {p : ℕ} [hp : Fact p.Prime] {Z : Type*} [CommGroup Z] [Finite Z]
    (hZ : Nat.card Z = p) :
    ∀ (k : ℕ) (H : Type*) [Group H] [Finite H], Nat.card H = p ^ k →
      Nat.card (H →* Z) ≤ p ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro H _ _ hH
    rw [pow_zero] at hH ⊢
    have : Subsingleton H := Finite.card_le_one_iff_subsingleton.mp hH.le
    have : Subsingleton (H →* Z) := ⟨fun f g => by
      ext x
      rw [Subsingleton.elim x 1, map_one, map_one]⟩
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  | succ k ih =>
    intro H _ _ hH
    have hP : IsPGroup p H := IsPGroup.of_card hH
    have hHgt : 1 < Nat.card H := by
      rw [hH]
      exact one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero k)
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp hHgt
    have : Nontrivial (Subgroup.center H) := hP.center_nontrivial
    have hZcard_gt : 1 < Nat.card (Subgroup.center H) := Finite.one_lt_card
    have hZp : IsPGroup p (Subgroup.center H) := hP.to_subgroup (Subgroup.center H)
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hZp
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
      rw [hr0', pow_zero] at hr
      omega
    let _ : Fintype (Subgroup.center H) := Fintype.ofFinite _
    have hp_dvd : p ∣ Fintype.card (Subgroup.center H) := by
      rw [← Nat.card_eq_fintype_card, hr]
      exact dvd_pow_self p hr_pos.ne'
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card p hp_dvd
    have hz_ord : orderOf (z : H) = p := by
      rw [Subgroup.orderOf_coe]
      exact hz
    let A : Subgroup H := Subgroup.zpowers (z : H)
    have hA_le_center : A ≤ Subgroup.center H := by
      rw [Subgroup.zpowers_le]
      exact z.2
    have : A.Normal := ⟨fun a ha g => by
      have hc := (Subgroup.mem_center_iff.mp (hA_le_center ha) g).symm
      rw [← hc, mul_inv_cancel_right]
      exact ha⟩
    have hA_card : Nat.card A = p := by
      rw [Nat.card_zpowers, hz_ord]
    have hQ_card : Nat.card (H ⧸ A) = p ^ k := by
      have hmul := Subgroup.card_mul_index A
      change Nat.card A * Nat.card (H ⧸ A) = Nat.card H at hmul
      rw [hA_card, hH, pow_succ'] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
    have hIH := ih (H ⧸ A) hQ_card
    have : Finite (H →* Z) :=
      Finite.of_injective (fun f : H →* Z => (f : H → Z)) DFunLike.coe_injective
    have : Finite ((H ⧸ A) →* Z) :=
      Finite.of_injective (fun f : (H ⧸ A) →* Z => (f : H ⧸ A → Z)) DFunLike.coe_injective
    let ev : (H →* Z) → Z := fun f => f (z : H)
    have hfiber : ∀ w : Z, Nat.card {f : H →* Z // ev f = w} ≤ Nat.card ((H ⧸ A) →* Z) := by
      intro w
      by_cases hne : Nonempty {f : H →* Z // ev f = w}
      · obtain ⟨⟨f₀, hf₀⟩⟩ := hne
        let encode : {f : H →* Z // ev f = w} → ((H ⧸ A) →* Z) := fun f =>
          let diff : H →* Z :=
            { toFun := fun x => f.1 x * (f₀ x)⁻¹
              map_one' := by simp
              map_mul' := fun x y => by
                rw [map_mul, map_mul, mul_inv]
                ac_rfl }
          QuotientGroup.lift A diff (by
            intro a ha
            rw [Subgroup.mem_zpowers_iff] at ha
            obtain ⟨m, rfl⟩ := ha
            change f.1 ((z : H) ^ m) * (f₀ ((z : H) ^ m))⁻¹ = 1
            rw [map_zpow, map_zpow]
            have heq : f.1 (z : H) = f₀ (z : H) := f.2.trans hf₀.symm
            rw [heq, mul_inv_cancel])
        have hinj : Function.Injective encode := by
          intro f₁ f₂ hEq
          apply Subtype.ext
          ext x
          have h1 := DFunLike.congr_fun hEq (QuotientGroup.mk x)
          change f₁.1 x * (f₀ x)⁻¹ = f₂.1 x * (f₀ x)⁻¹ at h1
          exact mul_right_cancel h1
        exact Nat.card_le_card_of_injective encode hinj
      · have : IsEmpty {f : H →* Z // ev f = w} := not_nonempty_iff.mp hne
        simp
    let _ : Fintype Z := Fintype.ofFinite Z
    have hsplit : Nat.card (H →* Z) = Nat.card (Σ w : Z, {f : H →* Z // ev f = w}) := by
      let e : (H →* Z) ≃ Σ w : Z, {f : H →* Z // ev f = w} :=
        { toFun := fun f => ⟨ev f, ⟨f, rfl⟩⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨w, ⟨f, hf⟩⟩ => by subst hf; rfl }
      exact Nat.card_congr e
    rw [hsplit, Nat.card_sigma]
    calc ∑ w : Z, Nat.card {f : H →* Z // ev f = w}
        ≤ ∑ _w : Z, Nat.card ((H ⧸ A) →* Z) := Finset.sum_le_sum fun w _ => hfiber w
      _ = Fintype.card Z * Nat.card ((H ⧸ A) →* Z) := by simp
      _ = p * Nat.card ((H ⧸ A) →* Z) := by rw [← Nat.card_eq_fintype_card, hZ]
      _ ≤ p * p ^ k := Nat.mul_le_mul_left p hIH
      _ = p ^ (k + 1) := (pow_succ' p k).symm

private lemma card_subgroups_of_card_eq_pow {p : ℕ} [hp : Fact p.Prime] :
    ∀ (e : ℕ) (Q : Type*) [Group Q] [Finite Q], Nat.card Q = p ^ e →
      ∀ k : ℕ, Nat.card {H : Subgroup Q // Nat.card H = p ^ k} ≤ 2 ^ e * p ^ (k * (e - k)) := by
  classical
  intro e
  induction e with
  | zero =>
    intro Q _ _ hQ k
    rw [pow_zero] at hQ
    have : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp hQ.le
    have : Subsingleton (Subgroup Q) := ⟨fun H K => by
      ext x
      rw [Subsingleton.elim x 1]
      simp⟩
    have : Subsingleton {H : Subgroup Q // Nat.card H = p ^ k} := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    calc Nat.card {H : Subgroup Q // Nat.card H = p ^ k}
        ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
      _ ≤ 2 ^ 0 * p ^ (k * (0 - k)) := by simp
  | succ e ih =>
    intro Q _ _ hQ k
    by_cases hk0 : k = 0
    · subst hk0
      have : Subsingleton {H : Subgroup Q // Nat.card H = p ^ 0} := ⟨fun H K => by
        apply Subtype.ext
        have h1 : H.1 = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have hsub : Subsingleton H.1 := Finite.card_le_one_iff_subsingleton.mp (by simpa using H.2.le)
          have : (⟨x, hx⟩ : H.1) = 1 := Subsingleton.elim _ _
          exact Subgroup.mem_bot.mpr (congrArg Subtype.val this)
        have h2 : K.1 = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          have hsub : Subsingleton K.1 := Finite.card_le_one_iff_subsingleton.mp (by simpa using K.2.le)
          have : (⟨x, hx⟩ : K.1) = 1 := Subsingleton.elim _ _
          exact Subgroup.mem_bot.mpr (congrArg Subtype.val this)
        rw [h1, h2]⟩
      calc Nat.card {H : Subgroup Q // Nat.card H = p ^ 0}
          ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr inferInstance
        _ ≤ 2 ^ (e + 1) * p ^ (0 * (e + 1 - 0)) := by
            simp only [zero_mul, pow_zero, mul_one]
            exact Nat.one_le_two_pow
    · by_cases hkle : k ≤ e + 1
      · have hP : IsPGroup p Q := IsPGroup.of_card hQ
        have hQgt : 1 < Nat.card Q := by
          rw [hQ]
          exact one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero e)
        have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp hQgt
        have : Nontrivial (Subgroup.center Q) := hP.center_nontrivial
        have hZcard_gt : 1 < Nat.card (Subgroup.center Q) := Finite.one_lt_card
        have hZp : IsPGroup p (Subgroup.center Q) := hP.to_subgroup (Subgroup.center Q)
        obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hZp
        have hr_pos : 0 < r := by
          by_contra hr0
          have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
          rw [hr0', pow_zero] at hr
          omega
        let _ : Fintype (Subgroup.center Q) := Fintype.ofFinite _
        have hp_dvd : p ∣ Fintype.card (Subgroup.center Q) := by
          rw [← Nat.card_eq_fintype_card, hr]
          exact dvd_pow_self p hr_pos.ne'
        obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card p hp_dvd
        have hz_ord : orderOf (z : Q) = p := by
          rw [Subgroup.orderOf_coe]
          exact hz
        let Z : Subgroup Q := Subgroup.zpowers (z : Q)
        have hZ_le_center : Z ≤ Subgroup.center Q := by
          rw [Subgroup.zpowers_le]
          exact z.2
        have : Z.Normal := ⟨fun a ha g => by
          have hc := (Subgroup.mem_center_iff.mp (hZ_le_center ha) g).symm
          rw [← hc, mul_inv_cancel_right]
          exact ha⟩
        have hZ_card : Nat.card Z = p := by
          rw [Nat.card_zpowers, hz_ord]
        let _ : CommGroup Z :=
          { mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (hZ_le_center a.2) b.1).symm }
        have hQbar_card : Nat.card (Q ⧸ Z) = p ^ e := by
          have hmul := Subgroup.card_mul_index Z
          change Nat.card Z * Nat.card (Q ⧸ Z) = Nat.card Q at hmul
          rw [hZ_card, hQ, pow_succ'] at hmul
          exact Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
        let π : Q →* Q ⧸ Z := QuotientGroup.mk' Z
        have hkerπ : π.ker = Z := QuotientGroup.ker_mk' Z
        let A := {H : Subgroup Q // Nat.card H = p ^ k ∧ Z ≤ H}
        let B := {H : Subgroup Q // Nat.card H = p ^ k ∧ ¬ (Z ≤ H)}
        have : Finite (Subgroup Q) :=
          Finite.of_injective (fun H : Subgroup Q => (H : Set Q)) SetLike.coe_injective
        have : Finite (Subgroup (Q ⧸ Z)) :=
          Finite.of_injective (fun H : Subgroup (Q ⧸ Z) => (H : Set (Q ⧸ Z))) SetLike.coe_injective
        have hsplit : Nat.card {H : Subgroup Q // Nat.card H = p ^ k} = Nat.card A + Nat.card B := by
          let eAB : {H : Subgroup Q // Nat.card H = p ^ k} ≃ A ⊕ B :=
            { toFun := fun H => if h : Z ≤ H.1 then Sum.inl ⟨H.1, H.2, h⟩ else Sum.inr ⟨H.1, H.2, h⟩
              invFun := fun s => match s with
                | Sum.inl H => ⟨H.1, H.2.1⟩
                | Sum.inr H => ⟨H.1, H.2.1⟩
              left_inv := fun H => by by_cases h : Z ≤ H.1 <;> simp [h]
              right_inv := fun s => by
                cases s with
                | inl H => simp [H.2.2]
                | inr H => simp [H.2.2] }
          rw [Nat.card_congr eAB, Nat.card_sum]
        -- Bound A
        have hA_bound : Nat.card A ≤ 2 ^ e * p ^ (k * (e + 1 - k)) := by
          let fA : A → {K : Subgroup (Q ⧸ Z) // Nat.card K = p ^ (k - 1)} := fun H =>
            ⟨H.1.map π, by
              let φ : H.1 →* Q ⧸ Z := π.comp H.1.subtype
              have hker : Nat.card φ.ker = p := by
                have heq : φ.ker = Z.subgroupOf H.1 := by
                  ext x
                  simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
                    Subgroup.mem_subgroupOf]
                  rw [← MonoidHom.mem_ker, hkerπ]
                rw [heq]
                let eZ : Z ≃ Z.subgroupOf H.1 :=
                  { toFun := fun a => ⟨⟨a.1, H.2.2 a.2⟩, a.2⟩
                    invFun := fun a => ⟨a.1.1, a.2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
                rw [← Nat.card_congr eZ, hZ_card]
              have hcard_range : Nat.card φ.range = Nat.card (H.1.map π) := by
                let eR : φ.range ≃ H.1.map π :=
                  { toFun := fun x => ⟨x.1, by rcases x.2 with ⟨a, ha⟩; exact ⟨a.1, a.2, ha⟩⟩
                    invFun := fun x => ⟨x.1, by rcases x.2 with ⟨a, ha, hax⟩; exact ⟨⟨a, ha⟩, hax⟩⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
                exact Nat.card_congr eR
              have hmul : Nat.card φ.ker * Nat.card φ.range = Nat.card H.1 := by
                have h1 := Subgroup.card_mul_index φ.ker
                have h2 : φ.ker.index = Nat.card φ.range := by
                  rw [Subgroup.index_ker]
                rw [h2] at h1
                exact h1
              rw [hker, hcard_range, H.2.1] at hmul
              have hk1 : p ^ k = p * p ^ (k - 1) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega]
                rw [pow_succ']
              exact Nat.eq_of_mul_eq_mul_left hp.out.pos (hmul.trans hk1)⟩
          have hfA_inj : Function.Injective fA := by
            intro H₁ H₂ hEq
            have hmap : H₁.1.map π = H₂.1.map π := congrArg Subtype.val hEq
            apply Subtype.ext
            have hcom1 : (H₁.1.map π).comap π = H₁.1 := by
              rw [Subgroup.comap_map_eq, hkerπ, sup_eq_left.mpr H₁.2.2]
            have hcom2 : (H₂.1.map π).comap π = H₂.1 := by
              rw [Subgroup.comap_map_eq, hkerπ, sup_eq_left.mpr H₂.2.2]
            rw [← hcom1, hmap, hcom2]
          have h1 := (Nat.card_le_card_of_injective fA hfA_inj).trans (ih (Q ⧸ Z) hQbar_card (k - 1))
          refine h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos ?_))
          have : e - (k - 1) = e + 1 - k := by omega
          rw [this]
          exact Nat.mul_le_mul_right _ (Nat.sub_le k 1)
        -- Bound B
        have hB_bound : Nat.card B ≤ 2 ^ e * p ^ (k * (e + 1 - k)) := by
          have hdisj : ∀ H : B, H.1 ⊓ Z = ⊥ := by
            intro H
            have hdvd : Nat.card (H.1 ⊓ Z : Subgroup Q) ∣ Nat.card Z := Subgroup.card_dvd_of_le inf_le_right
            rw [hZ_card] at hdvd
            rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp'
            · rw [eq_bot_iff]
              intro x hx
              have hsub : Subsingleton (H.1 ⊓ Z : Subgroup Q) :=
                Finite.card_le_one_iff_subsingleton.mp h1.le
              have : (⟨x, hx⟩ : (H.1 ⊓ Z : Subgroup Q)) = 1 := Subsingleton.elim _ _
              exact Subgroup.mem_bot.mpr (congrArg Subtype.val this)
            · exfalso
              have hle : H.1 ⊓ Z ≤ Z := inf_le_right
              have heq : H.1 ⊓ Z = Z := Subgroup.eq_of_le_of_card_ge hle (by rw [hp', hZ_card])
              have hZleH : Z ≤ H.1 := le_trans (le_of_eq heq.symm) inf_le_left
              exact H.2.2 hZleH
          let T := {K : Subgroup (Q ⧸ Z) // Nat.card K = p ^ k}
          let proj : B → T := fun H =>
            ⟨H.1.map π, by
              let φ : H.1 →* Q ⧸ Z := π.comp H.1.subtype
              have hinj : Function.Injective φ := by
                rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
                intro x hx
                have hxker : x.1 ∈ π.ker := MonoidHom.mem_ker.mp hx
                have hxZ : x.1 ∈ Z := (SetLike.ext_iff.mp hkerπ x.1).mp hxker
                have hxinf : x.1 ∈ H.1 ⊓ Z := ⟨x.2, hxZ⟩
                rw [hdisj H, Subgroup.mem_bot] at hxinf
                exact Subgroup.mem_bot.mpr (Subtype.ext hxinf)
              have hcard_range : Nat.card (H.1.map π) = Nat.card H.1 := by
                let eR : H.1 ≃ H.1.map π := Equiv.ofBijective
                  (fun a => ⟨π a.1, ⟨a.1, a.2, rfl⟩⟩)
                  ⟨fun a b h => hinj (congrArg Subtype.val h),
                   fun ⟨y, a, ha, hy⟩ => ⟨⟨a, ha⟩, Subtype.ext hy⟩⟩
                exact (Nat.card_congr eR).symm
              rw [hcard_range, H.2.1]⟩
          have hfiber : ∀ K : T, Nat.card {H : B // proj H = K} ≤ p ^ k := by
            intro K
            by_cases hne : Nonempty {H : B // proj H = K}
            · obtain ⟨⟨H₀, hH₀⟩⟩ := hne
              have hex : ∀ (H : {H : B // proj H = K}) (h : H₀.1),
                  ∃! a : Z, h.1 * a.1 ∈ H.1.1 := by
                intro H h
                have hmem : π h.1 ∈ H.1.1.map π := by
                  have h1 : H₀.1.map π = K.1 := congrArg Subtype.val hH₀
                  have h2 : H.1.1.map π = K.1 := congrArg Subtype.val H.2
                  rw [h2, ← h1]
                  exact ⟨h.1, h.2, rfl⟩
                rcases hmem with ⟨y, hy, hyπ⟩
                have haKer : h.1⁻¹ * y ∈ π.ker := by
                  rw [MonoidHom.mem_ker, map_mul, map_inv, hyπ, inv_mul_cancel]
                have haZ : h.1⁻¹ * y ∈ Z := (SetLike.ext_iff.mp hkerπ (h.1⁻¹ * y)).mp haKer
                refine ⟨⟨h.1⁻¹ * y, haZ⟩, by simpa using hy, ?_⟩
                intro a ha
                apply Subtype.ext
                have hdiff : (h.1 * a.1)⁻¹ * y ∈ H.1.1 ⊓ Z := by
                  refine ⟨H.1.1.mul_mem (H.1.1.inv_mem ha) hy, ?_⟩
                  have : (h.1 * a.1)⁻¹ * y = a.1⁻¹ * (h.1⁻¹ * y) := by group
                  rw [this]
                  exact Z.mul_mem (Z.inv_mem a.2) haZ
                rw [hdisj H.1, Subgroup.mem_bot] at hdiff
                have heq : h.1 * a.1 = y := inv_mul_eq_one.mp hdiff
                have : a.1 = h.1⁻¹ * y := by rw [← heq]; group
                exact this
              let toHom : {H : B // proj H = K} → (H₀.1 →* Z) := fun H =>
                { toFun := fun h => (hex H h).choose
                  map_one' := by
                    have h1 : ((1 : H₀.1) : Q) * ((1 : Z) : Q) ∈ H.1.1 := by simp
                    exact ((hex H 1).unique (hex H 1).choose_spec.1 h1)
                  map_mul' := fun h₁ h₂ => by
                    let a₁ := (hex H h₁).choose
                    let a₂ := (hex H h₂).choose
                    have hm₁ : h₁.1 * a₁.1 ∈ H.1.1 := (hex H h₁).choose_spec.1
                    have hm₂ : h₂.1 * a₂.1 ∈ H.1.1 := (hex H h₂).choose_spec.1
                    have hmul : (h₁.1 * h₂.1) * (a₁.1 * a₂.1) ∈ H.1.1 := by
                      have hcomm : a₁.1 * h₂.1 = h₂.1 * a₁.1 :=
                        (Subgroup.mem_center_iff.mp (hZ_le_center a₁.2) h₂.1).symm
                      have : (h₁.1 * h₂.1) * (a₁.1 * a₂.1) = (h₁.1 * a₁.1) * (h₂.1 * a₂.1) := by
                        calc (h₁.1 * h₂.1) * (a₁.1 * a₂.1)
                            = h₁.1 * (h₂.1 * a₁.1) * a₂.1 := by group
                          _ = h₁.1 * (a₁.1 * h₂.1) * a₂.1 := by rw [hcomm]
                          _ = (h₁.1 * a₁.1) * (h₂.1 * a₂.1) := by group
                      rw [this]
                      exact H.1.1.mul_mem hm₁ hm₂
                    exact (hex H (h₁ * h₂)).unique (hex H (h₁ * h₂)).choose_spec.1 hmul }
              have hinj : Function.Injective toHom := by
                intro H₁ H₂ hEq
                apply Subtype.ext
                apply Subtype.ext
                have hle : H₁.1.1 ≤ H₂.1.1 := by
                  intro y hy
                  have hmem : π y ∈ H₀.1.map π := by
                    have h1 : H₁.1.1.map π = K.1 := congrArg Subtype.val H₁.2
                    have h0 : H₀.1.map π = K.1 := congrArg Subtype.val hH₀
                    rw [h0, ← h1]
                    exact ⟨y, hy, rfl⟩
                  rcases hmem with ⟨h, hh, hhπ⟩
                  have haKer : h⁻¹ * y ∈ π.ker := by
                    rw [MonoidHom.mem_ker, map_mul, map_inv, hhπ, inv_mul_cancel]
                  have haZ : h⁻¹ * y ∈ Z := (SetLike.ext_iff.mp hkerπ (h⁻¹ * y)).mp haKer
                  let a : Z := ⟨h⁻¹ * y, haZ⟩
                  have ha1 : a = toHom H₁ ⟨h, hh⟩ :=
                    ((hex H₁ ⟨h, hh⟩).unique (by simpa [a] using hy) (hex H₁ ⟨h, hh⟩).choose_spec.1)
                  have ha2 : toHom H₁ ⟨h, hh⟩ = toHom H₂ ⟨h, hh⟩ := DFunLike.congr_fun hEq ⟨h, hh⟩
                  have hmem2 : h * (toHom H₂ ⟨h, hh⟩).1 ∈ H₂.1.1 := (hex H₂ ⟨h, hh⟩).choose_spec.1
                  rw [← ha2, ← ha1] at hmem2
                  simpa [a] using hmem2
                exact Subgroup.eq_of_le_of_card_ge hle (by rw [H₁.1.2.1, H₂.1.2.1])
              have : Finite (H₀.1 →* Z) :=
                Finite.of_injective (fun f : H₀.1 →* Z => (f : H₀.1 → Z)) DFunLike.coe_injective
              exact (Nat.card_le_card_of_injective toHom hinj).trans (card_hom_le_pow hZ_card k H₀.1 H₀.2.1)
            · have : IsEmpty {H : B // proj H = K} := not_nonempty_iff.mp hne
              simp
          have hB_card : Nat.card B ≤ Nat.card T * p ^ k := by
            let _ : Fintype T := Fintype.ofFinite T
            have hsig : Nat.card B = Nat.card (Σ K : T, {H : B // proj H = K}) := by
              let eB : B ≃ Σ K : T, {H : B // proj H = K} :=
                { toFun := fun H => ⟨proj H, ⟨H, rfl⟩⟩
                  invFun := fun s => s.2.1
                  left_inv := fun _ => rfl
                  right_inv := fun ⟨K, ⟨H, hH⟩⟩ => by subst hH; rfl }
              exact Nat.card_congr eB
            rw [hsig, Nat.card_sigma]
            calc ∑ K : T, Nat.card {H : B // proj H = K}
                ≤ ∑ _K : T, p ^ k := Finset.sum_le_sum fun K _ => hfiber K
              _ = Nat.card T * p ^ k := by simp [Nat.card_eq_fintype_card]
          by_cases hke : k ≤ e
          · calc Nat.card B ≤ Nat.card T * p ^ k := hB_card
              _ ≤ (2 ^ e * p ^ (k * (e - k))) * p ^ k := Nat.mul_le_mul_right _ (ih (Q ⧸ Z) hQbar_card k)
              _ = 2 ^ e * p ^ (k * (e - k) + k) := by rw [mul_assoc, ← pow_add]
              _ = 2 ^ e * p ^ (k * (e + 1 - k)) := by
                  congr 2
                  have : e + 1 - k = (e - k) + 1 := by omega
                  rw [this, Nat.mul_add, mul_one]
          · have hk_eq : k = e + 1 := by omega
            have : IsEmpty T := ⟨fun K => by
              have hle : Nat.card K.1 ≤ Nat.card (Q ⧸ Z) :=
                Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card K.1)
              rw [K.2, hQbar_card, hk_eq] at hle
              have hlt : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self e)
              omega⟩
            have hT0 : Nat.card T = 0 := by simp
            rw [hT0, zero_mul] at hB_card
            exact hB_card.trans (Nat.zero_le _)
        rw [hsplit]
        calc Nat.card A + Nat.card B
            ≤ 2 ^ e * p ^ (k * (e + 1 - k)) + 2 ^ e * p ^ (k * (e + 1 - k)) := Nat.add_le_add hA_bound hB_bound
          _ = 2 ^ (e + 1) * p ^ (k * (e + 1 - k)) := by rw [pow_succ']; ring
      · have : IsEmpty {H : Subgroup Q // Nat.card H = p ^ k} := ⟨fun H => by
          have hle : Nat.card H.1 ≤ Nat.card Q :=
            Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H.1)
          rw [H.2, hQ] at hle
          have hlt : p ^ (e + 1) < p ^ k := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
          omega⟩
        simp

private lemma card_subgroups_pgroup_le {p e : ℕ} [hp : Fact p.Prime]
    {Q : Type*} [Group Q] [Finite Q] (hQ : Nat.card Q = p ^ e) :
    (Nat.card (Subgroup Q) : ℝ) ≤ (e + 1 : ℝ) * (2 : ℝ) ^ e * (p : ℝ) ^ ((e : ℝ) ^ 2 / 4) := by
  classical
  have hP : IsPGroup p Q := IsPGroup.of_card hQ
  have : Finite (Subgroup Q) :=
    Finite.of_injective (fun H : Subgroup Q => (H : Set Q)) SetLike.coe_injective
  have hcard_le : ∀ H : Subgroup Q, ∃ k : Fin (e + 1), Nat.card H = p ^ k.val := by
    intro H
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hP.to_subgroup H)
    have hle : p ^ k ≤ p ^ e := by
      rw [← hk, ← hQ]
      exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)
    have hke : k ≤ e := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle
    exact ⟨⟨k, Nat.lt_succ_of_le hke⟩, hk⟩
  let encode : Subgroup Q → Σ k : Fin (e + 1), {H : Subgroup Q // Nat.card H = p ^ k.val} :=
    fun H => ⟨(hcard_le H).choose, ⟨H, (hcard_le H).choose_spec⟩⟩
  have hinj : Function.Injective encode := fun H₁ H₂ h => by
    exact congrArg (fun x : Σ k : Fin (e + 1), {H : Subgroup Q // Nat.card H = p ^ k.val} => x.2.1) h
  have hnat : Nat.card (Subgroup Q) ≤ ∑ k : Fin (e + 1), Nat.card {H : Subgroup Q // Nat.card H = p ^ k.val} := by
    rw [← Nat.card_sigma]
    exact Nat.card_le_card_of_injective encode hinj
  have hcast : (Nat.card (Subgroup Q) : ℝ) ≤
      ∑ k : Fin (e + 1), (Nat.card {H : Subgroup Q // Nat.card H = p ^ k.val} : ℝ) := by
    exact_mod_cast hnat
  refine hcast.trans ?_
  have hterm : ∀ k : Fin (e + 1),
      (Nat.card {H : Subgroup Q // Nat.card H = p ^ k.val} : ℝ) ≤
        (2 : ℝ) ^ e * (p : ℝ) ^ ((e : ℝ) ^ 2 / 4) := by
    intro k
    have h1 : (Nat.card {H : Subgroup Q // Nat.card H = p ^ k.val} : ℝ) ≤
        ((2 ^ e * p ^ (k.val * (e - k.val)) : ℕ) : ℝ) := by
      exact_mod_cast card_subgroups_of_card_eq_pow e Q hQ k.val
    refine h1.trans ?_
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_lt.le)
    have hke : k.val ≤ e := Nat.lt_succ_iff.mp k.2
    have hsubR : ((e - k.val : ℕ) : ℝ) = (e : ℝ) - (k.val : ℝ) := Nat.cast_sub hke
    rw [Nat.cast_mul, hsubR]
    nlinarith [sq_nonneg (2 * (k.val : ℝ) - (e : ℝ))]
  calc ∑ k : Fin (e + 1), (Nat.card {H : Subgroup Q // Nat.card H = p ^ k.val} : ℝ)
      ≤ ∑ _k : Fin (e + 1), (2 : ℝ) ^ e * (p : ℝ) ^ ((e : ℝ) ^ 2 / 4) := Finset.sum_le_sum fun k _ => hterm k
    _ = (e + 1 : ℝ) * ((2 : ℝ) ^ e * (p : ℝ) ^ ((e : ℝ) ^ 2 / 4)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (e + 1 : ℝ) * (2 : ℝ) ^ e * (p : ℝ) ^ ((e : ℝ) ^ 2 / 4) := by ring

private lemma factorization_factorial_mul_le {p : ℕ} [hp : Fact p.Prime] (m : ℕ) :
    (m.factorial).factorization p * (p - 1) ≤ m := by
  have hleg : (m.factorial).factorization p = ∑ k ∈ Finset.Ico 1 (Nat.log p m + 1), m / p ^ k := by
    rw [Nat.factorization_def m.factorial hp.out, padicValNat_factorial (Nat.lt_succ_self _)]
  rw [hleg, Finset.sum_mul]
  have htel : ∀ b : ℕ, (∑ k ∈ Finset.Ico 1 (b + 1), (m / p ^ k) * (p - 1)) + m / p ^ b ≤ m := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ b + 1)]
      have hdiv : p * (m / p ^ (b + 1)) ≤ m / p ^ b := by
        have : m / p ^ (b + 1) = (m / p ^ b) / p := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        rw [this]
        exact Nat.mul_div_le (m / p ^ b) p
      have hp1 : 1 ≤ p := hp.out.pos
      have hstep : (m / p ^ (b + 1)) * (p - 1) + m / p ^ (b + 1) = p * (m / p ^ (b + 1)) := by
        have : p - 1 + 1 = p := Nat.sub_add_cancel hp1
        calc (m / p ^ (b + 1)) * (p - 1) + m / p ^ (b + 1)
            = (m / p ^ (b + 1)) * (p - 1 + 1) := by ring
          _ = (m / p ^ (b + 1)) * p := by rw [this]
          _ = p * (m / p ^ (b + 1)) := mul_comm _ _
      omega
  exact le_trans (Nat.le_add_right _ _) (htel (Nat.log p m))

private lemma p_pow_four_le_two_pow_pred_sq {p : ℕ} (hp : 5 ≤ p) :
    p ^ 4 ≤ 2 ^ ((p - 1) ^ 2) := by
  have h1 : p ≤ 2 ^ (p - 1) := by
    have := Nat.lt_two_pow_self (n := p - 1)
    omega
  have h2 : 4 * (p - 1) ≤ (p - 1) ^ 2 := by
    have : 4 ≤ p - 1 := by omega
    calc 4 * (p - 1) ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ this
      _ = (p - 1) ^ 2 := (sq (p - 1)).symm
  calc p ^ 4 ≤ (2 ^ (p - 1)) ^ 4 := Nat.pow_le_pow_left h1 4
    _ = 2 ^ ((p - 1) * 4) := (pow_mul 2 (p - 1) 4).symm
    _ = 2 ^ (4 * (p - 1)) := by rw [mul_comm]
    _ ≤ 2 ^ ((p - 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) h2

private lemma pgroup_card_le_factorial_mul_sylow {p m : ℕ} (hp : p.Prime)
    (P : Sylow p (Equiv.Perm (Fin m))) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p H} ≤
      m.factorial * Nat.card (Subgroup (P : Subgroup (Equiv.Perm (Fin m)))) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Psub : Subgroup (Equiv.Perm (Fin m)) := P
  let represent (g : Equiv.Perm (Fin m)) : Psub →* Equiv.Perm (Fin m) :=
    (MulAut.conj g).toMonoidHom.comp Psub.subtype
  let f : Equiv.Perm (Fin m) × Subgroup Psub → Subgroup (Equiv.Perm (Fin m)) :=
    fun a => a.2.map (represent a.1)
  have hRange : ∀ H : Subgroup (Equiv.Perm (Fin m)), IsPGroup p H → H ∈ Set.range f := by
    intro H hH
    obtain ⟨Q, hQ⟩ := hH.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin m)) P Q
    have hHle : H ≤ Psub.map (MulAut.conj g).toMonoidHom := by
      intro x hx
      have hxQ : x ∈ (Q : Subgroup _) := hQ hx
      rw [← hg] at hxQ
      exact hxQ
    have hRep : (represent g).range = Psub.map (MulAut.conj g).toMonoidHom := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
    exact ⟨⟨g, H.comap (represent g)⟩, Subgroup.map_comap_eq_self (hRep ▸ hHle)⟩
  let transport (H : {H : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p H}) : Set.range f :=
    ⟨H.1, hRange H.1 H.2⟩
  calc Nat.card {H : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p H}
      ≤ Nat.card (Set.range f) :=
        Nat.card_le_card_of_injective transport
          (fun _ _ h => Subtype.ext (congrArg (fun x : Set.range f => x.val) h))
    _ ≤ Nat.card (Equiv.Perm (Fin m) × Subgroup Psub) := Finite.card_range_le f
    _ = m.factorial * Nat.card (Subgroup Psub) := by
        rw [Nat.card_prod, Nat.card_perm, Nat.card_fin]

theorem p_ge_5_bound :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (p m : ℕ), p.Prime → 5 ≤ p → p ≤ m →
      (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} : ℝ) ≤
        (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  classical
  refine ⟨3, by norm_num, ?_⟩
  intro p m hp hp5 hpm
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p (Equiv.Perm (Fin m)) := default
  let e : ℕ := (m.factorial).factorization p
  have hPcard : Nat.card (P : Subgroup (Equiv.Perm (Fin m))) = p ^ e := by
    have h := P.card_eq_multiplicity
    rw [Nat.card_perm, Nat.card_fin] at h
    exact h
  have he_mul : e * (p - 1) ≤ m := factorization_factorial_mul_le m
  have he_le_m : e ≤ m := by
    have h1 : 1 ≤ p - 1 := by omega
    calc e = e * 1 := (mul_one e).symm
      _ ≤ e * (p - 1) := Nat.mul_le_mul_left e h1
      _ ≤ m := he_mul
  have hm2 : 2 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm2)
  have hfac : (m.factorial : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) := by
    have hPow : (m : ℝ) ^ m = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hm0, Real.rpow_natCast]
    rw [← hPow]
    exact_mod_cast m.factorial_le_pow
  have hppow : (p : ℝ) ^ ((e : ℝ) ^ 2 / 4) ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16) := by
    have hppos : (0 : ℝ) < p := by positivity
    have hlogp : Real.logb 2 (p : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 / 4 := by
      have h4 : ((p ^ 4 : ℕ) : ℝ) ≤ ((2 ^ ((p - 1) ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast p_pow_four_le_two_pow_pred_sq hp5
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h4
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
      push_cast at hlog
      linarith
    have hpe : (p : ℝ) ^ ((e : ℝ) ^ 2 / 4) =
        (2 : ℝ) ^ (((e : ℝ) ^ 2 / 4) * Real.logb 2 (p : ℝ)) := by
      have h1 : (p : ℝ) = (2 : ℝ) ^ (Real.logb 2 (p : ℝ)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hppos).symm
      conv_lhs => rw [h1]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    rw [hpe]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hemR : (e : ℝ) * ((p - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast he_mul
    have hsq : ((e : ℝ) * ((p - 1 : ℕ) : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hemR 2
    have h1 : ((e : ℝ) ^ 2 / 4) * Real.logb 2 (p : ℝ) ≤
        ((e : ℝ) ^ 2 / 4) * (((p - 1 : ℕ) : ℝ) ^ 2 / 4) :=
      mul_le_mul_of_nonneg_left hlogp (by positivity)
    linarith
  have he1 : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
    have hnat : e + 1 ≤ 2 ^ m :=
      (Nat.add_le_add_right he_le_m 1).trans (Nat.lt_two_pow_self (n := m))
    have hc : ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Real.rpow_natCast] using hc
  have h2e : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast he_le_m)
  have hcov : (Nat.card {H : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p H} : ℝ) ≤
      (m.factorial : ℝ) * (Nat.card (Subgroup (P : Subgroup (Equiv.Perm (Fin m)))) : ℝ) := by
    exact_mod_cast pgroup_card_le_factorial_mul_sylow hp P
  have hsub := card_subgroups_pgroup_le hPcard
  calc (Nat.card {H : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p H} : ℝ)
      ≤ (m.factorial : ℝ) * ((e + 1 : ℝ) * (2 : ℝ) ^ e * (p : ℝ) ^ ((e : ℝ) ^ 2 / 4)) :=
        hcov.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) *
          ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16)) := by
        have he1' : (e : ℝ) + 1 ≤ (2 : ℝ) ^ (m : ℝ) := by exact_mod_cast he1
        gcongr
    _ = (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + (m : ℝ) * Real.logb 2 (m : ℝ) + (m : ℝ) + (m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
    _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + 3 * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
end PGeFive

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


theorem main_bo : UpperTabProp → H2 → SmallOrbitsProp := by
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

namespace Aux

open Finset
open scoped BigOperators Pointwise

namespace NilpotentCover

theorem pred_card_le_cover {G : Type} [Group G] [Finite G]
    (P : Subgroup G → Prop)
    (C : Finset (Subgroup G))
    (hCover : ∀ S : Subgroup G, P S →
      ∃ D ∈ C, ∃ g : G, S ≤ D.map (MulAut.conj g).toMonoidHom) :
    Nat.card {S : Subgroup G // P S} ≤
      ∑ D : C, Nat.card G * Nat.card (Subgroup (D.1 : Subgroup G)) := by
  classical
  let I := Σ D : C, G × Subgroup (D.1 : Subgroup G)
  let represent (D : Subgroup G) (g : G) : D →* G :=
    (MulAut.conj g).toMonoidHom.comp D.subtype
  let f (a : I) : Subgroup G := a.2.2.map (represent a.1.1 a.2.1)
  have hRange (S : Subgroup G) (hP : P S) : S ∈ Set.range f := by
    obtain ⟨D, hD, g, hg⟩ := hCover S hP
    have hRep : (represent D g).range = D.map (MulAut.conj g).toMonoidHom := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩; exact ⟨y.1, y.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
    refine ⟨⟨⟨D, hD⟩, g, S.comap (represent D g)⟩, ?_⟩
    exact Subgroup.map_comap_eq_self (hRep ▸ hg)
  let transport (S : {S : Subgroup G // P S}) : Set.range f :=
    ⟨S.1, hRange S.1 S.2⟩
  have hInj : Function.Injective transport := fun _ _ h =>
    Subtype.ext (congrArg (fun S : Set.range f => S.val) h)
  calc
    _ ≤ Nat.card (Set.range f) := Nat.card_le_card_of_injective transport hInj
    _ ≤ Nat.card I := Finite.card_range_le f
    _ = _ := by rw [Nat.card_sigma]; simp only [Nat.card_prod]

private theorem perm_factorial_bound (n : ℕ) (hn : 2 ≤ n) :
    ((2 : ℝ) ^ (n : ℝ)) * (Nat.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have hPow : (n : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 n) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hn0,
      Real.rpow_natCast]
  have hFin : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  calc
    _ ≤ (2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hFin]
      exact_mod_cast n.factorial_le_pow
    _ = (2 : ℝ) ^ ((n : ℝ) + (n : ℝ) * Real.logb 2 n) := by
      rw [hPow, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hlog)]

theorem pred_real_cover_bound (n : ℕ) (hn : 2 ≤ n)
    (P : Subgroup (Equiv.Perm (Fin n)) → Prop)
    (C : Finset (Subgroup (Equiv.Perm (Fin n))))
    (hC : (C.card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ))
    (hCover : ∀ S : Subgroup (Equiv.Perm (Fin n)), P S →
      ∃ D ∈ C, ∃ g : Equiv.Perm (Fin n), S ≤ D.map (MulAut.conj g).toMonoidHom)
    (q : ℝ) (hBound : ∀ D ∈ C, (Nat.card (Subgroup (D : Subgroup (Equiv.Perm (Fin n)))) : ℝ) ≤
      (2 : ℝ) ^ q) :
    (Nat.card {S : Subgroup (Equiv.Perm (Fin n)) // P S} : ℝ) ≤
      (2 : ℝ) ^ (q + 2 * (n : ℝ) * Real.logb 2 n) := by
  have hCast : (Nat.card {S : Subgroup (Equiv.Perm (Fin n)) // P S} : ℝ) ≤
      ∑ D : C, (Nat.card (Equiv.Perm (Fin n)) : ℝ) *
        (Nat.card (Subgroup (D.1 : Subgroup (Equiv.Perm (Fin n)))) : ℝ) := by
    exact_mod_cast pred_card_le_cover P C hCover
  calc
    _ ≤ ∑ D : C, (Nat.card (Equiv.Perm (Fin n)) : ℝ) * (2 : ℝ) ^ q := by
      apply hCast.trans
      exact sum_le_sum (fun D _ => mul_le_mul_of_nonneg_left (hBound D.1 D.2) (by positivity))
    _ = ((C.card : ℝ) * (Nat.card (Equiv.Perm (Fin n)) : ℝ)) * (2 : ℝ) ^ q := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      ring
    _ ≤ ((2 : ℝ) ^ (n : ℝ) * (Nat.card (Equiv.Perm (Fin n)) : ℝ)) * (2 : ℝ) ^ q := by
      gcongr
    _ ≤ (2 : ℝ) ^ (2 * (n : ℝ) * Real.logb 2 n) * (2 : ℝ) ^ q :=
      mul_le_mul_of_nonneg_right (perm_factorial_bound n hn) (by positivity)
    _ = _ := by rw [mul_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

end NilpotentCover

section NCoverSection
open Equiv
namespace NCover

variable {G : Type} [Group G] [Finite G]

-- Project onto one Sylow factor of the finite nilpotent group.
private theorem projection [Group.IsNilpotent G] {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card G).primeFactors) :
    ∃ (P : Sylow p G) (f : G →* P), Function.Surjective f ∧ ¬ p ∣ Nat.card f.ker := by
  classical
  let i : (Nat.card G).primeFactors := ⟨p, hp⟩
  let P : Sylow p G := default
  let e := (Sylow.directProductOfNormal (G := G) (fun _ => inferInstance)).symm
  let f := ((Pi.evalMonoidHom (fun Q : Sylow p G => Q) P).comp
    (Pi.evalMonoidHom (fun j : (Nat.card G).primeFactors => ∀ Q : Sylow (j : ℕ) G, Q) i)).comp
    e.toMonoidHom
  have hs : Function.Surjective f := by
    intro x
    exact ⟨e.symm (Pi.mulSingle i (Pi.mulSingle P x)), by simp [f]⟩
  refine ⟨P, f, hs, ?_⟩
  have hi : f.ker.index = Nat.card P := by
    rw [Subgroup.index_ker, f.range_eq_top_of_surjective hs, Nat.card_congr Subgroup.topEquiv.toEquiv]
  have hc := f.ker.card_mul_index
  rw [hi, ← P.1.index_mul_card] at hc
  have he : Nat.card f.ker = P.1.index := Nat.eq_of_mul_eq_mul_right Nat.card_pos hc
  rw [he]
  exact P.not_dvd_index

-- The kernel has order prime to p, also after restriction to H.
-- Thus projecting H preserves the p-part of its order.
private theorem coordSize {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (f : G →* P) (hf : Function.Surjective f) (hk : ¬ p ∣ Nat.card f.ker)
    (H : Subgroup G) :
    (H.map f).index = p ^ H.index.factorization p := by
  classical
  let k := f.ker.subgroupOf H
  have hn : ¬ p ∣ Nat.card k := by
    intro h
    apply hk
    have he : Nat.card k = Nat.card ((H ⊓ f.ker : Subgroup G)) := by
      change Nat.card (f.ker.subgroupOf H) = _
      rw [← Subgroup.inf_subgroupOf_left f.ker H]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [he] at h
    exact h.trans (Subgroup.card_dvd_of_le inf_le_right)
  have h1 := f.ker.card_mul_index
  rw [Subgroup.index_ker, f.range_eq_top_of_surjective hf, Nat.card_congr Subgroup.topEquiv.toEquiv] at h1
  have h2 := k.card_mul_index
  change Nat.card k * f.ker.relIndex H = _ at h2
  rw [Subgroup.relIndex_ker] at h2
  obtain ⟨b, hb, he⟩ := (Nat.dvd_prime_pow hp.out).mp
    (P.card_eq_multiplicity ▸ (H.map f).index_dvd_card)
  rw [he, ← Nat.factorization_pow_self hp.out (n := b), ← he]
  congr 1
  have val (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
      (a*b).factorization p = a.factorization p + b.factorization p := by
    simp [Nat.factorization_mul ha hb]
  have eqv := congrArg (fun n : ℕ => n.factorization p)
    (show Nat.card k * Nat.card (H.map f) * H.index =
      Nat.card f.ker * (Nat.card (H.map f) * (H.map f).index) by
        rw [h2, H.card_mul_index, (H.map f).card_mul_index, h1])
  rw [val _ _ (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne') H.index_ne_zero_of_finite,
    val _ _ Nat.card_pos.ne' Nat.card_pos.ne',
    val _ _ Nat.card_pos.ne' (mul_ne_zero Nat.card_pos.ne' (H.map f).index_ne_zero_of_finite),
    val _ _ Nat.card_pos.ne' (H.map f).index_ne_zero_of_finite,
    Nat.factorization_eq_zero_of_not_dvd hn, Nat.factorization_eq_zero_of_not_dvd hk] at eqv
  omega


private abbrev Axis (m p : ℕ) := Fin (p ^ m.factorization p)
private abbrev Grid (m : ℕ) := ∀ p : m.primeFactors, Axis m p
private noncomputable def selected (m : ℕ) (p : m.primeFactors) :
    Sylow (p : ℕ) (Perm (Axis m p)) := default
private abbrev Actors (m : ℕ) := ∀ p : m.primeFactors, selected m p

private theorem nilActors (m : ℕ) : Group.IsNilpotent (Actors m) := by
  have (p : m.primeFactors) : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have (p : m.primeFactors) : Group.IsNilpotent (selected m p) :=
    (selected m p).isPGroup'.isNilpotent
  exact Group.isNilpotent_pi

private def actGrid (m : ℕ) : Actors m →* Perm (Grid m) where
  toFun u := Equiv.piCongrRight fun p => (u p).val
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def cardEquiv {A B : Type} [Finite A] [Finite B]
    (h : Nat.card A = Nat.card B) : A ≃ B := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

private theorem fitAxis {p : ℕ} [Fact p.Prime] {P : Type} [Group P] (hP : IsPGroup p P)
    {A B : Type} [MulAction P A] [Finite A] [Finite B] (h : Nat.card A = Nat.card B)
    (L : Sylow p (Perm B)) :
    ∃ e : A ≃ B, ∀ g : P, ∃ u : L, ∀ x : A, e (g • x) = u.val (e x) := by
  classical
  let e := cardEquiv h
  let rho := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom P A)
  obtain ⟨Q, hQ⟩ := (hP.of_surjective rho.rangeRestrict rho.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨b, hb⟩ := MulAction.exists_smul_eq (Perm B) Q L
  refine ⟨e.trans b, fun g => ?_⟩
  have hu : (MulAut.conj b) (rho g) ∈ L := by
    rw [← hb]
    exact ⟨rho g, hQ ⟨g, rfl⟩, rfl⟩
  refine ⟨⟨_, hu⟩, fun x => ?_⟩
  change b (e (g • x)) = b (e (g • e.symm (b.symm (b (e x)))))
  simp

private theorem oneAxis [Group.IsNilpotent G] (H : Subgroup G)
    (p : H.index.primeFactors) :
    ∃ (K : Subgroup G) (c : G ⧸ H → Axis H.index p),
      H ≤ K ∧ K.index = (p : ℕ) ^ H.index.factorization p ∧
      (∀ x y : G, c x = c y ↔ x⁻¹*y ∈ K) ∧
      ∀ g : G, ∃ u : selected H.index p, ∀ z, c (g • z) = u.val (c z) := by
  classical
  have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hd := (Nat.dvd_of_mem_primeFactors p.2).trans H.index_dvd_card
  obtain ⟨P, f, hf, hk⟩ := projection (G := G) (Nat.mem_primeFactors.mpr ⟨Fact.out, hd, Nat.card_pos.ne'⟩)
  let J := H.map f
  have hsize := coordSize P f hf hk H
  obtain ⟨e, he⟩ := fitAxis (A := P ⧸ J) P.isPGroup'
    (by rw [Nat.card_fin]; exact hsize) (selected H.index p)
  let t : G ⧸ H → P ⧸ J := Quotient.map' f (fun a b hab => by
    apply (QuotientGroup.leftRel_apply).2
    rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem f (QuotientGroup.leftRel_apply.mp hab))
  refine ⟨J.comap f, e ∘ t, Subgroup.le_comap_map f H, (J.index_comap_of_surjective hf).trans hsize, ?_, ?_⟩
  · intro x y
    change e (QuotientGroup.mk (f x)) = e (QuotientGroup.mk (f y)) ↔ f (x⁻¹*y) ∈ J
    rw [e.injective.eq_iff, QuotientGroup.eq, map_mul, map_inv]
  · intro g
    obtain ⟨u, hu⟩ := he (f g)
    refine ⟨u, fun z => Quotient.inductionOn' z (fun x => ?_)⟩
    change e (QuotientGroup.mk (f (g*x))) = u.val (e (QuotientGroup.mk (f x)))
    rw [map_mul]
    exact hu (QuotientGroup.mk (f x))

private theorem fitCosets [Group.IsNilpotent G] (H : Subgroup G) :
    ∃ e : G ⧸ H ≃ Grid H.index, ∀ g : G, ∃ u : Actors H.index,
      ∀ z, e (g • z) = actGrid _ u (e z) := by
  classical
  choose K c hle hsize hsame hact using oneAxis H
  let J := iInf K
  have hHJ : H ≤ J := le_iInf hle
  -- Every prime-power factor of the original index divides the intersection index.
  have hJI : H.index ∣ J.index := by
    apply (Nat.factorization_le_iff_dvd H.index_ne_zero_of_finite J.index_ne_zero_of_finite).mp
    intro p
    by_cases hp : p ∈ H.index.primeFactors
    · have hd := Subgroup.index_dvd_of_le (iInf_le K ⟨p, hp⟩)
      rw [hsize] at hd
      exact ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization J.index_ne_zero_of_finite).mp hd
    · have hz : H.index.factorization p = 0 := by
        simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp
          (show p ∉ H.index.factorization.support by simpa using hp))
      rw [hz]
      exact Nat.zero_le _
  have hEq : H = J := by
    by_contra hn
    exact (not_lt_of_ge (Nat.le_of_dvd J.index_ne_zero_of_finite.bot_lt hJI)) (Subgroup.index_strictAnti (lt_of_le_of_ne hHJ hn))
  let t : G ⧸ H → Grid H.index := fun z p => c p z
  have hinj : Function.Injective t := by
    intro a b
    induction a using Quotient.inductionOn' with
    | _ x =>
      induction b using Quotient.inductionOn' with
      | _ y =>
        intro h
        apply QuotientGroup.eq.mpr
        rw [hEq]
        exact Subgroup.mem_iInf.mpr fun p => (hsame p x y).mp (congrFun h p)
  refine ⟨Equiv.ofBijective t ((Nat.bijective_iff_injective_and_card t).mpr ⟨hinj, ?_⟩), ?_⟩
  · change H.index = Nat.card (∀ p : H.index.primeFactors, Axis H.index p)
    rw [Nat.card_pi]
    simpa only [Axis, Nat.card_fin] using Nat.prod_primeFactors_coe_pow_factorization H.index_ne_zero_of_finite
  · intro g
    choose u hu using fun p => hact p g
    exact ⟨u, fun z => funext fun p => hu p z⟩


private abbrev Block {n : ℕ} (a : Nat.Partition n) := ↥a.parts.toEnumFinset
private abbrev degree {n : ℕ} {a : Nat.Partition n} (j : Block a) := j.val.1
private abbrev Model {n : ℕ} (a : Nat.Partition n) := Σ j : Block a, Grid (degree j)
private abbrev BlockActors {n : ℕ} (a : Nat.Partition n) := ∀ j : Block a, Actors (degree j)

private noncomputable def blockAct {n : ℕ} (a : Nat.Partition n) : BlockActors a →* Perm (Model a) :=
  (Perm.sigmaCongrRightHom _).comp (MonoidHom.pi fun j =>
    (actGrid (degree j)).comp (Pi.evalMonoidHom _ j))

private theorem matchIndices {I J : Type} [Fintype I] [Fintype J] (m : I → ℕ) (d : J → ℕ)
    (h : Finset.univ.val.map m = Finset.univ.val.map d) :
    ∃ r : I ≃ J, ∀ i, d (r i) = m i := by
  classical
  have hc {A : Type} [Fintype A] (f : A → ℕ) (k : ℕ) :
      Nat.card {i // f i = k} = (Finset.univ.val.map f).count k := by
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype, Multiset.count_map,
      ← Finset.filter_val, eq_comm]
  let v (k : ℕ) : {i // m i = k} ≃ {j // d j = k} := cardEquiv (by rw [hc, hc, h])
  exact ⟨Equiv.ofFiberEquiv v, Equiv.ofFiberEquiv_map v⟩

private theorem fitCosetsOfSize [Group.IsNilpotent G] (H : Subgroup G) (m : ℕ)
    (hm : H.index = m) :
    ∃ e : G ⧸ H ≃ Grid m, ∀ g : G, ∃ u : Actors m, ∀ z, e (g • z) = actGrid m u (e z) := by
  subst m
  exact fitCosets H

private theorem modelAction {n : ℕ} (S : Subgroup (Perm (Fin n))) [Group.IsNilpotent S] :
    ∃ (a : Nat.Partition n) (E : Model a ≃ Fin n),
      ∀ g : S, ∃ u : BlockActors a, ∀ x, E (blockAct a u x) = g.val (E x) := by
  classical
  let I := Quotient (MulAction.orbitRel S (Fin n))
  let : Fintype I := Fintype.ofFinite _
  let H (i : I) := MulAction.stabilizer S i.out
  let m (i : I) := (H i).index
  let E₀ : Fin n ≃ Σ i : I, S ⧸ H i := MulAction.selfEquivSigmaOrbitsQuotientStabilizer S (Fin n)
  let a : Nat.Partition n := {
    parts := Finset.univ.val.map m
    parts_pos := by
      intro k hk
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hk
      exact (H i).index_ne_zero_of_finite.bot_lt
    parts_sum := by
      change ∑ i, m i = n
      simpa only [Nat.card_sigma, Nat.card_fin, m, Subgroup.index] using Nat.card_congr E₀.symm }
  have hD : Finset.univ.val.map (degree (a := a)) = a.parts := by
    change Finset.univ.val.map (Prod.fst ∘ (Subtype.val : Block a → ℕ × ℕ)) = _
    rw [← Multiset.map_map]
    rw [← Finset.attach_eq_univ, Finset.attach_val, Multiset.attach_map_val]
    exact a.parts.map_toEnumFinset_fst
  -- Match equal-sized orbits to the numbered occurrences of that part.
  obtain ⟨r, hr⟩ := matchIndices m (degree (a := a)) hD.symm
  choose e he using fun j : Block a => fitCosetsOfSize (H (r.symm j)) (degree j)
    (by simpa using (hr (r.symm j)).symm)
  let E : Model a ≃ Fin n := ((Equiv.sigmaCongrRight fun j => (e j).symm).trans
    (Equiv.sigmaCongrLeft (β := fun i => S ⧸ H i) r.symm)).trans E₀.symm
  refine ⟨a, E, fun g => ?_⟩
  choose u hu using fun j => he j g
  refine ⟨u, ?_⟩
  rintro ⟨j, x⟩
  have hx : (e j).symm (actGrid _ (u j) x) = g • (e j).symm x := by
    apply (e j).injective
    simpa using (hu j ((e j).symm x)).symm
  change MulAction.ofQuotientStabilizer S _ ((e j).symm (actGrid _ (u j) x)) =
    g • MulAction.ofQuotientStabilizer S _ ((e j).symm x)
  rw [hx, MulAction.ofQuotientStabilizer_smul]

private noncomputable def cover {n : ℕ} (a : Nat.Partition n) : Subgroup (Perm (Fin n)) := by
  classical
  exact if h : Nonempty (Model a ≃ Fin n) then
    (h.some.permCongrHom.toMonoidHom.comp (blockAct a)).range else ⊥

private theorem nilCover {n : ℕ} (a : Nat.Partition n) : Group.IsNilpotent (cover a) := by
  classical
  have (j : Block a) : Group.IsNilpotent (Actors (degree j)) := nilActors _
  have : Group.IsNilpotent (BlockActors a) := Group.isNilpotent_pi
  by_cases h : Nonempty (Model a ≃ Fin n)
  · let f := h.some.permCongrHom.toMonoidHom.comp (blockAct a)
    have he : cover a = f.range := dif_pos h
    rw [he]
    exact Group.nilpotent_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  · have he : cover a = ⊥ := dif_neg h
    rw [he]
    infer_instance


private theorem modelAction_bounded {n C : ℕ} (S : Subgroup (Perm (Fin n))) [Group.IsNilpotent S]
    (hOrb : ∀ x : Fin n, Nat.card (MulAction.orbit S x) < C) :
    ∃ (a : Nat.Partition n) (E : Model a ≃ Fin n),
      (∀ d ∈ a.parts, d < C) ∧
      ∀ g : S, ∃ u : BlockActors a, ∀ x, E (blockAct a u x) = g.val (E x) := by
  classical
  let I := Quotient (MulAction.orbitRel S (Fin n))
  let : Fintype I := Fintype.ofFinite _
  let H (i : I) := MulAction.stabilizer S i.out
  let m (i : I) := (H i).index
  let E₀ : Fin n ≃ Σ i : I, S ⧸ H i := MulAction.selfEquivSigmaOrbitsQuotientStabilizer S (Fin n)
  let a : Nat.Partition n := {
    parts := Finset.univ.val.map m
    parts_pos := by
      intro k hk
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hk
      exact (H i).index_ne_zero_of_finite.bot_lt
    parts_sum := by
      change ∑ i, m i = n
      simpa only [Nat.card_sigma, Nat.card_fin, m, Subgroup.index] using Nat.card_congr E₀.symm }
  have hParts_lt : ∀ d ∈ a.parts, d < C := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hd
    have hidx : m i = Nat.card (MulAction.orbit S i.out) := by
      simpa only [m, H, Subgroup.index] using
        (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer S i.out)).symm
    rw [hidx]
    exact hOrb i.out
  have hD : Finset.univ.val.map (degree (a := a)) = a.parts := by
    change Finset.univ.val.map (Prod.fst ∘ (Subtype.val : Block a → ℕ × ℕ)) = _
    rw [← Multiset.map_map]
    rw [← Finset.attach_eq_univ, Finset.attach_val, Multiset.attach_map_val]
    exact a.parts.map_toEnumFinset_fst
  obtain ⟨r, hr⟩ := matchIndices m (degree (a := a)) hD.symm
  choose e he using fun j : Block a => fitCosetsOfSize (H (r.symm j)) (degree j)
    (by simpa using (hr (r.symm j)).symm)
  let E : Model a ≃ Fin n := ((Equiv.sigmaCongrRight fun j => (e j).symm).trans
    (Equiv.sigmaCongrLeft (β := fun i => S ⧸ H i) r.symm)).trans E₀.symm
  refine ⟨a, E, hParts_lt, fun g => ?_⟩
  choose u hu using fun j => he j g
  refine ⟨u, ?_⟩
  rintro ⟨j, x⟩
  have hx : (e j).symm (actGrid _ (u j) x) = g • (e j).symm x := by
    apply (e j).injective
    simpa using (hu j ((e j).symm x)).symm
  change MulAction.ofQuotientStabilizer S _ ((e j).symm (actGrid _ (u j) x)) =
    g • MulAction.ofQuotientStabilizer S _ ((e j).symm x)
  rw [hx, MulAction.ofQuotientStabilizer_smul]

private theorem cover_orbits_lt {n C : ℕ} (hC : 2 ≤ C) (a : Nat.Partition n)
    (ha : ∀ d ∈ a.parts, d < C) :
    ∀ x : Fin n, Nat.card (MulAction.orbit (cover a) x) < C := by
  classical
  intro x
  by_cases h : Nonempty (Model a ≃ Fin n)
  · have hcov : cover a = (h.some.permCongrHom.toMonoidHom.comp (blockAct a)).range := dif_pos h
    rw [hcov]
    let b : Model a ≃ Fin n := h.some
    let p0 : Model a := b.symm x
    have hsub : MulAction.orbit (b.permCongrHom.toMonoidHom.comp (blockAct a)).range x ⊆
        Set.range (fun g : Grid (degree p0.1) => b ⟨p0.1, g⟩) := by
      rintro y ⟨⟨σ, hσ⟩, rfl⟩
      rcases hσ with ⟨u, rfl⟩
      refine ⟨actGrid (degree p0.1) (u p0.1) p0.2, ?_⟩
      change b ⟨p0.1, actGrid (degree p0.1) (u p0.1) p0.2⟩ =
        b (blockAct a u (b.symm x))
      rfl
    have hle1 : Nat.card (MulAction.orbit (b.permCongrHom.toMonoidHom.comp (blockAct a)).range x) ≤
        Nat.card (Set.range (fun g : Grid (degree p0.1) => b ⟨p0.1, g⟩)) := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle2 : Nat.card (Set.range (fun g : Grid (degree p0.1) => b ⟨p0.1, g⟩)) ≤
        Nat.card (Grid (degree p0.1)) := Finite.card_range_le _
    have hmem : degree p0.1 ∈ a.parts := by
      rw [← a.parts.map_toEnumFinset_fst]
      exact Multiset.mem_map_of_mem Prod.fst p0.1.2
    have hpos : degree p0.1 ≠ 0 := (a.parts_pos hmem).ne'
    have hgrid : Nat.card (Grid (degree p0.1)) = degree p0.1 := by
      change Nat.card (∀ p : (degree p0.1).primeFactors, Axis (degree p0.1) p) = degree p0.1
      rw [Nat.card_pi]
      simpa only [Axis, Nat.card_fin] using (Nat.prod_primeFactors_coe_pow_factorization hpos).symm
    exact lt_of_le_of_lt ((hle1.trans hle2).trans hgrid.le) (ha _ hmem)
  · have hcov : cover a = ⊥ := dif_neg h
    rw [hcov]
    have horb : MulAction.orbit (⊥ : Subgroup (Perm (Fin n))) x = {x} := by
      ext y
      simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩
        change g x = x
        rw [Subgroup.mem_bot.mp hg]
        rfl
      · rintro rfl
        exact ⟨1, rfl⟩
    rw [horb, Nat.card_coe_set_eq, Set.ncard_singleton]
    omega

end NCover
end NCoverSection

private theorem family_cover (n : ℕ) (_hn : 2 ≤ n) :
    ∃ D : Nat.Partition n → Subgroup (Equiv.Perm (Fin n)),
      (∀ a, Group.IsNilpotent (D a)) ∧
      ∀ S : Subgroup (Equiv.Perm (Fin n)), Group.IsNilpotent S →
        ∃ a : Nat.Partition n, ∃ g : Equiv.Perm (Fin n),
          S ≤ (D a).map (MulAut.conj g).toMonoidHom := by
  classical
  refine ⟨NCover.cover, NCover.nilCover, ?_⟩
  intro S hS
  obtain ⟨a, E, hE⟩ := NCover.modelAction S
  have h : Nonempty (NCover.Model a ≃ Fin n) := ⟨E⟩
  let b := h.some
  let g := b.symm.trans E
  refine ⟨a, g, ?_⟩
  intro x hx
  obtain ⟨u, hu⟩ := hE ⟨x, hx⟩
  refine ⟨b.permCongrHom (NCover.blockAct a u), ?_, ?_⟩
  · unfold NCover.cover
    rw [dif_pos h]
    exact ⟨u, rfl⟩
  · apply Equiv.ext
    intro y
    change E (b.symm (b (NCover.blockAct a u (b.symm (b (E.symm y)))))) = x y
    simpa using hu (E.symm y)

namespace OMAProof.NilpotentSylow

theorem le_of_comap_eq {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (P : (p : (Nat.card G).primeFactors) → Sylow p G) (H K : Subgroup G)
    (h : ∀ p, H.comap (P p).1.subtype = K.comap (P p).1.subtype) : H ≤ K := by
  have key : ∀ p : (Nat.card G).primeFactors, ∀ Q : Subgroup G, Q ≤ H →
      IsPGroup (p : ℕ) Q → Q ≤ K := by
    intro p Q hQH hQ x hx
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    obtain ⟨S, hS⟩ := hQ.exists_le_sylow
    let u := Sylow.unique_of_normal (P p) inferInstance
    have hSP : S = P p := Subsingleton.elim _ _
    have hxP : x ∈ ((P p : Sylow (p : ℕ) G) : Subgroup G) := hSP ▸ hS hx
    have hmem : (⟨x, hxP⟩ : ((P p : Sylow (p : ℕ) G) : Subgroup G)) ∈
        H.comap (P p).1.subtype := hQH hx
    rw [h p] at hmem
    exact hmem
  have hLH : H ⊓ K ≤ H := inf_le_left
  suffices hc : Nat.card H ≤ Nat.card (H ⊓ K : Subgroup G) by
    have heq := Subgroup.eq_of_le_of_card_ge hLH hc
    rw [← heq]
    exact inf_le_right
  apply Nat.le_of_dvd Nat.card_pos
  rw [← Nat.factorization_prime_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  by_cases hqd : q ∣ Nat.card H
  · have hqG : q ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqd.trans (Subgroup.card_subgroup_dvd_card H),
        Nat.card_pos.ne'⟩
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q H))
    have hQ'H : (Q : Subgroup H).map H.subtype ≤ H := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hQ'p : IsPGroup q ((Q : Subgroup H).map H.subtype) := Q.isPGroup'.map H.subtype
    have hQ'K := key ⟨q, hqG⟩ _ hQ'H hQ'p
    have hle : (Q : Subgroup H).map H.subtype ≤ H ⊓ K := le_inf hQ'H hQ'K
    have hcard : Nat.card ((Q : Subgroup H).map H.subtype) =
        q ^ (Nat.card H).factorization q := by
      rw [Subgroup.card_map_of_injective H.subtype_injective]
      exact Q.card_eq_multiplicity
    have hdvd : q ^ (Nat.card H).factorization q ∣ Nat.card (H ⊓ K : Subgroup G) :=
      hcard ▸ Subgroup.card_dvd_of_le hle
    exact (hq.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd
  · rw [Nat.factorization_eq_zero_of_not_dvd hqd]
    exact Nat.zero_le _

end OMAProof.NilpotentSylow

namespace OMA.Erdos1162OrbitBudget

open Finset

private theorem product_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (N : ℕ) (hcop : (s : Set ι).Pairwise (fun i j => (f i).Coprime (f j)))
    (hdvd : ∀ i ∈ s, f i ∣ N) :
    (∏ i ∈ s, f i) ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro i hi
      exact hcop (mem_insert_self a s) (mem_insert_of_mem hi)
        (fun he => ha (he.symm ▸ hi))
    · exact hdvd a (mem_insert_self a s)
    · exact ih (hcop.mono (by
        intro i hi
        exact mem_insert_of_mem hi)) fun i hi => hdvd i (mem_insert_of_mem hi)

private theorem sum_le_product_of_two_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (htwo : ∀ i ∈ s, 2 ≤ f i) : (∑ i ∈ s, f i) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi⟩ := hs
      have hi' := ih fun j hj => htwo j (mem_insert_of_mem hj)
      have hsum : f i ≤ ∑ j ∈ s, f j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      have hp : 2 ≤ ∏ j ∈ s, f j :=
        (htwo i (mem_insert_of_mem hi)).trans (hsum.trans hi')
      exact (Nat.add_le_add_left hi' _).trans (Nat.add_le_mul (htwo a (mem_insert_self a s)) hp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

/-- A set of pairwise coprime divisors of a positive number, all at least two,
has total size at most that number. -/
theorem sum_le_of_pairwise_coprime_divisors {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {N : ℕ} (hN : 0 < N)
    (hcop : (s : Set ι).Pairwise (fun i j => (f i).Coprime (f j)))
    (hsize : ∀ i ∈ s, 2 ≤ f i ∧ f i ∣ N) :
    (∑ i ∈ s, f i) ≤ N :=
  (sum_le_product_of_two_le s f (fun i hi => (hsize i hi).1)).trans
    (Nat.le_of_dvd hN (product_dvd_of_pairwise_coprime s f N hcop (fun i hi => (hsize i hi).2)))

end OMA.Erdos1162OrbitBudget

namespace OMA.Erdos1162OrbitCard

open MulAction
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- The orbit of a normal subgroup has cardinality dividing that of the containing orbit. -/
theorem orbit_ncard_dvd_of_normal (N : Subgroup G) [N.Normal] (x : X) :
    (orbit N x).ncard ∣ (orbit G x).ncard := by
  let a : orbit G x := ⟨x, mem_orbit_self x⟩
  have himage : Subtype.val '' orbit N a = orbit N x := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_subgroup_orbit_iff.mp hz)
    · intro hy
      exact ⟨⟨y, orbit_subgroup_subset N x hy⟩, mem_subgroup_orbit_iff.mpr hy, rfl⟩
  have hcard : (orbit N a).ncard = (orbit N x).ncard := by
    rw [← himage, Subtype.val_injective.injOn.ncard_image]
  simpa only [hcard, Nat.card_coe_set_eq] using
    (IsBlock.orbit_of_normal (G := G) (N := N) a).ncard_dvd_card
      ⟨a, mem_orbit_self a⟩

/-- Every orbit of a Sylow subgroup is a prime power. -/
theorem sylow_orbit_ncard_eq_pow [Finite X] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (x : X) : ∃ k : ℕ, (orbit (P : Subgroup G) x).ncard = p ^ k := by
  simpa only [Nat.card_coe_set_eq] using P.isPGroup'.card_orbit x

/-- A Sylow orbit in a nilpotent action has size dividing its containing orbit size. -/
theorem sylow_orbit_ncard_dvd [Finite G] [Group.IsNilpotent G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (x : X) :
    (orbit (P : Subgroup G) x).ncard ∣ (orbit G x).ncard :=
  orbit_ncard_dvd_of_normal (P : Subgroup G) x

/-- A nontrivial Sylow orbit has at least as many points as its prime. -/
theorem prime_le_sylow_orbit_ncard [Finite X] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (x : X) (h : 1 < (orbit (P : Subgroup G) x).ncard) :
    p ≤ (orbit (P : Subgroup G) x).ncard := by
  obtain ⟨k, hk⟩ := sylow_orbit_ncard_eq_pow P x
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun he => by simp [hk, he] at h
  rw [hk]
  exact Nat.le_of_dvd (pow_pos (Fact.out (p := p.Prime)).pos k)
    (dvd_pow_self _ hkpos.ne')

/-- Sylow orbit cardinalities at distinct primes are coprime. -/
theorem sylow_orbit_ncard_coprime [Finite X] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (P : Sylow p G) (Q : Sylow q G) (hpq : p ≠ q) (x y : X) :
    (orbit (P : Subgroup G) x).ncard.Coprime (orbit (Q : Subgroup G) y).ncard := by
  obtain ⟨k, hk⟩ := sylow_orbit_ncard_eq_pow P x
  obtain ⟨l, hl⟩ := sylow_orbit_ncard_eq_pow Q y
  rw [hk, hl]
  exact Nat.coprime_pow_primes k l Fact.out Fact.out hpq

end OMA.Erdos1162OrbitCard

namespace OMA.Erdos1162SylowCentralizer

theorem sylow_sup_centralizer_eq_top {G : Type*} [Group G] [Finite G]
    (hG : Group.IsNilpotent G) {p : ℕ} (hp : p.Prime) (P : Sylow p G) :
    (P : Subgroup G) ⊔ Subgroup.centralizer ((P : Subgroup G) : Set G) = ⊤ := by
  classical
  let _ : Group.IsNilpotent G := hG
  let _ : Fact p.Prime := ⟨hp⟩
  let C := Subgroup.centralizer ((P : Subgroup G) : Set G)
  let K := (P : Subgroup G) ⊔ C
  change K = ⊤
  by_contra hK
  have hIndex : K.index ≠ 1 := fun h => hK (Subgroup.index_eq_one.mp h)
  obtain ⟨q, hq, hqIndex⟩ := Nat.exists_prime_and_dvd hIndex
  let _ : Fact q.Prime := ⟨hq⟩
  let Q : Sylow q G := default
  have hQ : (Q : Subgroup G) ≤ K := by
    by_cases hqp : q = p
    · subst q
      exact (Q.isPGroup'.le_sylow_of_normal P).trans le_sup_left
    · have hDisj : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
        IsPGroup.disjoint_of_ne p q (fun h => hqp h.symm) _ _ P.isPGroup' Q.isPGroup'
      have hCentral : (Q : Subgroup G) ≤ C := by
        intro x hx
        refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
        exact (Subgroup.commute_of_normal_of_disjoint _ _ inferInstance inferInstance
          hDisj y x hy hx).eq
      exact hCentral.trans le_sup_right
  exact Q.not_dvd_index (hqIndex.trans (Subgroup.index_dvd_of_le hQ))

theorem sylow_mul_centralizer {G : Type*} [Group G] [Finite G]
    (hG : Group.IsNilpotent G) {p : ℕ} (hp : p.Prime) (P : Sylow p G) (g : G) :
    ∃ a : P, ∃ b : Subgroup.centralizer ((P : Subgroup G) : Set G),
      g = (a : G) * (b : G) := by
  let _ : Group.IsNilpotent G := hG
  let _ : Fact p.Prime := ⟨hp⟩
  have hg : g ∈ (P : Subgroup G) ⊔ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
    rw [sylow_sup_centralizer_eq_top hG hp P]
    exact Subgroup.mem_top _
  obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab.symm⟩

end OMA.Erdos1162SylowCentralizer

namespace OMA.Erdos1162FaithfulSelected

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] [Finite X]

private abbrev ActiveOrbit (P : Subgroup G) :=
  {ω : orbitRel.Quotient G X // 1 < Nat.card (orbit P ω.out)}

private abbrev SelectedPoints (P : Subgroup G) :=
  Σ ω : ActiveOrbit (X := X) P, orbit P ω.val.out

private theorem fixes_all_of_fixes_representative_orbits (P : Subgroup G)
    (factor : ∀ g : G, ∃ a : P, ∃ b : Subgroup.centralizer (P : Set G),
      g = (a : G) * (b : G)) (u : P)
    (fix : ∀ w : ActiveOrbit (X := X) P, ∀ y : orbit P w.val.out, u • y = y)
    (x : X) : u • x = x := by
  let w : orbitRel.Quotient G X := Quotient.mk'' x
  have hx : x ∈ w.orbit := (orbitRel.Quotient.mem_orbit).mpr rfl
  rw [orbitRel.Quotient.orbit_eq_orbit_out w Quotient.out_eq'] at hx
  obtain ⟨g, hg⟩ := hx
  obtain ⟨a, b, rfl⟩ := factor g
  have ha' : (a : G) * (b : G) = (b : G) * (a : G) :=
    Subgroup.mem_centralizer_iff.mp b.property a a.property
  have hu' : (u : G) * (b : G) = (b : G) * (u : G) :=
    Subgroup.mem_centralizer_iff.mp b.property u u.property
  let y : orbit P w.out := ⟨a • w.out, mem_orbit w.out a⟩
  have hy : u • y = y := by
    by_cases h : 1 < Nat.card (orbit P w.out)
    · exact fix ⟨w, h⟩ y
    · have : Subsingleton (orbit P w.out) := Finite.card_le_one_iff_subsingleton.mp (le_of_not_gt h)
      exact Subsingleton.elim _ _
  have hy' : (u : G) • (y : X) = y := congrArg Subtype.val hy
  have hx' : (b : G) • (y : X) = x := by
    change ((a : G) * (b : G)) • w.out = x at hg
    rw [← hg, ha', mul_smul]
    rfl
  change (u : G) • x = x
  calc
    (u : G) • x = (u : G) • ((b : G) • (y : X)) := by rw [hx']
    _ = (b : G) • ((u : G) • (y : X)) := by rw [← mul_smul, hu', mul_smul]
    _ = x := by rw [hy', hx']

private theorem selectedAction_injective [FaithfulSMul G X] (P : Subgroup G)
    (factor : ∀ g : G, ∃ a : P, ∃ b : Subgroup.centralizer (P : Set G),
      g = (a : G) * (b : G)) :
    Function.Injective (MulAction.toPermHom P (SelectedPoints (X := X) P)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro u hu
  change (MulAction.toPermHom P (SelectedPoints (X := X) P)) u = 1 at hu
  apply Subgroup.mem_bot.mpr
  apply eq_of_smul_eq_smul (α := X)
  intro x
  rw [one_smul]
  apply fixes_all_of_fixes_representative_orbits P factor u _ x
  intro w y
  have h := congrArg (fun σ : Equiv.Perm (SelectedPoints (X := X) P) => σ ⟨w, y⟩) hu
  exact heq_iff_eq.mp (Sigma.ext_iff.mp h).2

private theorem activeOrbit_nonempty [FaithfulSMul G X] (P : Subgroup G) [Nontrivial P]
    (factor : ∀ g : G, ∃ a : P, ∃ b : Subgroup.centralizer (P : Set G),
      g = (a : G) * (b : G)) : Nonempty (ActiveOrbit (X := X) P) := by
  obtain ⟨u, hu⟩ := exists_ne (1 : P)
  by_contra noOrbit
  apply hu
  apply selectedAction_injective (X := X) P factor
  apply Equiv.ext
  intro z
  exact (noOrbit ⟨z.1⟩).elim

end OMA.Erdos1162FaithfulSelected

namespace OMA.Erdos1162SelectedDegree

open Finset MulAction
open scoped BigOperators

variable {D X : Type*} [Group D] [MulAction D X]
  [Fintype (orbitRel.Quotient D X)]

private noncomputable def selectedDegree (P : Subgroup D) : ℕ :=
  ∑ w ∈ (univ : Finset (orbitRel.Quotient D X)).filter
    (fun w => 1 < Nat.card (orbit P w.out)), Nat.card (orbit P w.out)

private theorem selectedDegree_eq_card [Finite X] (P : Subgroup D) :
    selectedDegree (X := X) P =
      Nat.card (Σ w : {w : orbitRel.Quotient D X // 1 < Nat.card (orbit P w.out)},
        orbit P w.val.out) := by
  classical
  rw [Nat.card_sigma]
  unfold selectedDegree
  exact Finset.sum_subtype
    (p := fun w : orbitRel.Quotient D X => 1 < Nat.card (orbit P w.out))
    ((univ : Finset (orbitRel.Quotient D X)).filter (fun w => 1 < Nat.card (orbit P w.out)))
    (fun w => by simp only [mem_filter, mem_univ, true_and]) (fun w => Nat.card (orbit P w.out))

omit [Fintype (orbitRel.Quotient D X)] in
private theorem orbit_sum_le [Finite D] [Finite X] (hD : Group.IsNilpotent D)
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) (w : orbitRel.Quotient D X) :
    (∑ p : (Nat.card D).primeFactors,
      if 1 < Nat.card (orbit (P p : Subgroup D) w.out) then
        Nat.card (orbit (P p : Subgroup D) w.out) else 0) ≤ Nat.card (orbit D w.out) := by
  classical
  let _ : Group.IsNilpotent D := hD
  let S := (Nat.card D).primeFactors
  let size (p : S) := Nat.card (orbit (P p : Subgroup D) w.out)
  let active := (univ : Finset S).filter (fun p => 1 < size p)
  have hN : 0 < Nat.card (orbit D w.out) := by
    let _ : Nonempty (orbit D w.out) := ⟨⟨w.out, mem_orbit_self _⟩⟩
    exact Nat.card_pos
  change (∑ p : S, if 1 < size p then size p else 0) ≤ _
  calc
    _ = ∑ p ∈ active, size p := by simp only [active, sum_filter]
    _ ≤ _ := by
      apply OMA.Erdos1162OrbitBudget.sum_le_of_pairwise_coprime_divisors active size hN
      · intro p _ q _ hpq
        let _ : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        let _ : Fact (Nat.Prime (q : ℕ)) := ⟨Nat.prime_of_mem_primeFactors q.property⟩
        have hne : (p : ℕ) ≠ (q : ℕ) := fun h => hpq (Subtype.ext h)
        simpa only [size, Nat.card_coe_set_eq] using
          OMA.Erdos1162OrbitCard.sylow_orbit_ncard_coprime (P p) (P q) hne w.out w.out
      · intro p hp
        let _ : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        have hActive : 1 < size p := (mem_filter.mp hp).2
        refine ⟨by omega, ?_⟩
        simpa only [size, Nat.card_coe_set_eq] using
          OMA.Erdos1162OrbitCard.sylow_orbit_ncard_dvd (P p) w.out

private theorem sum_selectedDegree_le [Finite D] [Finite X] (hD : Group.IsNilpotent D)
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) :
    (∑ p : (Nat.card D).primeFactors, selectedDegree (X := X) (P p : Subgroup D)) ≤
      Nat.card X := by
  classical
  simp_rw [selectedDegree, sum_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ w : orbitRel.Quotient D X, Nat.card (orbit D w.out) :=
      sum_le_sum (fun w _ => orbit_sum_le hD P w)
    _ = Nat.card X := Nat.card_sigma.symm.trans
      (Nat.card_congr (selfEquivSigmaOrbits D X).symm)

private theorem sum_degree_le [Finite D] [Finite X] (hD : Group.IsNilpotent D)
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) {m : ℕ → ℕ}
    (hm : ∀ p : (Nat.card D).primeFactors, m p = selectedDegree (X := X) (P p : Subgroup D)) :
    (∑ p ∈ (Nat.card D).primeFactors, m p) ≤ Nat.card X := by
  rw [← Finset.sum_finset_coe]
  exact (sum_congr rfl (fun p _ => hm p)).le.trans (sum_selectedDegree_le hD P)

end OMA.Erdos1162SelectedDegree

namespace OMA.Erdos1162ActionCore

open Finset MulAction
open OMA.Erdos1162FaithfulSelected OMA.Erdos1162SelectedDegree

private theorem sylow_nontrivial {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p ∈ (Nat.card G).primeFactors) (P : Sylow p G) : Nontrivial P := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hprime⟩
  have h := Nat.dvd_of_mem_primeFactors hp
  rw [← (P : Subgroup G).card_mul_index] at h
  have hdvd : p ∣ Nat.card P := (hprime.dvd_mul.mp h).resolve_right P.not_dvd_index
  exact Finite.one_lt_card_iff_nontrivial.mp (hprime.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hdvd))

private theorem prime_le_selectedDegree {D X : Type*} [Group D] [Finite D]
    [MulAction D X] [Finite X] [FaithfulSMul D X] [Fintype (orbitRel.Quotient D X)]
    (hD : Group.IsNilpotent D) {p : ℕ} (hp : p ∈ (Nat.card D).primeFactors) (P : Sylow p D) :
    p ≤ selectedDegree (X := X) (P : Subgroup D) := by
  classical
  have hprime := Nat.prime_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hprime⟩
  let _ : Nontrivial P := sylow_nontrivial hp P
  obtain ⟨w, hw⟩ := (activeOrbit_nonempty (X := X) (P : Subgroup D)
    (OMA.Erdos1162SylowCentralizer.sylow_mul_centralizer hD hprime P)).some
  have hsize := OMA.Erdos1162OrbitCard.prime_le_sylow_orbit_ncard P w.out
    (by simpa only [Nat.card_coe_set_eq] using hw)
  unfold selectedDegree
  have hwActive : w ∈ (univ : Finset (orbitRel.Quotient D X)).filter (fun j =>
      1 < Nat.card (orbit (P : Subgroup D) j.out)) := mem_filter.mpr ⟨mem_univ w, hw⟩
  have hsum := Finset.single_le_sum (f := fun j : orbitRel.Quotient D X =>
    Nat.card (orbit (P : Subgroup D) j.out)) (fun _ _ => Nat.zero_le _) hwActive
  exact (show p ≤ Nat.card (orbit (P : Subgroup D) w.out) by
    simpa only [Nat.card_coe_set_eq] using hsize).trans hsum

private theorem faithful_sylow_degrees (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : Group.IsNilpotent D) (P : (p : (Nat.card D).primeFactors) → Sylow p D) :
    ∃ m : ℕ → ℕ, (∀ p ∈ (Nat.card D).primeFactors, p ≤ m p) ∧
      (∑ p ∈ (Nat.card D).primeFactors, m p) ≤ n ∧
      ∀ p, ∃ f : P p →* Equiv.Perm (Fin (m p)), Function.Injective f := by
  classical
  let _ : Fintype (orbitRel.Quotient D (Fin n)) := Fintype.ofFinite _
  let S := (Nat.card D).primeFactors
  let m (p : ℕ) := if hp : p ∈ S then selectedDegree (X := Fin n) (P ⟨p, hp⟩ : Subgroup D) else 0
  have hm (p : S) : m p = selectedDegree (X := Fin n) (P p : Subgroup D) := dif_pos p.property
  refine ⟨m, fun p hp => ?_, ?_, fun p => ?_⟩
  · rw [hm (⟨p, hp⟩ : S)]
    exact prime_le_selectedDegree (X := Fin n) hD hp (P ⟨p, hp⟩)
  · simpa only [Nat.card_fin] using sum_degree_le (X := Fin n) hD P hm
  · let T := SelectedPoints (X := Fin n) (P p : Subgroup D)
    have hT : Nat.card T = m p := by
      rw [hm p, selectedDegree_eq_card]
    let e := Finite.equivFinOfCardEq hT
    refine ⟨e.permCongrHom.toMonoidHom.comp (toPermHom (P p) T),
      e.permCongrHom.injective.comp ?_⟩
    exact selectedAction_injective (P p : Subgroup D)
      (OMA.Erdos1162SylowCentralizer.sylow_mul_centralizer hD
        (Nat.prime_of_mem_primeFactors p.property) (P p))


private theorem faithful_sylow_degrees_bounded (n C : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : Group.IsNilpotent D) (hDorb : ∀ x : Fin n, Nat.card (MulAction.orbit D x) < C)
    (P : (p : (Nat.card D).primeFactors) → Sylow p D) :
    ∃ m : ℕ → ℕ, (∀ p ∈ (Nat.card D).primeFactors, p ≤ m p) ∧
      (∑ p ∈ (Nat.card D).primeFactors, m p) ≤ n ∧
      ∀ p, ∃ f : P p →* Equiv.Perm (Fin (m p)), Function.Injective f ∧
        ∀ (K : Subgroup (P p)) (i : Fin (m p)),
          Nat.card (MulAction.orbit (K.map f) i) < C := by
  classical
  let _ : Fintype (orbitRel.Quotient D (Fin n)) := Fintype.ofFinite _
  let S := (Nat.card D).primeFactors
  let m (p : ℕ) := if hp : p ∈ S then selectedDegree (X := Fin n) (P ⟨p, hp⟩ : Subgroup D) else 0
  have hm (p : S) : m p = selectedDegree (X := Fin n) (P p : Subgroup D) := dif_pos p.property
  refine ⟨m, fun p hp => ?_, ?_, fun p => ?_⟩
  · rw [hm (⟨p, hp⟩ : S)]
    exact prime_le_selectedDegree (X := Fin n) hD hp (P ⟨p, hp⟩)
  · simpa only [Nat.card_fin] using sum_degree_le (X := Fin n) hD P hm
  · let T := SelectedPoints (X := Fin n) (P p : Subgroup D)
    have hT : Nat.card T = m p := by
      rw [hm p, selectedDegree_eq_card]
    let e := Finite.equivFinOfCardEq hT
    let f : P p →* Equiv.Perm (Fin (m p)) :=
      e.permCongrHom.toMonoidHom.comp (toPermHom (P p) T)
    refine ⟨f, e.permCongrHom.injective.comp ?_, ?_⟩
    · exact selectedAction_injective (P p : Subgroup D)
        (OMA.Erdos1162SylowCentralizer.sylow_mul_centralizer hD
          (Nat.prime_of_mem_primeFactors p.property) (P p))
    · intro K i
      let z0 : T := e.symm i
      let w := z0.1
      have hsub : MulAction.orbit (K.map f) i ⊆
          Set.range (fun y : orbit (P p : Subgroup D) w.val.out => e ⟨w, y⟩) := by
        rintro j ⟨⟨σ, hσ⟩, rfl⟩
        rcases hσ with ⟨u, _, rfl⟩
        refine ⟨u • z0.2, ?_⟩
        change e ⟨w, u • z0.2⟩ = e ((toPermHom (P p) T u) (e.symm i))
        rfl
      have hle1 : Nat.card (MulAction.orbit (K.map f) i) ≤
          Nat.card (Set.range (fun y : orbit (P p : Subgroup D) w.val.out => e ⟨w, y⟩)) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle2 : Nat.card (Set.range (fun y : orbit (P p : Subgroup D) w.val.out => e ⟨w, y⟩)) ≤
          Nat.card (orbit (P p : Subgroup D) w.val.out) := Finite.card_range_le _
      have hle3 : Nat.card (orbit (P p : Subgroup D) w.val.out) ≤
          Nat.card (orbit D w.val.out) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_le_ncard (MulAction.orbit_subgroup_subset (P p : Subgroup D) w.val.out)
          (Set.toFinite _)
      exact lt_of_le_of_lt ((hle1.trans hle2).trans hle3) (hDorb w.val.out)

end OMA.Erdos1162ActionCore

private theorem family_cover_bounded (n C : ℕ) (hC : 2 ≤ C) :
    ∃ (F : Finset (Subgroup (Equiv.Perm (Fin n)))),
      F.card ≤ 2 ^ n ∧
      (∀ D ∈ F, Group.IsNilpotent D ∧ ∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) ∧
      ∀ S : Subgroup (Equiv.Perm (Fin n)),
        (Group.IsNilpotent S ∧ ∀ x : Fin n, Nat.card (MulAction.orbit S x) < C) →
        ∃ D ∈ F, ∃ g : Equiv.Perm (Fin n), S ≤ D.map (MulAut.conj g).toMonoidHom := by
  classical
  let Pset : Finset (Nat.Partition n) :=
    Finset.univ.filter (fun a : Nat.Partition n => ∀ d ∈ a.parts, d < C)
  let F : Finset (Subgroup (Equiv.Perm (Fin n))) := Pset.image NCover.cover
  refine ⟨F, ?_, ?_, ?_⟩
  · calc F.card ≤ Pset.card := Finset.card_image_le
      _ ≤ Fintype.card (Nat.Partition n) := by
          simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ Pset)
      _ ≤ Fintype.card (Composition n) :=
          Fintype.card_le_of_surjective (Nat.Partition.ofComposition n)
            Nat.Partition.ofComposition_surj
      _ = 2 ^ (n - 1) := composition_card n
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  · intro D hD
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hD
    have ha' : ∀ d ∈ a.parts, d < C := (Finset.mem_filter.mp ha).2
    exact ⟨NCover.nilCover a, NCover.cover_orbits_lt hC a ha'⟩
  · rintro S ⟨hSnil, hSorb⟩
    let _ : Group.IsNilpotent S := hSnil
    obtain ⟨a, E, ha_lt, hE⟩ := NCover.modelAction_bounded S hSorb
    have ha_mem : a ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_lt⟩
    have hne : Nonempty (NCover.Model a ≃ Fin n) := ⟨E⟩
    let b := hne.some
    let g := b.symm.trans E
    refine ⟨NCover.cover a, Finset.mem_image_of_mem NCover.cover ha_mem, g, ?_⟩
    intro x hx
    obtain ⟨u, hu⟩ := hE ⟨x, hx⟩
    refine ⟨b.permCongrHom (NCover.blockAct a u), ?_, ?_⟩
    · unfold NCover.cover
      rw [dif_pos hne]
      exact ⟨u, rfl⟩
    · apply Equiv.ext
      intro y
      change E (b.symm (b (NCover.blockAct a u (b.symm (b (E.symm y)))))) = x y
      simpa using hu (E.symm y)

private theorem sylow_factors_bounded (n C : ℕ) (D : Subgroup (Equiv.Perm (Fin n)))
    (hD : Group.IsNilpotent D) (hDorb : ∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) :
    ∃ (S : Finset ℕ) (m : ℕ → ℕ),
      (∀ p ∈ S, p.Prime ∧ p ≤ m p) ∧ (∑ p ∈ S, m p) ≤ n ∧
      Nat.card (Subgroup D) ≤
        ∏ p ∈ S, Nat.card {P : Subgroup (Equiv.Perm (Fin (m p))) //
          IsPGroup p P ∧ ∀ i : Fin (m p), Nat.card (MulAction.orbit P i) < C} := by
  classical
  let S := (Nat.card D).primeFactors
  let P (p : S) : Sylow p D := default
  obtain ⟨m, hm, hSum, hActions⟩ :=
    OMA.Erdos1162ActionCore.faithful_sylow_degrees_bounded n C D hD hDorb P
  let act (p : S) := (hActions p).choose
  have hAct (p : S) : Function.Injective (act p) := (hActions p).choose_spec.1
  have hActOrb (p : S) : ∀ (K : Subgroup (P p)) (i : Fin (m p)),
      Nat.card (MulAction.orbit (K.map (act p)) i) < C := (hActions p).choose_spec.2
  let T (p : ℕ) := {K : Subgroup (Equiv.Perm (Fin (m p))) //
    IsPGroup p K ∧ ∀ i : Fin (m p), Nat.card (MulAction.orbit K i) < C}
  let encode (H : Subgroup D) (p : S) : T p :=
    ⟨(H.comap (P p).1.subtype).map (act p),
      ((P p).isPGroup'.to_subgroup _).map (act p),
      hActOrb p (H.comap (P p).1.subtype)⟩
  have hEncode : Function.Injective encode := by
    intro H K h
    have hcomap : ∀ p : S, H.comap (P p).1.subtype = K.comap (P p).1.subtype := by
      intro p
      apply Subgroup.map_injective (hAct p)
      exact congrArg Subtype.val (congrFun h p)
    exact le_antisymm
      (OMAProof.NilpotentSylow.le_of_comap_eq P H K hcomap)
      (OMAProof.NilpotentSylow.le_of_comap_eq P K H fun p => (hcomap p).symm)
  refine ⟨S, m, fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hm p hp⟩, hSum, ?_⟩
  calc
    _ ≤ Nat.card (∀ p : S, T p) := Nat.card_le_card_of_injective encode hEncode
    _ = ∏ p : S, Nat.card (T p) := Nat.card_pi
    _ = _ := Finset.prod_finset_coe (fun p => Nat.card (T p)) S

private theorem sum_exponents_le_sixteenth (S : Finset ℕ) (m : ℕ → ℕ) (n : ℕ) (γ : ℝ)
    (hp : ∀ p ∈ S, 2 ≤ p) (hm : ∀ p ∈ S, p ≤ m p)
    (hn : ∑ p ∈ S, m p ≤ n) (hγ : 0 ≤ γ) :
    (∑ p ∈ S, ((m p : ℝ) ^ 2 / 16 + γ * (m p : ℝ) * Real.logb 2 (m p : ℝ))) ≤
      (n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ) := by
  have hsum : (∑ p ∈ S, (m p : ℝ)) ≤ n := by exact_mod_cast hn
  have hlogn : 0 ≤ Real.logb 2 (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hnpos)
  have hsq : ∑ p ∈ S, (m p : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun p _ => Nat.cast_nonneg (m p)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => Nat.cast_nonneg (m p)) hsum 2)
  calc
    _ ≤ ∑ p ∈ S, ((m p : ℝ) ^ 2 / 16 + γ * (m p : ℝ) * Real.logb 2 (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hpS
      have hm₂ : (2 : ℝ) ≤ m p := by exact_mod_cast (hp p hpS).trans (hm p hpS)
      have hm₀ : (0 : ℝ) < m p := by linarith
      have hmn : (m p : ℝ) ≤ n := (Finset.single_le_sum
        (fun i _ => Nat.cast_nonneg (m i)) hpS).trans hsum
      apply add_le_add le_rfl
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num) hm₀ hmn)
        (mul_nonneg hγ (Nat.cast_nonneg _))
    _ = (∑ p ∈ S, (m p : ℝ) ^ 2) / 16 +
        γ * (∑ p ∈ S, (m p : ℝ)) * Real.logb 2 (n : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right hsq (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hγ) hlogn)

private theorem count_product_le {ι : Type*} (S : Finset ι) (count : ι → ℕ) (weight : ι → ℝ)
    (budget : ℝ) (hcount : ∀ i ∈ S, (count i : ℝ) ≤ (2 : ℝ) ^ weight i)
    (hbudget : ∑ i ∈ S, weight i ≤ budget) :
    ((∏ i ∈ S, count i : ℕ) : ℝ) ≤ (2 : ℝ) ^ budget := by
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ i ∈ S, (2 : ℝ) ^ weight i :=
      Finset.prod_le_prod (fun i _ => Nat.cast_nonneg (count i)) hcount
    _ = (2 : ℝ) ^ (∑ i ∈ S, weight i) :=
      (Real.rpow_sum_of_pos (by norm_num) weight S).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hbudget

private theorem bound_mono {m : ℕ} {a b : ℝ} (hm : 2 ≤ m) (hab : a ≤ b) :
    (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + a * (m : ℝ) * Real.logb 2 (m : ℝ)) ≤
      (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + b * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hlog : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hm₁
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg m)) hlog))


private lemma bounded_pgroup_card_le (p m C : ℕ) :
    Nat.card {P : Subgroup (Equiv.Perm (Fin m)) //
      IsPGroup p P ∧ ∀ i : Fin m, Nat.card (MulAction.orbit P i) < C} ≤
    Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} := by
  let f : {P : Subgroup (Equiv.Perm (Fin m)) //
      IsPGroup p P ∧ ∀ i : Fin m, Nat.card (MulAction.orbit P i) < C} →
      {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} :=
    fun P => ⟨P.1, P.2.1⟩
  exact Nat.card_le_card_of_injective f fun _ _ h =>
    Subtype.ext (congrArg (fun x : {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} => x.1) h)

end Aux

theorem main : H1 → H2 →
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1.H1 := by
  classical
  intro h3 hProp74 C
  by_cases hC : 2 ≤ C
  · obtain ⟨γ5, hγ5, h5⟩ := PGeFive.p_ge_5_bound
    obtain ⟨γ3, hγ3, h3'⟩ := h3
    obtain ⟨γ2, hγ2, h2⟩ := BoundedOrb.main_bo UpperTab.main_proof hProp74 C
    let γ := max γ5 (max γ3 γ2)
    have hγ : 0 ≤ γ := hγ5.trans (le_max_left _ _)
    have hCounts : ∀ (p m : ℕ), p.Prime → p ≤ m →
        (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) //
          IsPGroup p P ∧ ∀ i : Fin m, Nat.card (MulAction.orbit P i) < C} : ℝ) ≤
          (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
      intro p m hp hpm
      have hm : 2 ≤ m := hp.two_le.trans hpm
      by_cases hp5 : 5 ≤ p
      · have hle : (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) //
            IsPGroup p P ∧ ∀ i : Fin m, Nat.card (MulAction.orbit P i) < C} : ℝ) ≤
            (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} : ℝ) := by
          exact_mod_cast Aux.bounded_pgroup_card_le p m C
        exact hle.trans ((h5 p m hp hp5 hpm).trans (Aux.bound_mono hm (le_max_left _ _)))
      · have hp_cases : p = 2 ∨ p = 3 := by
          have h2le : 2 ≤ p := hp.two_le
          have hpne4 : p ≠ 4 := fun h4 => absurd (h4 ▸ hp) (by decide)
          omega
        rcases hp_cases with rfl | rfl
        · exact (h2 m).trans
            (Aux.bound_mono hm ((le_max_right _ _).trans (le_max_right _ _)))
        · have hle : (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) //
              IsPGroup 3 P ∧ ∀ i : Fin m, Nat.card (MulAction.orbit P i) < C} : ℝ) ≤
              (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ) := by
            exact_mod_cast Aux.bounded_pgroup_card_le 3 m C
          exact hle.trans ((h3' m hpm).trans
            (Aux.bound_mono hm ((le_max_left _ _).trans (le_max_right _ _))))
    refine ⟨γ + 2, by positivity, ?_⟩
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨F, hFcard, hFprop, hFcov⟩ := Aux.family_cover_bounded n C hC
      have hFcard' : (F.card : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hFcard
      let q : ℝ := (n : ℝ) ^ 2 / 16 + γ * (n : ℝ) * Real.logb 2 (n : ℝ)
      have hLocal (D : Subgroup (Equiv.Perm (Fin n))) (hD : D ∈ F) :
          (Nat.card (Subgroup D) : ℝ) ≤ (2 : ℝ) ^ q := by
        obtain ⟨S, m, hp, hm, hDcount⟩ :=
          Aux.sylow_factors_bounded n C D (hFprop D hD).1 (hFprop D hD).2
        let A (p : ℕ) := Nat.card {P : Subgroup (Equiv.Perm (Fin (m p))) //
          IsPGroup p P ∧ ∀ i : Fin (m p), Nat.card (MulAction.orbit P i) < C}
        let e (p : ℕ) := (m p : ℝ) ^ 2 / 16 + γ * (m p : ℝ) * Real.logb 2 (m p : ℝ)
        have hCount (p : ℕ) (hpS : p ∈ S) : (A p : ℝ) ≤ (2 : ℝ) ^ e p :=
          hCounts p (m p) (hp p hpS).1 (hp p hpS).2
        have hSum : (∑ p ∈ S, e p) ≤ q :=
          Aux.sum_exponents_le_sixteenth S m n γ
            (fun p h => (hp p h).1.two_le) (fun p h => (hp p h).2) hm hγ
        exact (by exact_mod_cast hDcount :
            (Nat.card (Subgroup D) : ℝ) ≤ ((∏ p ∈ S, A p : ℕ) : ℝ)).trans
          (Aux.count_product_le S A e q hCount hSum)
      have h := Aux.NilpotentCover.pred_real_cover_bound n hn
        (fun H => Group.IsNilpotent H ∧ ∀ i : Fin n, Nat.card (MulAction.orbit H i) < C)
        F hFcard' hFcov q hLocal
      refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlogle : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) hn0 (by linarith)
      dsimp only [q]
      have hmul := mul_le_mul_of_nonneg_left hlogle (show (0 : ℝ) ≤ (γ + 2) * (n : ℝ) by positivity)
      linarith
    · have hsub : Subsingleton {H : Subgroup (Equiv.Perm (Fin n)) //
          Group.IsNilpotent H ∧ ∀ i : Fin n, Nat.card (MulAction.orbit H i) < C} := by
        have : Subsingleton (Fin n) := ⟨fun x y => Fin.ext (by omega)⟩
        have : Subsingleton (Equiv.Perm (Fin n)) :=
          ⟨fun f g => Equiv.ext fun x => Subsingleton.elim _ _⟩
        have : Subsingleton (Subgroup (Equiv.Perm (Fin n))) := ⟨fun x y => by
          ext g; rw [Subsingleton.elim g 1]; simp⟩
        exact ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
      have hcard : Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
          Group.IsNilpotent H ∧ ∀ i : Fin n, Nat.card (MulAction.orbit H i) < C} ≤ 1 :=
        Finite.card_le_one_iff_subsingleton.mpr hsub
      refine (show (_ : ℝ) ≤ 1 by exact_mod_cast hcard).trans ?_
      apply Real.one_le_rpow (by norm_num)
      have hlog0 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      positivity
  · refine ⟨0, le_rfl, ?_⟩
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hsub : Subsingleton {H : Subgroup (Equiv.Perm (Fin 0)) //
          Group.IsNilpotent H ∧ ∀ i : Fin 0, Nat.card (MulAction.orbit H i) < C} := by
        have : Subsingleton (Equiv.Perm (Fin 0)) :=
          ⟨fun f g => Equiv.ext fun x => Fin.elim0 x⟩
        have : Subsingleton (Subgroup (Equiv.Perm (Fin 0))) := ⟨fun x y => by
          ext g; rw [Subsingleton.elim g 1]; simp⟩
        exact ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
      have hr : (Nat.card {H : Subgroup (Equiv.Perm (Fin 0)) //
          Group.IsNilpotent H ∧ ∀ i : Fin 0, Nat.card (MulAction.orbit H i) < C} : ℝ) ≤ 1 := by
        exact_mod_cast Finite.card_le_one_iff_subsingleton.mpr hsub
      simpa using hr
    · have hemp : IsEmpty {H : Subgroup (Equiv.Perm (Fin n)) //
          Group.IsNilpotent H ∧ ∀ i : Fin n, Nat.card (MulAction.orbit H i) < C} := ⟨fun H => by
        let i0 : Fin n := ⟨0, hn⟩
        have hpos : 0 < Nat.card (MulAction.orbit H.1 i0) := by
          have : Nonempty (MulAction.orbit H.1 i0) := ⟨⟨i0, MulAction.mem_orbit_self i0⟩⟩
          exact Nat.card_pos
        have hlt := H.2.2 i0
        omega⟩
      have hzero : Nat.card {H : Subgroup (Equiv.Perm (Fin n)) //
          Group.IsNilpotent H ∧ ∀ i : Fin n, Nat.card (MulAction.orbit H i) < C} = 0 := by
        let _ : Fintype {H : Subgroup (Equiv.Perm (Fin n)) //
            Group.IsNilpotent H ∧ ∀ i : Fin n, Nat.card (MulAction.orbit H i) < C} := Fintype.ofIsEmpty
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_eq_zero
      rw [hzero, Nat.cast_zero]
      positivity

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H1_R1
