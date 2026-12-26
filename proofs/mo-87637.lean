import OMAStatements.S_mo_87637
import Mathlib

open OMA.S_mo_87637

namespace OMAMo87637Proof

private lemma aff_lie_part (k : Type) [Field k] [CharZero k] :
    (∀ u : AffSL2 k, affBracket u u = 0) ∧
    (∀ u v w : AffSL2 k,
      affBracket u (affBracket v w) + affBracket v (affBracket w u) +
      affBracket w (affBracket u v) = 0) := by
  have hbr_skew : ∀ X Y b : SL2B, sl2Br k X Y b = -sl2Br k Y X b := by
    intro X Y b; cases X <;> cases Y <;> cases b <;> simp [sl2Br]
  have hform_sym : ∀ X Y : SL2B, sl2Form k X Y = sl2Form k Y X := by
    intro X Y; cases X <;> cases Y <;> simp [sl2Form]
  have hbr_jac : ∀ X Y Z b : SL2B,
      (sl2Br k Y Z .E * sl2Br k X .E b + sl2Br k Y Z .F * sl2Br k X .F b + sl2Br k Y Z .H * sl2Br k X .H b) +
      (sl2Br k Z X .E * sl2Br k Y .E b + sl2Br k Z X .F * sl2Br k Y .F b + sl2Br k Z X .H * sl2Br k Y .H b) +
      (sl2Br k X Y .E * sl2Br k Z .E b + sl2Br k X Y .F * sl2Br k Z .F b + sl2Br k X Y .H * sl2Br k Z .H b) = 0 := by
    intro X Y Z b; cases X <;> cases Y <;> cases Z <;> cases b <;> simp [sl2Br] <;> norm_num
  have hcoc : ∀ (X Y Z : SL2B) (l m n : ℤ),
      (if l + (m + n) = 0 then (l : k) * (sl2Br k Y Z .E * sl2Form k X .E + sl2Br k Y Z .F * sl2Form k X .F + sl2Br k Y Z .H * sl2Form k X .H) else 0) +
      (if m + (n + l) = 0 then (m : k) * (sl2Br k Z X .E * sl2Form k Y .E + sl2Br k Z X .F * sl2Form k Y .F + sl2Br k Z X .H * sl2Form k Y .H) else 0) +
      (if n + (l + m) = 0 then (n : k) * (sl2Br k X Y .E * sl2Form k Z .E + sl2Br k X Y .F * sl2Form k Z .F + sl2Br k X Y .H * sl2Form k Z .H) else 0) = 0 := by
    intro X Y Z l m n
    rw [show l + (m + n) = l + m + n by omega, show m + (n + l) = l + m + n by omega,
      show n + (l + m) = l + m + n by omega]
    split_ifs with h
    · have hc1 : (sl2Br k Y Z .E * sl2Form k X .E + sl2Br k Y Z .F * sl2Form k X .F + sl2Br k Y Z .H * sl2Form k X .H) =
          (sl2Br k X Y .E * sl2Form k Z .E + sl2Br k X Y .F * sl2Form k Z .F + sl2Br k X Y .H * sl2Form k Z .H) := by
        cases X <;> cases Y <;> cases Z <;> simp [sl2Br, sl2Form]
      have hc2 : (sl2Br k Z X .E * sl2Form k Y .E + sl2Br k Z X .F * sl2Form k Y .F + sl2Br k Z X .H * sl2Form k Y .H) =
          (sl2Br k X Y .E * sl2Form k Z .E + sl2Br k X Y .F * sl2Form k Z .F + sl2Br k X Y .H * sl2Form k Z .H) := by
        cases X <;> cases Y <;> cases Z <;> simp [sl2Br, sl2Form]
      rw [hc1, hc2]
      have hcast : (l : k) + (m : k) + (n : k) = 0 := by exact_mod_cast h
      linear_combination hcast * (sl2Br k X Y .E * sl2Form k Z .E + sl2Br k X Y .F * sl2Form k Z .F + sl2Br k X Y .H * sl2Form k Z .H)
    · simp
  have hbr_add_l : ∀ u1 u2 w : AffSL2 k, affBracket (u1 + u2) w = affBracket u1 w + affBracket u2 w := by
    intro ⟨u1, c1⟩ ⟨u2, c2⟩ ⟨w, d⟩; apply Prod.ext
    · simp only [affBracket, Prod.fst_add]
      exact Finsupp.sum_add_index' (fun _ => by simp [Finsupp.sum_zero_index]) (fun p a b => by
        simp only [add_mul, ← Finsupp.sum_add]
        refine Finsupp.sum_congr fun q _ => ?_
        simp only [Finsupp.single_add]; abel)
    · simp only [affBracket, Prod.fst_add, Prod.snd_add]
      exact Finsupp.sum_add_index' (fun _ => by simp) (fun p a b => by
        rw [← Finsupp.sum_add]; refine Finsupp.sum_congr fun q _ => ?_
        split_ifs <;> ring)
  have hbr_add_r : ∀ u w1 w2 : AffSL2 k, affBracket u (w1 + w2) = affBracket u w1 + affBracket u w2 := by
    intro ⟨u, c⟩ ⟨w1, d1⟩ ⟨w2, d2⟩; apply Prod.ext
    · simp only [affBracket, Prod.fst_add]
      rw [← Finsupp.sum_add]; refine Finsupp.sum_congr fun p _ => ?_
      exact Finsupp.sum_add_index' (fun _ => by simp) (fun q a b => by
        simp only [mul_add, add_mul, Finsupp.single_add]; abel)
    · simp only [affBracket, Prod.fst_add, Prod.snd_add]
      rw [← Finsupp.sum_add]; refine Finsupp.sum_congr fun p _ => ?_
      exact Finsupp.sum_add_index' (fun _ => by simp) (fun q a b => by
        split_ifs <;> ring)
  have hbr_skew_full : ∀ u w : AffSL2 k, affBracket u w = -affBracket w u := by
    intro ⟨u, c⟩ ⟨w, d⟩
    apply Prod.ext
    · change u.sum (fun p a => w.sum _) = -(w.sum (fun q b => u.sum _))
      rw [Finsupp.sum_comm]; rw [← Finsupp.sum_neg]
      refine Finsupp.sum_congr fun q _ => ?_
      rw [← Finsupp.sum_neg]; refine Finsupp.sum_congr fun p _ => ?_
      simp only [hbr_skew q.1 p.1, mul_neg, mul_comm (u p) (w q), add_comm q.2 p.2,
        Finsupp.single_neg, neg_add]; abel
    · change u.sum (fun p a => w.sum _) = -(w.sum (fun q b => u.sum _))
      rw [Finsupp.sum_comm, ← Finsupp.sum_neg]
      refine Finsupp.sum_congr fun q _ => ?_
      rw [← Finsupp.sum_neg]; refine Finsupp.sum_congr fun p _ => ?_
      rw [add_comm p.2 q.2]; split_ifs with h
      · have hq : (q.2 : k) = -(p.2 : k) := by
          have : (q.2 : k) + (p.2 : k) = 0 := by exact_mod_cast h
          linear_combination this
        rw [hq, hform_sym q.1 p.1]; ring
      · simp
  have hbr_single : ∀ (p q : SL2B × ℤ) (a b : k) (c d : k),
      affBracket (Finsupp.single p a, c) (Finsupp.single q b, d) =
        (Finsupp.single (SL2B.E, p.2 + q.2) (a * b * sl2Br k p.1 q.1 .E) +
         Finsupp.single (SL2B.F, p.2 + q.2) (a * b * sl2Br k p.1 q.1 .F) +
         Finsupp.single (SL2B.H, p.2 + q.2) (a * b * sl2Br k p.1 q.1 .H),
         if p.2 + q.2 = 0 then a * b * (p.2 : k) * sl2Form k p.1 q.1 else 0) := by
    intro p q a b c d; apply Prod.ext
    · dsimp only [affBracket]
      rw [Finsupp.sum_single_index (by rw [Finsupp.sum]; simp [zero_mul]),
          Finsupp.sum_single_index (by simp only [mul_zero, zero_mul, Finsupp.single_zero, add_zero])]
    · dsimp only [affBracket]
      rw [Finsupp.sum_single_index (by rw [Finsupp.sum]; simp [zero_mul]),
          Finsupp.sum_single_index (by simp only [mul_zero, zero_mul, ite_self])]
  have hbr_zero_c_l : ∀ c : k, ∀ w : AffSL2 k, affBracket (0, c) w = 0 := fun c ⟨w, d⟩ => by
    apply Prod.ext <;> simp [affBracket]
  have hbr_zero_c_r : ∀ u : AffSL2 k, ∀ d : k, affBracket u (0, d) = 0 := fun ⟨u, c⟩ d => by
    apply Prod.ext <;> simp [affBracket]
  have hbr_ind_l : ∀ (P : AffSL2 k → Prop),
      (∀ c0 : k, P (0, c0)) →
      (∀ p a, P (Finsupp.single p a, 0)) →
      (∀ x y, P x → P y → P (x + y)) → ∀ x : AffSL2 k, P x := by
    intro P h0 hs hadd ⟨u, c⟩
    have hu : ∀ f : (SL2B × ℤ) →₀ k, P (f, 0) := by
      intro f
      induction f using Finsupp.induction_linear with
      | zero => exact h0 0
      | add f g ihf ihg =>
        rw [show (f + g, (0 : k)) = (f, 0) + (g, 0) from Prod.ext rfl (add_zero 0).symm]
        exact hadd (f, 0) (g, 0) ihf ihg
      | single p a => exact hs p a
    have heq : (u, c) = (u, 0) + (0, c) := by ext <;> simp
    rw [heq]; exact hadd _ _ (hu u) (h0 c)
  constructor
  · intro u
    have h := hbr_skew_full u u
    have h2 : (2 : k) • affBracket u u = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
    apply Prod.ext
    · ext p
      have := congr_arg (fun z : AffSL2 k => z.1 p) h2
      simp only [Prod.smul_fst, Prod.fst_zero, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.coe_zero, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    · have := congr_arg Prod.snd h2
      simp only [Prod.smul_snd, Prod.snd_zero, smul_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  · intro u v w
    revert v w
    refine hbr_ind_l (fun u => ∀ v w, affBracket u (affBracket v w) + affBracket v (affBracket w u) + affBracket w (affBracket u v) = 0) ?_ ?_ ?_ u
    · intro c0 v w; simp [show (0 : AffSL2 k) = (0, 0) from rfl, hbr_zero_c_l, hbr_zero_c_r]
    · intro p1 a1 v w
      revert w
      refine hbr_ind_l (fun v => ∀ w, affBracket (Finsupp.single p1 a1, 0) (affBracket v w) + affBracket v (affBracket w (Finsupp.single p1 a1, 0)) + affBracket w (affBracket (Finsupp.single p1 a1, 0) v) = 0) ?_ ?_ ?_ v
      · intro c0 w; simp [show (0 : AffSL2 k) = (0, 0) from rfl, hbr_zero_c_l, hbr_zero_c_r]
      · intro p2 a2 w
        refine hbr_ind_l (fun w => affBracket (Finsupp.single p1 a1, 0) (affBracket (Finsupp.single p2 a2, 0) w) + affBracket (Finsupp.single p2 a2, 0) (affBracket w (Finsupp.single p1 a1, 0)) + affBracket w (affBracket (Finsupp.single p1 a1, 0) (Finsupp.single p2 a2, 0)) = 0) ?_ ?_ ?_ w
        · intro c0; simp [show (0 : AffSL2 k) = (0, 0) from rfl, hbr_zero_c_l, hbr_zero_c_r]
        · intro p3 a3
          have hdrop2 : ∀ (q : SL2B × ℤ) (b : k) (f : (SL2B × ℤ) →₀ k) (c : k),
              affBracket (Finsupp.single q b, 0) (f, c) = affBracket (Finsupp.single q b, 0) (f, 0) :=
            fun _ _ _ _ => rfl
          rw [hbr_single p2 p3 a2 a3 0 0, hbr_single p3 p1 a3 a1 0 0, hbr_single p1 p2 a1 a2 0 0,
            hdrop2 p1, hdrop2 p2, hdrop2 p3]
          simp only [show ∀ (f g : (SL2B × ℤ) →₀ k), (f + g, (0 : k)) = (f, 0) + (g, 0) from
            fun f g => Prod.ext rfl (add_zero 0).symm, hbr_add_r, hbr_single]
          apply Prod.ext
          · ext ⟨b, t⟩
            simp only [Prod.fst_add, Prod.fst_zero, Finsupp.coe_add, Pi.add_apply,
              Finsupp.single_apply, Prod.mk.injEq, Finsupp.coe_zero, Pi.zero_apply]
            have hsum1 : p1.2 + (p2.2 + p3.2) = p1.2 + p2.2 + p3.2 := by omega
            have hsum2 : p2.2 + (p3.2 + p1.2) = p1.2 + p2.2 + p3.2 := by omega
            have hsum3 : p3.2 + (p1.2 + p2.2) = p1.2 + p2.2 + p3.2 := by omega
            rw [hsum1, hsum2, hsum3]
            by_cases ht : p1.2 + p2.2 + p3.2 = t
            · subst ht
              have hj := hbr_jac p1.1 p2.1 p3.1 b
              cases b <;> simp only [and_true, reduceCtorEq, and_false, ite_true, ite_false, add_zero, zero_add] <;>
                linear_combination a1 * a2 * a3 * hj
            · simp [ht]
          · simp only [Prod.snd_add, Prod.snd_zero]
            have hc := hcoc p1.1 p2.1 p3.1 p1.2 p2.2 p3.2
            rw [show p1.2 + (p2.2 + p3.2) = p1.2 + p2.2 + p3.2 by omega,
              show p2.2 + (p3.2 + p1.2) = p1.2 + p2.2 + p3.2 by omega,
              show p3.2 + (p1.2 + p2.2) = p1.2 + p2.2 + p3.2 by omega] at hc ⊢
            split_ifs with h
            · simp only [h, show p1.2 + p2.2 + p3.2 = 0 from h, ite_true] at hc ⊢
              linear_combination a1 * a2 * a3 * hc
            · simp
        · intro x y ihx ihy
          simp only [hbr_add_l, hbr_add_r]
          calc _ = (affBracket _ (affBracket _ x) + affBracket _ (affBracket x _) + affBracket x (affBracket _ _)) +
                   (affBracket _ (affBracket _ y) + affBracket _ (affBracket y _) + affBracket y (affBracket _ _)) := by abel
            _ = 0 := by rw [ihx, ihy, add_zero]
      · intro x y ihx ihy w
        simp only [hbr_add_l, hbr_add_r]
        calc _ = (affBracket _ (affBracket x w) + affBracket x (affBracket w _) + affBracket w (affBracket _ x)) +
                 (affBracket _ (affBracket y w) + affBracket y (affBracket w _) + affBracket w (affBracket _ y)) := by abel
          _ = 0 := by rw [ihx w, ihy w, add_zero]
    · intro x y ihx ihy v w
      simp only [hbr_add_l, hbr_add_r]
      calc _ = (affBracket x (affBracket v w) + affBracket v (affBracket w x) + affBracket w (affBracket x v)) +
               (affBracket y (affBracket v w) + affBracket v (affBracket w y) + affBracket w (affBracket y v)) := by abel
        _ = 0 := by rw [ihx v w, ihy v w, add_zero]

set_option maxHeartbeats 1200000 in
private lemma sugawara_part (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (κ : k) (ρ : AffSL2Rep k V κ) :
    ∃ L0 : V →ₗ[k] V,
      (∀ (v : V) (M : ℕ), (∀ (X : SL2B) (m : ℤ), (M : ℤ) < m → ρ.act X m v = 0) →
        L0 v = sugawaraTrunc ρ M v) ∧
      (∀ (X : SL2B) (n : ℤ) (v : V),
        L0 (ρ.act X n v) - ρ.act X n (L0 v) = -((κ + 2) * (n : k)) • ρ.act X n v) ∧
      (κ = -2 → ∀ (X : SL2B) (n : ℤ) (v : V), L0 (ρ.act X n v) = ρ.act X n (L0 v)) ∧
      (∀ (X : SL2B) (n : ℤ), n ≠ 0 → ρ.act X n ≠ 0 →
        ((∀ v : V, L0 (ρ.act X n v) = ρ.act X n (L0 v)) ↔ κ = -2)) := by
  let Ω (a b : ℤ) (v : V) : V :=
    ρ.act .E a (ρ.act .F b v) + ρ.act .F a (ρ.act .E b v) +
      ((2 : k)⁻¹) • ρ.act .H a (ρ.act .H b v)
  have htrunc_eq : ∀ (v : V) (M1 M2 : ℕ),
      (∀ (X : SL2B) (m : ℤ), (M1 : ℤ) < m → ρ.act X m v = 0) →
      (∀ (X : SL2B) (m : ℤ), (M2 : ℤ) < m → ρ.act X m v = 0) →
      sugawaraTrunc ρ M1 v = sugawaraTrunc ρ M2 v := by
    intro v M1 M2 h1 h2
    have hle : ∀ (A B : ℕ), A ≤ B →
        (∀ (X : SL2B) (m : ℤ), (A : ℤ) < m → ρ.act X m v = 0) →
        sugawaraTrunc ρ A v = sugawaraTrunc ρ B v := by
      intro A B hAB hA; dsimp [sugawaraTrunc]; congr 1
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hAB) fun m hm hna => ?_
      have hgt : A < m := by
        simp only [Finset.mem_Icc] at hm hna; omega
      have hgt' : (A : ℤ) < (m : ℤ) := by exact_mod_cast hgt
      simp [hA .F m hgt', hA .E m hgt', hA .H m hgt']
    rcases le_total M1 M2 with h | h
    · exact hle M1 M2 h h1
    · exact (hle M2 M1 h h2).symm
  let L0fun (v : V) : V := sugawaraTrunc ρ (Classical.choose (ρ.restricted v)) v
  have hL0_eq : ∀ (v : V) (M : ℕ),
      (∀ (X : SL2B) (m : ℤ), (M : ℤ) < m → ρ.act X m v = 0) → L0fun v = sugawaraTrunc ρ M v :=
    fun v M hM => htrunc_eq v _ M (Classical.choose_spec (ρ.restricted v)) hM
  let L0 : V →ₗ[k] V :=
    { toFun := L0fun
      map_add' := fun u v => by
        obtain ⟨Mu, hMu⟩ := ρ.restricted u; obtain ⟨Mv, hMv⟩ := ρ.restricted v
        let M := max Mu Mv
        have hu : ∀ X m, (M : ℤ) < m → ρ.act X m u = 0 := fun X m h => hMu X m (by omega)
        have hv : ∀ X m, (M : ℤ) < m → ρ.act X m v = 0 := fun X m h => hMv X m (by omega)
        have huv : ∀ X m, (M : ℤ) < m → ρ.act X m (u + v) = 0 := fun X m h => by
          rw [map_add, hu X m h, hv X m h, add_zero]
        rw [hL0_eq (u + v) M huv, hL0_eq u M hu, hL0_eq v M hv]
        dsimp [sugawaraTrunc]
        simp only [map_add, smul_add, Finset.sum_add_distrib]; abel
      map_smul' := fun r v => by
        obtain ⟨Mv, hMv⟩ := ρ.restricted v
        have hrv : ∀ X m, (Mv : ℤ) < m → ρ.act X m (r • v) = 0 := fun X m h => by
          rw [map_smul, hMv X m h, smul_zero]
        rw [hL0_eq (r • v) Mv hrv, hL0_eq v Mv hMv, RingHom.id_apply]
        dsimp [sugawaraTrunc]
        simp only [map_smul, smul_add, Finset.smul_sum, smul_comm r ((2 : k)⁻¹)] }
  -- Helper: commutator identities
  have hcomm_E : ∀ (a b : ℤ) (v : V),
      ρ.act .E a (ρ.act .E b v) = ρ.act .E b (ρ.act .E a v) := fun a b v => by
    have h := LinearMap.congr_fun (ρ.comm .E .E a b) v
    simp [sl2Br, sl2Form] at h; exact sub_eq_zero.mp h
  have hcomm_F : ∀ (a b : ℤ) (v : V),
      ρ.act .F a (ρ.act .F b v) = ρ.act .F b (ρ.act .F a v) := fun a b v => by
    have h := LinearMap.congr_fun (ρ.comm .F .F a b) v
    simp [sl2Br, sl2Form] at h; exact sub_eq_zero.mp h
  have hcomm_HE : ∀ (a b : ℤ) (v : V),
      ρ.act .H a (ρ.act .E b v) - ρ.act .E b (ρ.act .H a v) = (2 : k) • ρ.act .E (a + b) v := fun a b v => by
    have h := LinearMap.congr_fun (ρ.comm .H .E a b) v
    simpa [sl2Br, sl2Form] using h
  have hcomm_HF : ∀ (a b : ℤ) (v : V),
      ρ.act .H a (ρ.act .F b v) - ρ.act .F b (ρ.act .H a v) = (-2 : k) • ρ.act .F (a + b) v := fun a b v => by
    have h := LinearMap.congr_fun (ρ.comm .H .F a b) v
    simpa [sl2Br, sl2Form] using h
  have hcomm_EF : ∀ (a b : ℤ) (v : V),
      ρ.act .E a (ρ.act .F b v) - ρ.act .F b (ρ.act .E a v) =
        ρ.act .H (a + b) v + (if a + b = 0 then (a : k) * κ else 0) • v := fun a b v => by
    have h := LinearMap.congr_fun (ρ.comm .E .F a b) v
    split_ifs at h ⊢ <;> simpa [sl2Br, sl2Form] using h
  have hcomm_HH : ∀ (a b : ℤ) (v : V),
      ρ.act .H a (ρ.act .H b v) - ρ.act .H b (ρ.act .H a v) =
        (if a + b = 0 then (a : k) * 2 * κ else 0) • v := fun a b v => by
    have h := LinearMap.congr_fun (ρ.comm .H .H a b) v
    split_ifs at h ⊢ <;> simpa [sl2Br, sl2Form] using h
  -- Define normal-ordered pair term T_m(X, n) = [Ω(-m, m), X(n)] for any m : ℤ
  have hΩ_comm_H : ∀ (a b n : ℤ) (v : V),
      Ω a b (ρ.act .H n v) - ρ.act .H n (Ω a b v) =
        (2 : k) • (ρ.act .E a (ρ.act .F (b + n) v) - ρ.act .E (a + n) (ρ.act .F b v) -
                   ρ.act .F a (ρ.act .E (b + n) v) + ρ.act .F (a + n) (ρ.act .E b v)) +
        ((if b + n = 0 then (b : k) * κ else 0) • ρ.act .H a v +
         (if a + n = 0 then (a : k) * κ else 0) • ρ.act .H b v) := by
    intro a b n v
    have hFE : ∀ p q w, ρ.act .F p (ρ.act .H q w) = ρ.act .H q (ρ.act .F p w) + (2 : k) • ρ.act .F (p + q) w := fun p q w => by
      have := hcomm_HF q p w; rw [add_comm q p] at this
      calc ρ.act .F p (ρ.act .H q w) = ρ.act .H q (ρ.act .F p w) - (ρ.act .H q (ρ.act .F p w) - ρ.act .F p (ρ.act .H q w)) := by abel
        _ = ρ.act .H q (ρ.act .F p w) - (-2 : k) • ρ.act .F (p + q) w := by rw [this]
        _ = _ := by rw [neg_smul]; abel
    have hEH : ∀ p q w, ρ.act .E p (ρ.act .H q w) = ρ.act .H q (ρ.act .E p w) - (2 : k) • ρ.act .E (p + q) w := fun p q w => by
      have := hcomm_HE q p w; rw [add_comm q p] at this
      calc ρ.act .E p (ρ.act .H q w) = ρ.act .H q (ρ.act .E p w) - (ρ.act .H q (ρ.act .E p w) - ρ.act .E p (ρ.act .H q w)) := by abel
        _ = _ := by rw [this]
    have hHH' : ∀ p q w, ρ.act .H p (ρ.act .H q w) = ρ.act .H q (ρ.act .H p w) + (if p + q = 0 then (p : k) * 2 * κ else 0) • w := fun p q w => by
      have := hcomm_HH p q w
      calc ρ.act .H p (ρ.act .H q w) = ρ.act .H q (ρ.act .H p w) + (ρ.act .H p (ρ.act .H q w) - ρ.act .H q (ρ.act .H p w)) := by abel
        _ = _ := by rw [this]
    have t1 : ρ.act .E a (ρ.act .F b (ρ.act .H n v)) - ρ.act .H n (ρ.act .E a (ρ.act .F b v)) =
        (2 : k) • ρ.act .E a (ρ.act .F (b + n) v) - (2 : k) • ρ.act .E (a + n) (ρ.act .F b v) := by
      rw [hFE b n v, map_add, map_smul, hEH a n (ρ.act .F b v)]; abel
    have t2 : ρ.act .F a (ρ.act .E b (ρ.act .H n v)) - ρ.act .H n (ρ.act .F a (ρ.act .E b v)) =
        -(2 : k) • ρ.act .F a (ρ.act .E (b + n) v) + (2 : k) • ρ.act .F (a + n) (ρ.act .E b v) := by
      rw [hEH b n v, map_sub, map_smul, hFE a n (ρ.act .E b v)]; simp only [neg_smul]; abel
    have t3 : ((2 : k)⁻¹) • (ρ.act .H a (ρ.act .H b (ρ.act .H n v)) - ρ.act .H n (ρ.act .H a (ρ.act .H b v))) =
        (if b + n = 0 then (b : k) * κ else 0) • ρ.act .H a v +
        (if a + n = 0 then (a : k) * κ else 0) • ρ.act .H b v := by
      rw [hHH' b n v, map_add, map_smul, hHH' a n (ρ.act .H b v)]
      have hsc : ∀ (p : ℤ), (2 : k)⁻¹ * (if p + n = 0 then (p : k) * 2 * κ else 0) =
          if p + n = 0 then (p : k) * κ else 0 := fun p => by
        split_ifs <;> (field_simp; try simp)
      rw [show ρ.act .H n (ρ.act .H a (ρ.act .H b v)) + (if a + n = 0 then (a : k) * 2 * κ else 0) • ρ.act .H b v +
          (if b + n = 0 then (b : k) * 2 * κ else 0) • ρ.act .H a v -
          ρ.act .H n (ρ.act .H a (ρ.act .H b v)) =
          (if b + n = 0 then (b : k) * 2 * κ else 0) • ρ.act .H a v +
          (if a + n = 0 then (a : k) * 2 * κ else 0) • ρ.act .H b v by abel,
        smul_add, smul_smul, smul_smul, hsc b, hsc a]
    dsimp [Ω]
    rw [map_add, map_add, map_smul]
    calc (ρ.act .E a (ρ.act .F b (ρ.act .H n v)) + ρ.act .F a (ρ.act .E b (ρ.act .H n v)) +
            (2 : k)⁻¹ • ρ.act .H a (ρ.act .H b (ρ.act .H n v))) -
          (ρ.act .H n (ρ.act .E a (ρ.act .F b v)) + ρ.act .H n (ρ.act .F a (ρ.act .E b v)) +
            (2 : k)⁻¹ • ρ.act .H n (ρ.act .H a (ρ.act .H b v)))
        = (ρ.act .E a (ρ.act .F b (ρ.act .H n v)) - ρ.act .H n (ρ.act .E a (ρ.act .F b v))) +
          (ρ.act .F a (ρ.act .E b (ρ.act .H n v)) - ρ.act .H n (ρ.act .F a (ρ.act .E b v))) +
          (2 : k)⁻¹ • (ρ.act .H a (ρ.act .H b (ρ.act .H n v)) - ρ.act .H n (ρ.act .H a (ρ.act .H b v))) := by
            rw [smul_sub]; abel
      _ = _ := by
          rw [t1, t2, t3]
          simp only [smul_add, smul_sub, neg_smul]; abel
  have hΩ_comm_E : ∀ (a b n : ℤ) (v : V),
      Ω a b (ρ.act .E n v) - ρ.act .E n (Ω a b v) =
        (ρ.act .H a (ρ.act .E (b + n) v) - ρ.act .E a (ρ.act .H (b + n) v) -
         (ρ.act .H (a + n) (ρ.act .E b v) - ρ.act .E (a + n) (ρ.act .H b v))) +
        ((if b + n = 0 then (b : k) * κ else 0) • ρ.act .E a v +
         (if a + n = 0 then (a : k) * κ else 0) • ρ.act .E b v) := by
    intro a b n v
    have hFE : ∀ p q w, ρ.act .F p (ρ.act .E q w) = ρ.act .E q (ρ.act .F p w) - ρ.act .H (p + q) w +
        (if p + q = 0 then (p : k) * κ else 0) • w := fun p q w => by
      have := hcomm_EF q p w; rw [add_comm q p] at this
      have hc : (if p + q = 0 then (p : k) * κ else 0) = -(if p + q = 0 then (q : k) * κ else 0) := by
        split_ifs with h
        · have : (p : k) + (q : k) = 0 := by exact_mod_cast h
          linear_combination this * κ
        · simp
      rw [hc, neg_smul]
      calc ρ.act .F p (ρ.act .E q w) = ρ.act .E q (ρ.act .F p w) - (ρ.act .E q (ρ.act .F p w) - ρ.act .F p (ρ.act .E q w)) := by abel
        _ = ρ.act .E q (ρ.act .F p w) - (ρ.act .H (p + q) w + (if p + q = 0 then (q : k) * κ else 0) • w) := by rw [this]
        _ = _ := by abel
    have hHE : ∀ p q w, ρ.act .H p (ρ.act .E q w) = ρ.act .E q (ρ.act .H p w) + (2 : k) • ρ.act .E (p + q) w := fun p q w => by
      have := hcomm_HE p q w
      calc ρ.act .H p (ρ.act .E q w) = ρ.act .E q (ρ.act .H p w) + (ρ.act .H p (ρ.act .E q w) - ρ.act .E q (ρ.act .H p w)) := by abel
        _ = _ := by rw [this]
    have t1 : ρ.act .E a (ρ.act .F b (ρ.act .E n v)) - ρ.act .E n (ρ.act .E a (ρ.act .F b v)) =
        -ρ.act .E a (ρ.act .H (b + n) v) + (if b + n = 0 then (b : k) * κ else 0) • ρ.act .E a v := by
      rw [hFE b n v, map_add, map_sub, map_smul, hcomm_E a n (ρ.act .F b v)]; abel
    have t2 : ρ.act .F a (ρ.act .E b (ρ.act .E n v)) - ρ.act .E n (ρ.act .F a (ρ.act .E b v)) =
        -ρ.act .H (a + n) (ρ.act .E b v) + (if a + n = 0 then (a : k) * κ else 0) • ρ.act .E b v := by
      rw [hcomm_E b n v, hFE a n (ρ.act .E b v)]; abel
    have t3 : (2 : k)⁻¹ • (ρ.act .H a (ρ.act .H b (ρ.act .E n v)) - ρ.act .E n (ρ.act .H a (ρ.act .H b v))) =
        ρ.act .H a (ρ.act .E (b + n) v) + ρ.act .E (a + n) (ρ.act .H b v) := by
      rw [hHE b n v, map_add, map_smul, hHE a n (ρ.act .H b v)]
      rw [show ρ.act .E n (ρ.act .H a (ρ.act .H b v)) + (2 : k) • ρ.act .E (a + n) (ρ.act .H b v) +
          (2 : k) • ρ.act .H a (ρ.act .E (b + n) v) - ρ.act .E n (ρ.act .H a (ρ.act .H b v)) =
          (2 : k) • (ρ.act .H a (ρ.act .E (b + n) v) + ρ.act .E (a + n) (ρ.act .H b v)) by rw [smul_add]; abel,
        smul_smul, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]
    dsimp [Ω]
    rw [map_add, map_add, map_smul]
    calc (ρ.act .E a (ρ.act .F b (ρ.act .E n v)) + ρ.act .F a (ρ.act .E b (ρ.act .E n v)) +
            (2 : k)⁻¹ • ρ.act .H a (ρ.act .H b (ρ.act .E n v))) -
          (ρ.act .E n (ρ.act .E a (ρ.act .F b v)) + ρ.act .E n (ρ.act .F a (ρ.act .E b v)) +
            (2 : k)⁻¹ • ρ.act .E n (ρ.act .H a (ρ.act .H b v)))
        = (ρ.act .E a (ρ.act .F b (ρ.act .E n v)) - ρ.act .E n (ρ.act .E a (ρ.act .F b v))) +
          (ρ.act .F a (ρ.act .E b (ρ.act .E n v)) - ρ.act .E n (ρ.act .F a (ρ.act .E b v))) +
          (2 : k)⁻¹ • (ρ.act .H a (ρ.act .H b (ρ.act .E n v)) - ρ.act .E n (ρ.act .H a (ρ.act .H b v))) := by
            rw [smul_sub]; abel
      _ = _ := by rw [t1, t2, t3]; abel
  -- Helper: compute [L0, X(n)] for any bilinear shift family!
  have hcomm_L0_H : ∀ (n : ℤ) (v : V),
      L0 (ρ.act .H n v) - ρ.act .H n (L0 v) = -((κ + 2) * (n : k)) • ρ.act .H n v := by
    intro n v
    obtain ⟨Mv, hMv⟩ := ρ.restricted v
    obtain ⟨Mhv, hMhv⟩ := ρ.restricted (ρ.act .H n v)
    let M : ℕ := max Mv Mhv + n.natAbs + 2
    have hv_van : ∀ X m, (M : ℤ) < m → ρ.act X m v = 0 := fun X m h => hMv X m (by omega)
    have hhv_van : ∀ X m, (M : ℤ) < m → ρ.act X m (ρ.act .H n v) = 0 := fun X m h => hMhv X m (by omega)
    have hL0_sum : L0 (ρ.act .H n v) - ρ.act .H n (L0 v) =
        (2 : k)⁻¹ • (Ω 0 0 (ρ.act .H n v) - ρ.act .H n (Ω 0 0 v)) +
        ∑ m ∈ Finset.Icc (1 : ℕ) M, (Ω (-(m : ℤ)) (m : ℤ) (ρ.act .H n v) - ρ.act .H n (Ω (-(m : ℤ)) (m : ℤ) v)) := by
      change L0fun (ρ.act .H n v) - ρ.act .H n (L0fun v) = _
      rw [hL0_eq (ρ.act .H n v) M hhv_van, hL0_eq v M hv_van]
      dsimp [sugawaraTrunc, Ω]
      rw [map_add, map_smul, map_sum, Finset.sum_sub_distrib]; simp only [smul_sub]; abel
    rw [hL0_sum]
    have hT_van : ∀ (a b : ℤ), (Mv : ℤ) < b →
        ρ.act .E a (ρ.act .F b v) - ρ.act .F a (ρ.act .E b v) = 0 := fun a b hb => by
      rw [hMv .F b hb, hMv .E b hb, map_zero, map_zero, sub_self]
    let T (t : ℤ) (m : ℤ) : V :=
      ρ.act .E (-m) (ρ.act .F (m + t) v) - ρ.act .F (-m) (ρ.act .E (m + t) v)
    have hstep : ∀ m : ℤ, Ω (-m) m (ρ.act .H n v) - ρ.act .H n (Ω (-m) m v) =
        (2 : k) • (T n m - T n (m - n)) +
        ((if m + n = 0 then (m : k) * κ else 0) • ρ.act .H (-m) v +
         (if -m + n = 0 then ((-m : ℤ) : k) * κ else 0) • ρ.act .H m v) := fun m => by
      rw [hΩ_comm_H (-m) m n v]; congr 1
      dsimp [T]; rw [show -m + n = -(m - n) by ring, show m - n + n = m by ring, smul_sub]
      simp only [smul_add, smul_sub]; abel
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · -- n = -K with K ≥ 1
      set K : ℕ := n.natAbs with hKdef
      have hK_pos : 1 ≤ K := Int.natAbs_pos.mpr (ne_of_lt hn)
      have hn_eq : n = -(K : ℤ) := by omega
      have hKM : K < M := by omega
      have h0 : (2 : k)⁻¹ • (Ω 0 0 (ρ.act .H n v) - ρ.act .H n (Ω 0 0 v)) =
          ρ.act .E 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .E (-(K : ℤ)) (ρ.act .F 0 v) -
          ρ.act .F 0 (ρ.act .E (-(K : ℤ)) v) + ρ.act .F (-(K : ℤ)) (ρ.act .E 0 v) := by
        rw [hΩ_comm_H 0 0 n v, hn_eq]
        have hnz : -(K : ℤ) ≠ 0 := by omega
        simp only [zero_add, hnz, ite_false, zero_smul, add_zero, smul_smul,
          inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]
      have hcen : ∑ m ∈ Finset.Icc (1 : ℕ) M,
          ((if (m : ℤ) + n = 0 then ((m : ℤ) : k) * κ else 0) • ρ.act .H (-(m : ℤ)) v +
           (if -(m : ℤ) + n = 0 then ((-(m : ℤ) : ℤ) : k) * κ else 0) • ρ.act .H (m : ℤ) v) =
          ((K : k) * κ) • ρ.act .H (-(K : ℤ)) v := by
        rw [Finset.sum_eq_single K]
        · rw [hn_eq, if_pos (by omega), if_neg (by omega), zero_smul, add_zero]; norm_cast
        · intro m hm hne; rw [hn_eq, if_neg (by omega), if_neg (by omega), zero_smul, zero_smul, add_zero]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hK_pos, le_of_lt hKM⟩) h
      have htel : ∑ m ∈ Finset.Icc (1 : ℕ) M, (T n (m : ℤ) - T n ((m : ℤ) - n)) =
          ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1), (ρ.act .E (-(m : ℤ)) (ρ.act .F ((m : ℤ) - (K : ℤ)) v) -
            ρ.act .F (-(m : ℤ)) (ρ.act .E ((m : ℤ) - (K : ℤ)) v)) +
          (ρ.act .E (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .E 0 v)) := by
        have hrew : ∀ m : ℕ, T n (m : ℤ) - T n ((m : ℤ) - n) = T n (m : ℤ) - T n ((m + K : ℕ) : ℤ) := by
          intro m; congr 2; push_cast; omega
        simp_rw [hrew]; rw [Finset.sum_sub_distrib]
        have hsplit1 : Finset.Icc (1 : ℕ) M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj1 : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hsum2 : ∑ m ∈ Finset.Icc (1 : ℕ) M, T n ((m + K : ℕ) : ℤ) =
            ∑ j ∈ Finset.Icc (K + 1) (M + K), T n (j : ℤ) :=
          Finset.sum_bij (fun m _ => m + K)
            (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
            (fun _ _ _ _ h => by omega)
            (fun j hj => ⟨j - K, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
            (fun _ _ => rfl)
        have hsplit2 : Finset.Icc (K + 1) (M + K) = Finset.Icc (K + 1) M ∪ Finset.Icc (M + 1) (M + K) := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj2 : Disjoint (Finset.Icc (K + 1) M) (Finset.Icc (M + 1) (M + K)) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have htail : ∑ j ∈ Finset.Icc (M + 1) (M + K), T n (j : ℤ) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            simp only [Finset.mem_Icc] at hj
            exact hT_van (-(j : ℤ)) ((j : ℤ) + n) (by omega)
        rw [hsum2, hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2, htail, add_zero,
          show (∑ x ∈ Finset.Icc 1 K, T n ↑x + ∑ x ∈ Finset.Icc (K + 1) M, T n ↑x) -
            ∑ x ∈ Finset.Icc (K + 1) M, T n ↑x = ∑ x ∈ Finset.Icc 1 K, T n ↑x by abel]
        have hsplitK : Finset.Icc 1 K = Finset.Icc 1 (K - 1) ∪ {K} := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
        have hdisjK : Disjoint (Finset.Icc 1 (K - 1)) {K} := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
        rw [hsplitK, Finset.sum_union hdisjK, Finset.sum_singleton]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_; dsimp [T]; rw [hn_eq]; ring_nf
        · dsimp [T]; rw [hn_eq]; ring_nf
      have hmid : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
          (ρ.act .E (-(m : ℤ)) (ρ.act .F ((m : ℤ) - (K : ℤ)) v) -
           ρ.act .F (-(m : ℤ)) (ρ.act .E ((m : ℤ) - (K : ℤ)) v)) =
          ((K - 1 : ℕ) : k) • ρ.act .H (-(K : ℤ)) v := by
        rw [Finset.sum_sub_distrib]
        have hreidx : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .F (-(m : ℤ)) (ρ.act .E ((m : ℤ) - (K : ℤ)) v) =
            ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .F ((m : ℤ) - (K : ℤ)) (ρ.act .E (-(m : ℤ)) v) :=
          Finset.sum_bij (fun m _ => K - m)
            (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun j hj => ⟨K - j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
            (fun m hm => by
              simp only [Finset.mem_Icc] at hm
              have h1 : -(m : ℤ) = ((K - m : ℕ) : ℤ) - (K : ℤ) := by omega
              have h2 : (m : ℤ) - (K : ℤ) = -((K - m : ℕ) : ℤ) := by omega
              rw [h1, h2])
        rw [hreidx, ← Finset.sum_sub_distrib]
        have hterm : ∀ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .E (-(m : ℤ)) (ρ.act .F ((m : ℤ) - (K : ℤ)) v) -
            ρ.act .F ((m : ℤ) - (K : ℤ)) (ρ.act .E (-(m : ℤ)) v) = ρ.act .H (-(K : ℤ)) v := fun m _ => by
          rw [hcomm_EF, if_neg (by omega), zero_smul, add_zero, show -(m : ℤ) + ((m : ℤ) - (K : ℤ)) = -(K : ℤ) by ring]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
          show K - 1 + 1 - 1 = K - 1 by omega, ← Nat.cast_smul_eq_nsmul k]
      have hbd : (ρ.act .E 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .E (-(K : ℤ)) (ρ.act .F 0 v) -
          ρ.act .F 0 (ρ.act .E (-(K : ℤ)) v) + ρ.act .F (-(K : ℤ)) (ρ.act .E 0 v)) +
          (2 : k) • (ρ.act .E (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .E 0 v)) =
          (2 : k) • ρ.act .H (-(K : ℤ)) v := by
        have h1 : ρ.act .E 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .F (-(K : ℤ)) (ρ.act .E 0 v) = ρ.act .H (-(K : ℤ)) v := by
          rw [hcomm_EF, if_neg (by omega), zero_smul, add_zero, zero_add]
        have h2 : ρ.act .E (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F 0 (ρ.act .E (-(K : ℤ)) v) = ρ.act .H (-(K : ℤ)) v := by
          rw [hcomm_EF, if_neg (by omega), zero_smul, add_zero, add_zero]
        have hsum : (ρ.act .E 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .F (-(K : ℤ)) (ρ.act .E 0 v)) +
            (ρ.act .E (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F 0 (ρ.act .E (-(K : ℤ)) v)) = (2 : k) • ρ.act .H (-(K : ℤ)) v := by
          rw [h1, h2, two_smul]
        rw [← hsum, two_smul]; abel
      simp_rw [hstep]; rw [Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [h0, hcen, htel, hmid, smul_add]
      calc _ = ((ρ.act .E 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .E (-(K : ℤ)) (ρ.act .F 0 v) -
              ρ.act .F 0 (ρ.act .E (-(K : ℤ)) v) + ρ.act .F (-(K : ℤ)) (ρ.act .E 0 v)) +
            (2 : k) • (ρ.act .E (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .E 0 v))) +
            (2 : k) • (((K - 1 : ℕ) : k) • ρ.act .H (-(K : ℤ)) v) +
            ((K : k) * κ) • ρ.act .H (-(K : ℤ)) v := by abel
        _ = (2 : k) • ρ.act .H (-(K : ℤ)) v + ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .H (-(K : ℤ)) v +
            ((K : k) * κ) • ρ.act .H (-(K : ℤ)) v := by rw [hbd, smul_smul]
        _ = -((κ + 2) * (n : k)) • ρ.act .H n v := by
            rw [hn_eq, ← add_smul, ← add_smul]; congr 1
            have : ((K - 1 : ℕ) : k) = (K : k) - 1 := by
              rw [Nat.cast_sub hK_pos, Nat.cast_one]
            rw [this]; push_cast; ring
    · -- n = 0
      rw [hΩ_comm_H 0 0 0 v]
      have hsum0 : ∑ m ∈ Finset.Icc (1 : ℕ) M,
          (Ω (-(m : ℤ)) (m : ℤ) (ρ.act .H 0 v) - ρ.act .H 0 (Ω (-(m : ℤ)) (m : ℤ) v)) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          rw [hstep, sub_zero, sub_self, smul_zero, zero_add]
          simp only [Finset.mem_Icc] at hm
          rw [if_neg (by omega), if_neg (by omega)]; simp
      rw [hsum0, add_zero, Int.cast_zero, mul_zero, neg_zero, zero_smul]
      simp only [add_zero, sub_self, if_true, Int.cast_zero, zero_mul, zero_smul, smul_zero, zero_sub, neg_add_cancel]
    · -- n = K with K ≥ 1
      set K : ℕ := n.natAbs with hKdef
      have hK_pos : 1 ≤ K := Int.natAbs_pos.mpr (ne_of_gt hn)
      have hn_eq : n = (K : ℤ) := by omega
      have hKM : K < M := by omega
      have h0 : (2 : k)⁻¹ • (Ω 0 0 (ρ.act .H n v) - ρ.act .H n (Ω 0 0 v)) =
          ρ.act .E 0 (ρ.act .F (K : ℤ) v) - ρ.act .E (K : ℤ) (ρ.act .F 0 v) -
          ρ.act .F 0 (ρ.act .E (K : ℤ) v) + ρ.act .F (K : ℤ) (ρ.act .E 0 v) := by
        rw [hΩ_comm_H 0 0 n v, hn_eq]
        have hnz : (K : ℤ) ≠ 0 := by omega
        simp only [zero_add, hnz, ite_false, zero_smul, add_zero, smul_smul,
          inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]
      have hcen : ∑ m ∈ Finset.Icc (1 : ℕ) M,
          ((if (m : ℤ) + n = 0 then ((m : ℤ) : k) * κ else 0) • ρ.act .H (-(m : ℤ)) v +
           (if -(m : ℤ) + n = 0 then ((-(m : ℤ) : ℤ) : k) * κ else 0) • ρ.act .H (m : ℤ) v) =
          -((K : k) * κ) • ρ.act .H (K : ℤ) v := by
        rw [Finset.sum_eq_single K]
        · rw [hn_eq, if_neg (by omega), if_pos (by omega), zero_smul, zero_add, neg_smul]; push_cast; simp
        · intro m hm hne; rw [hn_eq, if_neg (by omega), if_neg (by omega), zero_smul, zero_smul, add_zero]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hK_pos, le_of_lt hKM⟩) h
      have htel : ∑ m ∈ Finset.Icc (1 : ℕ) M, (T n (m : ℤ) - T n ((m : ℤ) - n)) =
          -(∑ m ∈ Finset.Icc (1 : ℕ) (K - 1), (ρ.act .E ((K : ℤ) - (m : ℤ)) (ρ.act .F (m : ℤ) v) -
              ρ.act .F ((K : ℤ) - (m : ℤ)) (ρ.act .E (m : ℤ) v))) -
          (ρ.act .E 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .E (K : ℤ) v)) := by
        rw [Finset.sum_sub_distrib]
        have hsplit1 : Finset.Icc (1 : ℕ) M = Finset.Icc 1 (M - K) ∪ Finset.Icc (M - K + 1) M := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj1 : Disjoint (Finset.Icc 1 (M - K)) (Finset.Icc (M - K + 1) M) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have htail : ∑ m ∈ Finset.Icc (M - K + 1) M, T n (m : ℤ) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            simp only [Finset.mem_Icc] at hm
            exact hT_van (-(m : ℤ)) ((m : ℤ) + n) (by omega)
        have hsplit2 : Finset.Icc (1 : ℕ) M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj2 : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hsum2 : ∑ m ∈ Finset.Icc (K + 1) M, T n ((m : ℤ) - n) =
            ∑ j ∈ Finset.Icc 1 (M - K), T n (j : ℤ) :=
          Finset.sum_bij (fun m _ => m - K)
            (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun j hj => ⟨j + K, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
            (fun m hm => by simp only [Finset.mem_Icc] at hm; congr 1; omega)
        have hlhs1 : ∑ m ∈ Finset.Icc (1 : ℕ) M, T n (m : ℤ) = ∑ m ∈ Finset.Icc 1 (M - K), T n (m : ℤ) := by
          rw [hsplit1, Finset.sum_union hdisj1, htail, add_zero]
        have hlhs2 : ∑ m ∈ Finset.Icc (1 : ℕ) M, T n ((m : ℤ) - n) =
            ∑ m ∈ Finset.Icc 1 K, T n ((m : ℤ) - n) + ∑ j ∈ Finset.Icc 1 (M - K), T n (j : ℤ) := by
          rw [hsplit2, Finset.sum_union hdisj2, hsum2]
        rw [hlhs1, hlhs2,
          show ∑ x ∈ Finset.Icc 1 (M - K), T n ↑x -
            (∑ x ∈ Finset.Icc 1 K, T n (↑x - n) + ∑ x ∈ Finset.Icc 1 (M - K), T n ↑x) =
            -(∑ x ∈ Finset.Icc 1 K, T n (↑x - n)) by abel]
        have hsplitK : Finset.Icc 1 K = Finset.Icc 1 (K - 1) ∪ {K} := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
        have hdisjK : Disjoint (Finset.Icc 1 (K - 1)) {K} := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
        rw [hsplitK, Finset.sum_union hdisjK, Finset.sum_singleton, neg_add, ← sub_eq_add_neg]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun m _ => ?_; dsimp [T]; rw [hn_eq]; ring_nf
        · dsimp [T]; rw [hn_eq]; ring_nf
      have hmid : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
          (ρ.act .E ((K : ℤ) - (m : ℤ)) (ρ.act .F (m : ℤ) v) -
           ρ.act .F ((K : ℤ) - (m : ℤ)) (ρ.act .E (m : ℤ) v)) =
          ((K - 1 : ℕ) : k) • ρ.act .H (K : ℤ) v := by
        rw [Finset.sum_sub_distrib]
        have hreidx : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .F ((K : ℤ) - (m : ℤ)) (ρ.act .E (m : ℤ) v) =
            ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .F (m : ℤ) (ρ.act .E ((K : ℤ) - (m : ℤ)) v) :=
          Finset.sum_bij (fun m _ => K - m)
            (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun j hj => ⟨K - j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
            (fun m hm => by
              simp only [Finset.mem_Icc] at hm
              have h1 : (K : ℤ) - (m : ℤ) = ((K - m : ℕ) : ℤ) := by omega
              have h2 : (m : ℤ) = (K : ℤ) - ((K - m : ℕ) : ℤ) := by omega
              rw [h1, h2])
        rw [hreidx, ← Finset.sum_sub_distrib]
        have hterm : ∀ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .E ((K : ℤ) - (m : ℤ)) (ρ.act .F (m : ℤ) v) -
            ρ.act .F (m : ℤ) (ρ.act .E ((K : ℤ) - (m : ℤ)) v) = ρ.act .H (K : ℤ) v := fun m _ => by
          rw [hcomm_EF, if_neg (by omega), zero_smul, add_zero, show (K : ℤ) - (m : ℤ) + (m : ℤ) = (K : ℤ) by ring]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
          show K - 1 + 1 - 1 = K - 1 by omega, ← Nat.cast_smul_eq_nsmul k]
      have hbd : (ρ.act .E 0 (ρ.act .F (K : ℤ) v) - ρ.act .E (K : ℤ) (ρ.act .F 0 v) -
          ρ.act .F 0 (ρ.act .E (K : ℤ) v) + ρ.act .F (K : ℤ) (ρ.act .E 0 v)) -
          (2 : k) • (ρ.act .E 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .E (K : ℤ) v)) =
          -(2 : k) • ρ.act .H (K : ℤ) v := by
        have h1 : ρ.act .E 0 (ρ.act .F (K : ℤ) v) - ρ.act .F (K : ℤ) (ρ.act .E 0 v) = ρ.act .H (K : ℤ) v := by
          rw [hcomm_EF, if_neg (by omega), zero_smul, add_zero, zero_add]
        have h2 : ρ.act .E (K : ℤ) (ρ.act .F 0 v) - ρ.act .F 0 (ρ.act .E (K : ℤ) v) = ρ.act .H (K : ℤ) v := by
          rw [hcomm_EF, if_neg (by omega), zero_smul, add_zero, add_zero]
        have hsum : (ρ.act .E 0 (ρ.act .F (K : ℤ) v) - ρ.act .F (K : ℤ) (ρ.act .E 0 v)) +
            (ρ.act .E (K : ℤ) (ρ.act .F 0 v) - ρ.act .F 0 (ρ.act .E (K : ℤ) v)) = (2 : k) • ρ.act .H (K : ℤ) v := by
          rw [h1, h2, two_smul]
        rw [neg_smul, ← hsum, two_smul]; abel
      simp_rw [hstep]; rw [Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [h0, hcen, htel, hmid, smul_sub, smul_neg]
      calc _ = ((ρ.act .E 0 (ρ.act .F (K : ℤ) v) - ρ.act .E (K : ℤ) (ρ.act .F 0 v) -
              ρ.act .F 0 (ρ.act .E (K : ℤ) v) + ρ.act .F (K : ℤ) (ρ.act .E 0 v)) -
            (2 : k) • (ρ.act .E 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .E (K : ℤ) v))) -
            (2 : k) • (((K - 1 : ℕ) : k) • ρ.act .H (K : ℤ) v) -
            ((K : k) * κ) • ρ.act .H (K : ℤ) v := by rw [neg_smul]; abel
        _ = -(2 : k) • ρ.act .H (K : ℤ) v - ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .H (K : ℤ) v -
            ((K : k) * κ) • ρ.act .H (K : ℤ) v := by rw [hbd, smul_smul]
        _ = -((κ + 2) * (n : k)) • ρ.act .H n v := by
            rw [hn_eq, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
            congr 1
            have : ((K - 1 : ℕ) : k) = (K : k) - 1 := by
              rw [Nat.cast_sub hK_pos, Nat.cast_one]
            rw [this]; push_cast; ring
  have hcomm_L0_E : ∀ (n : ℤ) (v : V),
      L0 (ρ.act .E n v) - ρ.act .E n (L0 v) = -((κ + 2) * (n : k)) • ρ.act .E n v := by
    intro n v
    obtain ⟨Mv, hMv⟩ := ρ.restricted v
    obtain ⟨Mhv, hMhv⟩ := ρ.restricted (ρ.act .E n v)
    let M : ℕ := max Mv Mhv + n.natAbs + 2
    have hv_van : ∀ X m, (M : ℤ) < m → ρ.act X m v = 0 := fun X m h => hMv X m (by omega)
    have hhv_van : ∀ X m, (M : ℤ) < m → ρ.act X m (ρ.act .E n v) = 0 := fun X m h => hMhv X m (by omega)
    have hL0_sum : L0 (ρ.act .E n v) - ρ.act .E n (L0 v) =
        (2 : k)⁻¹ • (Ω 0 0 (ρ.act .E n v) - ρ.act .E n (Ω 0 0 v)) +
        ∑ m ∈ Finset.Icc (1 : ℕ) M, (Ω (-(m : ℤ)) (m : ℤ) (ρ.act .E n v) - ρ.act .E n (Ω (-(m : ℤ)) (m : ℤ) v)) := by
      change L0fun (ρ.act .E n v) - ρ.act .E n (L0fun v) = _
      rw [hL0_eq (ρ.act .E n v) M hhv_van, hL0_eq v M hv_van]
      dsimp [sugawaraTrunc, Ω]
      rw [map_add, map_smul, map_sum, Finset.sum_sub_distrib]; simp only [smul_sub]; abel
    rw [hL0_sum]
    have hS_van : ∀ (a b : ℤ), (Mv : ℤ) < b →
        ρ.act .H a (ρ.act .E b v) - ρ.act .E a (ρ.act .H b v) = 0 := fun a b hb => by
      rw [hMv .E b hb, hMv .H b hb, map_zero, map_zero, sub_self]
    let S (t : ℤ) (m : ℤ) : V :=
      ρ.act .H (-m) (ρ.act .E (m + t) v) - ρ.act .E (-m) (ρ.act .H (m + t) v)
    have hstep : ∀ m : ℤ, Ω (-m) m (ρ.act .E n v) - ρ.act .E n (Ω (-m) m v) =
        (S n m - S n (m - n)) +
        ((if m + n = 0 then (m : k) * κ else 0) • ρ.act .E (-m) v +
         (if -m + n = 0 then ((-m : ℤ) : k) * κ else 0) • ρ.act .E m v) := fun m => by
      rw [hΩ_comm_E (-m) m n v]; congr 1
      dsimp [S]; rw [show -m + n = -(m - n) by ring, show m - n + n = m by ring]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · set K : ℕ := n.natAbs with hKdef
      have hK_pos : 1 ≤ K := Int.natAbs_pos.mpr (ne_of_lt hn)
      have hn_eq : n = -(K : ℤ) := by omega
      have hKM : K < M := by omega
      have h0 : (2 : k)⁻¹ • (Ω 0 0 (ρ.act .E n v) - ρ.act .E n (Ω 0 0 v)) =
          (2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (-(K : ℤ)) v) - ρ.act .E 0 (ρ.act .H (-(K : ℤ)) v) -
            (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v))) := by
        rw [hΩ_comm_E 0 0 n v, hn_eq]
        have hnz : -(K : ℤ) ≠ 0 := by omega
        simp only [zero_add, hnz, ite_false, zero_smul, add_zero]
      have hcen : ∑ m ∈ Finset.Icc (1 : ℕ) M,
          ((if (m : ℤ) + n = 0 then ((m : ℤ) : k) * κ else 0) • ρ.act .E (-(m : ℤ)) v +
           (if -(m : ℤ) + n = 0 then ((-(m : ℤ) : ℤ) : k) * κ else 0) • ρ.act .E (m : ℤ) v) =
          ((K : k) * κ) • ρ.act .E (-(K : ℤ)) v := by
        rw [Finset.sum_eq_single K]
        · rw [hn_eq, if_pos (by omega), if_neg (by omega), zero_smul, add_zero]; norm_cast
        · intro m hm hne; rw [hn_eq, if_neg (by omega), if_neg (by omega), zero_smul, zero_smul, add_zero]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hK_pos, le_of_lt hKM⟩) h
      have htel : ∑ m ∈ Finset.Icc (1 : ℕ) M, (S n (m : ℤ) - S n ((m : ℤ) - n)) =
          ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1), (ρ.act .H (-(m : ℤ)) (ρ.act .E ((m : ℤ) - (K : ℤ)) v) -
            ρ.act .E (-(m : ℤ)) (ρ.act .H ((m : ℤ) - (K : ℤ)) v)) +
          (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v)) := by
        have hrew : ∀ m : ℕ, S n (m : ℤ) - S n ((m : ℤ) - n) = S n (m : ℤ) - S n ((m + K : ℕ) : ℤ) := by
          intro m; congr 2; push_cast; omega
        simp_rw [hrew]; rw [Finset.sum_sub_distrib]
        have hsplit1 : Finset.Icc (1 : ℕ) M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj1 : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hsum2 : ∑ m ∈ Finset.Icc (1 : ℕ) M, S n ((m + K : ℕ) : ℤ) =
            ∑ j ∈ Finset.Icc (K + 1) (M + K), S n (j : ℤ) :=
          Finset.sum_bij (fun m _ => m + K)
            (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
            (fun _ _ _ _ h => by omega)
            (fun j hj => ⟨j - K, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
            (fun _ _ => rfl)
        have hsplit2 : Finset.Icc (K + 1) (M + K) = Finset.Icc (K + 1) M ∪ Finset.Icc (M + 1) (M + K) := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj2 : Disjoint (Finset.Icc (K + 1) M) (Finset.Icc (M + 1) (M + K)) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have htail : ∑ j ∈ Finset.Icc (M + 1) (M + K), S n (j : ℤ) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            simp only [Finset.mem_Icc] at hj
            exact hS_van (-(j : ℤ)) ((j : ℤ) + n) (by omega)
        rw [hsum2, hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2, htail, add_zero,
          show (∑ x ∈ Finset.Icc 1 K, S n ↑x + ∑ x ∈ Finset.Icc (K + 1) M, S n ↑x) -
            ∑ x ∈ Finset.Icc (K + 1) M, S n ↑x = ∑ x ∈ Finset.Icc 1 K, S n ↑x by abel]
        have hsplitK : Finset.Icc 1 K = Finset.Icc 1 (K - 1) ∪ {K} := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
        have hdisjK : Disjoint (Finset.Icc 1 (K - 1)) {K} := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
        rw [hsplitK, Finset.sum_union hdisjK, Finset.sum_singleton]
        congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_; dsimp [S]; rw [hn_eq]; ring_nf
        · dsimp [S]; rw [hn_eq]; ring_nf
      have hmid : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
          (ρ.act .H (-(m : ℤ)) (ρ.act .E ((m : ℤ) - (K : ℤ)) v) -
           ρ.act .E (-(m : ℤ)) (ρ.act .H ((m : ℤ) - (K : ℤ)) v)) =
          ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .E (-(K : ℤ)) v := by
        rw [Finset.sum_sub_distrib]
        have hreidx : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .E (-(m : ℤ)) (ρ.act .H ((m : ℤ) - (K : ℤ)) v) =
            ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .E ((m : ℤ) - (K : ℤ)) (ρ.act .H (-(m : ℤ)) v) :=
          Finset.sum_bij (fun m _ => K - m)
            (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun j hj => ⟨K - j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
            (fun m hm => by
              simp only [Finset.mem_Icc] at hm
              have h1 : -(m : ℤ) = ((K - m : ℕ) : ℤ) - (K : ℤ) := by omega
              have h2 : (m : ℤ) - (K : ℤ) = -((K - m : ℕ) : ℤ) := by omega
              rw [h1, h2])
        rw [hreidx, ← Finset.sum_sub_distrib]
        have hterm : ∀ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .H (-(m : ℤ)) (ρ.act .E ((m : ℤ) - (K : ℤ)) v) -
            ρ.act .E ((m : ℤ) - (K : ℤ)) (ρ.act .H (-(m : ℤ)) v) = (2 : k) • ρ.act .E (-(K : ℤ)) v := fun m _ => by
          rw [hcomm_HE, show -(m : ℤ) + ((m : ℤ) - (K : ℤ)) = -(K : ℤ) by ring]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
          show K - 1 + 1 - 1 = K - 1 by omega, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_comm]
      have hbd : (2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (-(K : ℤ)) v) - ρ.act .E 0 (ρ.act .H (-(K : ℤ)) v) -
            (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v))) +
          (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v)) =
          (2 : k) • ρ.act .E (-(K : ℤ)) v := by
        have h1 : ρ.act .H 0 (ρ.act .E (-(K : ℤ)) v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v) = (2 : k) • ρ.act .E (-(K : ℤ)) v := by
          rw [hcomm_HE, zero_add]
        have h2 : ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E 0 (ρ.act .H (-(K : ℤ)) v) = (2 : k) • ρ.act .E (-(K : ℤ)) v := by
          rw [hcomm_HE, add_zero]
        have htwo : ∀ w : V, (2 : k)⁻¹ • w + w = (2 : k)⁻¹ • ((2 : k) • w + w) := fun w => by
          rw [smul_add, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]; abel
        have hr : (2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (-(K : ℤ)) v) - ρ.act .E 0 (ρ.act .H (-(K : ℤ)) v) -
            (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v))) +
            (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v)) =
            (2 : k)⁻¹ • ((ρ.act .H 0 (ρ.act .E (-(K : ℤ)) v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v)) +
              (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E 0 (ρ.act .H (-(K : ℤ)) v))) := by
          calc (2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (-(K : ℤ)) v) - ρ.act .E 0 (ρ.act .H (-(K : ℤ)) v) -
                  (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v))) +
                (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v))
              = (2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (-(K : ℤ)) v) - ρ.act .E 0 (ρ.act .H (-(K : ℤ)) v) -
                  (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v))) +
                (2 : k)⁻¹ • ((2 : k) • (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v))) := by
                  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]
            _ = _ := by rw [← smul_add]; congr 1; rw [two_smul]; abel
        rw [hr, h1, h2, ← add_smul, show (2 : k) + 2 = 2 * 2 by ring, smul_smul,
          ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_mul]
      simp_rw [hstep]; rw [Finset.sum_add_distrib]
      rw [h0, hcen, htel, hmid]
      calc _ = ((2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (-(K : ℤ)) v) - ρ.act .E 0 (ρ.act .H (-(K : ℤ)) v) -
              (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v))) +
            (ρ.act .H (-(K : ℤ)) (ρ.act .E 0 v) - ρ.act .E (-(K : ℤ)) (ρ.act .H 0 v))) +
            ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .E (-(K : ℤ)) v +
            ((K : k) * κ) • ρ.act .E (-(K : ℤ)) v := by abel
        _ = (2 : k) • ρ.act .E (-(K : ℤ)) v + ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .E (-(K : ℤ)) v +
            ((K : k) * κ) • ρ.act .E (-(K : ℤ)) v := by rw [hbd]
        _ = -((κ + 2) * (n : k)) • ρ.act .E n v := by
            rw [hn_eq, ← add_smul, ← add_smul]; congr 1
            have : ((K - 1 : ℕ) : k) = (K : k) - 1 := by
              rw [Nat.cast_sub hK_pos, Nat.cast_one]
            rw [this]; push_cast; ring
    · rw [hΩ_comm_E 0 0 0 v]
      have hsum0 : ∑ m ∈ Finset.Icc (1 : ℕ) M,
          (Ω (-(m : ℤ)) (m : ℤ) (ρ.act .E 0 v) - ρ.act .E 0 (Ω (-(m : ℤ)) (m : ℤ) v)) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          rw [hstep, sub_zero, sub_self, zero_add]
          simp only [Finset.mem_Icc] at hm
          rw [if_neg (by omega), if_neg (by omega)]; simp
      rw [hsum0, add_zero, Int.cast_zero, mul_zero, neg_zero, zero_smul]
      simp only [add_zero, sub_self, if_true, Int.cast_zero, zero_mul, zero_smul, smul_zero, zero_sub, neg_add_cancel]
    · set K : ℕ := n.natAbs with hKdef
      have hK_pos : 1 ≤ K := Int.natAbs_pos.mpr (ne_of_gt hn)
      have hn_eq : n = (K : ℤ) := by omega
      have hKM : K < M := by omega
      have h0 : (2 : k)⁻¹ • (Ω 0 0 (ρ.act .E n v) - ρ.act .E n (Ω 0 0 v)) =
          (2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v) -
            (ρ.act .H (K : ℤ) (ρ.act .E 0 v) - ρ.act .E (K : ℤ) (ρ.act .H 0 v))) := by
        rw [hΩ_comm_E 0 0 n v, hn_eq]
        have hnz : (K : ℤ) ≠ 0 := by omega
        simp only [zero_add, hnz, ite_false, zero_smul, add_zero]
      have hcen : ∑ m ∈ Finset.Icc (1 : ℕ) M,
          ((if (m : ℤ) + n = 0 then ((m : ℤ) : k) * κ else 0) • ρ.act .E (-(m : ℤ)) v +
           (if -(m : ℤ) + n = 0 then ((-(m : ℤ) : ℤ) : k) * κ else 0) • ρ.act .E (m : ℤ) v) =
          -((K : k) * κ) • ρ.act .E (K : ℤ) v := by
        rw [Finset.sum_eq_single K]
        · rw [hn_eq, if_neg (by omega), if_pos (by omega), zero_smul, zero_add, neg_smul]; push_cast; simp
        · intro m hm hne; rw [hn_eq, if_neg (by omega), if_neg (by omega), zero_smul, zero_smul, add_zero]
        · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hK_pos, le_of_lt hKM⟩) h
      have htel : ∑ m ∈ Finset.Icc (1 : ℕ) M, (S n (m : ℤ) - S n ((m : ℤ) - n)) =
          -(∑ m ∈ Finset.Icc (1 : ℕ) (K - 1), (ρ.act .H ((K : ℤ) - (m : ℤ)) (ρ.act .E (m : ℤ) v) -
              ρ.act .E ((K : ℤ) - (m : ℤ)) (ρ.act .H (m : ℤ) v))) -
          (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v)) := by
        rw [Finset.sum_sub_distrib]
        have hsplit1 : Finset.Icc (1 : ℕ) M = Finset.Icc 1 (M - K) ∪ Finset.Icc (M - K + 1) M := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj1 : Disjoint (Finset.Icc 1 (M - K)) (Finset.Icc (M - K + 1) M) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have htail : ∑ m ∈ Finset.Icc (M - K + 1) M, S n (m : ℤ) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            simp only [Finset.mem_Icc] at hm
            exact hS_van (-(m : ℤ)) ((m : ℤ) + n) (by omega)
        have hsplit2 : Finset.Icc (1 : ℕ) M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj2 : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hsum2 : ∑ m ∈ Finset.Icc (K + 1) M, S n ((m : ℤ) - n) =
            ∑ j ∈ Finset.Icc 1 (M - K), S n (j : ℤ) :=
          Finset.sum_bij (fun m _ => m - K)
            (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun j hj => ⟨j + K, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
            (fun m hm => by simp only [Finset.mem_Icc] at hm; congr 1; omega)
        have hlhs1 : ∑ m ∈ Finset.Icc (1 : ℕ) M, S n (m : ℤ) = ∑ m ∈ Finset.Icc 1 (M - K), S n (m : ℤ) := by
          rw [hsplit1, Finset.sum_union hdisj1, htail, add_zero]
        have hlhs2 : ∑ m ∈ Finset.Icc (1 : ℕ) M, S n ((m : ℤ) - n) =
            ∑ m ∈ Finset.Icc 1 K, S n ((m : ℤ) - n) + ∑ j ∈ Finset.Icc 1 (M - K), S n (j : ℤ) := by
          rw [hsplit2, Finset.sum_union hdisj2, hsum2]
        rw [hlhs1, hlhs2,
          show ∑ x ∈ Finset.Icc 1 (M - K), S n ↑x -
            (∑ x ∈ Finset.Icc 1 K, S n (↑x - n) + ∑ x ∈ Finset.Icc 1 (M - K), S n ↑x) =
            -(∑ x ∈ Finset.Icc 1 K, S n (↑x - n)) by abel]
        have hsplitK : Finset.Icc 1 K = Finset.Icc 1 (K - 1) ∪ {K} := by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
        have hdisjK : Disjoint (Finset.Icc 1 (K - 1)) {K} := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
        rw [hsplitK, Finset.sum_union hdisjK, Finset.sum_singleton, neg_add, ← sub_eq_add_neg]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun m _ => ?_; dsimp [S]; rw [hn_eq]; ring_nf
        · dsimp [S]; rw [hn_eq]; ring_nf
      have hmid : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
          (ρ.act .H ((K : ℤ) - (m : ℤ)) (ρ.act .E (m : ℤ) v) -
           ρ.act .E ((K : ℤ) - (m : ℤ)) (ρ.act .H (m : ℤ) v)) =
          ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .E (K : ℤ) v := by
        rw [Finset.sum_sub_distrib]
        have hreidx : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .E ((K : ℤ) - (m : ℤ)) (ρ.act .H (m : ℤ) v) =
            ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .E (m : ℤ) (ρ.act .H ((K : ℤ) - (m : ℤ)) v) :=
          Finset.sum_bij (fun m _ => K - m)
            (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun j hj => ⟨K - j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
            (fun m hm => by
              simp only [Finset.mem_Icc] at hm
              have h1 : (K : ℤ) - (m : ℤ) = ((K - m : ℕ) : ℤ) := by omega
              have h2 : (m : ℤ) = (K : ℤ) - ((K - m : ℕ) : ℤ) := by omega
              rw [h1, h2])
        rw [hreidx, ← Finset.sum_sub_distrib]
        have hterm : ∀ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            ρ.act .H ((K : ℤ) - (m : ℤ)) (ρ.act .E (m : ℤ) v) -
            ρ.act .E (m : ℤ) (ρ.act .H ((K : ℤ) - (m : ℤ)) v) = (2 : k) • ρ.act .E (K : ℤ) v := fun m _ => by
          rw [hcomm_HE, show (K : ℤ) - (m : ℤ) + (m : ℤ) = (K : ℤ) by ring]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
          show K - 1 + 1 - 1 = K - 1 by omega, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_comm]
      have hbd : (2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v) -
            (ρ.act .H (K : ℤ) (ρ.act .E 0 v) - ρ.act .E (K : ℤ) (ρ.act .H 0 v))) -
          (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v)) =
          -(2 : k) • ρ.act .E (K : ℤ) v := by
        have h1 : ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E (K : ℤ) (ρ.act .H 0 v) = (2 : k) • ρ.act .E (K : ℤ) v := by
          rw [hcomm_HE, zero_add]
        have h2 : ρ.act .H (K : ℤ) (ρ.act .E 0 v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v) = (2 : k) • ρ.act .E (K : ℤ) v := by
          rw [hcomm_HE, add_zero]
        have hr : (2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v) -
            (ρ.act .H (K : ℤ) (ρ.act .E 0 v) - ρ.act .E (K : ℤ) (ρ.act .H 0 v))) -
            (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v)) =
            -((2 : k)⁻¹ • ((ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E (K : ℤ) (ρ.act .H 0 v)) +
              (ρ.act .H (K : ℤ) (ρ.act .E 0 v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v)))) := by
          calc (2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v) -
                  (ρ.act .H (K : ℤ) (ρ.act .E 0 v) - ρ.act .E (K : ℤ) (ρ.act .H 0 v))) -
                (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v))
              = (2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v) -
                  (ρ.act .H (K : ℤ) (ρ.act .E 0 v) - ρ.act .E (K : ℤ) (ρ.act .H 0 v))) -
                (2 : k)⁻¹ • ((2 : k) • (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v))) := by
                  rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]
            _ = _ := by rw [← smul_sub, ← smul_neg]; congr 1; rw [two_smul]; abel
        rw [hr, h1, h2, ← add_smul, show (2 : k) + 2 = 2 * 2 by ring, smul_smul,
          ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_mul, neg_smul]
      simp_rw [hstep]; rw [Finset.sum_add_distrib]
      rw [h0, hcen, htel, hmid]
      calc _ = ((2 : k)⁻¹ • (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v) -
              (ρ.act .H (K : ℤ) (ρ.act .E 0 v) - ρ.act .E (K : ℤ) (ρ.act .H 0 v))) -
            (ρ.act .H 0 (ρ.act .E (K : ℤ) v) - ρ.act .E 0 (ρ.act .H (K : ℤ) v))) -
            ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .E (K : ℤ) v -
            ((K : k) * κ) • ρ.act .E (K : ℤ) v := by rw [neg_smul]; abel
        _ = -(2 : k) • ρ.act .E (K : ℤ) v - ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .E (K : ℤ) v -
            ((K : k) * κ) • ρ.act .E (K : ℤ) v := by rw [hbd]
        _ = -((κ + 2) * (n : k)) • ρ.act .E n v := by
            rw [hn_eq, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
            congr 1
            have : ((K - 1 : ℕ) : k) = (K : k) - 1 := by
              rw [Nat.cast_sub hK_pos, Nat.cast_one]
            rw [this]; push_cast; ring
  have hcomm_L0 : ∀ (X : SL2B) (n : ℤ) (v : V),
      L0 (ρ.act X n v) - ρ.act X n (L0 v) = -((κ + 2) * (n : k)) • ρ.act X n v := by
    intro X n v
    cases X
    · exact hcomm_L0_E n v
    · -- Chevalley involution E ↔ F, H ↔ -H
      have hΩ_comm_F : ∀ (a b n : ℤ) (w : V),
          Ω a b (ρ.act .F n w) - ρ.act .F n (Ω a b w) =
            -(ρ.act .H a (ρ.act .F (b + n) w) - ρ.act .F a (ρ.act .H (b + n) w) -
             (ρ.act .H (a + n) (ρ.act .F b w) - ρ.act .F (a + n) (ρ.act .H b w))) +
            ((if b + n = 0 then (b : k) * κ else 0) • ρ.act .F a w +
             (if a + n = 0 then (a : k) * κ else 0) • ρ.act .F b w) := by
        intro a b n w
        have hHF : ∀ p q u, ρ.act .H p (ρ.act .F q u) = ρ.act .F q (ρ.act .H p u) - (2 : k) • ρ.act .F (p + q) u := fun p q u => by
          have := hcomm_HF p q u; rw [neg_smul] at this
          calc ρ.act .H p (ρ.act .F q u) = ρ.act .F q (ρ.act .H p u) + (ρ.act .H p (ρ.act .F q u) - ρ.act .F q (ρ.act .H p u)) := by abel
            _ = _ := by rw [this]; abel
        have hEF : ∀ p q u, ρ.act .E p (ρ.act .F q u) = ρ.act .F q (ρ.act .E p u) + ρ.act .H (p + q) u +
            (if p + q = 0 then (p : k) * κ else 0) • u := fun p q u => by
          have := hcomm_EF p q u
          calc ρ.act .E p (ρ.act .F q u) = ρ.act .F q (ρ.act .E p u) + (ρ.act .E p (ρ.act .F q u) - ρ.act .F q (ρ.act .E p u)) := by abel
            _ = _ := by rw [this]; abel
        have t1 : ρ.act .E a (ρ.act .F b (ρ.act .F n w)) - ρ.act .F n (ρ.act .E a (ρ.act .F b w)) =
            ρ.act .H (a + n) (ρ.act .F b w) + (if a + n = 0 then (a : k) * κ else 0) • ρ.act .F b w := by
          rw [hcomm_F b n w, hEF a n (ρ.act .F b w)]; abel
        have t2 : ρ.act .F a (ρ.act .E b (ρ.act .F n w)) - ρ.act .F n (ρ.act .F a (ρ.act .E b w)) =
            ρ.act .F a (ρ.act .H (b + n) w) + (if b + n = 0 then (b : k) * κ else 0) • ρ.act .F a w := by
          rw [hEF b n w, map_add, map_add, map_smul, hcomm_F a n (ρ.act .E b w)]; abel
        have t3 : (2 : k)⁻¹ • (ρ.act .H a (ρ.act .H b (ρ.act .F n w)) - ρ.act .F n (ρ.act .H a (ρ.act .H b w))) =
            -(ρ.act .H a (ρ.act .F (b + n) w) + ρ.act .F (a + n) (ρ.act .H b w)) := by
          rw [hHF b n w, map_sub, map_smul, hHF a n (ρ.act .H b w)]
          rw [show ρ.act .F n (ρ.act .H a (ρ.act .H b w)) - (2 : k) • ρ.act .F (a + n) (ρ.act .H b w) -
              (2 : k) • ρ.act .H a (ρ.act .F (b + n) w) - ρ.act .F n (ρ.act .H a (ρ.act .H b w)) =
              -(2 : k) • (ρ.act .H a (ρ.act .F (b + n) w) + ρ.act .F (a + n) (ρ.act .H b w)) by
                rw [neg_smul, smul_add]; abel,
            neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]
        dsimp [Ω]; rw [map_add, map_add, map_smul]
        calc (ρ.act .E a (ρ.act .F b (ρ.act .F n w)) + ρ.act .F a (ρ.act .E b (ρ.act .F n w)) +
                (2 : k)⁻¹ • ρ.act .H a (ρ.act .H b (ρ.act .F n w))) -
              (ρ.act .F n (ρ.act .E a (ρ.act .F b w)) + ρ.act .F n (ρ.act .F a (ρ.act .E b w)) +
                (2 : k)⁻¹ • ρ.act .F n (ρ.act .H a (ρ.act .H b w)))
            = (ρ.act .E a (ρ.act .F b (ρ.act .F n w)) - ρ.act .F n (ρ.act .E a (ρ.act .F b w))) +
              (ρ.act .F a (ρ.act .E b (ρ.act .F n w)) - ρ.act .F n (ρ.act .F a (ρ.act .E b w))) +
              (2 : k)⁻¹ • (ρ.act .H a (ρ.act .H b (ρ.act .F n w)) - ρ.act .F n (ρ.act .H a (ρ.act .H b w))) := by
                rw [smul_sub]; abel
          _ = _ := by rw [t1, t2, t3]; abel
      -- Same proof as E with sign flipped on [H, F] = -2F:
      obtain ⟨Mv, hMv⟩ := ρ.restricted v
      obtain ⟨Mhv, hMhv⟩ := ρ.restricted (ρ.act .F n v)
      let M : ℕ := max Mv Mhv + n.natAbs + 2
      have hv_van : ∀ X m, (M : ℤ) < m → ρ.act X m v = 0 := fun X m h => hMv X m (by omega)
      have hhv_van : ∀ X m, (M : ℤ) < m → ρ.act X m (ρ.act .F n v) = 0 := fun X m h => hMhv X m (by omega)
      have hL0_sum : L0 (ρ.act .F n v) - ρ.act .F n (L0 v) =
          (2 : k)⁻¹ • (Ω 0 0 (ρ.act .F n v) - ρ.act .F n (Ω 0 0 v)) +
          ∑ m ∈ Finset.Icc (1 : ℕ) M, (Ω (-(m : ℤ)) (m : ℤ) (ρ.act .F n v) - ρ.act .F n (Ω (-(m : ℤ)) (m : ℤ) v)) := by
        change L0fun (ρ.act .F n v) - ρ.act .F n (L0fun v) = _
        rw [hL0_eq (ρ.act .F n v) M hhv_van, hL0_eq v M hv_van]
        dsimp [sugawaraTrunc, Ω]
        rw [map_add, map_smul, map_sum, Finset.sum_sub_distrib]; simp only [smul_sub]; abel
      rw [hL0_sum]
      have hS_van : ∀ (a b : ℤ), (Mv : ℤ) < b →
          -(ρ.act .H a (ρ.act .F b v) - ρ.act .F a (ρ.act .H b v)) = 0 := fun a b hb => by
        rw [hMv .F b hb, hMv .H b hb, map_zero, map_zero, sub_self, neg_zero]
      let SF (t : ℤ) (m : ℤ) : V :=
        -(ρ.act .H (-m) (ρ.act .F (m + t) v) - ρ.act .F (-m) (ρ.act .H (m + t) v))
      have hstep : ∀ m : ℤ, Ω (-m) m (ρ.act .F n v) - ρ.act .F n (Ω (-m) m v) =
          (SF n m - SF n (m - n)) +
          ((if m + n = 0 then (m : k) * κ else 0) • ρ.act .F (-m) v +
           (if -m + n = 0 then ((-m : ℤ) : k) * κ else 0) • ρ.act .F m v) := fun m => by
        rw [hΩ_comm_F (-m) m n v]; congr 1
        dsimp [SF]; rw [show -m + n = -(m - n) by ring, show m - n + n = m by ring]; abel
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · set K : ℕ := n.natAbs with hKdef
        have hK_pos : 1 ≤ K := Int.natAbs_pos.mpr (ne_of_lt hn)
        have hn_eq : n = -(K : ℤ) := by omega
        have hKM : K < M := by omega
        have h0 : (2 : k)⁻¹ • (Ω 0 0 (ρ.act .F n v) - ρ.act .F n (Ω 0 0 v)) =
            (2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .F 0 (ρ.act .H (-(K : ℤ)) v) -
              (ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v)))) := by
          rw [hΩ_comm_F 0 0 n v, hn_eq]
          have hnz : -(K : ℤ) ≠ 0 := by omega
          simp only [zero_add, hnz, ite_false, zero_smul, add_zero]
        have hcen : ∑ m ∈ Finset.Icc (1 : ℕ) M,
            ((if (m : ℤ) + n = 0 then ((m : ℤ) : k) * κ else 0) • ρ.act .F (-(m : ℤ)) v +
             (if -(m : ℤ) + n = 0 then ((-(m : ℤ) : ℤ) : k) * κ else 0) • ρ.act .F (m : ℤ) v) =
            ((K : k) * κ) • ρ.act .F (-(K : ℤ)) v := by
          rw [Finset.sum_eq_single K]
          · rw [hn_eq, if_pos (by omega), if_neg (by omega), zero_smul, add_zero]; norm_cast
          · intro m hm hne; rw [hn_eq, if_neg (by omega), if_neg (by omega), zero_smul, zero_smul, add_zero]
          · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hK_pos, le_of_lt hKM⟩) h
        have htel : ∑ m ∈ Finset.Icc (1 : ℕ) M, (SF n (m : ℤ) - SF n ((m : ℤ) - n)) =
            ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1), -(ρ.act .H (-(m : ℤ)) (ρ.act .F ((m : ℤ) - (K : ℤ)) v) -
              ρ.act .F (-(m : ℤ)) (ρ.act .H ((m : ℤ) - (K : ℤ)) v)) +
            -(ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v)) := by
          have hrew : ∀ m : ℕ, SF n (m : ℤ) - SF n ((m : ℤ) - n) = SF n (m : ℤ) - SF n ((m + K : ℕ) : ℤ) := by
            intro m; congr 2; push_cast; omega
          simp_rw [hrew]; rw [Finset.sum_sub_distrib]
          have hsplit1 : Finset.Icc (1 : ℕ) M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
            ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj1 : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
            rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          have hsum2 : ∑ m ∈ Finset.Icc (1 : ℕ) M, SF n ((m + K : ℕ) : ℤ) =
              ∑ j ∈ Finset.Icc (K + 1) (M + K), SF n (j : ℤ) :=
            Finset.sum_bij (fun m _ => m + K)
              (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
              (fun _ _ _ _ h => by omega)
              (fun j hj => ⟨j - K, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
              (fun _ _ => rfl)
          have hsplit2 : Finset.Icc (K + 1) (M + K) = Finset.Icc (K + 1) M ∪ Finset.Icc (M + 1) (M + K) := by
            ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj2 : Disjoint (Finset.Icc (K + 1) M) (Finset.Icc (M + 1) (M + K)) := by
            rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          have htail : ∑ j ∈ Finset.Icc (M + 1) (M + K), SF n (j : ℤ) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              simp only [Finset.mem_Icc] at hj
              exact hS_van (-(j : ℤ)) ((j : ℤ) + n) (by omega)
          rw [hsum2, hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2, htail, add_zero,
            show (∑ x ∈ Finset.Icc 1 K, SF n ↑x + ∑ x ∈ Finset.Icc (K + 1) M, SF n ↑x) -
              ∑ x ∈ Finset.Icc (K + 1) M, SF n ↑x = ∑ x ∈ Finset.Icc 1 K, SF n ↑x by abel]
          have hsplitK : Finset.Icc 1 K = Finset.Icc 1 (K - 1) ∪ {K} := by
            ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
          have hdisjK : Disjoint (Finset.Icc 1 (K - 1)) {K} := by
            rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
          rw [hsplitK, Finset.sum_union hdisjK, Finset.sum_singleton]
          congr 1
          · refine Finset.sum_congr rfl fun m _ => ?_; dsimp [SF]; rw [hn_eq]; ring_nf
          · dsimp [SF]; rw [hn_eq]; ring_nf
        have hmid : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            -(ρ.act .H (-(m : ℤ)) (ρ.act .F ((m : ℤ) - (K : ℤ)) v) -
             ρ.act .F (-(m : ℤ)) (ρ.act .H ((m : ℤ) - (K : ℤ)) v)) =
            ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .F (-(K : ℤ)) v := by
          simp_rw [neg_sub]; rw [Finset.sum_sub_distrib]
          have hreidx : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
              ρ.act .F (-(m : ℤ)) (ρ.act .H ((m : ℤ) - (K : ℤ)) v) =
              ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
              ρ.act .F ((m : ℤ) - (K : ℤ)) (ρ.act .H (-(m : ℤ)) v) :=
            Finset.sum_bij (fun m _ => K - m)
              (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
              (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
              (fun j hj => ⟨K - j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
              (fun m hm => by
                simp only [Finset.mem_Icc] at hm
                have h1 : -(m : ℤ) = ((K - m : ℕ) : ℤ) - (K : ℤ) := by omega
                have h2 : (m : ℤ) - (K : ℤ) = -((K - m : ℕ) : ℤ) := by omega
                rw [h1, h2])
          rw [hreidx, ← Finset.sum_sub_distrib]
          have hterm : ∀ m ∈ Finset.Icc (1 : ℕ) (K - 1),
              ρ.act .F ((m : ℤ) - (K : ℤ)) (ρ.act .H (-(m : ℤ)) v) -
              ρ.act .H (-(m : ℤ)) (ρ.act .F ((m : ℤ) - (K : ℤ)) v) = (2 : k) • ρ.act .F (-(K : ℤ)) v := fun m _ => by
            have := hcomm_HF (-(m : ℤ)) ((m : ℤ) - (K : ℤ)) v
            rw [show -(m : ℤ) + ((m : ℤ) - (K : ℤ)) = -(K : ℤ) by ring, neg_smul] at this
            rw [← neg_sub, this, neg_neg]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
            show K - 1 + 1 - 1 = K - 1 by omega, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_comm]
        have hbd : (2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .F 0 (ρ.act .H (-(K : ℤ)) v) -
              (ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v)))) +
            -(ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v)) =
            (2 : k) • ρ.act .F (-(K : ℤ)) v := by
          have h1 : ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v) - ρ.act .H 0 (ρ.act .F (-(K : ℤ)) v) = (2 : k) • ρ.act .F (-(K : ℤ)) v := by
            have := hcomm_HF 0 (-(K : ℤ)) v; rw [zero_add, neg_smul] at this; rw [← neg_sub, this, neg_neg]
          have h2 : ρ.act .F 0 (ρ.act .H (-(K : ℤ)) v) - ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) = (2 : k) • ρ.act .F (-(K : ℤ)) v := by
            have := hcomm_HF (-(K : ℤ)) 0 v; rw [add_zero, neg_smul] at this; rw [← neg_sub, this, neg_neg]
          have hr : (2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .F 0 (ρ.act .H (-(K : ℤ)) v) -
                (ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v)))) +
              -(ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v)) =
              (2 : k)⁻¹ • ((ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v) - ρ.act .H 0 (ρ.act .F (-(K : ℤ)) v)) +
                (ρ.act .F 0 (ρ.act .H (-(K : ℤ)) v) - ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v))) := by
            calc (2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .F 0 (ρ.act .H (-(K : ℤ)) v) -
                    (ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v)))) +
                  -(ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v))
                = (2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .F 0 (ρ.act .H (-(K : ℤ)) v) -
                    (ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v)))) +
                  (2 : k)⁻¹ • ((2 : k) • (ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v) - ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v))) := by
                    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]; abel
              _ = _ := by rw [← smul_add]; congr 1; rw [two_smul]; abel
          rw [hr, h1, h2, ← add_smul, show (2 : k) + 2 = 2 * 2 by ring, smul_smul,
            ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_mul]
        simp_rw [hstep]; rw [Finset.sum_add_distrib]
        rw [h0, hcen, htel, hmid]
        calc _ = ((2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (-(K : ℤ)) v) - ρ.act .F 0 (ρ.act .H (-(K : ℤ)) v) -
                (ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v)))) +
              -(ρ.act .H (-(K : ℤ)) (ρ.act .F 0 v) - ρ.act .F (-(K : ℤ)) (ρ.act .H 0 v))) +
              ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .F (-(K : ℤ)) v +
              ((K : k) * κ) • ρ.act .F (-(K : ℤ)) v := by abel
          _ = (2 : k) • ρ.act .F (-(K : ℤ)) v + ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .F (-(K : ℤ)) v +
              ((K : k) * κ) • ρ.act .F (-(K : ℤ)) v := by rw [hbd]
          _ = -((κ + 2) * (n : k)) • ρ.act .F n v := by
              rw [hn_eq, ← add_smul, ← add_smul]; congr 1
              have : ((K - 1 : ℕ) : k) = (K : k) - 1 := by
                rw [Nat.cast_sub hK_pos, Nat.cast_one]
              rw [this]; push_cast; ring
      · rw [hΩ_comm_F 0 0 0 v]
        have hsum0 : ∑ m ∈ Finset.Icc (1 : ℕ) M,
            (Ω (-(m : ℤ)) (m : ℤ) (ρ.act .F 0 v) - ρ.act .F 0 (Ω (-(m : ℤ)) (m : ℤ) v)) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            rw [hstep, sub_zero, sub_self, zero_add]
            simp only [Finset.mem_Icc] at hm
            rw [if_neg (by omega), if_neg (by omega)]; simp
        rw [hsum0, add_zero, Int.cast_zero, mul_zero, neg_zero, zero_smul]
        simp only [add_zero, sub_self, if_true, Int.cast_zero, zero_mul, zero_smul, neg_zero, smul_zero]
      · set K : ℕ := n.natAbs with hKdef
        have hK_pos : 1 ≤ K := Int.natAbs_pos.mpr (ne_of_gt hn)
        have hn_eq : n = (K : ℤ) := by omega
        have hKM : K < M := by omega
        have h0 : (2 : k)⁻¹ • (Ω 0 0 (ρ.act .F n v) - ρ.act .F n (Ω 0 0 v)) =
            (2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v) -
              (ρ.act .H (K : ℤ) (ρ.act .F 0 v) - ρ.act .F (K : ℤ) (ρ.act .H 0 v)))) := by
          rw [hΩ_comm_F 0 0 n v, hn_eq]
          have hnz : (K : ℤ) ≠ 0 := by omega
          simp only [zero_add, hnz, ite_false, zero_smul, add_zero]
        have hcen : ∑ m ∈ Finset.Icc (1 : ℕ) M,
            ((if (m : ℤ) + n = 0 then ((m : ℤ) : k) * κ else 0) • ρ.act .F (-(m : ℤ)) v +
             (if -(m : ℤ) + n = 0 then ((-(m : ℤ) : ℤ) : k) * κ else 0) • ρ.act .F (m : ℤ) v) =
            -((K : k) * κ) • ρ.act .F (K : ℤ) v := by
          rw [Finset.sum_eq_single K]
          · rw [hn_eq, if_neg (by omega), if_pos (by omega), zero_smul, zero_add, neg_smul]; push_cast; simp
          · intro m hm hne; rw [hn_eq, if_neg (by omega), if_neg (by omega), zero_smul, zero_smul, add_zero]
          · intro h; exact absurd (Finset.mem_Icc.mpr ⟨hK_pos, le_of_lt hKM⟩) h
        have htel : ∑ m ∈ Finset.Icc (1 : ℕ) M, (SF n (m : ℤ) - SF n ((m : ℤ) - n)) =
            -(∑ m ∈ Finset.Icc (1 : ℕ) (K - 1), -(ρ.act .H ((K : ℤ) - (m : ℤ)) (ρ.act .F (m : ℤ) v) -
                ρ.act .F ((K : ℤ) - (m : ℤ)) (ρ.act .H (m : ℤ) v))) -
            -(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v)) := by
          rw [Finset.sum_sub_distrib]
          have hsplit1 : Finset.Icc (1 : ℕ) M = Finset.Icc 1 (M - K) ∪ Finset.Icc (M - K + 1) M := by
            ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj1 : Disjoint (Finset.Icc 1 (M - K)) (Finset.Icc (M - K + 1) M) := by
            rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          have htail : ∑ m ∈ Finset.Icc (M - K + 1) M, SF n (m : ℤ) = 0 :=
            Finset.sum_eq_zero fun m hm => by
              simp only [Finset.mem_Icc] at hm
              exact hS_van (-(m : ℤ)) ((m : ℤ) + n) (by omega)
          have hsplit2 : Finset.Icc (1 : ℕ) M = Finset.Icc 1 K ∪ Finset.Icc (K + 1) M := by
            ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj2 : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) M) := by
            rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          have hsum2 : ∑ m ∈ Finset.Icc (K + 1) M, SF n ((m : ℤ) - n) =
              ∑ j ∈ Finset.Icc 1 (M - K), SF n (j : ℤ) :=
            Finset.sum_bij (fun m _ => m - K)
              (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
              (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
              (fun j hj => ⟨j + K, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
              (fun m hm => by simp only [Finset.mem_Icc] at hm; congr 1; omega)
          have hlhs1 : ∑ m ∈ Finset.Icc (1 : ℕ) M, SF n (m : ℤ) = ∑ m ∈ Finset.Icc 1 (M - K), SF n (m : ℤ) := by
            rw [hsplit1, Finset.sum_union hdisj1, htail, add_zero]
          have hlhs2 : ∑ m ∈ Finset.Icc (1 : ℕ) M, SF n ((m : ℤ) - n) =
              ∑ m ∈ Finset.Icc 1 K, SF n ((m : ℤ) - n) + ∑ j ∈ Finset.Icc 1 (M - K), SF n (j : ℤ) := by
            rw [hsplit2, Finset.sum_union hdisj2, hsum2]
          rw [hlhs1, hlhs2,
            show ∑ x ∈ Finset.Icc 1 (M - K), SF n ↑x -
              (∑ x ∈ Finset.Icc 1 K, SF n (↑x - n) + ∑ x ∈ Finset.Icc 1 (M - K), SF n ↑x) =
              -(∑ x ∈ Finset.Icc 1 K, SF n (↑x - n)) by abel]
          have hsplitK : Finset.Icc 1 K = Finset.Icc 1 (K - 1) ∪ {K} := by
            ext m; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
          have hdisjK : Disjoint (Finset.Icc 1 (K - 1)) {K} := by
            rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
          rw [hsplitK, Finset.sum_union hdisjK, Finset.sum_singleton, neg_add, ← sub_eq_add_neg]
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun m _ => ?_; dsimp [SF]; rw [hn_eq]; ring_nf
          · dsimp [SF]; rw [hn_eq]; ring_nf
        have hmid : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
            -(ρ.act .H ((K : ℤ) - (m : ℤ)) (ρ.act .F (m : ℤ) v) -
             ρ.act .F ((K : ℤ) - (m : ℤ)) (ρ.act .H (m : ℤ) v)) =
            ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .F (K : ℤ) v := by
          simp_rw [neg_sub]; rw [Finset.sum_sub_distrib]
          have hreidx : ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
              ρ.act .F ((K : ℤ) - (m : ℤ)) (ρ.act .H (m : ℤ) v) =
              ∑ m ∈ Finset.Icc (1 : ℕ) (K - 1),
              ρ.act .F (m : ℤ) (ρ.act .H ((K : ℤ) - (m : ℤ)) v) :=
            Finset.sum_bij (fun m _ => K - m)
              (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
              (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
              (fun j hj => ⟨K - j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by simp only [Finset.mem_Icc] at hj; omega⟩)
              (fun m hm => by
                simp only [Finset.mem_Icc] at hm
                have h1 : (K : ℤ) - (m : ℤ) = ((K - m : ℕ) : ℤ) := by omega
                have h2 : (m : ℤ) = (K : ℤ) - ((K - m : ℕ) : ℤ) := by omega
                rw [h1, h2])
          rw [hreidx, ← Finset.sum_sub_distrib]
          have hterm : ∀ m ∈ Finset.Icc (1 : ℕ) (K - 1),
              ρ.act .F (m : ℤ) (ρ.act .H ((K : ℤ) - (m : ℤ)) v) -
              ρ.act .H ((K : ℤ) - (m : ℤ)) (ρ.act .F (m : ℤ) v) = (2 : k) • ρ.act .F (K : ℤ) v := fun m _ => by
            have := hcomm_HF ((K : ℤ) - (m : ℤ)) (m : ℤ) v
            rw [show (K : ℤ) - (m : ℤ) + (m : ℤ) = (K : ℤ) by ring, neg_smul] at this
            rw [← neg_sub, this, neg_neg]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
            show K - 1 + 1 - 1 = K - 1 by omega, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_comm]
        have hbd : (2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v) -
              (ρ.act .H (K : ℤ) (ρ.act .F 0 v) - ρ.act .F (K : ℤ) (ρ.act .H 0 v)))) -
            -(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v)) =
            -(2 : k) • ρ.act .F (K : ℤ) v := by
          have h1 : ρ.act .F (K : ℤ) (ρ.act .H 0 v) - ρ.act .H 0 (ρ.act .F (K : ℤ) v) = (2 : k) • ρ.act .F (K : ℤ) v := by
            have := hcomm_HF 0 (K : ℤ) v; rw [zero_add, neg_smul] at this; rw [← neg_sub, this, neg_neg]
          have h2 : ρ.act .F 0 (ρ.act .H (K : ℤ) v) - ρ.act .H (K : ℤ) (ρ.act .F 0 v) = (2 : k) • ρ.act .F (K : ℤ) v := by
            have := hcomm_HF (K : ℤ) 0 v; rw [add_zero, neg_smul] at this; rw [← neg_sub, this, neg_neg]
          have hr : (2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v) -
                (ρ.act .H (K : ℤ) (ρ.act .F 0 v) - ρ.act .F (K : ℤ) (ρ.act .H 0 v)))) -
              -(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v)) =
              -((2 : k)⁻¹ • ((ρ.act .F (K : ℤ) (ρ.act .H 0 v) - ρ.act .H 0 (ρ.act .F (K : ℤ) v)) +
                (ρ.act .F 0 (ρ.act .H (K : ℤ) v) - ρ.act .H (K : ℤ) (ρ.act .F 0 v)))) := by
            calc (2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v) -
                    (ρ.act .H (K : ℤ) (ρ.act .F 0 v) - ρ.act .F (K : ℤ) (ρ.act .H 0 v)))) -
                  -(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v))
                = (2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v) -
                    (ρ.act .H (K : ℤ) (ρ.act .F 0 v) - ρ.act .F (K : ℤ) (ρ.act .H 0 v)))) +
                  (2 : k)⁻¹ • ((2 : k) • (ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v))) := by
                    rw [sub_neg_eq_add, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_smul]
              _ = _ := by rw [← smul_add, ← smul_neg]; congr 1; rw [two_smul]; abel
          rw [hr, h1, h2, ← add_smul, show (2 : k) + 2 = 2 * 2 by ring, smul_smul,
            ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : k) ≠ 0), one_mul, neg_smul]
        simp_rw [hstep]; rw [Finset.sum_add_distrib]
        rw [h0, hcen, htel, hmid]
        calc _ = ((2 : k)⁻¹ • (-(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v) -
                (ρ.act .H (K : ℤ) (ρ.act .F 0 v) - ρ.act .F (K : ℤ) (ρ.act .H 0 v)))) -
              -(ρ.act .H 0 (ρ.act .F (K : ℤ) v) - ρ.act .F 0 (ρ.act .H (K : ℤ) v))) -
              ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .F (K : ℤ) v -
              ((K : k) * κ) • ρ.act .F (K : ℤ) v := by rw [neg_smul]; abel
          _ = -(2 : k) • ρ.act .F (K : ℤ) v - ((2 : k) * ((K - 1 : ℕ) : k)) • ρ.act .F (K : ℤ) v -
              ((K : k) * κ) • ρ.act .F (K : ℤ) v := by rw [hbd]
          _ = -((κ + 2) * (n : k)) • ρ.act .F n v := by
              rw [hn_eq, sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
              congr 1
              have : ((K - 1 : ℕ) : k) = (K : k) - 1 := by
                rw [Nat.cast_sub hK_pos, Nat.cast_one]
              rw [this]; push_cast; ring
    · exact hcomm_L0_H n v
  refine ⟨L0, hL0_eq, hcomm_L0, ?_, ?_⟩
  · intro hκ X n v
    have h0 : -((κ + 2) * (n : k)) = 0 := by rw [hκ]; ring
    have := hcomm_L0 X n v; rw [h0, zero_smul] at this; exact sub_eq_zero.mp this
  · intro X n hn hne
    constructor
    · intro hc
      have hex : ∃ v : V, ρ.act X n v ≠ 0 := by
        by_contra h; push Not at h; exact hne (LinearMap.ext h)
      obtain ⟨v, hv⟩ := hex
      have := hcomm_L0 X n v
      rw [hc v, sub_self] at this
      have hsc : -((κ + 2) * (n : k)) = 0 := (smul_eq_zero.mp this.symm).resolve_right hv
      have hmul : (κ + 2) * (n : k) = 0 := neg_eq_zero.mp hsc
      have hn0 : (n : k) ≠ 0 := by exact_mod_cast hn
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_right hn0)
    · rintro rfl v
      have := hcomm_L0 X n v; simp at this; exact sub_eq_zero.mp this

private lemma exp_part (α : ℝ) (hα : ¬ ∃ q : ℚ, (q : ℝ) = α) :
    (∀ t : ℂ, HasDerivAt (fun s : ℂ => Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * s))
      (2 * Real.pi * Complex.I * (α : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * t)) t) ∧
    (∀ t : ℂ, Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (t + 1)) =
      Complex.exp (2 * Real.pi * Complex.I * (α : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * t)) ∧
    (∀ m : ℕ, 1 ≤ m → (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))) ^ m ≠ 1) ∧
    (∀ z : ℂ, HasDerivAt (fun w : ℂ => Complex.exp ((α : ℂ) * w ^ 2 / 2))
      ((α : ℂ) * z * Complex.exp ((α : ℂ) * z ^ 2 / 2)) z) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have hlin : HasDerivAt (fun s : ℂ => 2 * Real.pi * Complex.I * (α : ℂ) * s)
        (2 * Real.pi * Complex.I * (α : ℂ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * Complex.I * (α : ℂ))
    have hcexp : HasDerivAt Complex.exp (Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * t))
        (2 * Real.pi * Complex.I * (α : ℂ) * t) := by
      simpa using Complex.hasDerivAt_exp (2 * Real.pi * Complex.I * (α : ℂ) * t)
    simpa [Function.comp_def, mul_comm] using hcexp.comp t hlin
  · intro t
    rw [← Complex.exp_add]; congr 1; ring
  · intro m hm heq
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
    obtain ⟨n, hn⟩ := heq
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) * (α : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by
      linear_combination hn
    have heq' : (m : ℂ) * (α : ℂ) = (n : ℂ) := mul_left_cancel₀ hpi hmul
    have hreal : (m : ℝ) * α = (n : ℝ) := by exact_mod_cast heq'
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    refine hα ⟨(n : ℚ) / (m : ℚ), ?_⟩
    push_cast
    exact (div_eq_iff hm_ne).mpr (by linarith)
  · intro z
    have hq : HasDerivAt (fun w : ℂ => (α : ℂ) * w ^ 2 / 2) ((α : ℂ) * z) z := by
      have hsq : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
        simpa using hasDerivAt_pow 2 z
      rw [show (α : ℂ) * z = (α : ℂ) * (2 * z) / 2 by ring]
      exact (hsq.const_mul (α : ℂ)).div_const (2 : ℂ)
    have hcexp : HasDerivAt Complex.exp (Complex.exp ((α : ℂ) * z ^ 2 / 2))
        ((α : ℂ) * z ^ 2 / 2) := by
      simpa using Complex.hasDerivAt_exp ((α : ℂ) * z ^ 2 / 2)
    simpa [Function.comp_def, mul_comm] using hcexp.comp z hq

end OMAMo87637Proof

theorem OMA.solution : type_of% @OMA.S_mo_87637.main :=
  ⟨OMAMo87637Proof.aff_lie_part, OMAMo87637Proof.sugawara_part, OMAMo87637Proof.exp_part⟩
