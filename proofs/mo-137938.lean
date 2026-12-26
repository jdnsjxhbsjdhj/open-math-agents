import OMAStatements.S_mo_137938
import Mathlib

namespace OMA.P_mo_137938

open OMA.S_mo_137938

lemma cross_symm {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q : A → B) (x y : A) : crossEff q x y = crossEff q y x := by
  unfold crossEff; rw [add_comm x y]; abel

lemma cross_add_right {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → B} (hq : IsQuadMap q) (x y₁ y₂ : A) :
    crossEff q x (y₁ + y₂) = crossEff q x y₁ + crossEff q x y₂ := by
  rw [cross_symm q x (y₁ + y₂), hq.cross_add_left, cross_symm q y₁ x, cross_symm q y₂ x]

lemma map_zero_of_quad {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → B} (hq : IsQuadMap q) : q 0 = 0 := by
  have h := hq.cross_add_left 0 0 0
  simp only [crossEff, add_zero, sub_self, zero_sub] at h
  exact neg_eq_zero.mp (left_eq_add.mp h)

lemma cross_zero_left {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → B} (hq : IsQuadMap q) (y : A) : crossEff q 0 y = 0 := by
  unfold crossEff; rw [zero_add, map_zero_of_quad hq]; abel

lemma cross_neg_left {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → B} (hq : IsQuadMap q) (x y : A) : crossEff q (-x) y = -crossEff q x y := by
  have h := hq.cross_add_left (-x) x y
  rw [neg_add_cancel, cross_zero_left hq] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma cross_zsmul_left {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → B} (hq : IsQuadMap q) (m : ℤ) (x y : A) :
    crossEff q (m • x) y = m • crossEff q x y := by
  induction m using Int.induction_on with
  | zero => simp [cross_zero_left hq]
  | succ k ih =>
    rw [add_zsmul, one_zsmul, hq.cross_add_left, ih, add_zsmul, one_zsmul]
  | pred k ih =>
    rw [show (-(k : ℤ) - 1) • x = -(k : ℤ) • x + (-x) by
      rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul]]
    rw [hq.cross_add_left, ih, cross_neg_left hq]
    rw [show (-(k : ℤ) - 1) = -(k : ℤ) + (-1) by ring, add_zsmul, neg_one_zsmul]

lemma cross_self {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → B} (hq : IsQuadMap q) (x : A) : crossEff q x x = (2 : ℤ) • q x := by
  have h1 : crossEff q x (-x) = -crossEff q x x := by
    rw [cross_symm, cross_neg_left hq, cross_symm]
  have h2 : crossEff q x (-x) = -((2 : ℤ) • q x) := by
    unfold crossEff
    rw [add_neg_cancel, map_zero_of_quad hq, hq.map_neg, two_zsmul]
    abel
  rw [h2] at h1
  have := congrArg Neg.neg h1
  simpa using this.symm

lemma map_zsmul_of_quad {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {q : A → B} (hq : IsQuadMap q) (m : ℤ) (x : A) : q (m • x) = (m ^ 2) • q x := by
  induction m using Int.induction_on with
  | zero => simp [map_zero_of_quad hq]
  | succ k ih =>
    have hstep : q ((k : ℤ) • x + x) = q ((k : ℤ) • x) + q x + crossEff q ((k : ℤ) • x) x := by
      unfold crossEff; abel
    rw [add_zsmul, one_zsmul, hstep, ih, cross_zsmul_left hq, cross_self hq, smul_smul]
    rw [show (k : ℤ) ^ 2 • q x + q x + ((k : ℤ) * 2) • q x =
      (k : ℤ) ^ 2 • q x + (1 : ℤ) • q x + ((k : ℤ) * 2) • q x by simp]
    rw [← add_zsmul, ← add_zsmul]
    congr 1; ring
  | pred k ih =>
    have hstep : q (-(k : ℤ) • x + (-x)) = q (-(k : ℤ) • x) + q (-x) + crossEff q (-(k : ℤ) • x) (-x) := by
      unfold crossEff; abel
    have hcr : crossEff q (-(k : ℤ) • x) (-x) = ((k : ℤ) * 2) • q x := by
      rw [cross_zsmul_left hq, cross_symm, cross_neg_left hq, cross_symm, cross_self hq,
        smul_neg, neg_smul, neg_neg, smul_smul]
    have hsub : (-(k : ℤ) - 1) • x = -(k : ℤ) • x + (-x) := by
      rw [sub_eq_add_neg, add_zsmul, neg_one_zsmul]
    rw [hsub, hstep, ih, hq.map_neg, hcr]
    rw [show (-(k : ℤ)) ^ 2 • q x + q x + ((k : ℤ) * 2) • q x =
      (-(k : ℤ)) ^ 2 • q x + (1 : ℤ) • q x + ((k : ℤ) * 2) • q x by simp]
    rw [← add_zsmul, ← add_zsmul]
    congr 1; ring

end OMA.P_mo_137938

open OMA.P_mo_137938 OMA.S_mo_137938 in
theorem OMA.solution : type_of% @OMA.S_mo_137938.main := by
  intro A B C _ _ _ q qAB qZ n p q' r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hq
    exact ⟨map_zero_of_quad hq, cross_symm q, cross_self hq, map_zsmul_of_quad hq⟩
  · intro hq m
    have h := map_zsmul_of_quad hq m 1
    rwa [smul_eq_mul, mul_one] at h
  · intro hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun a => by simpa using hq.map_neg (a, 0), fun a₁ a₂ y => by
        simpa [crossEff] using hq.cross_add_left (a₁, 0) (a₂, 0) (y, 0)⟩
    · exact ⟨fun b => by simpa using hq.map_neg (0, b), fun b₁ b₂ y => by
        simpa [crossEff] using hq.cross_add_left (0, b₁) (0, b₂) (0, y)⟩
    · intro a₁ a₂ b
      simpa using (hq.cross_add_left (a₁, 0) (a₂, 0) (0, b)).symm
    · intro a b₁ b₂
      simpa using (cross_add_right hq (a, 0) (0, b₁) (0, b₂)).symm
    · intro a b
      unfold crossEff
      have hsum : (a, 0) + (0, b) = (a, b) := by ext <;> simp
      rw [hsum]; abel
  · intro hn hodd f hf
    have hz : (n : ℤ) • (1 : ZMod n) = 0 := by simp
    have h1 := map_zsmul_of_quad hf (n : ℤ) 1
    rw [hz, map_zero_of_quad hf] at h1
    have hneg := map_zsmul_of_quad hf (n : ℤ) 1
    have hcr := cross_zsmul_left hf (n : ℤ) 1 1
    rw [hz, cross_zero_left hf, cross_self hf, smul_smul] at hcr
    have h2 : (2 * (n : ℤ)) • f 1 = 0 := by
      rw [mul_comm]; exact hcr.symm
    have hn2 : (n : ℤ) ^ 2 • f 1 = 0 := h1.symm
    rcases hodd with ⟨t, ht⟩
    have hlin : (n : ℤ) = (n : ℤ) ^ 2 - (t : ℤ) * (2 * (n : ℤ)) := by
      have ht' : (n : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      nlinarith
    rw [hlin, sub_zsmul, mul_zsmul, h2, smul_zero, neg_zero, add_zero, hn2]
  · intro hn heven
    have hq_ev : IsQuadMap (evenQuad n) := by
      haveI : NeZero n := ⟨by omega⟩
      rcases heven with ⟨m, rfl⟩
      have hm : 0 < m := by omega
      have hcast_eq : ∀ a : ℕ, evenQuad (m + m) (a : ZMod (m + m)) = ((a : ZMod (2 * (m + m))) ^ 2) := by
        intro a
        rw [evenQuad, ZMod.val_natCast]
        have hdiv : a = (m + m) * (a / (m + m)) + a % (m + m) := (Nat.div_add_mod _ _).symm
        have hmod : (a % (m + m)) ^ 2 ≡ a ^ 2 [MOD 2 * (m + m)] := by
          rw [Nat.ModEq]
          conv_rhs => rw [hdiv]
          rw [show ((m + m) * (a / (m + m)) + a % (m + m)) ^ 2 =
            (a % (m + m)) ^ 2 + 2 * (m + m) * ((a / (m + m)) * (a % (m + m)) + m * (a / (m + m)) ^ 2) by ring,
            Nat.add_mul_mod_self_left]
        have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
        simpa [Nat.cast_pow] using this
      constructor
      · intro x
        have hx := ZMod.natCast_zmod_val x
        have hlt : x.val < m + m := ZMod.val_lt x
        have hneg : -x = ((m + m - x.val : ℕ) : ZMod (m + m)) := by
          conv_lhs => rw [← hx]
          rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub]
        rw [hneg, hcast_eq, ← hx, hcast_eq]
        have hmod : (m + m - x.val) ^ 2 ≡ x.val ^ 2 [MOD 2 * (m + m)] := by
          have h1 : (m + m - x.val) ^ 2 + 2 * (m + m) * x.val = x.val ^ 2 + 2 * (m + m) * m := by
            zify [le_of_lt hlt]; ring
          rw [Nat.ModEq]
          have := congrArg (· % (2 * (m + m))) h1
          rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at this
        have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
        simpa [Nat.cast_pow] using this
      · intro x₁ x₂ y
        have hcr : ∀ a b : ℕ, crossEff (evenQuad (m + m)) (a : ZMod (m + m)) (b : ZMod (m + m)) =
            2 * (a : ZMod (2 * (m + m))) * (b : ZMod (2 * (m + m))) := fun a b => by
          unfold crossEff
          rw [← Nat.cast_add, hcast_eq, hcast_eq, hcast_eq]
          push_cast; ring
        rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, ← ZMod.natCast_zmod_val y,
          ← Nat.cast_add, hcr, hcr, hcr]
        push_cast; ring
    have hev1 : evenQuad n 1 = 1 := by
      unfold evenQuad
      haveI : Fact (1 < n) := ⟨by rcases heven with ⟨m, rfl⟩; omega⟩
      simp [ZMod.val_one]
    have h2n : ∀ f : ZMod n → C, IsQuadMap f → (2 * n : ℤ) • f 1 = 0 := fun f hf => by
      have hz : (n : ℤ) • (1 : ZMod n) = 0 := by simp
      have hcr := cross_zsmul_left hf (n : ℤ) 1 1
      rw [hz, cross_zero_left hf, cross_self hf, smul_smul] at hcr
      rw [mul_comm]; exact hcr.symm
    exact ⟨hq_ev, hev1, h2n⟩
  · have hc : ∀ a b : ℕ, (shuffles a b).card = Nat.choose (a + b) a := fun a b => by
      simp [shuffles, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    refine ⟨hc p q', ?_, ?_⟩
    · rw [hc p q', hc q' p, add_comm p q', Nat.choose_symm_add]
    · rw [hc p q', hc (p + q') r, hc q' r, hc p (q' + r)]
      have h1 := Nat.choose_mul (n := p + q' + r) (k := p + q') (s := p) (by omega)
      have hs1 : Nat.choose (p + q' + r) (p + q') = Nat.choose (p + q' + r) r := by
        rw [← Nat.choose_symm (by omega : p + q' ≤ p + q' + r)]; congr 1; omega
      have h1' : Nat.choose (p + q' + r) r * Nat.choose (p + q') p =
          Nat.choose (p + q' + r) p * Nat.choose (q' + r) q' := by
        rw [← hs1, h1, show p + q' + r - p = q' + r by omega,
          show p + q' - p = q' by omega]
      rw [show p + (q' + r) = p + q' + r by omega, hs1,
        mul_comm (Nat.choose (p + q') p), h1', mul_comm]
