import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R2
import Mathlib

-- Step LeinsterGroup.infinitely_many_leinster_groups.R2.H1
-- Proves that for every prime p ≥ 5, PSL₂(𝔽_p) = SL₂(𝔽_p) / {±I} is a finite
-- non-abelian simple group of order p * (p^2 - 1) / 2.

namespace OMA.LeinsterR2H1

/-- 2×2 matrices of determinant 1 over a commutative ring. -/
structure SL2 (F : Type) [CommRing F] where
  a : F
  b : F
  c : F
  d : F
  det : a * d - b * c = 1

namespace SL2

variable {F : Type} [CommRing F]

lemma ext {x y : SL2 F} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

def negOne : SL2 F := ⟨-1, 0, 0, -1, by ring⟩

instance : Mul (SL2 F) := ⟨fun x y => ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
  x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d,
  by linear_combination y.det * (x.a * x.d - x.b * x.c) + x.det⟩⟩

instance : One (SL2 F) := ⟨⟨1, 0, 0, 1, by ring⟩⟩

instance : Inv (SL2 F) := ⟨fun x => ⟨x.d, -x.b, -x.c, x.a, by linear_combination x.det⟩⟩

@[simp] lemma one_e : (1 : SL2 F).a = 1 ∧ (1 : SL2 F).b = 0 ∧ (1 : SL2 F).c = 0 ∧
    (1 : SL2 F).d = 1 := ⟨rfl, rfl, rfl, rfl⟩

@[simp] lemma mul_e (x y : SL2 F) : (x * y).a = x.a * y.a + x.b * y.c ∧
    (x * y).b = x.a * y.b + x.b * y.d ∧ (x * y).c = x.c * y.a + x.d * y.c ∧
    (x * y).d = x.c * y.b + x.d * y.d := ⟨rfl, rfl, rfl, rfl⟩

@[simp] lemma inv_e (x : SL2 F) : x⁻¹.a = x.d ∧ x⁻¹.b = -x.b ∧ x⁻¹.c = -x.c ∧ x⁻¹.d = x.a :=
  ⟨rfl, rfl, rfl, rfl⟩

instance : Group (SL2 F) := Group.ofLeftAxioms (fun _ _ _ => by apply SL2.ext <;> simp <;> ring)
  (fun _ => by apply SL2.ext <;> simp) fun x => by
    apply SL2.ext <;> simp <;> first | ring1 | linear_combination x.det

noncomputable instance [Fintype F] : Fintype (SL2 F) :=
  Fintype.ofInjective (fun M : SL2 F => (M.a, M.b, M.c, M.d)) fun x y h => by
    cases x; cases y; simp_all

/-- Upper-triangular transvection `[[1, x], [0, 1]]`. -/
def U (x : F) : SL2 F := ⟨1, x, 0, 1, by ring⟩

/-- Lower-triangular transvection `[[1, 0], [y, 1]]`. -/
def L (y : F) : SL2 F := ⟨1, 0, y, 1, by ring⟩

/-- Weyl element `[[0, t], [-t⁻¹, 0]]`. -/
def W {K : Type} [Field K] (t : K) (ht : t ≠ 0) : SL2 K :=
  ⟨0, t, -t⁻¹, 0, by field_simp; ring⟩

/-- Diagonal element `[[a, 0], [0, a⁻¹]]`. -/
def D {K : Type} [Field K] (a : K) (ha : a ≠ 0) : SL2 K :=
  ⟨a, 0, 0, a⁻¹, by field_simp; ring⟩

lemma U_zero : U (0 : F) = 1 := by apply SL2.ext <;> rfl

lemma U_mul (x y : F) : U x * U y = U (x + y) := by
  apply SL2.ext <;> simp [U]; ring

lemma U_pow (x : F) (k : ℕ) : (U x) ^ k = U ((k : F) * x) := by
  induction k with
  | zero => simp [U_zero]
  | succ k ih =>
    rw [pow_succ, ih, U_mul, Nat.cast_succ]
    congr 1; ring

lemma negOne_mul_negOne : (negOne : SL2 F) * negOne = 1 := by
  apply SL2.ext <;> simp [negOne]

lemma negOne_inv : (negOne : SL2 F)⁻¹ = negOne := by
  apply SL2.ext <;> simp [negOne]

lemma conj_negOne (g : SL2 F) : g * negOne * g⁻¹ = negOne := by
  rw [show g * negOne = negOne * g by apply SL2.ext <;> simp [negOne], mul_assoc, mul_inv_cancel,
    mul_one]

/-- The central subgroup `{I, -I}` of `SL2 F`. -/
def Z (F : Type) [CommRing F] : Subgroup (SL2 F) where
  carrier := {x | x = 1 ∨ x = negOne}
  mul_mem' := by rintro x y (rfl | rfl) (rfl | rfl) <;> simp [negOne_mul_negOne]
  one_mem' := Or.inl rfl
  inv_mem' := by rintro x (rfl | rfl) <;> simp [negOne_inv]

instance Z_normal : (Z F).Normal where
  conj_mem x hx g := by
    rcases hx with rfl | rfl
    · left; simp
    · right; exact conj_negOne g

section Field

variable {K : Type} [Field K]

lemma W_eq_UL (t : K) (ht : t ≠ 0) : W t ht = U t * L (-t⁻¹) * U t := by
  apply SL2.ext <;> simp only [W, U, L, mul_e] <;> field_simp <;> ring

lemma D_eq_WW (a : K) (ha : a ≠ 0) : D a ha = W a ha * (W 1 one_ne_zero)⁻¹ := by
  apply SL2.ext <;> simp [D, W]

lemma conj_W1_U (x : K) : W 1 one_ne_zero * U (-x) * (W 1 one_ne_zero)⁻¹ = L x := by
  apply SL2.ext <;> simp [W, U, L]

/-- Every element of `SL2 K` lies in any subgroup containing all `U x` and `L y`. -/
lemma mem_of_U_L_mem (N : Subgroup (SL2 K))
    (hU : ∀ x : K, U x ∈ N) (hL : ∀ y : K, L y ∈ N) (M : SL2 K) : M ∈ N := by
  have hW : ∀ (t : K) (ht : t ≠ 0), W t ht ∈ N := fun t ht => by
    rw [W_eq_UL t ht]
    exact N.mul_mem (N.mul_mem (hU t) (hL (-t⁻¹))) (hU t)
  have hD : ∀ (a : K) (ha : a ≠ 0), D a ha ∈ N := fun a ha => by
    rw [D_eq_WW a ha]
    exact N.mul_mem (hW a ha) (N.inv_mem (hW 1 one_ne_zero))
  by_cases ha : M.a = 0
  · have hb : M.b ≠ 0 := by
      intro h0
      have := M.det
      rw [ha, h0] at this
      norm_num at this
    have hc : M.c = -M.b⁻¹ := by
      have := M.det
      rw [ha] at this
      field_simp at this ⊢
      linear_combination -this
    have hM : M = L (M.d * M.b⁻¹) * W M.b hb := by
      apply SL2.ext <;> simp [L, W, ha, hc]
      field_simp
    rw [hM]
    exact N.mul_mem (hL _) (hW M.b hb)
  · have hM : M = L (M.c * M.a⁻¹) * D M.a ha * U (M.a⁻¹ * M.b) := by
      apply SL2.ext <;> simp [L, D, U]
      · field_simp
      · field_simp
      · field_simp
        linear_combination M.det
    rw [hM]
    exact N.mul_mem (N.mul_mem (hL _) (hD M.a ha)) (hU _)

end Field

section PrimeField

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma two_ne (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := fun h => by
  simpa [h] using ZMod.val_ofNat_of_lt (show 2 < p by omega)

lemma three_ne (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := fun h => by
  simpa [h] using ZMod.val_ofNat_of_lt (show 3 < p by omega)

lemma card_SL2_zmod : Fintype.card (SL2 (ZMod p)) = p * (p ^ 2 - 1) := by
  have hb (M : SL2 (ZMod p)) (ha : M.a = 0) : M.b ≠ 0 := fun h => by simpa [ha, h] using M.det
  let e : SL2 (ZMod p) ≃
      ({a : ZMod p // a ≠ 0} × ZMod p × ZMod p) ⊕ ({b : ZMod p // b ≠ 0} × ZMod p) :=
    { toFun := fun M =>
        if ha : M.a = 0 then .inr (⟨M.b, hb M ha⟩, M.d) else .inl (⟨M.a, ha⟩, M.b, M.c)
      invFun := fun
        | .inl (⟨a, ha⟩, b, c) => ⟨a, b, c, a⁻¹ * (1 + b * c), by field_simp; ring⟩
        | .inr (⟨b, hb⟩, d) => ⟨0, b, -b⁻¹, d, by field_simp; ring⟩
      left_inv := fun M => by
        by_cases ha : M.a = 0
        · have := hb M ha
          apply SL2.ext <;> simp [ha]
          field_simp
          linear_combination M.det - M.d * ha
        · apply SL2.ext <;> simp [ha]
          field_simp
          linear_combination -M.det
      right_inv := by rintro (⟨⟨a, h⟩, b, c⟩ | ⟨⟨b, h⟩, d⟩) <;> simp [h] }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have h1 : 1 ≤ p ^ 2 := by nlinarith
  zify [hp1, h1]
  ring

lemma card_Z_zmod (hp5 : 5 ≤ p) : Fintype.card (Z (ZMod p)) = 2 :=
  (Fintype.card_of_subtype {1, negOne} (by simp [Z])).trans (Finset.card_pair fun h =>
    two_ne hp5 (by have : (1 : ZMod p) = -1 := congrArg SL2.a h; linear_combination this))

/-- If a normal subgroup `N` of `SL2 (ZMod p)` contains `U t` for some `t ≠ 0`, then `N = ⊤`. -/
lemma eq_top_of_U_mem (N : Subgroup (SL2 (ZMod p))) [hN : N.Normal]
    {t : ZMod p} (ht : t ≠ 0) (hmem : U t ∈ N) : N = ⊤ := by
  have hU (x : ZMod p) : U x ∈ N := by
    have := N.pow_mem hmem (x * t⁻¹).val
    rwa [U_pow, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ht] at this
  exact eq_top_iff.2 fun M _ => mem_of_U_L_mem N hU (fun y => conj_W1_U y ▸ hN.conj_mem _ (hU _) _) M

/-- An upper-triangular non-central element of `N` forces `N = ⊤`. -/
lemma exists_U_mem_of_c_eq_zero (hp5 : 5 ≤ p) (N : Subgroup (SL2 (ZMod p))) [hN : N.Normal]
    (M : SL2 (ZMod p)) (hM : M ∈ N) (hc : M.c = 0) (hnotZ : M ∉ Z (ZMod p)) : N = ⊤ := by
  have hd : M.a * M.d = 1 := by simpa [hc] using M.det
  have ha := left_ne_zero_of_mul_eq_one hd
  have hd := eq_inv_of_mul_eq_one_right hd
  by_cases h2 : M.a ^ 2 = 1
  · have hb : M.b ≠ 0 := fun hb => hnotZ <| by
      rcases sq_eq_one_iff.1 h2 with h | h
      · left; apply SL2.ext <;> simp [h, hb, hc, hd]
      · right; apply SL2.ext <;> simp [negOne, h, hb, hc, hd]
    have : M * M = U (2 * M.a * M.b) := by
      rcases sq_eq_one_iff.1 h2 with h | h <;> apply SL2.ext <;> simp [U, h, hc, hd] <;> ring
    exact eq_top_of_U_mem N (mul_ne_zero (mul_ne_zero (two_ne hp5) ha) hb) (this ▸ N.mul_mem hM hM)
  · have : M * (U 1 * M⁻¹ * (U 1)⁻¹) = U (M.a ^ 2 - 1) := by
      apply SL2.ext <;> simp [U, hc, hd] <;> field_simp; ring
    exact eq_top_of_U_mem N (sub_ne_zero.2 h2) (this ▸ N.mul_mem hM (hN.conj_mem _ (N.inv_mem hM) _))

/-- An element of `N` with non-zero `c` and non-zero trace forces `N = ⊤`: conjugate it so that
`d = 0`, then its commutator with `D 2` is upper triangular and non-central. -/
lemma exists_U_mem_of_c_ne_zero_trace_ne_zero (hp5 : 5 ≤ p) (N : Subgroup (SL2 (ZMod p)))
    [hN : N.Normal] (M : SL2 (ZMod p)) (hM : M ∈ N) (hc : M.c ≠ 0) (hs : M.a + M.d ≠ 0) :
    N = ⊤ := by
  have h2 := two_ne hp5
  let M1 := U (M.d * M.c⁻¹) * M * (U (M.d * M.c⁻¹))⁻¹
  have hM1 : M1 ∈ N := hN.conj_mem M hM _
  have hd : M1.d = 0 := by simp [M1, U]; field_simp; ring
  have ha : M1.a = M.a + M.d := by simp [M1, U]; field_simp
  have hb : M1.b ≠ 0 := fun h => by simpa [hd, h] using M1.det
  let M2 := D 2 h2 * M1 * (D 2 h2)⁻¹ * M1⁻¹
  have hb2 : M2.b = 3 * M1.a * M1.b := by simp [M2, D]; field_simp; ring
  exact exists_U_mem_of_c_eq_zero hp5 N M2 (N.mul_mem (hN.conj_mem _ hM1 _) (N.inv_mem hM1))
    (by simp [M2, D, hd]) fun h => mul_ne_zero (mul_ne_zero (three_ne hp5) (ha ▸ hs)) hb
      (hb2 ▸ by rcases h with h | h <;> simp [h, negOne])

/-- Every normal subgroup of `SL2 (ZMod p)` for prime `p ≥ 5` is either `≤ Z` or `= ⊤`. -/
lemma normal_le_Z_or_eq_top (hp5 : 5 ≤ p) (N : Subgroup (SL2 (ZMod p))) [hN : N.Normal] :
    N ≤ Z (ZMod p) ∨ N = ⊤ := by
  refine or_iff_not_imp_left.2 fun hle => ?_
  obtain ⟨M, hM, hnotZ⟩ := SetLike.not_le_iff_exists.1 hle
  by_cases hc : M.c = 0
  · exact exists_U_mem_of_c_eq_zero hp5 N M hM hc hnotZ
  let K := U M.c⁻¹ * M * (U M.c⁻¹)⁻¹ * M⁻¹
  have h1 := inv_mul_cancel₀ hc
  have hKc : K.c = M.c := by simp [K, U]; linear_combination M.c * h1
  have hKt : K.a + K.d = 3 := by
    simp [K, U]; linear_combination 2 * M.det + (M.c⁻¹ * M.c + 1) * h1
  exact exists_U_mem_of_c_ne_zero_trace_ne_zero hp5 N K
    (N.mul_mem (hN.conj_mem M hM _) (N.inv_mem hM)) (hKc ▸ hc) (hKt ▸ three_ne hp5)

end PrimeField

end SL2

end OMA.LeinsterR2H1

open OMA.LeinsterR2H1 in
theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2.H1 := by
  intro p hp5 hp
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Z := SL2.Z (ZMod p)
  have hnonab : ¬ ∀ a b : SL2 (ZMod p) ⧸ Z, a * b = b * a := fun h => by
    have := h (SL2.U (1 : ZMod p)) (SL2.L (1 : ZMod p))
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at this
    rcases this with h | h <;> simpa [SL2.U, SL2.L, SL2.negOne] using congrArg SL2.b h
  have : Nontrivial (SL2 (ZMod p) ⧸ Z) :=
    not_subsingleton_iff_nontrivial.1 fun _ => hnonab fun _ _ => Subsingleton.elim _ _
  refine ⟨SL2 (ZMod p) ⧸ Z, inferInstance, inferInstance, ⟨fun H hH => ?_⟩, hnonab, ?_⟩
  · rcases SL2.normal_le_Z_or_eq_top hp5 (H.comap (QuotientGroup.mk' Z)) with h | h
    · refine Or.inl (eq_bot_iff.2 fun x hx => ?_)
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z x
      exact Subgroup.mem_bot.2 ((QuotientGroup.eq_one_iff g).2 (h hx))
    · exact Or.inr (Subgroup.comap_injective (QuotientGroup.mk'_surjective Z)
        (h.trans (Subgroup.comap_top _).symm))
  · have := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      SL2.card_SL2_zmod, (SL2.card_Z_zmod hp5 : Fintype.card Z = 2)] at this
    omega
