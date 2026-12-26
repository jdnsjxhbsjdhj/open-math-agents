-- Credit: @chrisneeley
import OMAReductions.R_Green31_green_31_variants_abelian_R1_H2_R1

/-!
# Proof of `Green31.green_31.variants.abelian.R1.H2.R1.H2`

Constructs a Babai–Sós Sidon set of size `2^r` inside `(Fin r → ZMod 4)` via the Teichmüller
section of length-two Witt vectors `W₂(𝔽_{2^r}) ≃+ (Fin r → ZMod 4)`.
-/

-- Credit: @longvvy

namespace OMA.P_Green31_green_31_variants_abelian_R1_H2_R1_H2

open OMA.R_Green31_green_31_variants_abelian_R1_H2_R1

/-- Length-two Witt vectors over a characteristic-2 field `K`. -/
private structure Witt2 (K : Type) where
  x : K
  y : K
  deriving DecidableEq

private lemma witt2_ext {K : Type} {a b : Witt2 K} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a; cases b; simp only at hx hy; subst hx; subst hy; rfl

private def witt2EquivProd (K : Type) : Witt2 K ≃ K × K where
  toFun w := (w.x, w.y)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance (K : Type) [Fintype K] : Fintype (Witt2 K) :=
  Fintype.ofEquiv (K × K) (witt2EquivProd K).symm

private lemma card_witt2 (K : Type) [Fintype K] : Fintype.card (Witt2 K) = Fintype.card K ^ 2 := by
  rw [Fintype.card_congr (witt2EquivProd K), Fintype.card_prod, sq]

section WittGroup

variable {K : Type} [Field K] [CharP K 2]

private lemma char2_add_self (a : K) : a + a = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc
    a + a = (2 : K) * a := by ring
    _ = 0 * a := by rw [h2]
    _ = 0 := zero_mul a

private lemma char2_sq_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    have hcross : (f i + ∑ j ∈ s, f j) ^ 2 =
        (f i) ^ 2 + (∑ j ∈ s, f j) ^ 2 + (f i * ∑ j ∈ s, f j + f i * ∑ j ∈ s, f j) := by ring
    rw [hcross, char2_add_self, add_zero]

private instance : Zero (Witt2 K) := ⟨⟨0, 0⟩⟩
private instance : Add (Witt2 K) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y + a.x * b.x⟩⟩
private instance : Neg (Witt2 K) := ⟨fun a => ⟨a.x, a.y + a.x * a.x⟩⟩

private instance : AddCommGroup (Witt2 K) where
  add_assoc a b c := by
    apply witt2_ext
    · change a.x + b.x + c.x = a.x + (b.x + c.x); ring
    · change a.y + b.y + a.x * b.x + c.y + (a.x + b.x) * c.x =
        a.y + (b.y + c.y + b.x * c.x) + a.x * (b.x + c.x); ring
  zero_add a := by
    apply witt2_ext
    · change (0 : K) + a.x = a.x; ring
    · change (0 : K) + a.y + 0 * a.x = a.y; ring
  add_zero a := by
    apply witt2_ext
    · change a.x + (0 : K) = a.x; ring
    · change a.y + (0 : K) + a.x * 0 = a.y; ring
  add_comm a b := by
    apply witt2_ext
    · change a.x + b.x = b.x + a.x; ring
    · change a.y + b.y + a.x * b.x = b.y + a.y + b.x * a.x; ring
  neg_add_cancel a := by
    apply witt2_ext
    · change a.x + a.x = 0
      exact char2_add_self a.x
    · change a.y + a.x * a.x + a.y + a.x * a.x = 0
      have h1 : a.y + a.x * a.x + a.y + a.x * a.x = (a.y + a.y) + (a.x * a.x + a.x * a.x) := by ring
      rw [h1, char2_add_self, char2_add_self, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec

private lemma witt2_two_nsmul (a : Witt2 K) : 2 • a = ⟨0, a.x ^ 2⟩ := by
  rw [two_nsmul]
  apply witt2_ext
  · change a.x + a.x = 0
    exact char2_add_self a.x
  · change a.y + a.y + a.x * a.x = a.x ^ 2
    rw [char2_add_self, zero_add, sq]

private lemma witt2_four_nsmul (a : Witt2 K) : 4 • a = 0 := by
  have h4 : (4 : ℕ) • a = 2 • (2 • a) := by rw [← mul_nsmul]
  rw [h4, witt2_two_nsmul, witt2_two_nsmul]
  apply witt2_ext
  · rfl
  · change (0 : K) ^ 2 = 0; ring

private lemma witt2_zmod4_add (w : Witt2 K) (a b : ZMod 4) :
    (a + b).val • w = a.val • w + b.val • w := by
  have hmod : (a + b).val % 4 = (a.val + b.val) % 4 := by
    rw [ZMod.val_add, Nat.mod_mod]
  have h1 : ∀ n : ℕ, n • w = (n % 4) • w := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 4]
    rw [add_nsmul, mul_nsmul, witt2_four_nsmul, smul_zero, zero_add]
  rw [h1 (a + b).val, hmod, ← h1 (a.val + b.val), add_nsmul]

private def witt2Fst : Witt2 K →+ K where
  toFun w := w.x
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma witt2_sum_zero_fst {ι : Type*} (s : Finset ι) (f : ι → K) :
    (∑ i ∈ s, (⟨0, f i⟩ : Witt2 K)) = ⟨0, ∑ i ∈ s, f i⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih]
    apply witt2_ext
    · change (0 : K) + 0 = 0; ring
    · change f i + ∑ j ∈ s, f j + 0 * 0 = f i + ∑ j ∈ s, f j; ring

private lemma teichmuller_sidon :
    ∀ a b c d : K, (⟨a, 0⟩ : Witt2 K) + ⟨b, 0⟩ = ⟨c, 0⟩ + ⟨d, 0⟩ →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  intro a b c d h
  have hx : a + b = c + d := congrArg Witt2.x h
  have hy : a * b = c * d := by
    have h' : (0 : K) + 0 + a * b = (0 : K) + 0 + c * d := congrArg Witt2.y h
    simpa only [zero_add] using h'
  have hprod : (a - c) * (a - d) = 0 := by
    calc
      (a - c) * (a - d) = a * a - a * (c + d) + c * d := by ring
      _ = a * a - a * (a + b) + a * b := by rw [← hx, ← hy]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hprod with hac | had
  · have h1 : a = c := sub_eq_zero.mp hac
    left
    refine ⟨h1, ?_⟩
    rw [h1] at hx
    exact add_left_cancel hx
  · have h1 : a = d := sub_eq_zero.mp had
    right
    refine ⟨h1, ?_⟩
    rw [h1, add_comm c d] at hx
    exact add_left_cancel hx

end WittGroup

section MainProof
open scoped Classical

theorem solution_aux : OMA.R_Green31_green_31_variants_abelian_R1_H2_R1.H2 := by
  intro G _ _ _ _ ⟨r, f, hr, hf_inj, hsz⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K : Type := GaloisField 2 r
  have : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ r := by
    have h := GaloisField.card 2 r hr.ne'
    simpa [Nat.card_eq_fintype_card] using h
  have hrank : Module.finrank (ZMod 2) K = r := by
    have hc : Fintype.card K = Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) K :=
      Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    rw [hcardK, ZMod.card 2] at hc
    exact (Nat.pow_right_injective (by decide : 1 < 2) hc).symm
  let e : Module.Basis (Fin r) (ZMod 2) K :=
    (Module.finBasis (ZMod 2) K).reindex (finCongr hrank)
  let φ : (Fin r → ZMod 4) →+ Witt2 K :=
    { toFun := fun v => ∑ i : Fin r, (v i).val • (⟨e i, 0⟩ : Witt2 K)
      map_zero' := by simp
      map_add' := fun u v => by
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact witt2_zmod4_add ⟨e i, 0⟩ (u i) (v i) }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    -- Step 1: First coordinate shows every (v i) is even (0 or 2 in ZMod 4)
    have hfst : ∑ i : Fin r, ((v i).val : ZMod 2) • e i = 0 := by
      have h1 : witt2Fst (∑ i : Fin r, (v i).val • (⟨e i, 0⟩ : Witt2 K)) = 0 := by
        change witt2Fst (φ v) = 0
        rw [hv]; rfl
      rw [map_sum] at h1
      have hterm : ∀ i : Fin r, witt2Fst ((v i).val • (⟨e i, 0⟩ : Witt2 K)) = ((v i).val : ZMod 2) • e i := by
        intro i
        rw [map_nsmul]
        change (v i).val • e i = ((v i).val : ZMod 2) • e i
        rw [nsmul_eq_mul, Algebra.smul_def, map_natCast]
      simpa only [hterm] using h1
    have heven : ∀ i : Fin r, ((v i).val : ZMod 2) = 0 := by
      intro i
      have hli := Fintype.linearIndependent_iff.mp e.linearIndependent
      exact hli (fun i => ((v i).val : ZMod 2)) hfst i
    have hv02 : ∀ i : Fin r, v i = 0 ∨ v i = 2 := by
      intro i
      have h0 := heven i
      have hlt : (v i).val < 4 := ZMod.val_lt (v i)
      have hval_even : (v i).val % 2 = 0 := by
        have := (ZMod.natCast_eq_zero_iff (v i).val 2).mp h0
        omega
      have hcases : (v i).val = 0 ∨ (v i).val = 2 := by omega
      rcases hcases with h0' | h2'
      · left; exact (ZMod.val_eq_zero (v i)).mp h0'
      · right
        have := ZMod.natCast_zmod_val (v i)
        rw [h2'] at this
        simpa using this.symm
    -- Step 2: Second coordinate shows no (v i) equals 2
    let b : Fin r → ZMod 2 := fun i => if v i = 2 then 1 else 0
    have hφ_eq : φ v = ⟨0, ∑ i : Fin r, (b i • e i) ^ 2⟩ := by
      have hterm : ∀ i : Fin r, (v i).val • (⟨e i, 0⟩ : Witt2 K) = ⟨0, (b i • e i) ^ 2⟩ := by
        intro i
        rcases hv02 i with h0 | h2
        · simp [h0, b]
          rfl
        · have hval2 : (2 : ZMod 4).val = 2 := by decide
          rw [h2, hval2, witt2_two_nsmul]
          simp [b, h2]
      change ∑ i : Fin r, (v i).val • (⟨e i, 0⟩ : Witt2 K) = _
      simp_rw [hterm]
      exact witt2_sum_zero_fst Finset.univ (fun i => (b i • e i) ^ 2)
    have hsq0 : (∑ i : Fin r, b i • e i) ^ 2 = 0 := by
      rw [char2_sq_sum]
      exact congrArg Witt2.y (hφ_eq.symm.trans hv)
    have hsum0 : ∑ i : Fin r, b i • e i = 0 := sq_eq_zero_iff.mp hsq0
    have hb0 : ∀ i : Fin r, b i = 0 :=
      Fintype.linearIndependent_iff.mp e.linearIndependent b hsum0
    ext i
    rcases hv02 i with h0 | h2
    · exact h0
    · exfalso
      have := hb0 i
      simp [b, h2] at this
  have hcard_eq : Fintype.card (Fin r → ZMod 4) = Fintype.card (Witt2 K) := by
    rw [Fintype.card_fun, ZMod.card 4, Fintype.card_fin, card_witt2, hcardK]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  let ψ : Witt2 K ≃+ (Fin r → ZMod 4) := (AddEquiv.ofBijective φ hφ_bij).symm
  let g : Witt2 K →+ G := f.comp ψ.toAddMonoidHom
  have hg_inj : Function.Injective g := hf_inj.comp ψ.injective
  let teich : K → G := fun a => g ⟨a, 0⟩
  have hteich_inj : Function.Injective teich := fun a b hab =>
    congrArg Witt2.x (hg_inj hab)
  let S : Finset G := Finset.univ.image teich
  have hScard : S.card = 2 ^ r := by
    rw [Finset.card_image_of_injective _ hteich_inj, Finset.card_univ, hcardK]
  have hSid : Green31.IsGroupSidon (S : Set G) := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂ hsum
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx₁ hx₂ hy₁ hy₂
    rcases hx₁ with ⟨a, rfl⟩
    rcases hx₂ with ⟨b, rfl⟩
    rcases hy₁ with ⟨c, rfl⟩
    rcases hy₂ with ⟨d, rfl⟩
    have hw : (⟨a, 0⟩ : Witt2 K) + ⟨b, 0⟩ = ⟨c, 0⟩ + ⟨d, 0⟩ :=
      hg_inj (by simpa only [teich, map_add] using hsum)
    rcases teichmuller_sidon a b c d hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨S, ?_⟩
  have hk : Nat.choose S.card 2 ≤ (S.offDiag.image (fun z : G × G => z.1 + z.2)).card :=
    choose_le_offDiag S hSid
  have hkR : (Nat.choose S.card 2 : ℝ) ≤
      ((S.offDiag.image (fun z : G × G => z.1 + z.2)).card : ℝ) := by exact_mod_cast hk
  have hsz' : 4 * Fintype.card G ≤ 75 ^ 2 * S.card ^ 2 := by
    rw [hScard, ← pow_mul, mul_comm r 2, pow_mul]
    simpa [show (2 : ℕ) ^ 2 = 4 by decide] using hsz
  have h4 : 2 * Real.sqrt (Fintype.card G : ℝ) ≤ 75 * (S.card : ℝ) := sqrt_bound hsz'
  linarith only [h4, hkR]

end MainProof

end OMA.P_Green31_green_31_variants_abelian_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R1_H2_R1.H2 :=
  OMA.P_Green31_green_31_variants_abelian_R1_H2_R1_H2.solution_aux
