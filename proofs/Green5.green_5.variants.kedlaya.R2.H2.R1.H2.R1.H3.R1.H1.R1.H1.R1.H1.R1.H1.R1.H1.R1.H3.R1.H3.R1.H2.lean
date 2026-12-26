import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# Bender-Glauberman Theorem 3.8 (prime-order case)

Proof of `H2`: if an element `x` of prime order acts coprimely on a normal subgroup `N` of a finite
solvable group `G` of odd order, and `x` fixes no nontrivial element of the Fitting subgroup `F` of
`N`, then `[N, x] ≤ F`.

Credit: @bigdegenenergy
-/

open Subgroup
open scoped DirectSum commutatorElement

namespace OMA.P_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2

/- Part 1: Arithmetic and Representation-Theoretic Obstructions -/

/-- The core arithmetic obstruction: if `r` is an odd prime, `S > 1` is odd, `m` is a family of
`r` natural numbers with one zero entry, sum `S`, and `r * ∑ m_i^2 = S^2 + r - 1`, contradiction. -/
private lemma int_obstruction {ι : Type*} [Fintype ι] {r : ℕ} (hrodd : Odd r) (hr3 : 3 ≤ r)
    (hcard : Fintype.card ι = r) (i0 : ι) (m : ι → ℕ) (hm0 : m i0 = 0)
    (hSodd : Odd (∑ i, m i)) (hS1 : 1 < ∑ i, m i)
    (heq : r * ∑ i, m i ^ 2 = (∑ i, m i) ^ 2 + r - 1) : False := by
  classical
  set S : ℕ := ∑ i, m i
  set T2 : ℕ := ∑ i, m i ^ 2
  let s : Finset ι := Finset.univ.erase i0
  have hscard : s.card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, hcard]
  have hS_eq : S = ∑ i ∈ s, m i := by
    simp [S, s, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hm0]
  have hT2_eq : T2 = ∑ i ∈ s, m i ^ 2 := by
    simp [T2, s, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hm0]
  have hT2_ge_S : S ≤ T2 := by
    rw [hS_eq, hT2_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith
  have hCS : S ^ 2 ≤ (r - 1) * T2 := by
    have h1 : (∑ i ∈ s, (m i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (m i : ℤ) ^ 2 := by
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℤ)) (fun i => (m i : ℤ))
      simpa [mul_comm] using h2
    have h1' : (S : ℤ) ^ 2 ≤ ((r - 1 : ℕ) : ℤ) * (T2 : ℤ) := by
      simpa [hS_eq, hT2_eq, hscard] using h1
    exact_mod_cast h1'
  have hS_le : S ≤ r - 1 := by
    have h1 : r * S ^ 2 ≤ r * ((r - 1) * T2) := Nat.mul_le_mul_left r hCS
    have h2 : r * ((r - 1) * T2) = (r - 1) * (r * T2) := by ring
    rw [h2, heq] at h1
    have h3 : S ^ 2 ≤ (r - 1) ^ 2 := by
      have h1z : (r : ℤ) * (S : ℤ) ^ 2 ≤ ((r : ℤ) - 1) * ((S : ℤ) ^ 2 + (r : ℤ) - 1) := by
        have hr1 : 1 ≤ r := by omega
        have hS2 : 1 ≤ S ^ 2 + r := by omega
        zify [hr1, hS2] at h1
        linarith
      have hsq : (S : ℤ) ^ 2 ≤ ((r : ℤ) - 1) ^ 2 := by nlinarith
      have hr1 : 1 ≤ r := by omega
      zify [hr1]
      exact hsq
    nlinarith
  have hS_ge : r - 1 ≤ S := by
    have h1 : r * S ≤ r * T2 := Nat.mul_le_mul_left r hT2_ge_S
    rw [heq] at h1
    have h1z : (r : ℤ) * (S : ℤ) ≤ (S : ℤ) ^ 2 + (r : ℤ) - 1 := by
      have hS2 : 1 ≤ S ^ 2 + r := by omega
      zify [hS2] at h1
      linarith
    have hfac : ((S : ℤ) - 1) * ((r : ℤ) - 1 - (S : ℤ)) ≤ 0 := by nlinarith
    have hpos : (0 : ℤ) < (S : ℤ) - 1 := by omega
    have hle0 : (r : ℤ) - 1 - (S : ℤ) ≤ 0 := nonpos_of_mul_nonpos_right hfac hpos
    omega
  have hSeq : S = r - 1 := le_antisymm hS_le hS_ge
  obtain ⟨a, ha⟩ := hrodd
  obtain ⟨b, hb⟩ := hSodd
  omega

/-- Linear independence of nonzero simultaneous eigenvectors of a family of linear maps
with pairwise distinct eigenvalue functions. -/
private lemma linearIndependent_of_simultaneous_eigenvectors {K E ι α : Type*} [Field K]
    [AddCommGroup E] [Module K E] (T : α → Module.End K E)
    (v : ι → E) (hv : ∀ i, v i ≠ 0)
    (χ : ι → α → K)
    (heig : ∀ i a, T a (v i) = χ i a • v i)
    (hdist : Function.Injective χ) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hc i his
    by_cases hs1 : s.card ≤ 1
    · have hs_eq : s = {i} := by
        ext k
        simp only [Finset.mem_singleton]
        constructor
        · intro hk; exact Finset.card_le_one.mp hs1 k hk i his
        · rintro rfl; exact his
      rw [hs_eq, Finset.sum_singleton] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hv i)
    · have hne : (s.erase i).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h1 : s.card - 1 = 0 := by
          rw [← Finset.card_erase_of_mem his, hemp, Finset.card_empty]
        omega
      obtain ⟨j, hj⟩ := hne
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
      have hχne : χ j ≠ χ i := fun h => hji (hdist h)
      obtain ⟨a, ha⟩ : ∃ a, χ j a ≠ χ i a := by
        by_contra h
        push Not at h
        exact hχne (funext h)
      have h0 : ∑ k ∈ s, (c k * (χ k a - χ j a)) • v k = 0 := by
        have hTa : T a (∑ k ∈ s, c k • v k) = 0 := by rw [hc, map_zero]
        have hscale : χ j a • (∑ k ∈ s, c k • v k) = 0 := by rw [hc, smul_zero]
        rw [map_sum] at hTa
        rw [Finset.smul_sum] at hscale
        have hsub : (∑ k ∈ s, T a (c k • v k)) - ∑ k ∈ s, χ j a • (c k • v k) = 0 := by
          rw [hTa, hscale, sub_self]
        rw [← Finset.sum_sub_distrib] at hsub
        convert hsub using 2 with k _
        rw [map_smul, heig k a, smul_smul, smul_smul, ← sub_smul]
        congr 1; ring
      have h0' : ∑ k ∈ s.erase j, (c k * (χ k a - χ j a)) • v k = 0 := by
        rw [← Finset.add_sum_erase _ _ hjs] at h0
        simp only [sub_self, mul_zero, zero_smul, zero_add] at h0
        exact h0
      have hlt : s.erase j ⊂ s := Finset.erase_ssubset hjs
      have hci : c i * (χ i a - χ j a) = 0 :=
        ih (s.erase j) hlt (fun k => c k * (χ k a - χ j a)) h0' i (Finset.mem_erase.mpr ⟨hji.symm, his⟩)
      exact (mul_eq_zero.mp hci).resolve_right (sub_ne_zero.mpr ha.symm)

/-- Case 1 (abelian `Q`): an abelian `q`-group acted on by `x` of prime order `r` with `[Q, x] = Q`
cannot act faithfully on a nontrivial `K`-vector space with `C_V(x) = 0`. -/
private theorem case1_obstruction {p q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    {K : Type*} [Field K] [IsAlgClosed K] [CharP K p]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    {Q : Type*} [Group Q] [Finite Q] (hQp : IsPGroup q Q) (hQne : Nontrivial Q)
    (hQcomm : ∀ a b : Q, a * b = b * a)
    (cx : MulAut Q) (hcx_r : cx ^ r = 1)
    (hQgen : ∀ χ : Q →* Kˣ, (∀ g : Q, χ (cx g) = χ g) → χ = 1)
    (ρ : Q →* Module.End K V) (hρ_inj : Function.Injective ρ)
    (Tx : Module.End K V) (hTx_r : Tx ^ r = 1)
    (hTx_conj : ∀ g : Q, Tx * ρ g = ρ (cx g) * Tx)
    (hTx_fix : ∀ v : V, Tx v = v → v = 0) : False := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have : Fintype Q := Fintype.ofFinite Q
  have hQcard_ne : (Nat.card Q : K) ≠ 0 := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
    rw [hk, Nat.cast_pow]
    refine pow_ne_zero k ?_
    intro h0
    have hdiv : p ∣ q := (CharP.cast_eq_zero_iff K p q).mp h0
    by_cases hp0 : p = 0
    · exact hq.ne_zero (by simpa [hp0] using hdiv)
    · have h1 : p = 1 ∨ p = q := (Nat.dvd_prime hq).mp hdiv
      rcases h1 with hp1 | hpq'
      · exact CharP.char_ne_one K p hp1
      · exact hpq hpq'
  have hss : ∀ g : Q, (ρ g).IsSemisimple := by
    intro g
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ (Nat.card Q) - Polynomial.C 1) ?_ ?_
    · exact (Polynomial.separable_X_pow_sub_C 1 hQcard_ne one_ne_zero).squarefree
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, ← map_pow,
        pow_card_eq_one', map_one, sub_self]
  have hme : ∀ g μ, (ρ g).maxGenEigenspace μ = (ρ g).eigenspace μ := fun g μ =>
    (hss g).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  have hcomm : ∀ a b : Q, Commute (ρ a) (ρ b) := fun a b => by
    rw [commute_iff_eq, ← map_mul, hQcomm, map_mul]
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun g => ρ g) (fun a b _ => hcomm a b) (fun g => Module.End.iSup_maxGenEigenspace_eq_top _)
  simp only [hme] at htop
  set E : (Q → K) → Submodule K V := fun χ => ⨅ g, (ρ g).eigenspace (χ g) with hE
  have memE : ∀ χ v, v ∈ E χ ↔ ∀ g, ρ g v = χ g • v := by
    intro χ v; simp [hE]
  have hex : ∃ χ : Q → K, (∃ g : Q, χ g ≠ 1) ∧ ∃ v : V, v ∈ E χ ∧ v ≠ 0 := by
    by_contra h
    push Not at h
    have htriv : ∀ g : Q, ρ g = 1 := by
      intro g
      apply LinearMap.ext
      intro v
      have hv : v ∈ ⨆ χ, E χ := htop ▸ Submodule.mem_top
      induction hv using Submodule.iSup_induction' with
      | mem χ w hw =>
        by_cases hw0 : w = 0
        · simp [hw0]
        · have h1 : ∀ a, χ a = 1 := by
            by_contra hne
            push Not at hne
            exact hw0 (h χ hne w hw)
          rw [(memE χ w).mp hw g, h1 g, one_smul]; rfl
      | zero => simp
      | add x y _ _ hx hy => simp [map_add, hx, hy]
    obtain ⟨g, hg⟩ := exists_ne (1 : Q)
    exact hg (hρ_inj ((htriv g).trans (map_one ρ).symm))
  obtain ⟨χ, ⟨g0, hg0⟩, v, hvE, hv0⟩ := hex
  have hχmul : ∀ a b : Q, χ (a * b) = χ a * χ b := by
    intro a b
    have h1 := (memE χ v).mp hvE (a * b)
    rw [map_mul, Module.End.mul_apply, (memE χ v).mp hvE b, map_smul, (memE χ v).mp hvE a,
      smul_smul, mul_comm (χ b)] at h1
    exact (smul_left_injective K hv0 h1).symm
  have hχ1 : χ 1 = 1 := by
    have h1 := (memE χ v).mp hvE 1
    rw [map_one] at h1
    exact (smul_left_injective K hv0 (by simpa using h1)).symm
  have hχne0 : ∀ g : Q, χ g ≠ 0 := fun g h0 => by
    have h1 : χ g * χ g⁻¹ = 1 := by rw [← hχmul, mul_inv_cancel, hχ1]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  let χhom : Q →* Kˣ :=
    { toFun := fun g => Units.mk0 (χ g) (hχne0 g)
      map_one' := Units.ext hχ1
      map_mul' := fun a b => Units.ext (hχmul a b) }
  have hχhom_ne1 : χhom ≠ 1 := fun h => hg0 (by
    have := congrArg (fun f : Q →* Kˣ => ((f g0 : Kˣ) : K)) h
    simpa [χhom] using this)
  have hTx_pow_conj : ∀ (k : ℕ) (g : Q), Tx ^ k * ρ g = ρ ((cx ^ k) g) * Tx ^ k := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [pow_succ', mul_assoc, ih g, ← mul_assoc, hTx_conj, mul_assoc]
      congr 1
      congr 1; rw [pow_succ']; rfl
  have hTx_ne : ∀ (k : ℕ), (Tx ^ k) v ≠ 0 := by
    intro k hk
    have h1 : ((Tx ^ k) ^ r) v = v := by
      rw [← pow_mul, mul_comm, pow_mul, hTx_r, one_pow]; rfl
    have h2 : ((Tx ^ k) ^ r) v = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
      rw [hm, pow_succ, Module.End.mul_apply, hk, map_zero]
    exact hv0 (h1.symm.trans h2)
  let w : Fin r → V := fun i => (Tx ^ i.val) v
  let ψ : Fin r → Q → K := fun i g => χ (((cx⁻¹) ^ i.val) g)
  have heig : ∀ (i : Fin r) (g : Q), ρ g (w i) = ψ i g • w i := by
    intro i g
    have h1 := congrArg (fun f : Module.End K V => f v) (hTx_pow_conj i.val (((cx⁻¹) ^ i.val) g))
    have h2 : (cx ^ i.val) (((cx⁻¹) ^ i.val) g) = g := by
      change (cx ^ i.val * (cx⁻¹) ^ i.val) g = g
      rw [inv_pow, mul_inv_cancel]; rfl
    rw [h2] at h1
    change (ρ g * Tx ^ i.val) v = _
    rw [← h1, Module.End.mul_apply, (memE χ v).mp hvE, map_smul]
  have hdist : Function.Injective ψ := by
    have haux : ∀ {a b : ℕ} (hab : a < b) (hbr : b < r),
        ψ ⟨a, lt_trans hab hbr⟩ = ψ ⟨b, hbr⟩ → False := by
      intro a b hab hbr heq
      set d : ℕ := b - a
      have hdpos : 0 < d := by omega
      have hdr : d < r := by omega
      have hfix_d : ∀ g : Q, χ (((cx⁻¹) ^ d) g) = χ g := by
        intro g
        have h1 := congrFun heq ((cx ^ a) g)
        simp only [ψ] at h1
        have ha1 : ((cx⁻¹) ^ a) ((cx ^ a) g) = g := by
          change ((cx⁻¹) ^ a * cx ^ a) g = g
          rw [inv_pow, inv_mul_cancel]; rfl
        have hb1 : ((cx⁻¹) ^ b) ((cx ^ a) g) = ((cx⁻¹) ^ d) g := by
          have hba : b = d + a := by omega
          rw [hba, pow_add]
          change ((cx⁻¹) ^ d) (((cx⁻¹) ^ a) ((cx ^ a) g)) = _
          rw [ha1]
        rw [ha1, hb1] at h1
        exact h1.symm
      have hfix_pow : ∀ (m : ℕ) (g : Q), χ ((((cx⁻¹) ^ d) ^ m) g) = χ g := by
        intro m
        induction m with
        | zero => intro g; rfl
        | succ m ih =>
          intro g
          rw [pow_succ']
          change χ (((cx⁻¹) ^ d) ((((cx⁻¹) ^ d) ^ m) g)) = χ g
          rw [hfix_d, ih]
      have hmod : ∃ m : ℕ, (m * d) % r = r - 1 := by
        let dz : ZMod r := d
        have : Fact r.Prime := ⟨hr⟩
        have hdz : dz ≠ 0 := by
          intro h0
          have := (ZMod.natCast_eq_zero_iff d r).mp h0
          exact (Nat.not_dvd_of_pos_of_lt hdpos hdr) this
        let mz : ZMod r := -dz⁻¹
        refine ⟨mz.val, ?_⟩
        have h1 : ((mz.val * d : ℕ) : ZMod r) = ((r - 1 : ℕ) : ZMod r) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          have h2 : mz * dz = -1 := by simp [mz, hdz]
          rw [h2]
          have hr1 : r - 1 + 1 = r := by have := hr.pos; omega
          have h3 : ((r - 1 : ℕ) : ZMod r) + 1 = 0 := by
            norm_cast
            rw [hr1, ZMod.natCast_self]
          exact eq_neg_of_add_eq_zero_left h3 |>.symm
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_natCast] at h2
        have hrm1 : (r - 1) % r = r - 1 := Nat.mod_eq_of_lt (by have := hr.pos; omega)
        rwa [hrm1] at h2
      obtain ⟨m, hm⟩ := hmod
      have hcx_eq : ((cx⁻¹) ^ d) ^ m = cx := by
        rw [← pow_mul, mul_comm d m]
        have hdiv : m * d = r * (m * d / r) + (r - 1) := by
          have := Nat.div_add_mod (m * d) r; omega
        have hcinv_r : (cx⁻¹) ^ r = 1 := by rw [inv_pow, hcx_r, inv_one]
        rw [hdiv, pow_add, pow_mul, hcinv_r, one_pow, one_mul]
        have hmul : (cx⁻¹) ^ (r - 1) * cx⁻¹ = 1 := by
          rw [← pow_succ, show r - 1 + 1 = r by have := hr.pos; omega, hcinv_r]
        exact eq_of_mul_inv_eq_one hmul
      have hfix_cx : ∀ g : Q, χhom (cx g) = χhom g := by
        intro g
        apply Units.ext
        change χ (cx g) = χ g
        rw [← hcx_eq]
        exact hfix_pow m g
      exact hχhom_ne1 (hQgen χhom hfix_cx)
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact haux hlt j.2 hij
    · exact haux hgt i.2 hij.symm
  have hli : LinearIndependent K w :=
    linearIndependent_of_simultaneous_eigenvectors ρ w (fun i => hTx_ne i.val) ψ heig hdist
  set u : V := ∑ i : Fin r, w i
  have hu0 : u ≠ 0 := by
    intro hu
    have h0 := linearIndependent_iff'.mp hli Finset.univ (fun _ => (1 : K))
      (by simpa [u] using hu) ⟨0, hr.pos⟩ (Finset.mem_univ _)
    exact one_ne_zero h0
  have hTu : Tx u = u := by
    simp only [u, w, map_sum]
    have h1 : ∀ i : Fin r, Tx ((Tx ^ i.val) v) = (Tx ^ (i.val + 1)) v := fun i => by
      rw [pow_succ']; rfl
    simp_rw [h1]
    have : NeZero r := ⟨hr.ne_zero⟩
    let e : Fin r ≃ Fin r :=
      { toFun := fun i => ⟨(i.val + 1) % r, Nat.mod_lt _ hr.pos⟩
        invFun := fun i => ⟨(i.val + (r - 1)) % r, Nat.mod_lt _ hr.pos⟩
        left_inv := fun i => by
          ext; dsimp
          have hr1 : 1 ≤ r := hr.pos
          have : (i.val + 1) % r + (r - 1) ≡ i.val + 1 + (r - 1) [MOD r] :=
            (Nat.mod_modEq _ _).add_right _
          rw [Nat.ModEq] at this
          rw [this, show i.val + 1 + (r - 1) = i.val + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.2]
        right_inv := fun i => by
          ext; dsimp
          have hr1 : 1 ≤ r := hr.pos
          have : (i.val + (r - 1)) % r + 1 ≡ i.val + (r - 1) + 1 [MOD r] :=
            (Nat.mod_modEq _ _).add_right _
          rw [Nat.ModEq] at this
          rw [this, show i.val + (r - 1) + 1 = i.val + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt i.2] }
    refine Fintype.sum_equiv e _ _ fun i => ?_
    dsimp [e]
    by_cases hi : i.val + 1 < r
    · rw [Nat.mod_eq_of_lt hi]
    · have heq : i.val + 1 = r := by omega
      rw [heq, Nat.mod_self, hTx_r, pow_zero]
  exact hu0 (hTx_fix u hTu)

/-- Schur's lemma for a finite-dimensional simple `Q`-module over an algebraically closed field. -/
private lemma schur_end {K U Q : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Nontrivial U]
    [Group Q] (ρ : Q →* Module.End K U)
    (hsimple : ∀ S : Submodule K U, (∀ g : Q, ∀ u ∈ S, ρ g u ∈ S) → S = ⊥ ∨ S = ⊤)
    (f : Module.End K U) (hf : ∀ g : Q, f * ρ g = ρ g * f) :
    ∃ c : K, f = c • (1 : Module.End K U) := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  refine ⟨c, ?_⟩
  let g : Module.End K U := f - c • 1
  have hker_inv : ∀ q : Q, ∀ u ∈ LinearMap.ker g, ρ q u ∈ LinearMap.ker g := by
    intro q u hu
    rw [LinearMap.mem_ker] at hu ⊢
    have hcomm : g * ρ q = ρ q * g := by
      simp only [g, sub_mul, mul_sub, hf q, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    change (g * ρ q) u = 0
    rw [hcomm, Module.End.mul_apply, hu, map_zero]
  have hker_ne : LinearMap.ker g ≠ ⊥ := by
    have heq : LinearMap.ker g = f.eigenspace c := by
      ext u; simp [g, sub_eq_zero]
    rw [heq]
    exact Module.End.hasEigenvalue_iff.mp hc
  have hker_top : LinearMap.ker g = ⊤ := (hsimple _ hker_inv).resolve_left hker_ne
  apply LinearMap.ext
  intro u
  have hu : g u = 0 := LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)
  exact sub_eq_zero.mp hu

/-- Burnside's theorem via Jacobson density: for a finite-dimensional simple `Q`-module `U` over an
algebraically closed field `K`, the representation `K[Q] → End_K(U)` is surjective. -/
private lemma burnside_surjective {K U Q : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Nontrivial U]
    [Group Q] (ρ : Q →* Module.End K U)
    (hsimple : ∀ S : Submodule K U, (∀ g : Q, ∀ u ∈ S, ρ g u ∈ S) → S = ⊥ ∨ S = ⊤) :
    Function.Surjective (MonoidAlgebra.lift K (Module.End K U) Q ρ) := by
  classical
  let φ : MonoidAlgebra K Q →ₐ[K] Module.End K U := MonoidAlgebra.lift K (Module.End K U) Q ρ
  let : Module (MonoidAlgebra K Q) U := Module.compHom U φ.toRingHom
  have hsmul : ∀ (a : MonoidAlgebra K Q) (u : U), a • u = φ a u := fun _ _ => rfl
  have : IsScalarTower K (MonoidAlgebra K Q) U :=
    ⟨fun c a u => by simp only [hsmul, map_smul]; rfl⟩
  have : IsSimpleModule (MonoidAlgebra K Q) U := by
    rw [isSimpleModule_iff]
    refine ⟨fun S => ?_⟩
    let SK : Submodule K U := S.restrictScalars K
    have hinv : ∀ g : Q, ∀ u ∈ SK, ρ g u ∈ SK := by
      intro g u hu
      have h1 : MonoidAlgebra.single g (1 : K) • u ∈ S := S.smul_mem _ hu
      have h2 : φ (MonoidAlgebra.single g (1 : K)) = ρ g := by
        simp [φ, MonoidAlgebra.lift_single]
      simpa [SK, hsmul, h2] using h1
    rcases hsimple SK hinv with hbot | htop
    · left; exact Submodule.ext fun u => by simpa [SK] using congrArg (u ∈ ·) hbot
    · right; exact Submodule.ext fun u => by simpa [SK] using congrArg (u ∈ ·) htop
  have hend : ∀ f : Module.End (MonoidAlgebra K Q) U, ∃ c : K, ∀ u : U, f u = c • u := by
    intro f
    let fK : Module.End K U := f.restrictScalars K
    have hfcomm : ∀ g : Q, fK * ρ g = ρ g * fK := by
      intro g
      apply LinearMap.ext
      intro u
      have h1 : φ (MonoidAlgebra.single g (1 : K)) = ρ g := by
        simp [φ, MonoidAlgebra.lift_single]
      change f (ρ g u) = ρ g (f u)
      rw [← h1, ← hsmul, ← hsmul, f.map_smul]
    obtain ⟨c, hc⟩ := schur_end ρ hsimple fK hfcomm
    exact ⟨c, fun u => by simpa [fK] using congrArg (fun h : Module.End K U => h u) hc⟩
  intro T
  let T' : Module.End (Module.End (MonoidAlgebra K Q) U) U :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := fun f u => by
        obtain ⟨c, hc⟩ := hend f
        change T (f u) = f (T u)
        rw [hc u, hc (T u), T.map_smul] }
  let b := Module.finBasis K U
  let s : Finset U := Finset.univ.image b
  obtain ⟨r, hr⟩ := jacobson_density T' s
  refine ⟨r, b.ext fun i => ?_⟩
  have hi : b i ∈ s := Finset.mem_image_of_mem b (Finset.mem_univ i)
  exact (hr (b i) hi).symm

/-- For a simple `Q`-module `U` over algebraically closed `K` where `[Q, Q] ≤ Z(Q)` and `Z(Q)` acts
by an injective scalar character `lam`, `{ ρ x.out | x : Q ⧸ Z(Q) }` is a `K`-basis of `End_K(U)`. -/
private lemma basis_end_of_central_commutator {K U Q : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Nontrivial U]
    [Group Q] [Finite Q]
    (hcommZ : commutator Q ≤ Subgroup.center Q)
    (ρ : Q →* Module.End K U)
    (hsimple : ∀ S : Submodule K U, (∀ g : Q, ∀ u ∈ S, ρ g u ∈ S) → S = ⊥ ∨ S = ⊤)
    (lam : Subgroup.center Q →* Kˣ) (hlam_inj : Function.Injective lam)
    (hZact : ∀ z : Subgroup.center Q, ρ z.1 = (lam z : K) • (1 : Module.End K U)) :
    ∃ b : Module.Basis (Q ⧸ Subgroup.center Q) K (Module.End K U),
      ∀ x : Q ⧸ Subgroup.center Q, b x = ρ x.out := by
  classical
  let Z := Subgroup.center Q
  let v : Q ⧸ Z → Module.End K U := fun x => ρ x.out
  have hv0 : ∀ x : Q ⧸ Z, v x ≠ 0 := by
    intro x h0
    have h1 : (1 : Module.End K U) = 0 := by
      calc (1 : Module.End K U) = ρ (x.out * x.out⁻¹) := by rw [mul_inv_cancel, map_one]
        _ = v x * ρ x.out⁻¹ := map_mul ρ _ _
        _ = 0 := by rw [h0, zero_mul]
    exact one_ne_zero h1
  let AdQ : Q → Module.End K (Module.End K U) := fun h =>
    { toFun := fun A => ρ h * A * ρ h⁻¹
      map_add' := fun A B => by rw [mul_add, add_mul]
      map_smul' := fun c A => by simp }
  have hcomm_mem : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ ∈ Z := fun a b =>
    hcommZ (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
  let χ : (Q ⧸ Z) → Q → K := fun x h => (lam ⟨h * x.out * h⁻¹ * x.out⁻¹, hcomm_mem h x.out⟩ : K)
  have heig : ∀ x h, AdQ h (v x) = χ x h • v x := by
    intro x h
    change ρ h * ρ x.out * ρ h⁻¹ = _
    have heq : h * x.out * h⁻¹ = (h * x.out * h⁻¹ * x.out⁻¹) * x.out := by group
    rw [← map_mul, ← map_mul, heq, map_mul,
      hZact ⟨h * x.out * h⁻¹ * x.out⁻¹, hcomm_mem h x.out⟩, smul_mul_assoc, one_mul]
  have hdist : Function.Injective χ := by
    intro x y hxy
    have hcomm_eq : ∀ h : Q, h * x.out * h⁻¹ * x.out⁻¹ = h * y.out * h⁻¹ * y.out⁻¹ := by
      intro h
      have h1 := congrFun hxy h
      exact congrArg Subtype.val (hlam_inj (Units.ext h1))
    have hmemZ : x.out * y.out⁻¹ ∈ Z := by
      rw [Subgroup.mem_center_iff]
      intro h
      have h1 := hcomm_eq h
      have h3 : h * y.out * h⁻¹ * y.out⁻¹ ∈ Z := hcomm_mem h y.out
      have h4 : h * x.out * h⁻¹ = (h * y.out * h⁻¹ * y.out⁻¹) * x.out := by
        rw [← h1]; group
      have h5 : h * (x.out * y.out⁻¹) * h⁻¹ = (h * x.out * h⁻¹) * (h * y.out * h⁻¹)⁻¹ := by group
      rw [h4] at h5
      have h6 : (h * y.out * h⁻¹ * y.out⁻¹) * x.out * (h * y.out * h⁻¹)⁻¹ =
          x.out * ((h * y.out * h⁻¹ * y.out⁻¹) * (h * y.out * h⁻¹)⁻¹) := by
        have hc := Subgroup.mem_center_iff.mp h3 x.out
        calc (h * y.out * h⁻¹ * y.out⁻¹) * x.out * (h * y.out * h⁻¹)⁻¹
            = (x.out * (h * y.out * h⁻¹ * y.out⁻¹)) * (h * y.out * h⁻¹)⁻¹ := by rw [hc]
          _ = x.out * ((h * y.out * h⁻¹ * y.out⁻¹) * (h * y.out * h⁻¹)⁻¹) := by group
      rw [h6] at h5
      have h7 : (h * y.out * h⁻¹ * y.out⁻¹) * (h * y.out * h⁻¹)⁻¹ = y.out⁻¹ := by
        have hc := Subgroup.mem_center_iff.mp h3 (h * y.out * h⁻¹)⁻¹
        calc (h * y.out * h⁻¹ * y.out⁻¹) * (h * y.out * h⁻¹)⁻¹
            = (h * y.out * h⁻¹)⁻¹ * (h * y.out * h⁻¹ * y.out⁻¹) := by rw [hc]
          _ = y.out⁻¹ := by group
      rw [h7] at h5
      calc h * (x.out * y.out⁻¹) = (h * (x.out * y.out⁻¹) * h⁻¹) * h := by group
        _ = (x.out * y.out⁻¹) * h := by rw [h5]
    have hqeq : (x.out : Q ⧸ Z) = (y.out : Q ⧸ Z) := by
      rw [QuotientGroup.eq]
      have hinv := Z.inv_mem hmemZ
      have heq : x.out⁻¹ * y.out = x.out⁻¹ * (x.out * y.out⁻¹)⁻¹ * x.out := by group
      rw [heq]
      exact Subgroup.Normal.conj_mem' inferInstance _ hinv x.out
    simpa only [Quotient.out_eq] using hqeq
  have hli : LinearIndependent K v :=
    linearIndependent_of_simultaneous_eigenvectors AdQ v hv0 χ heig hdist
  have hspan : Submodule.span K (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro T _
    obtain ⟨a, ha⟩ := burnside_surjective ρ hsimple T
    rw [← ha]
    refine MonoidAlgebra.induction_linear a (by simp)
      (fun f g hf hg => by rw [map_add]; exact Submodule.add_mem _ hf hg) (fun g c => ?_)
    have hsingle : MonoidAlgebra.lift K (Module.End K U) Q ρ (MonoidAlgebra.single g c) = c • ρ g := by
      simp [MonoidAlgebra.lift_single]
    rw [hsingle]
    let x : Q ⧸ Z := g
    have hz : g * x.out⁻¹ ∈ Z := by
      have h1 : (g : Q ⧸ Z) = (x.out : Q ⧸ Z) := (Quotient.out_eq x).symm
      rw [QuotientGroup.eq] at h1
      have h2 := Z.inv_mem h1
      have h3 : g * x.out⁻¹ = x.out * (g⁻¹ * x.out)⁻¹ * x.out⁻¹ := by group
      rw [h3]
      exact Subgroup.Normal.conj_mem inferInstance _ h2 x.out
    have hg_eq : g = (g * x.out⁻¹) * x.out := by group
    rw [hg_eq, map_mul, hZact ⟨g * x.out⁻¹, hz⟩, smul_mul_assoc, one_mul, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  exact ⟨Module.Basis.mk hli hspan.ge, fun x => by simp [Module.Basis.mk_apply, v]⟩

/-- Two simple `Q`-modules with the same faithful central character `lam` (when `[Q, Q] ≤ Z(Q)`)
are `Q`-equivariantly `K`-linearly isomorphic. -/
private lemma simple_iso_of_same_central_char {K U U' Q : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Nontrivial U]
    [AddCommGroup U'] [Module K U'] [FiniteDimensional K U'] [Nontrivial U']
    [Group Q] [Finite Q]
    (hcommZ : commutator Q ≤ Subgroup.center Q)
    (ρ : Q →* Module.End K U) (ρ' : Q →* Module.End K U')
    (hsimple : ∀ S : Submodule K U, (∀ g : Q, ∀ u ∈ S, ρ g u ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsimple' : ∀ S : Submodule K U', (∀ g : Q, ∀ u ∈ S, ρ' g u ∈ S) → S = ⊥ ∨ S = ⊤)
    (lam : Subgroup.center Q →* Kˣ) (hlam_inj : Function.Injective lam)
    (hZact : ∀ z : Subgroup.center Q, ρ z.1 = (lam z : K) • (1 : Module.End K U))
    (hZact' : ∀ z : Subgroup.center Q, ρ' z.1 = (lam z : K) • (1 : Module.End K U')) :
    ∃ e : U ≃ₗ[K] U', ∀ g : Q, ∀ u : U, e (ρ g u) = ρ' g (e u) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let Z := Subgroup.center Q
  obtain ⟨bEnd, hbEnd⟩ := basis_end_of_central_commutator hcommZ ρ hsimple lam hlam_inj hZact
  have hli : LinearIndependent K (fun x : Q ⧸ Z => ρ x.out) :=
    (show (fun x : Q ⧸ Z => ρ x.out) = bEnd from funext fun x => (hbEnd x).symm) ▸ bEnd.linearIndependent
  let φ : MonoidAlgebra K Q →ₐ[K] Module.End K U := MonoidAlgebra.lift K (Module.End K U) Q ρ
  let φ' : MonoidAlgebra K Q →ₐ[K] Module.End K U' := MonoidAlgebra.lift K (Module.End K U') Q ρ'
  have hsurj : Function.Surjective φ := burnside_surjective ρ hsimple
  have hker : ∀ a : MonoidAlgebra K Q, φ a = 0 → φ' a = 0 := by
    intro a ha
    have hz_mem : ∀ g : Q, g * ((g : Q ⧸ Z).out)⁻¹ ∈ Z := by
      intro g
      have h1 : (g : Q ⧸ Z) = ((g : Q ⧸ Z).out : Q ⧸ Z) := (Quotient.out_eq (g : Q ⧸ Z)).symm
      rw [QuotientGroup.eq] at h1
      have h2 := Z.inv_mem h1
      have h3 : g * ((g : Q ⧸ Z).out)⁻¹ = (g : Q ⧸ Z).out * (g⁻¹ * (g : Q ⧸ Z).out)⁻¹ * ((g : Q ⧸ Z).out)⁻¹ := by group
      rw [h3]
      exact Subgroup.Normal.conj_mem inferInstance _ h2 _
    let coeff : Q ⧸ Z → K := fun x =>
      ∑ g ∈ Finset.univ.filter (fun g : Q => (g : Q ⧸ Z) = x),
        a.coeff g * (lam ⟨g * ((g : Q ⧸ Z).out)⁻¹, hz_mem g⟩ : K)
    have ha_sum : a = ∑ g : Q, MonoidAlgebra.single g (a.coeff g) := by
      ext g
      simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
    have hφ_eq : φ a = ∑ x : Q ⧸ Z, coeff x • ρ x.out := by
      conv_lhs => rw [ha_sum, map_sum]
      simp_rw [φ, MonoidAlgebra.lift_single]
      have hsplit : ∀ g : Q, a.coeff g • ρ g = (a.coeff g * (lam ⟨g * ((g : Q ⧸ Z).out)⁻¹, hz_mem g⟩ : K)) • ρ (g : Q ⧸ Z).out := by
        intro g
        have hρg : ρ g = (lam ⟨g * ((g : Q ⧸ Z).out)⁻¹, hz_mem g⟩ : K) • ρ (g : Q ⧸ Z).out := by
          have hg : g = (g * ((g : Q ⧸ Z).out)⁻¹) * (g : Q ⧸ Z).out := by group
          conv_lhs => rw [hg]
          rw [map_mul, hZact ⟨g * ((g : Q ⧸ Z).out)⁻¹, hz_mem g⟩, smul_mul_assoc, one_mul]
        rw [hρg, smul_smul]
      simp_rw [hsplit]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Q => (g : Q ⧸ Z))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun g hg => ?_
      congr 1
      exact congrArg (fun z : Q ⧸ Z => ρ z.out) (Finset.mem_filter.mp hg).2
    have hφ'_eq : φ' a = ∑ x : Q ⧸ Z, coeff x • ρ' x.out := by
      conv_lhs => rw [ha_sum, map_sum]
      simp_rw [φ', MonoidAlgebra.lift_single]
      have hsplit : ∀ g : Q, a.coeff g • ρ' g = (a.coeff g * (lam ⟨g * ((g : Q ⧸ Z).out)⁻¹, hz_mem g⟩ : K)) • ρ' (g : Q ⧸ Z).out := by
        intro g
        have hρg : ρ' g = (lam ⟨g * ((g : Q ⧸ Z).out)⁻¹, hz_mem g⟩ : K) • ρ' (g : Q ⧸ Z).out := by
          have hg : g = (g * ((g : Q ⧸ Z).out)⁻¹) * (g : Q ⧸ Z).out := by group
          conv_lhs => rw [hg]
          rw [map_mul, hZact' ⟨g * ((g : Q ⧸ Z).out)⁻¹, hz_mem g⟩, smul_mul_assoc, one_mul]
        rw [hρg, smul_smul]
      simp_rw [hsplit]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Q => (g : Q ⧸ Z))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun g hg => ?_
      congr 1
      exact congrArg (fun z : Q ⧸ Z => ρ' z.out) (Finset.mem_filter.mp hg).2
    rw [hφ_eq] at ha
    have hcoeff0 : ∀ x : Q ⧸ Z, coeff x = 0 := fun x =>
      linearIndependent_iff'.mp hli Finset.univ coeff ha x (Finset.mem_univ x)
    rw [hφ'_eq]
    simp [hcoeff0]
  obtain ⟨u', hu'⟩ := exists_ne (0 : U')
  let pre : Module.End K U → MonoidAlgebra K Q := fun A => (hsurj A).choose
  have hpre : ∀ A, φ (pre A) = A := fun A => (hsurj A).choose_spec
  have hwell : ∀ a b, φ a = φ b → φ' a u' = φ' b u' := by
    intro a b hab
    have h0 : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h1 := hker (a - b) h0
    rw [map_sub] at h1
    have h2 : φ' a = φ' b := sub_eq_zero.mp h1
    rw [h2]
  let ψ : Module.End K U →ₗ[K] U' :=
    { toFun := fun A => φ' (pre A) u'
      map_add' := fun A B => by
        have h1 := hwell (pre (A + B)) (pre A + pre B) (by rw [map_add, hpre, hpre, hpre])
        rw [h1, map_add]; rfl
      map_smul' := fun c A => by
        have h1 := hwell (pre (c • A)) (c • pre A) (by rw [map_smul, hpre, hpre])
        rw [h1, map_smul]; rfl }
  have hψ_mul : ∀ (g : Q) (A : Module.End K U), ψ (ρ g * A) = ρ' g (ψ A) := by
    intro g A
    have h1 := hwell (pre (ρ g * A)) (MonoidAlgebra.single g (1 : K) * pre A) (by
      rw [map_mul, hpre, hpre]; simp [φ, MonoidAlgebra.lift_single])
    change φ' (pre (ρ g * A)) u' = ρ' g (φ' (pre A) u')
    rw [h1, map_mul, Module.End.mul_apply]
    simp [φ', MonoidAlgebra.lift_single]
  have hψ_one : ψ 1 = u' := by
    have h1 := hwell (pre 1) 1 (by rw [hpre, map_one])
    change φ' (pre 1) u' = u'
    rw [h1, map_one]; rfl
  let b := Module.finBasis K U
  let ι : Fin (Module.finrank K U) → U →ₗ[K] Module.End K U := fun i =>
    { toFun := fun u => LinearMap.toSpanSingleton K U u ∘ₗ b.coord i
      map_add' := fun u1 u2 => by ext x; simp
      map_smul' := fun c u => by ext x; simp [smul_smul, mul_comm] }
  have hι_comm : ∀ i g u, ι i (ρ g u) = ρ g * ι i u := by
    intro i g u
    ext x
    simp [ι, map_smul]
  have hsum_one : ∑ i, ι i (b i) = (1 : Module.End K U) := by
    apply b.ext
    intro j
    simp only [LinearMap.sum_apply, Module.End.one_apply, ι, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, Module.Basis.coord_apply, LinearMap.toSpanSingleton_apply]
    rw [Finset.sum_eq_single j]
    · simp [Module.Basis.repr_self]
    · intro i _ hij; simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne hij]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hex_i : ∃ i, ψ.comp (ι i) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ψ 1 = 0 := by
      rw [← hsum_one, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact congrArg (fun f : U →ₗ[K] U' => f (b i)) (hall i)
    exact hu' (hψ_one.symm.trans h0)
  obtain ⟨i, hi⟩ := hex_i
  let f : U →ₗ[K] U' := ψ.comp (ι i)
  have hf_comm : ∀ g u, f (ρ g u) = ρ' g (f u) := fun g u => by
    change ψ (ι i (ρ g u)) = ρ' g (ψ (ι i u))
    rw [hι_comm, hψ_mul]
  have hker_f : LinearMap.ker f = ⊥ := by
    have hinv : ∀ g : Q, ∀ u ∈ LinearMap.ker f, ρ g u ∈ LinearMap.ker f := by
      intro g u hu
      rw [LinearMap.mem_ker] at hu ⊢
      rw [hf_comm, hu, map_zero]
    rcases hsimple _ hinv with hbot | htop
    · exact hbot
    · exfalso; apply hi; apply LinearMap.ext; intro u
      exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  have hrange_f : LinearMap.range f = ⊤ := by
    have hinv : ∀ g : Q, ∀ v ∈ LinearMap.range f, ρ' g v ∈ LinearMap.range f := by
      rintro g _ ⟨u, rfl⟩
      exact ⟨ρ g u, hf_comm g u⟩
    rcases hsimple' _ hinv with hbot | htop
    · exfalso; apply hi; apply LinearMap.ext; intro u
      exact (Submodule.mem_bot K).mp (hbot ▸ LinearMap.mem_range_self f u)
    · exact htop
  exact ⟨LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker_f, LinearMap.range_eq_top.mp hrange_f⟩, hf_comm⟩

/-- Step 1 of Case 2: the center `Z(Q)` acts by an injective scalar character on a faithful simple
`Q ⋊ ⟨x⟩`-module `W`. -/
private lemma case2_central_char {K W Q : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Nontrivial W]
    [Group Q]
    (cx : MulAut Q) (hcx_Z : ∀ z ∈ Subgroup.center Q, cx z = z)
    (ρ : Q →* Module.End K W) (hρ_inj : Function.Injective ρ)
    (Tx : Module.End K W) (hTx_conj : ∀ g : Q, Tx * ρ g = ρ (cx g) * Tx)
    (hW_simple : ∀ S : Submodule K W, (∀ g : Q, ∀ v ∈ S, ρ g v ∈ S) →
      (∀ v ∈ S, Tx v ∈ S) → S = ⊥ ∨ S = ⊤) :
    ∃ lam : Subgroup.center Q →* Kˣ, Function.Injective lam ∧
      ∀ z : Subgroup.center Q, ρ z.1 = (lam z : K) • (1 : Module.End K W) := by
  classical
  let Z := Subgroup.center Q
  have hZscalar : ∀ z : Z, ∃ c : K, ρ z.1 = c • (1 : Module.End K W) := by
    intro z
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ z.1)
    refine ⟨c, ?_⟩
    let g := ρ z.1 - c • (1 : Module.End K W)
    have hker_Q : ∀ q : Q, ∀ v ∈ LinearMap.ker g, ρ q v ∈ LinearMap.ker g := by
      intro q v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have hqcomm : ρ z.1 * ρ q = ρ q * ρ z.1 := by
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.2 q]
      have hcomm : g * ρ q = ρ q * g := by
        simp only [g, sub_mul, mul_sub, hqcomm, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      change (g * ρ q) v = 0
      rw [hcomm, Module.End.mul_apply, hv, map_zero]
    have hker_Tx : ∀ v ∈ LinearMap.ker g, Tx v ∈ LinearMap.ker g := by
      intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have hcomm : g * Tx = Tx * g := by
        have h1 : Tx * ρ z.1 = ρ z.1 * Tx := by rw [hTx_conj z.1, hcx_Z z.1 z.2]
        simp only [g, sub_mul, mul_sub, h1, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      change (g * Tx) v = 0
      rw [hcomm, Module.End.mul_apply, hv, map_zero]
    have hker_ne : LinearMap.ker g ≠ ⊥ := by
      have heq : LinearMap.ker g = (ρ z.1).eigenspace c := by
        ext v; simp [g, sub_eq_zero]
      rw [heq]
      exact Module.End.hasEigenvalue_iff.mp hc
    have hker_top : LinearMap.ker g = ⊤ := (hW_simple _ hker_Q hker_Tx).resolve_left hker_ne
    apply LinearMap.ext
    intro v
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top))
  let lam_val : Z → K := fun z => (hZscalar z).choose
  have hlam_spec : ∀ z : Z, ρ z.1 = lam_val z • (1 : Module.End K W) := fun z => (hZscalar z).choose_spec
  have hlam_ne0 : ∀ z : Z, lam_val z ≠ 0 := by
    intro z h0
    have h1 : (1 : Module.End K W) = 0 := by
      calc (1 : Module.End K W) = ρ (z.1 * z.1⁻¹) := by rw [mul_inv_cancel, map_one]
        _ = ρ z.1 * ρ z.1⁻¹ := map_mul ρ _ _
        _ = 0 := by rw [hlam_spec z, h0, zero_smul, zero_mul]
    exact one_ne_zero h1
  let lam : Z →* Kˣ :=
    { toFun := fun z => Units.mk0 (lam_val z) (hlam_ne0 z)
      map_one' := Units.ext (by
        have h1 := hlam_spec 1
        rw [OneMemClass.coe_one, map_one] at h1
        have h2 : (lam_val 1 - 1) • (1 : Module.End K W) = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right one_ne_zero))
      map_mul' := fun a b => Units.ext (by
        have h1 := hlam_spec (a * b)
        rw [Subgroup.coe_mul, map_mul, hlam_spec a, hlam_spec b, smul_mul_assoc, mul_smul_comm,
          one_mul, smul_smul] at h1
        have h2 : (lam_val (a * b) - lam_val a * lam_val b) • (1 : Module.End K W) = 0 := by
          rw [sub_smul, ← h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right one_ne_zero)) }
  refine ⟨lam, ?_, fun z => hlam_spec z⟩
  intro a b hab
  apply Subtype.ext
  apply hρ_inj
  rw [hlam_spec a, hlam_spec b]
  have : lam_val a = lam_val b := congrArg Units.val hab
  rw [this]

/-- Step 2 of Case 2: a simple `Q ⋊ ⟨x⟩`-module with faithful central character `lam` is already
simple as a `Q`-module. -/
private lemma case2_simple_restriction {r : ℕ} (hr : r.Prime)
    {K W Q : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Nontrivial W]
    [Group Q] [Finite Q]
    (hcommZ : commutator Q ≤ Subgroup.center Q)
    (cx : MulAut Q) (hcx_r : cx ^ r = 1)
    (ρ : Q →* Module.End K W)
    (Tx : Module.End K W) (hTx_r : Tx ^ r = 1)
    (hTx_conj : ∀ g : Q, Tx * ρ g = ρ (cx g) * Tx)
    (hW_simple : ∀ S : Submodule K W, (∀ g : Q, ∀ v ∈ S, ρ g v ∈ S) →
      (∀ v ∈ S, Tx v ∈ S) → S = ⊥ ∨ S = ⊤)
    (lam : Subgroup.center Q →* Kˣ) (hlam_inj : Function.Injective lam)
    (hZact : ∀ z : Subgroup.center Q, ρ z.1 = (lam z : K) • (1 : Module.End K W)) :
    ∀ S : Submodule K W, (∀ g : Q, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  classical
  let Z := Subgroup.center Q
  have hex_d : ∃ d : ℕ, 0 < d ∧ ∃ U : Submodule K W,
      (∀ g : Q, ∀ v ∈ U, ρ g v ∈ U) ∧ Module.finrank K U = d :=
    ⟨Module.finrank K W, Module.finrank_pos, ⊤, fun _ _ _ => trivial, finrank_top K W⟩
  set d0 := Nat.find hex_d
  obtain ⟨hd0_pos, U, hU_inv, hU_dim⟩ := Nat.find_spec hex_d
  change Module.finrank K U = d0 at hU_dim
  have : Nontrivial U := Module.finrank_pos_iff.mp (by rw [hU_dim]; exact hd0_pos)
  let ρU : Q →* Module.End K U :=
    { toFun := fun g => (ρ g).restrict (hU_inv g)
      map_one' := by ext u; simp
      map_mul' := fun a b => by ext u; simp }
  have hU_simple : ∀ S : Submodule K U, (∀ g : Q, ∀ u ∈ S, ρU g u ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S hS
    by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · right
      let SW : Submodule K W := S.map U.subtype
      have hSW_inv : ∀ g : Q, ∀ v ∈ SW, ρ g v ∈ SW := by
        rintro g _ ⟨u, hu, rfl⟩
        exact ⟨ρU g u, hS g u hu, rfl⟩
      have hSW_pos : 0 < Module.finrank K SW := by
        have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hbot
        have h1 : Module.finrank K SW = Module.finrank K S :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype S).symm
        rw [h1]; exact Module.finrank_pos
      have hle_d0 : Module.finrank K SW ≤ d0 := by
        rw [← hU_dim]
        have h1 : Module.finrank K SW = Module.finrank K S :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype S).symm
        rw [h1]; exact Submodule.finrank_le S
      have hge_d0 : d0 ≤ Module.finrank K SW := Nat.find_min' hex_d ⟨hSW_pos, SW, hSW_inv, rfl⟩
      have hS_dim : Module.finrank K S = Module.finrank K U := by
        have h1 : Module.finrank K SW = Module.finrank K S :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype S).symm
        omega
      exact Submodule.eq_top_of_finrank_eq hS_dim
  have hTx_bij : Function.Bijective Tx := by
    have hmul : Tx * Tx ^ (r - 1) = 1 := by
      rw [← pow_succ', show r - 1 + 1 = r by have := hr.pos; omega, hTx_r]
    have hmul' : Tx ^ (r - 1) * Tx = 1 := by
      rw [← pow_succ, show r - 1 + 1 = r by have := hr.pos; omega, hTx_r]
    exact ⟨Function.LeftInverse.injective (g := fun v => (Tx ^ (r - 1)) v) fun v => by
        change (Tx ^ (r - 1) * Tx) v = v; rw [hmul']; rfl,
      Function.RightInverse.surjective (g := fun v => (Tx ^ (r - 1)) v) fun v => by
        change (Tx * Tx ^ (r - 1)) v = v; rw [hmul]; rfl⟩
  let U' : Submodule K W := U.map Tx
  have hU'_inv : ∀ g : Q, ∀ v ∈ U', ρ g v ∈ U' := by
    rintro g _ ⟨u, hu, rfl⟩
    refine ⟨ρ (cx⁻¹ g) u, hU_inv _ u hu, ?_⟩
    change (Tx * ρ (cx⁻¹ g)) u = (ρ g * Tx) u
    rw [hTx_conj (cx⁻¹ g), MulAut.apply_inv_self]
  have : Nontrivial U' := by
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    refine nontrivial_iff.mpr ⟨⟨Tx u.1, ⟨u.1, u.2, rfl⟩⟩, 0, fun h => hu (Subtype.ext ?_)⟩
    exact hTx_bij.1 (by simpa using congrArg Subtype.val h)
  let ρU' : Q →* Module.End K U' :=
    { toFun := fun g => (ρ g).restrict (hU'_inv g)
      map_one' := by ext u; simp
      map_mul' := fun a b => by ext u; simp }
  have hU'_simple : ∀ S : Submodule K U', (∀ g : Q, ∀ u ∈ S, ρU' g u ∈ S) → S = ⊥ ∨ S = ⊤ := by
    intro S hS
    by_cases hbot : S = ⊥
    · exact Or.inl hbot
    · right
      let SW : Submodule K W := S.map U'.subtype
      have hSW_inv : ∀ g : Q, ∀ v ∈ SW, ρ g v ∈ SW := by
        rintro g _ ⟨u, hu, rfl⟩
        exact ⟨ρU' g u, hS g u hu, rfl⟩
      have hSW_pos : 0 < Module.finrank K SW := by
        have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hbot
        have h1 : Module.finrank K SW = Module.finrank K S :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U'.subtype U'.injective_subtype S).symm
        rw [h1]; exact Module.finrank_pos
      have hU'_dim : Module.finrank K U' = d0 := by
        rw [← hU_dim]
        exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Tx hTx_bij.1 U).symm
      have hle_d0 : Module.finrank K SW ≤ d0 := by
        rw [← hU'_dim]
        have h1 : Module.finrank K SW = Module.finrank K S :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U'.subtype U'.injective_subtype S).symm
        rw [h1]; exact Submodule.finrank_le S
      have hge_d0 : d0 ≤ Module.finrank K SW := Nat.find_min' hex_d ⟨hSW_pos, SW, hSW_inv, rfl⟩
      have hS_dim : Module.finrank K S = Module.finrank K U' := by
        have h1 : Module.finrank K SW = Module.finrank K S :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U'.subtype U'.injective_subtype S).symm
        omega
      exact Submodule.eq_top_of_finrank_eq hS_dim
  have hZactU : ∀ z : Z, ρU z.1 = (lam z : K) • (1 : Module.End K U) := fun z => by
    ext u; exact congrArg (fun f : Module.End K W => f u.1) (hZact z)
  have hZactU' : ∀ z : Z, ρU' z.1 = (lam z : K) • (1 : Module.End K U') := fun z => by
    ext u; exact congrArg (fun f : Module.End K W => f u.1) (hZact z)
  obtain ⟨φ, hφ_comm⟩ := simple_iso_of_same_central_char hcommZ ρU ρU' hU_simple hU'_simple
    lam hlam_inj hZactU hZactU'
  let eTx : U ≃ₗ[K] U' := Submodule.equivMapOfInjective Tx hTx_bij.1 U
  let A : U ≃ₗ[K] U := φ.trans eTx.symm
  have hA_val : ∀ u : U, Tx (A u).1 = (φ u).1 := fun u =>
    congrArg Subtype.val (eTx.apply_symm_apply (φ u))
  have hA_conj : ∀ g : Q, ∀ u : U, A (ρU g u) = ρU (cx⁻¹ g) (A u) := by
    intro g u
    apply Subtype.ext
    apply hTx_bij.1
    rw [hA_val, hφ_comm g u]
    change ρ g (φ u).1 = (Tx * ρ (cx⁻¹ g)) (A u).1
    rw [hTx_conj (cx⁻¹ g), MulAut.apply_inv_self]
    change ρ g (φ u).1 = ρ g (Tx (A u).1)
    rw [hA_val]
  have hApow_conj : ∀ (k : ℕ) (g : Q) (u : U),
      ((A.toLinearMap ^ k) (ρU g u)) = ρU (((cx⁻¹) ^ k) g) ((A.toLinearMap ^ k) u) := by
    intro k
    induction k with
    | zero => intro g u; rfl
    | succ k ih =>
      intro g u
      rw [pow_succ', Module.End.mul_apply, ih]
      change A (ρU (((cx⁻¹) ^ k) g) ((A.toLinearMap ^ k) u)) = _
      rw [hA_conj, pow_succ', MulAut.mul_apply]
      rfl
  have hAr_comm : ∀ g : Q, A.toLinearMap ^ r * ρU g = ρU g * A.toLinearMap ^ r := by
    intro g
    apply LinearMap.ext
    intro u
    change (A.toLinearMap ^ r) (ρU g u) = ρU g ((A.toLinearMap ^ r) u)
    rw [hApow_conj r g u]
    have h1 : (cx⁻¹) ^ r = 1 := by rw [inv_pow, hcx_r, inv_one]
    rw [h1]; rfl
  obtain ⟨c, hc⟩ := schur_end ρU hU_simple (A.toLinearMap ^ r) hAr_comm
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    have h1 : (A.toLinearMap ^ r) u = 0 := congrArg (fun f : Module.End K U => f u) hc
    have hbij : Function.Bijective (A.toLinearMap ^ r) := by
      have hpow : ∀ n : ℕ, Function.Bijective (A.toLinearMap ^ n) := by
        intro n
        induction n with
        | zero => exact Function.bijective_id
        | succ n ih =>
          rw [pow_succ']
          exact A.bijective.comp ih
      exact hpow r
    exact hu (hbij.1 (h1.trans (map_zero _).symm))
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hr.pos
  let B : Module.End K U := d⁻¹ • A.toLinearMap
  have hB_r : B ^ r = 1 := by
    simp only [B, smul_pow, hc, smul_smul, inv_pow, hd, inv_mul_cancel₀ hc0, one_smul]
  have hB_conj : ∀ g : Q, ∀ u : U, B (ρU g u) = ρU (cx⁻¹ g) (B u) := fun g u => by
    change d⁻¹ • A (ρU g u) = ρU (cx⁻¹ g) (d⁻¹ • A u)
    rw [hA_conj, map_smul]
  let HomQ : Submodule K (U →ₗ[K] W) :=
    { carrier := { f | ∀ g : Q, ∀ u : U, f (ρU g u) = ρ g (f u) }
      add_mem' := fun {f1 f2} h1 h2 g u => by simp [h1 g u, h2 g u]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun c {f} hf g u => by simp [hf g u] }
  have : Nontrivial HomQ := by
    refine nontrivial_iff.mpr ⟨⟨U.subtype, fun g u => rfl⟩, 0, fun h => ?_⟩
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    have h1 := congrArg (fun f : HomQ => f.1 u) h
    exact hu (Subtype.ext h1)
  let L : Module.End K HomQ :=
    { toFun := fun f => ⟨Tx.comp (f.1.comp B), fun g u => by
        change Tx (f.1 (B (ρU g u))) = ρ g (Tx (f.1 (B u)))
        rw [hB_conj g u, f.2 (cx⁻¹ g) (B u)]
        change (Tx * ρ (cx⁻¹ g)) (f.1 (B u)) = (ρ g * Tx) (f.1 (B u))
        rw [hTx_conj (cx⁻¹ g), MulAut.apply_inv_self]⟩
      map_add' := fun f1 f2 => by ext u; simp
      map_smul' := fun c f => by ext u; simp }
  obtain ⟨ζ, hζ⟩ := Module.End.exists_eigenvalue L
  obtain ⟨f, hf_eig, hf0⟩ : ∃ f : HomQ, L f = ζ • f ∧ f ≠ 0 := by
    rw [Module.End.hasEigenvalue_iff] at hζ
    obtain ⟨f, hfmem, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hζ
    exact ⟨f, Module.End.mem_eigenspace_iff.mp hfmem, hfne⟩
  have hf_val : ∀ u : U, Tx (f.1 (B u)) = ζ • f.1 u := fun u =>
    congrArg (fun g : HomQ => g.1 u) hf_eig
  have hrange_Q : ∀ g : Q, ∀ v ∈ LinearMap.range f.1, ρ g v ∈ LinearMap.range f.1 := by
    rintro g _ ⟨u, rfl⟩
    exact ⟨ρU g u, f.2 g u⟩
  have hrange_Tx : ∀ v ∈ LinearMap.range f.1, Tx v ∈ LinearMap.range f.1 := by
    rintro _ ⟨u, rfl⟩
    refine ⟨ζ • ((B ^ (r - 1)) u), ?_⟩
    rw [map_smul, ← hf_val]
    have hmul : B * B ^ (r - 1) = 1 := by
      rw [← pow_succ', show r - 1 + 1 = r by have := hr.pos; omega, hB_r]
    have hBu : B ((B ^ (r - 1)) u) = u := by
      change (B * B ^ (r - 1)) u = u; rw [hmul]; rfl
    rw [hBu]
  have hrange_ne : LinearMap.range f.1 ≠ ⊥ := by
    intro hbot
    apply hf0
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    exact (Submodule.mem_bot K).mp (hbot ▸ LinearMap.mem_range_self f.1 u)
  have hrange_top : LinearMap.range f.1 = ⊤ :=
    (hW_simple _ hrange_Q hrange_Tx).resolve_left hrange_ne
  have hker_bot : LinearMap.ker f.1 = ⊥ := by
    have hinv : ∀ g : Q, ∀ u ∈ LinearMap.ker f.1, ρU g u ∈ LinearMap.ker f.1 := by
      intro g u hu
      rw [LinearMap.mem_ker] at hu ⊢
      rw [f.2 g u, hu, map_zero]
    rcases hU_simple _ hinv with hbot | htop
    · exact hbot
    · exfalso; apply hf0; apply Subtype.ext; apply LinearMap.ext; intro u
      exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
  let eUW : U ≃ₗ[K] W :=
    LinearEquiv.ofBijective f.1 ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hrange_top⟩
  intro S hS
  let SU : Submodule K U := S.comap eUW.toLinearMap
  have hSU_inv : ∀ g : Q, ∀ u ∈ SU, ρU g u ∈ SU := by
    intro g u hu
    change f.1 (ρU g u) ∈ S
    rw [f.2 g u]
    exact hS g (f.1 u) hu
  rcases hU_simple SU hSU_inv with hbot | htop
  · left
    ext v
    obtain ⟨u, rfl⟩ := eUW.surjective v
    have := congrArg (u ∈ ·) hbot
    simpa [SU, eUW] using this
  · right
    ext v
    obtain ⟨u, rfl⟩ := eUW.surjective v
    have := congrArg (u ∈ ·) htop
    simpa [SU, eUW] using this

/-- Step 5 of Case 2: compute `finrank K W` and `finrank K (ker (Ad - 1))` from eigenspaces of `Tx`. -/
private lemma case2_finrank_comm_eig {r : ℕ} (hr : r.Prime)
    {K W : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hrK : (r : K) ≠ 0)
    (Tx : Module.End K W) (hTx_r : Tx ^ r = 1)
    (hTx_fix : ∀ v : W, Tx v = v → v = 0)
    (Ad : Module.End K (Module.End K W))
    (hAd_def : ∀ B, Ad B = Tx * B * Tx ^ (r - 1)) :
    ∃ (R : Finset K), (1 : K) ∈ R ∧
      R.card = r ∧
      Module.finrank K (Tx.eigenspace (1 : K)) = 0 ∧
      Module.finrank K W = ∑ μ : R, Module.finrank K (Tx.eigenspace μ.1) ∧
      Module.finrank K (LinearMap.ker (Ad - 1)) = ∑ μ : R, Module.finrank K (Tx.eigenspace μ.1) ^ 2 := by
  classical
  have hTx_mul_inv : Tx * Tx ^ (r - 1) = 1 := by
    rw [← pow_succ', show r - 1 + 1 = r by have := hr.pos; omega, hTx_r]
  have hTx_inv_mul : Tx ^ (r - 1) * Tx = 1 := by
    rw [← pow_succ, show r - 1 + 1 = r by have := hr.pos; omega, hTx_r]
  let CommTx : Submodule K (Module.End K W) := LinearMap.ker (Ad - 1)
  have hmem_CommTx : ∀ B : Module.End K W, B ∈ CommTx ↔ Tx * B = B * Tx := by
    intro B
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, hAd_def]
    constructor
    · intro h
      calc Tx * B = (Tx * B * Tx ^ (r - 1)) * Tx := by rw [mul_assoc, mul_assoc, hTx_inv_mul, mul_one]
        _ = B * Tx := by rw [h]
    · intro h
      rw [h, mul_assoc, hTx_mul_inv, mul_one]
  let poly : Polynomial K := Polynomial.X ^ r - Polynomial.C 1
  have hsep : poly.Separable := Polynomial.separable_X_pow_sub_C 1 hrK one_ne_zero
  have hdeg : poly.natDegree = r := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow r
    · simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hr.pos
  have hpoly_ne : poly ≠ 0 := by
    intro h0; have := congrArg Polynomial.natDegree h0; rw [hdeg, Polynomial.natDegree_zero] at this
    exact hr.ne_zero this
  let R : Finset K := poly.roots.toFinset
  have hmem_R : ∀ μ : K, μ ∈ R ↔ μ ^ r = 1 := by
    intro μ
    simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def,
      poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
  have hR_card : R.card = r := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have h1R : (1 : K) ∈ R := (hmem_R 1).mpr (one_pow r)
  have hTx_ss : Tx.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree (by simp [poly, hTx_r])
  have hme_Tx : ∀ μ : K, Tx.maxGenEigenspace μ = Tx.eigenspace μ := fun μ =>
    hTx_ss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ
  have heig_bot_of_not_R : ∀ μ : K, μ ∉ R → Tx.eigenspace μ = ⊥ := by
    intro μ hμ
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    have hpow : ∀ k : ℕ, (Tx ^ k) v = μ ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, Module.End.mem_eigenspace_iff.mp hv,
          smul_smul, pow_succ', mul_comm]
    have hr1 : v = μ ^ r • v := by
      have := hpow r; rw [hTx_r] at this; exact this
    have hμr : μ ^ r = 1 := smul_left_injective K hv0 (by simpa using hr1.symm)
    exact hμ ((hmem_R μ).mpr hμr)
  have htop_R : (⨆ μ : R, Tx.eigenspace μ.1) = ⊤ := by
    have htop := Module.End.iSup_maxGenEigenspace_eq_top Tx
    simp only [hme_Tx] at htop
    rw [eq_top_iff, ← htop]
    refine iSup_le fun μ => ?_
    by_cases hμ : μ ∈ R
    · exact le_iSup (fun x : R => Tx.eigenspace x.1) ⟨μ, hμ⟩
    · rw [heig_bot_of_not_R μ hμ]; exact bot_le
  have hind_R : iSupIndep (fun μ : R => Tx.eigenspace μ.1) :=
    (Module.End.eigenspaces_iSupIndep Tx).comp Subtype.val_injective
  have hisInt : DirectSum.IsInternal (fun μ : R => Tx.eigenspace μ.1) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind_R htop_R
  let eW : (⨁ μ : R, Tx.eigenspace μ.1) ≃ₗ[K] W :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun μ : R => Tx.eigenspace μ.1)) hisInt
  have hpres : ∀ (B : CommTx) (μ : R), ∀ v ∈ Tx.eigenspace μ.1, B.1 v ∈ Tx.eigenspace μ.1 := by
    intro B μ v hv
    rw [Module.End.mem_eigenspace_iff]
    have hcomm : Tx (B.1 v) = B.1 (Tx v) :=
      congrArg (fun f : Module.End K W => f v) ((hmem_CommTx B.1).mp B.2)
    rw [hcomm, Module.End.mem_eigenspace_iff.mp hv, map_smul]
  let φComm : CommTx →ₗ[K] (Π μ : R, Module.End K (Tx.eigenspace μ.1)) :=
    { toFun := fun B μ => (B.1).restrict (hpres B μ)
      map_add' := fun A B => by ext μ v; rfl
      map_smul' := fun c A => by ext μ v; rfl }
  have hφComm_bij : Function.Bijective φComm := by
    constructor
    · intro A B hAB
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      have hv : v ∈ ⨆ μ : R, Tx.eigenspace μ.1 := htop_R ▸ Submodule.mem_top
      induction hv using Submodule.iSup_induction' with
      | mem μ w hw =>
        exact congrArg (fun f : Π μ : R, Module.End K (Tx.eigenspace μ.1) => (f μ ⟨w, hw⟩).1) hAB
      | zero => simp
      | add x y _ _ hx hy => simp [map_add, hx, hy]
    · intro F
      let Fsum : Module.End K (⨁ μ : R, Tx.eigenspace μ.1) :=
        DirectSum.toModule K R _ fun μ => (DirectSum.lof K R (fun μ : R => Tx.eigenspace μ.1) μ).comp (F μ)
      let B : Module.End K W := eW.toLinearMap.comp (Fsum.comp eW.symm.toLinearMap)
      have heW_lof : ∀ (μ : R) (w : Tx.eigenspace μ.1),
          eW (DirectSum.lof K R (fun μ : R => Tx.eigenspace μ.1) μ w) = w.1 := fun μ w => by
        change DirectSum.coeLinearMap (fun μ : R => Tx.eigenspace μ.1)
          (DirectSum.of (fun μ : R => Tx.eigenspace μ.1) μ w) = w.1
        simp
      have hB_eig : ∀ (μ : R) (v : Tx.eigenspace μ.1), B v.1 = (F μ v).1 := by
        intro μ v
        have heW_symm : eW.symm v.1 = DirectSum.lof K R (fun μ : R => Tx.eigenspace μ.1) μ v := by
          rw [← heW_lof μ v, eW.symm_apply_apply]
        simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe, heW_symm, Fsum,
          DirectSum.toModule_lof, heW_lof]
      have hB_comm : B ∈ CommTx := by
        rw [hmem_CommTx]
        apply LinearMap.ext
        intro v
        have hv : v ∈ ⨆ μ : R, Tx.eigenspace μ.1 := htop_R ▸ Submodule.mem_top
        induction hv using Submodule.iSup_induction' with
        | mem μ w hw =>
          change Tx (B w) = B (Tx w)
          rw [hB_eig μ ⟨w, hw⟩, Module.End.mem_eigenspace_iff.mp hw, map_smul,
            hB_eig μ ⟨w, hw⟩, Module.End.mem_eigenspace_iff.mp (F μ ⟨w, hw⟩).2]
        | zero => simp
        | add x y _ _ hx hy => simp [map_add, hx, hy]
      refine ⟨⟨B, hB_comm⟩, ?_⟩
      ext μ v
      exact hB_eig μ v
  have hfinrank_W : Module.finrank K W = ∑ μ : R, Module.finrank K (Tx.eigenspace μ.1) := by
    have h1 := LinearEquiv.finrank_eq eW
    rw [← h1]
    have h2 : Module.finrank K (⨁ μ : R, Tx.eigenspace μ.1) =
        Module.finrank K (Π μ : R, Tx.eigenspace μ.1) :=
      LinearEquiv.finrank_eq (DirectSum.linearEquivFunOnFintype K _ _)
    rw [h2, Module.finrank_pi_fintype]
  have hfinrank_Comm_eig : Module.finrank K CommTx =
      ∑ μ : R, Module.finrank K (Tx.eigenspace μ.1) ^ 2 := by
    have h1 := LinearEquiv.finrank_eq (LinearEquiv.ofBijective φComm hφComm_bij)
    rw [h1, Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [sq, Module.finrank_linearMap]
  have hm1 : Module.finrank K (Tx.eigenspace (1 : K)) = 0 := by
    have hbot : Tx.eigenspace (1 : K) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      exact hTx_fix v (by simpa [Module.End.mem_eigenspace_iff] using hv)
    simp [hbot]
  exact ⟨R, h1R, hR_card, hm1, hfinrank_W, hfinrank_Comm_eig⟩

/-- Step 6 of Case 2: compute `r * finrank K (ker (Ad - 1)) = Nat.card (Q ⧸ Z) + r - 1`
via the orbits of `cx` on the basis `bEnd'`. -/
private lemma case2_finrank_comm_orb {r : ℕ} (hr : r.Prime)
    {K W Q : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [Group Q] [Finite Q]
    (hrK : (r : K) ≠ 0)
    (cx : MulAut Q) (hcx_r : cx ^ r = 1)
    (hcx_Z : ∀ z ∈ Subgroup.center Q, cx z = z)
    (hcx_free : ∀ g : Q, g⁻¹ * cx g ∈ Subgroup.center Q → g ∈ Subgroup.center Q)
    (ρ : Q →* Module.End K W)
    (Tx : Module.End K W) (hTx_r : Tx ^ r = 1)
    (hTx_conj : ∀ g : Q, Tx * ρ g = ρ (cx g) * Tx)
    (lam : Subgroup.center Q →* Kˣ)
    (hZact : ∀ z : Subgroup.center Q, ρ z.1 = (lam z : K) • (1 : Module.End K W))
    (bEnd' : Module.Basis (Q ⧸ Subgroup.center Q) K (Module.End K W))
    (hbEnd'_apply : ∀ x : Q ⧸ Subgroup.center Q, bEnd' x = ρ x.out)
    (Ad : Module.End K (Module.End K W))
    (hAd_def : ∀ B, Ad B = Tx * B * Tx ^ (r - 1))
    (hAd_r : Ad ^ r = 1) :
    r * Module.finrank K (LinearMap.ker (Ad - 1)) = Nat.card (Q ⧸ Subgroup.center Q) + r - 1 := by
  classical
  let Z := Subgroup.center Q
  have : Fintype (Q ⧸ Z) := Fintype.ofFinite _
  have hTx_mul_inv : Tx * Tx ^ (r - 1) = 1 := by
    rw [← pow_succ', show r - 1 + 1 = r by have := hr.pos; omega, hTx_r]
  have hcx_Z_map : Z ≤ Z.comap cx.toMonoidHom := fun z hz => by
    change cx z ∈ Z
    rw [hcx_Z z hz]; exact hz
  have hmap_mk : ∀ g : Q, QuotientGroup.map Z Z cx.toMonoidHom hcx_Z_map (g : Q ⧸ Z) = (cx g : Q ⧸ Z) :=
    fun _ => rfl
  let σ : MulAut (Q ⧸ Z) :=
    MulEquiv.ofBijective (QuotientGroup.map Z Z cx.toMonoidHom hcx_Z_map)
      (by
        constructor
        · intro x y hxy
          obtain ⟨a, rfl⟩ := Quotient.exists_rep x
          obtain ⟨b, rfl⟩ := Quotient.exists_rep y
          change QuotientGroup.map Z Z cx.toMonoidHom hcx_Z_map (a : Q ⧸ Z) =
            QuotientGroup.map Z Z cx.toMonoidHom hcx_Z_map (b : Q ⧸ Z) at hxy
          rw [hmap_mk, hmap_mk, QuotientGroup.eq] at hxy
          rw [QuotientGroup.eq]
          have h1 : cx (a⁻¹ * b) ∈ Z := by simpa [map_mul, map_inv] using hxy
          have h2 : cx (a⁻¹ * b) = a⁻¹ * b := cx.injective (hcx_Z _ h1)
          rwa [← h2]
        · intro y
          obtain ⟨b, rfl⟩ := Quotient.exists_rep y
          refine ⟨(cx⁻¹ b : Q ⧸ Z), ?_⟩
          change QuotientGroup.map Z Z cx.toMonoidHom hcx_Z_map (cx⁻¹ b : Q ⧸ Z) = (b : Q ⧸ Z)
          rw [hmap_mk]; simp)
  have hσ_mk : ∀ g : Q, σ (g : Q ⧸ Z) = (cx g : Q ⧸ Z) := fun _ => rfl
  have hσ_r : σ ^ r = 1 := by
    apply MulEquiv.ext
    intro x
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    have hpow : ∀ k : ℕ, (σ ^ k) (g : Q ⧸ Z) = ((cx ^ k) g : Q ⧸ Z) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih, hσ_mk]
    rw [hpow r, hcx_r]; rfl
  have hσ_free : ∀ x : Q ⧸ Z, σ x = x → x = 1 := by
    intro x hx
    obtain ⟨g, rfl⟩ := Quotient.exists_rep x
    rw [hσ_mk, QuotientGroup.eq] at hx
    have h1 : (g⁻¹ * cx g)⁻¹ ∈ Z := by
      have : (g⁻¹ * cx g)⁻¹ = (cx g)⁻¹ * g := by group
      rw [this]; exact hx
    exact (QuotientGroup.eq_one_iff g).mpr (hcx_free g (by simpa using Z.inv_mem h1))
  have hout_eq : ∀ x : Q ⧸ Z, (x.out : Q ⧸ Z) = x := fun x => Quotient.out_eq' x
  have hAd_bEnd : ∀ x : Q ⧸ Z, ∃ c : Kˣ, Ad (bEnd' x) = (c : K) • bEnd' (σ x) := by
    intro x
    have hmem : cx x.out * (σ x).out⁻¹ ∈ Z := by
      have h1 : (cx x.out : Q ⧸ Z) = ((σ x).out : Q ⧸ Z) := by
        rw [← hσ_mk, hout_eq x, hout_eq (σ x)]
      rw [QuotientGroup.eq] at h1
      have h2 := Z.inv_mem h1
      have h3 : cx x.out * (σ x).out⁻¹ = (σ x).out * ((cx x.out)⁻¹ * (σ x).out)⁻¹ * (σ x).out⁻¹ := by group
      rw [h3]; exact Subgroup.Normal.conj_mem inferInstance _ h2 _
    refine ⟨lam ⟨cx x.out * (σ x).out⁻¹, hmem⟩, ?_⟩
    rw [hbEnd'_apply, hbEnd'_apply, hAd_def]
    rw [hTx_conj x.out, mul_assoc, hTx_mul_inv, mul_one]
    have heq : cx x.out = (cx x.out * (σ x).out⁻¹) * (σ x).out := by group
    conv_lhs => rw [heq]
    rw [map_mul, hZact ⟨cx x.out * (σ x).out⁻¹, hmem⟩, smul_mul_assoc, one_mul]
  let sc : Q ⧸ Z → Kˣ := fun x => (hAd_bEnd x).choose
  have hsc : ∀ x : Q ⧸ Z, Ad (bEnd' x) = (sc x : K) • bEnd' (σ x) := fun x => (hAd_bEnd x).choose_spec
  have hAd_pow_bEnd : ∀ (k : ℕ) (x : Q ⧸ Z), ∃ c : Kˣ, (Ad ^ k) (bEnd' x) = (c : K) • bEnd' ((σ ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; exact ⟨1, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨c, hc⟩ := ih x
      refine ⟨c * sc ((σ ^ k) x), ?_⟩
      rw [pow_succ', Module.End.mul_apply, hc, map_smul, hsc, smul_smul, Units.val_mul,
        pow_succ', MulAut.mul_apply]
  have : NeZero r := ⟨hr.ne_zero⟩
  let act : MulAction (Multiplicative (ZMod r)) (Q ⧸ Z) :=
    { smul := fun a x => (σ ^ (Multiplicative.toAdd a).val) x
      one_smul := fun x => by change (σ ^ (0 : ZMod r).val) x = x; simp
      mul_smul := fun a b x => by
        change (σ ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b).val)) x =
          (σ ^ (Multiplicative.toAdd a).val) ((σ ^ (Multiplicative.toAdd b).val) x)
        rw [← MulAut.mul_apply, ← pow_add]
        have hmod : (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
            ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % r := ZMod.val_add _ _
        rw [hmod]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) r
        have h1 : σ ^ ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) =
            σ ^ (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % r) := by
          conv_lhs => rw [← hdiv, pow_add, pow_mul, hσ_r, one_pow, one_mul]
        rw [h1] }
  let orbRel := MulAction.orbitRel (Multiplicative (ZMod r)) (Q ⧸ Z)
  let : Setoid (Q ⧸ Z) := orbRel
  let Orb := Quotient orbRel
  have : Fintype Orb := Fintype.ofFinite Orb
  have hσ_inj_orbit : ∀ {x : Q ⧸ Z}, x ≠ 1 → Function.Injective (fun k : Fin r => (σ ^ k.val) x) := by
    intro x hx i j hij
    by_contra hne
    have haux : ∀ {a b : ℕ}, a < b → b < r → (σ ^ a) x = (σ ^ b) x → False := by
      intro a b hab hbr h
      set d : ℕ := b - a
      have hd : (σ ^ d) x = x := by
        have hba : b = a + d := by omega
        rw [hba, pow_add] at h
        exact (σ ^ a).injective h.symm
      have hpow : ∀ m : ℕ, ((σ ^ d) ^ m) x = x := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ']; exact (congrArg (σ ^ d) ih).trans hd
      have hmod1 : ∃ m : ℕ, (m * d) % r = 1 := by
        have : Fact r.Prime := ⟨hr⟩
        let dz : ZMod r := d
        have hdz : dz ≠ 0 := fun h0 =>
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) ((ZMod.natCast_eq_zero_iff d r).mp h0)
        refine ⟨(dz⁻¹).val, ?_⟩
        have h1 : (((dz⁻¹).val * d : ℕ) : ZMod r) = (1 : ZMod r) := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact inv_mul_cancel₀ hdz
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_one] at h2
        exact h2
      obtain ⟨m, hm⟩ := hmod1
      have hσ1 : (σ ^ d) ^ m = σ := by
        rw [← pow_mul, mul_comm d m]
        have hdiv := Nat.div_add_mod (m * d) r
        rw [hm] at hdiv
        rw [← hdiv, pow_add, pow_mul, hσ_r, one_pow, one_mul, pow_one]
      exact hx (hσ_free x (hσ1 ▸ hpow m))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact haux hlt j.2 hij
    · exact haux hgt i.2 hij.symm
  have horb_card : r * Fintype.card Orb = Fintype.card (Q ⧸ Z) + r - 1 := by
    let O1 : Orb := Quotient.mk orbRel 1
    have hfiber : ∀ o : Orb, (Finset.univ.filter (fun x : Q ⧸ Z => Quotient.mk orbRel x = o)).card =
        if o = O1 then 1 else r := by
      intro o
      obtain ⟨x, rfl⟩ := Quotient.exists_rep o
      by_cases hx : x = 1
      · subst hx
        rw [if_pos rfl]
        have hfilt : Finset.univ.filter (fun y : Q ⧸ Z => Quotient.mk orbRel y = O1) = {1} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, O1]
          constructor
          · intro hy
            obtain ⟨a, ha⟩ := Quotient.exact hy
            have h1 : (σ ^ (Multiplicative.toAdd a).val) 1 = 1 := map_one _
            exact (ha.symm.trans h1)
          · rintro rfl; rfl
        rw [hfilt, Finset.card_singleton]
      · have hneO1 : (Quotient.mk orbRel x : Orb) ≠ O1 := by
          intro h
          obtain ⟨a, ha⟩ := Quotient.exact h
          have h1 : (σ ^ (Multiplicative.toAdd a).val) 1 = 1 := map_one _
          exact hx (ha.symm.trans h1)
        rw [if_neg hneO1]
        have hfilt : Finset.univ.filter (fun y : Q ⧸ Z => Quotient.mk orbRel y = Quotient.mk orbRel x) =
            Finset.univ.image (fun k : Fin r => (σ ^ k.val) x) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hy
            obtain ⟨a, ha⟩ := Quotient.exact hy
            exact ⟨⟨(Multiplicative.toAdd a).val, ZMod.val_lt _⟩, ha⟩
          · rintro ⟨k, rfl⟩
            exact Quotient.sound ⟨Multiplicative.ofAdd (k.val : ZMod r), by
              change (σ ^ ((k.val : ZMod r).val)) x = (σ ^ k.val) x
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.2]⟩
        rw [hfilt, Finset.card_image_of_injective _ (hσ_inj_orbit hx), Finset.card_fin]
    have hsum : Fintype.card (Q ⧸ Z) = ∑ o : Orb,
        (Finset.univ.filter (fun x : Q ⧸ Z => Quotient.mk orbRel x = o)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    simp_rw [hfiber] at hsum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ O1)] at hsum
    simp only [ite_true] at hsum
    have hrest : ∑ o ∈ Finset.univ.erase O1, (if o = O1 then 1 else r) = (Fintype.card Orb - 1) * r := by
      rw [Finset.sum_congr rfl fun o ho => if_neg (Finset.mem_erase.mp ho).1,
        Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ O1), Finset.card_univ]
    rw [hrest] at hsum
    have hpos : 1 ≤ Fintype.card Orb := Fintype.card_pos_iff.mpr ⟨O1⟩
    have hcr : 1 ≤ Fintype.card (Q ⧸ Z) + r := by have := hr.pos; omega
    zify [hpos, hcr] at hsum ⊢
    linarith
  let CommTx : Submodule K (Module.End K W) := LinearMap.ker (Ad - 1)
  let vO : Orb → CommTx := fun o =>
    ⟨∑ k : Fin r, (Ad ^ k.val) (bEnd' o.out), by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, map_sum]
      have h1 : ∀ k : Fin r, Ad ((Ad ^ k.val) (bEnd' o.out)) = (Ad ^ (k.val + 1)) (bEnd' o.out) :=
        fun k => by rw [pow_succ']; rfl
      simp_rw [h1]
      let e : Fin r ≃ Fin r :=
        { toFun := fun i => ⟨(i.val + 1) % r, Nat.mod_lt _ hr.pos⟩
          invFun := fun i => ⟨(i.val + (r - 1)) % r, Nat.mod_lt _ hr.pos⟩
          left_inv := fun i => by
            ext; dsimp
            have hr1 : 1 ≤ r := hr.pos
            have : (i.val + 1) % r + (r - 1) ≡ i.val + 1 + (r - 1) [MOD r] :=
              (Nat.mod_modEq _ _).add_right _
            rw [Nat.ModEq] at this
            rw [this, show i.val + 1 + (r - 1) = i.val + r by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt i.2]
          right_inv := fun i => by
            ext; dsimp
            have hr1 : 1 ≤ r := hr.pos
            have : (i.val + (r - 1)) % r + 1 ≡ i.val + (r - 1) + 1 [MOD r] :=
              (Nat.mod_modEq _ _).add_right _
            rw [Nat.ModEq] at this
            rw [this, show i.val + (r - 1) + 1 = i.val + r by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt i.2] }
      refine Fintype.sum_equiv e _ _ fun i => ?_
      dsimp [e]
      by_cases hi : i.val + 1 < r
      · rw [Nat.mod_eq_of_lt hi]
      · have heq : i.val + 1 = r := by omega
        rw [heq, Nat.mod_self, hAd_r, pow_zero]⟩
  have hvO_repr_zero : ∀ (o : Orb) (x : Q ⧸ Z), Quotient.mk orbRel x ≠ o → bEnd'.repr (vO o).1 x = 0 := by
    intro o x hne
    simp only [vO, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    obtain ⟨c, hc⟩ := hAd_pow_bEnd k.val o.out
    rw [hc, map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul]
    have hneq : (σ ^ k.val) o.out ≠ x := by
      intro heq
      apply hne
      rw [← heq]
      have h1 : Quotient.mk orbRel ((σ ^ k.val) o.out) = Quotient.mk orbRel o.out :=
        Quotient.sound ⟨Multiplicative.ofAdd (k.val : ZMod r), by
          change (σ ^ ((k.val : ZMod r).val)) o.out = (σ ^ k.val) o.out
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.2]⟩
      rw [h1, Quotient.out_eq]
    rw [Finsupp.single_eq_of_ne hneq.symm, mul_zero]
  have hvO_repr_self : ∀ (o : Orb), bEnd'.repr (vO o).1 o.out ≠ 0 := by
    intro o
    simp only [vO, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    by_cases ho1 : o.out = 1
    · have hAd1 : ∀ k : ℕ, (Ad ^ k) (bEnd' 1) = bEnd' 1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Module.End.mul_apply, ih, hbEnd'_apply, hAd_def]
          have h1 : ((1 : Q ⧸ Z).out) ∈ Z := (QuotientGroup.eq_one_iff _).mp (hout_eq 1)
          rw [hTx_conj, hcx_Z _ h1, mul_assoc, hTx_mul_inv, mul_one]
      rw [ho1]
      simp_rw [hAd1, Module.Basis.repr_self, Finsupp.single_eq_same]
      simpa using hrK
    · rw [Finset.sum_eq_single (⟨0, hr.pos⟩ : Fin r)]
      · simp [Module.Basis.repr_self]
      · intro k _ hk0
        obtain ⟨c, hc⟩ := hAd_pow_bEnd k.val o.out
        rw [hc, map_smul, Finsupp.coe_smul, Pi.smul_apply, Module.Basis.repr_self, smul_eq_mul]
        have hneq : (σ ^ k.val) o.out ≠ o.out := fun heq =>
          hk0 (hσ_inj_orbit ho1 (by simpa using heq))
        rw [Finsupp.single_eq_of_ne hneq.symm, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hvO_li : LinearIndependent K vO := by
    rw [linearIndependent_iff']
    intro s c hc o hos
    have h1 := congrArg (fun B : CommTx => bEnd'.repr B.1 o.out) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      map_sum, map_smul, map_zero, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [Finset.sum_eq_single o] at h1
    · exact (mul_eq_zero.mp h1).resolve_right (hvO_repr_self o)
    · intro o' _ ho'o
      rw [hvO_repr_zero o' o.out (by rw [Quotient.out_eq]; exact ho'o.symm), mul_zero]
    · intro h; exact (h hos).elim
  have hvO_span : Submodule.span K (Set.range vO) = ⊤ := by
    rw [eq_top_iff]
    intro B _
    let coeff : Orb → K := fun o => bEnd'.repr B.1 o.out * (bEnd'.repr (vO o).1 o.out)⁻¹
    let D : CommTx := B - ∑ o : Orb, coeff o • vO o
    have hD_out : ∀ o : Orb, bEnd'.repr D.1 o.out = 0 := by
      intro o
      simp only [D, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        map_sub, map_sum, map_smul, Finsupp.coe_sub, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single o]
      · simp [coeff, mul_assoc, inv_mul_cancel₀ (hvO_repr_self o)]
      · intro o' _ ho'o
        rw [hvO_repr_zero o' o.out (by rw [Quotient.out_eq]; exact ho'o.symm), mul_zero]
      · intro h; exact (h (Finset.mem_univ o)).elim
    have hD_step : ∀ x : Q ⧸ Z, bEnd'.repr D.1 x = 0 → bEnd'.repr D.1 (σ x) = 0 := by
      intro x hx
      have hAdD : Ad D.1 = D.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp D.2)
      have h1 : D.1 = ∑ y : Q ⧸ Z, bEnd'.repr D.1 y • bEnd' y := (bEnd'.sum_repr D.1).symm
      have h2 : Ad D.1 = ∑ y : Q ⧸ Z, (bEnd'.repr D.1 y * (sc y : K)) • bEnd' (σ y) := by
        conv_lhs => rw [h1]
        rw [map_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_smul, hsc y, smul_smul]
      rw [h2] at hAdD
      have h3 := congrArg (fun M : Module.End K W => bEnd'.repr M (σ x)) hAdD
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self] at h3
      rw [Finset.sum_eq_single x] at h3
      · rw [Finsupp.single_eq_same, hx, zero_mul, mul_one] at h3
        exact h3.symm
      · intro y _ hyx
        rw [Finsupp.single_eq_of_ne (fun h => hyx (σ.injective h.symm)), mul_zero]
      · intro h; exact (h (Finset.mem_univ x)).elim
    have hD_pow : ∀ (k : ℕ) (x : Q ⧸ Z), bEnd'.repr D.1 x = 0 → bEnd'.repr D.1 ((σ ^ k) x) = 0 := by
      intro k
      induction k with
      | zero => intro x hx; exact hx
      | succ k ih =>
        intro x hx
        rw [pow_succ']
        exact hD_step _ (ih x hx)
    have hD0 : D = 0 := by
      apply Subtype.ext
      apply bEnd'.repr.injective
      ext x
      rw [ZeroMemClass.coe_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      let o : Orb := Quotient.mk orbRel x
      have hrel : Quotient.mk orbRel x = Quotient.mk orbRel o.out := by rw [Quotient.out_eq]
      obtain ⟨a, ha⟩ := Quotient.exact hrel
      rw [← ha]
      exact hD_pow (Multiplicative.toAdd a).val o.out (hD_out o)
    have hBeq : B = ∑ o : Orb, coeff o • vO o := sub_eq_zero.mp hD0
    rw [hBeq]
    exact Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨o, rfl⟩)
  have hfinrank_Comm_orb : Module.finrank K CommTx = Fintype.card Orb :=
    Module.finrank_eq_card_basis (Module.Basis.mk hvO_li hvO_span.ge)
  rw [hfinrank_Comm_orb, Nat.card_eq_fintype_card]
  exact horb_card

private lemma exists_Ad_conj {r : ℕ} {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (Tx : Module.End K W) (hTx_r : Tx ^ r = 1) :
    ∃ Ad : Module.End K (Module.End K W),
      (∀ B, Ad B = Tx * B * Tx ^ (r - 1)) ∧ Ad ^ r = 1 := by
  let Ad0 : Module.End K (Module.End K W) :=
    { toFun := fun B => Tx * B * Tx ^ (r - 1)
      map_add' := fun A B => by rw [mul_add, add_mul]
      map_smul' := fun c A => by simp }
  refine ⟨Ad0, fun _ => rfl, ?_⟩
  have hAd_pow : ∀ (k : ℕ) (B : Module.End K W),
      (Ad0 ^ k) B = Tx ^ k * B * (Tx ^ (r - 1)) ^ k := by
    intro k
    induction k with
    | zero => intro B; simp
    | succ k ih =>
      intro B
      rw [pow_succ', Module.End.mul_apply, ih]
      change Tx * (Tx ^ k * B * (Tx ^ (r - 1)) ^ k) * Tx ^ (r - 1) = _
      rw [pow_succ', pow_succ]; simp only [mul_assoc]
  ext B v
  rw [hAd_pow r B, hTx_r, ← pow_mul, mul_comm (r - 1) r, pow_mul, hTx_r, one_pow, one_mul, mul_one]
  rfl

/-- Case 2 (nonabelian `Q`): a finite nonabelian `q`-group with `[Q, Q] ≤ Z(Q)` acted on by `x` of
odd prime order `r ≠ q` centralizing `Z(Q)` and acting freely on `Q / Z(Q)` cannot have a faithful
simple `Q ⋊ ⟨x⟩`-module over algebraically closed `K` of char `p ≠ r` with `C_W(x) = 0`. -/
private theorem case2_obstruction {p q r : ℕ} (hq : q.Prime) (hqodd : Odd q)
    (hr : r.Prime) (hrodd : Odd r) (hpr : p ≠ r)
    {K : Type*} [Field K] [IsAlgClosed K] [CharP K p]
    {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Nontrivial W]
    {Q : Type*} [Group Q] [Finite Q] (hQp : IsPGroup q Q)
    (hQnonab : ¬ IsMulCommutative Q)
    (hcommZ : commutator Q ≤ Subgroup.center Q)
    (cx : MulAut Q) (hcx_r : cx ^ r = 1)
    (hcx_Z : ∀ z ∈ Subgroup.center Q, cx z = z)
    (hcx_free : ∀ g : Q, g⁻¹ * cx g ∈ Subgroup.center Q → g ∈ Subgroup.center Q)
    (ρ : Q →* Module.End K W) (hρ_inj : Function.Injective ρ)
    (Tx : Module.End K W) (hTx_r : Tx ^ r = 1)
    (hTx_conj : ∀ g : Q, Tx * ρ g = ρ (cx g) * Tx)
    (hW_simple : ∀ S : Submodule K W, (∀ g : Q, ∀ v ∈ S, ρ g v ∈ S) →
      (∀ v ∈ S, Tx v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hTx_fix : ∀ v : W, Tx v = v → v = 0) : False := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hr3 : 3 ≤ r := by
    have h2 := hr.two_le
    rcases h2.eq_or_lt with h | h
    · exfalso; rw [← h] at hrodd; exact (Nat.not_even_iff_odd.mpr hrodd) ⟨1, rfl⟩
    · exact h
  have hrK : (r : K) ≠ 0 := by
    intro h0
    have hdiv : p ∣ r := (CharP.cast_eq_zero_iff K p r).mp h0
    by_cases hp0 : p = 0
    · exact hr.ne_zero (by simpa [hp0] using hdiv)
    · rcases (Nat.dvd_prime hr).mp hdiv with hp1 | hpr'
      · exact CharP.char_ne_one K p hp1
      · exact hpr hpr'
  obtain ⟨lam, hlam_inj, hlam_spec⟩ := case2_central_char cx hcx_Z ρ hρ_inj Tx hTx_conj hW_simple
  have hW_Qsimple := case2_simple_restriction hr hcommZ cx hcx_r ρ Tx hTx_r hTx_conj hW_simple
    lam hlam_inj hlam_spec
  obtain ⟨bEnd', hbEnd'_apply⟩ :=
    basis_end_of_central_commutator hcommZ ρ hW_Qsimple lam hlam_inj hlam_spec
  have hdim_sq : Module.finrank K W ^ 2 = Nat.card (Q ⧸ Subgroup.center Q) := by
    have : Fintype (Q ⧸ Subgroup.center Q) := Fintype.ofFinite _
    have h1 : Module.finrank K (Module.End K W) = Fintype.card (Q ⧸ Subgroup.center Q) :=
      Module.finrank_eq_card_basis bEnd'
    have h2 : Module.finrank K (Module.End K W) = Module.finrank K W * Module.finrank K W :=
      Module.finrank_linearMap K K W W
    rw [sq, ← h2, h1, Nat.card_eq_fintype_card]
  have hQbar_odd : Odd (Nat.card (Q ⧸ Subgroup.center Q)) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
    have hdvd : Nat.card (Q ⧸ Subgroup.center Q) ∣ q ^ k := by
      rw [← hk, ← Subgroup.index_eq_card]
      exact Subgroup.index_dvd_card (Subgroup.center Q)
    exact (hqodd.pow (n := k)).of_dvd_nat hdvd
  have hSodd : Odd (Module.finrank K W) := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    have hsqeven : Even (Module.finrank K W ^ 2) := by
      obtain ⟨m, hm⟩ := heven; exact ⟨2 * m ^ 2, by rw [hm]; ring⟩
    rw [hdim_sq] at hsqeven
    exact (Nat.not_even_iff_odd.mpr hQbar_odd) hsqeven
  have hS1 : 1 < Module.finrank K W := by
    by_contra hle
    have hpos : 0 < Module.finrank K W := Module.finrank_pos
    have h1 : Module.finrank K W = 1 := by omega
    rw [h1, one_pow] at hdim_sq
    have hZtop : Subgroup.center Q = ⊤ := Subgroup.index_eq_one.mp (by
      rw [Subgroup.index_eq_card]; exact hdim_sq.symm)
    apply hQnonab
    refine ⟨⟨fun a b => ?_⟩⟩
    have haZ : a ∈ Subgroup.center Q := hZtop ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.mp haZ b).symm
  obtain ⟨Ad, hAd_def, hAd_r⟩ := exists_Ad_conj Tx hTx_r
  obtain ⟨R, h1R, hR_card, hm1, hfinrank_W, hfinrank_Comm_eig⟩ :=
    case2_finrank_comm_eig hr hrK Tx hTx_r hTx_fix Ad hAd_def
  have hcomm_orb := case2_finrank_comm_orb hr hrK cx hcx_r hcx_Z hcx_free ρ Tx hTx_r hTx_conj
    lam hlam_spec bEnd' hbEnd'_apply Ad hAd_def hAd_r
  let m : R → ℕ := fun μ => Module.finrank K (Tx.eigenspace μ.1)
  have hS_eq : ∑ μ : R, m μ = Module.finrank K W := hfinrank_W.symm
  have h1 : Module.finrank K (LinearMap.ker (Ad - 1)) = ∑ μ : R, m μ ^ 2 := hfinrank_Comm_eig
  have h2 : r * Module.finrank K (LinearMap.ker (Ad - 1)) = Nat.card (Q ⧸ Subgroup.center Q) + r - 1 := hcomm_orb
  have heq : r * ∑ μ : R, m μ ^ 2 = (∑ μ : R, m μ) ^ 2 + r - 1 := by
    rw [← h1, hS_eq, hdim_sq]
    exact h2
  have hcardR : Fintype.card R = r := by rw [Fintype.card_coe, hR_card]
  have hm1' : m ⟨1, h1R⟩ = 0 := hm1
  have hSodd' : Odd (∑ μ : R, m μ) := hS_eq ▸ hSodd
  have hS1' : 1 < ∑ μ : R, m μ := hS_eq ▸ hS1
  exact int_obstruction hrodd hr3 hcardR ⟨1, h1R⟩ m hm1' hSodd' hS1' heq

/- Part 2: Group-Theoretic Reductions and Minimal Counterexample -/

private lemma isPGroup_of_le {G : Type*} [Group G] {p : ℕ} {A B : Subgroup G}
    (hB : IsPGroup p B) (hAB : A ≤ B) : IsPGroup p A := fun a => by
  obtain ⟨k, hk⟩ := hB ⟨a.1, hAB a.2⟩
  exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩

private lemma normal_centralizer {G : Type*} [Group G] {N : Subgroup G} (hN : N.Normal) :
    (Subgroup.centralizer (N : Set G)).Normal := by
  constructor
  intro c hc g
  rw [Subgroup.mem_centralizer_iff]
  intro n hn
  have hgn : g⁻¹ * n * g ∈ N := hN.conj_mem' n hn g
  have hcomm := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * n * g) hgn
  calc n * (g * c * g⁻¹) = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by rw [hcomm]
    _ = (g * c * g⁻¹) * n := by group

/-- An automorphism of prime order `r` fixing a coset of an invariant subgroup of order prime to `r`
fixes an element of the coset. -/
private lemma coprime_lift {X : Type*} [Group X] [Finite X] (c : MulAut X) {r : ℕ} (hr : r.Prime)
    (hc : c ^ r = 1) (N : Subgroup X) (hN : ∀ n ∈ N, c n ∈ N) (hrN : ¬ r ∣ Nat.card N) (x : X)
    (hx : x⁻¹ * c x ∈ N) : ∃ n ∈ N, c (x * n) = x * n := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Fintype N := Fintype.ofFinite _
  let f : Function.End N := fun n => ⟨x⁻¹ * c x * c n, mul_mem hx (hN n n.2)⟩
  have hf : ∀ k : ℕ, ∀ n : N, (((f ^ k) n : N) : X) = x⁻¹ * (c ^ k) (x * n) := by
    intro k
    induction k with
    | zero =>
      intro n
      have h0 : (f ^ 0) n = n := rfl
      rw [h0]; simp
    | succ k ih =>
      intro n
      have h1 : (f ^ (k + 1)) n = f ((f ^ k) n) := by rw [pow_succ']; rfl
      rw [h1]
      change x⁻¹ * c x * c (((f ^ k) n : N) : X) = _
      rw [ih, pow_succ', MulAut.mul_apply, map_mul c x⁻¹, map_inv]; group
  have h1 : f ^ r ^ 1 = 1 := by
    rw [pow_one]
    funext n
    apply Subtype.ext
    have h0 : (1 : Function.End N) n = n := rfl
    rw [hf, hc, h0]; simp
  have h2 := Equiv.Perm.card_fixedPoints_modEq h1
  by_contra hcon
  push Not at hcon
  have h3 : Fintype.card f.fixedPoints = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun n => hcon n.1 n.1.2 ?_⟩
    have h4 : f n.1 = n.1 := n.2
    have h5 : x⁻¹ * c x * c (n.1 : X) = (n.1 : X) := congrArg Subtype.val h4
    rw [map_mul]
    nth_rw 2 [← h5]; group
  rw [h3] at h2
  exact hrN (Nat.card_eq_fintype_card (α := N) ▸ Nat.modEq_zero_iff_dvd.mp h2)

/-- Stability lemma for coprime action: a `p'`-element stabilizing `P₁ ◁ P` and acting trivially on
both `P₁` and `P / P₁` acts trivially on `P`. -/
private lemma stability_coprime {H : Type*} [Group H] [Finite H] {p : ℕ} (hp : p.Prime)
    {P P₁ : Subgroup H} (hPp : IsPGroup p P) (hP₁P : P₁ ≤ P) (hP₁norm : (P₁.subgroupOf P).Normal)
    {g : H} (hcop : Nat.Coprime (orderOf g) p)
    (hgP₁ : ∀ a ∈ P₁, g * a = a * g)
    (hgQ : ∀ a ∈ P, g * a * g⁻¹ * a⁻¹ ∈ P₁) :
    ∀ a ∈ P, g * a = a * g := by
  have : Fact p.Prime := ⟨hp⟩
  intro a ha
  set c : H := a⁻¹ * (g * a * g⁻¹)
  have hcP₁ : c ∈ P₁ := by
    have h1 : g * a * g⁻¹ * a⁻¹ ∈ P₁ := hgQ a ha
    have h2 : a⁻¹ * (g * a * g⁻¹ * a⁻¹) * a ∈ P₁ := by
      have hconj := hP₁norm.conj_mem' ⟨g * a * g⁻¹ * a⁻¹, hP₁P h1⟩ h1 ⟨a, ha⟩
      exact hconj
    have heq : a⁻¹ * (g * a * g⁻¹ * a⁻¹) * a = c := by simp only [c]; group
    rwa [heq] at h2
  have hgc : g * c * g⁻¹ = c := by rw [hgP₁ c hcP₁]; group
  have hpow : ∀ m : ℕ, g ^ m * a * (g ^ m)⁻¹ = a * c ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hga : g * a * g⁻¹ = a * c := by simp only [c]; group
      have hgc' : g * c ^ m * g⁻¹ = c ^ m := by rw [← conj_pow, hgc]
      calc g ^ (m + 1) * a * (g ^ (m + 1))⁻¹
          = g * (g ^ m * a * (g ^ m)⁻¹) * g⁻¹ := by rw [pow_succ']; group
        _ = g * (a * c ^ m) * g⁻¹ := by rw [ih]
        _ = (g * a * g⁻¹) * (g * c ^ m * g⁻¹) := by group
        _ = (a * c) * c ^ m := by rw [hga, hgc']
        _ = a * c ^ (m + 1) := by rw [pow_succ', mul_assoc]
  have hord := hpow (orderOf g)
  rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hord
  have hc_pow : c ^ orderOf g = 1 := mul_left_cancel (hord.symm.trans (mul_one a).symm)
  have hdvd1 : orderOf c ∣ orderOf g := orderOf_dvd_of_pow_eq_one hc_pow
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hPp) ⟨c, hP₁P hcP₁⟩
  have hordc : orderOf c = p ^ k := by
    rw [← hk]; exact Subgroup.orderOf_coe (⟨c, hP₁P hcP₁⟩ : P)
  rw [hordc] at hdvd1
  have hc1 : orderOf c = 1 := by
    rw [hordc]
    exact Nat.eq_one_of_dvd_coprimes (hcop.pow_right k) hdvd1 dvd_rfl
  have hc_eq1 : c = 1 := orderOf_eq_one_iff.mp hc1
  have hga : g * a * g⁻¹ = a * c := by simp only [c]; group
  rw [hc_eq1, mul_one] at hga
  exact mul_inv_eq_iff_eq_mul.mp hga

/-- A minimal nontrivial `A`-invariant normal subgroup of a `p`-group is elementary abelian. -/
private lemma elem_abelian_of_minimal_normal {H : Type*} [Group H] [Finite H] {p : ℕ} (hp : p.Prime)
    {P A : Subgroup H} (hPp : IsPGroup p P) (hPne : P ≠ ⊥) (hAP : A ≤ normalizer (P : Set H))
    (hmin : ∀ P₁ : Subgroup H, P₁ ≤ P → (P₁.subgroupOf P).Normal → A ≤ normalizer (P₁ : Set H) →
      P₁ = ⊥ ∨ P₁ = P) :
    (∀ a ∈ P, ∀ b ∈ P, a * b = b * a) ∧ (∀ a ∈ P, a ^ p = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hPne
  have hPnil : Group.IsNilpotent P := hPp.isNilpotent
  -- Center of P is nontrivial, normal in P, and A-invariant, hence equals P
  let Z : Subgroup H := (Subgroup.center P).map P.subtype
  have hZP : Z ≤ P := Subgroup.map_subtype_le _
  have hZne : Z ≠ ⊥ := by
    intro hbot
    have h1 : Subgroup.center P = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      exact mem_bot.mpr (Subtype.ext (mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem P.subtype hz)))
    exact Group.IsNilpotent.center_ne_bot (G := P) h1
  have hZnorm : (Z.subgroupOf P).Normal := by
    have heq : Z.subgroupOf P = Subgroup.center P := by
      ext z; simp [Z, Subgroup.mem_subgroupOf, Subgroup.mem_map]
    rw [heq]; infer_instance
  have hZA : A ≤ normalizer (Z : Set H) := by
    intro a ha
    rw [mem_normalizer_iff]
    intro x
    have hconj : ∀ y ∈ Z, a * y * a⁻¹ ∈ Z := by
      rintro _ ⟨z, hz, rfl⟩
      have haz : a * z.1 * a⁻¹ ∈ P := (mem_normalizer_iff.mp (hAP ha) z.1).mp z.2
      refine ⟨⟨a * z.1 * a⁻¹, haz⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_center_iff]
      intro w
      apply Subtype.ext
      have hw : a⁻¹ * w.1 * a ∈ P := by
        have h1 := (mem_normalizer_iff.mp (hAP (A.inv_mem ha)) w.1).mp w.2
        simpa using h1
      have hcomm := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨a⁻¹ * w.1 * a, hw⟩)
      change (a⁻¹ * w.1 * a) * z.1 = z.1 * (a⁻¹ * w.1 * a) at hcomm
      change w.1 * (a * z.1 * a⁻¹) = a * z.1 * a⁻¹ * w.1
      calc w.1 * (a * z.1 * a⁻¹) = a * ((a⁻¹ * w.1 * a) * z.1) * a⁻¹ := by group
        _ = a * (z.1 * (a⁻¹ * w.1 * a)) * a⁻¹ := by rw [hcomm]
        _ = a * z.1 * a⁻¹ * w.1 := by group
    constructor
    · exact hconj x
    · intro hx
      have h1 : a⁻¹ * (a * x * a⁻¹) * a ∈ Z := by
        have ha' := A.inv_mem ha
        have h2 : ∀ y ∈ Z, a⁻¹ * y * a ∈ Z := by
          rintro _ ⟨z, hz, rfl⟩
          have haz : a⁻¹ * z.1 * a ∈ P := by
            have := (mem_normalizer_iff.mp (hAP ha') z.1).mp z.2
            simpa using this
          refine ⟨⟨a⁻¹ * z.1 * a, haz⟩, ?_, rfl⟩
          rw [SetLike.mem_coe, Subgroup.mem_center_iff]
          intro w
          apply Subtype.ext
          have hw : a * w.1 * a⁻¹ ∈ P := (mem_normalizer_iff.mp (hAP ha) w.1).mp w.2
          have hcomm := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨a * w.1 * a⁻¹, hw⟩)
          change (a * w.1 * a⁻¹) * z.1 = z.1 * (a * w.1 * a⁻¹) at hcomm
          change w.1 * (a⁻¹ * z.1 * a) = a⁻¹ * z.1 * a * w.1
          calc w.1 * (a⁻¹ * z.1 * a) = a⁻¹ * ((a * w.1 * a⁻¹) * z.1) * a := by group
            _ = a⁻¹ * (z.1 * (a * w.1 * a⁻¹)) * a := by rw [hcomm]
            _ = a⁻¹ * z.1 * a * w.1 := by group
        exact h2 _ hx
      simpa [mul_assoc] using h1
  have hZeqP : Z = P := (hmin Z hZP hZnorm hZA).resolve_left hZne
  have hPcomm : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a := by
    intro a ha b hb
    obtain ⟨z, hz, hza⟩ := hZeqP ▸ ha
    have h1 := congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨b, hb⟩)
    change b * z.1 = z.1 * b at h1
    change z.1 = a at hza
    exact (hza ▸ h1).symm
  -- Now Ω = { a ∈ P | a ^ p = 1 } is a nontrivial A-invariant normal subgroup of P, hence equals P
  let Ω : Subgroup H :=
    { carrier := { a : H | a ∈ P ∧ a ^ p = 1 }
      one_mem' := ⟨P.one_mem, one_pow p⟩
      mul_mem' := fun {a b} ha hb => ⟨P.mul_mem ha.1 hb.1, by
        rw [(show Commute a b from hPcomm a ha.1 b hb.1).mul_pow, ha.2, hb.2, mul_one]⟩
      inv_mem' := fun {a} ha => ⟨P.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hΩP : Ω ≤ P := fun _ ha => ha.1
  have hΩne : Ω ≠ ⊥ := by
    have : Fintype P := Fintype.ofFinite P
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hPp
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [pow_zero] at hk
      exact hPne (Subgroup.card_eq_one.mp hk)
    have hpdvd : p ∣ Fintype.card P := by
      rw [← Nat.card_eq_fintype_card, hk]
      exact dvd_pow_self p hk0
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card p hpdvd
    intro hbot
    have hyΩ : y.1 ∈ Ω := ⟨y.2, by
      have : orderOf y.1 = p := by simpa using hy
      rw [← this, pow_orderOf_eq_one]⟩
    have hy1 : y.1 = 1 := mem_bot.mp (hbot ▸ hyΩ)
    have hyord : orderOf y = 1 := by rw [show y = 1 from Subtype.ext hy1, orderOf_one]
    exact hp.ne_one (hy.symm.trans hyord)
  have hΩnorm : (Ω.subgroupOf P).Normal := by
    constructor
    intro a ha g
    have hcomm : g.1 * a.1 = a.1 * g.1 := hPcomm g.1 g.2 a.1 a.2
    change g.1 * a.1 * g.1⁻¹ ∈ Ω
    rw [hcomm, mul_inv_cancel_right]
    exact ha
  have hΩA : A ≤ normalizer (Ω : Set H) := by
    intro a ha
    rw [mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      exact ⟨(mem_normalizer_iff.mp (hAP ha) x).mp hx.1, by rw [conj_pow, hx.2]; group⟩
    · intro hx
      refine ⟨(mem_normalizer_iff.mp (hAP ha) x).mpr hx.1, ?_⟩
      have h1 : a * x ^ p * a⁻¹ = 1 := by rw [← conj_pow]; exact hx.2
      calc x ^ p = a⁻¹ * (a * x ^ p * a⁻¹) * a := by group
        _ = a⁻¹ * 1 * a := by rw [h1]
        _ = 1 := by group
  have hΩeqP : Ω = P := (hmin Ω hΩP hΩnorm hΩA).resolve_left hΩne
  exact ⟨hPcomm, fun a ha => (hΩeqP ▸ ha).2⟩

/-- Nonabelian structure of a minimal `x`-invariant `q`-group `Q` with `[Q, x] = Q`. -/
private lemma pqx_nonabelian_Q_structure {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    {Q : Type*} [Group Q] [Finite Q] (hQp : IsPGroup q Q) (hQnonab : ¬ IsMulCommutative Q)
    (cx : MulAut Q) (hcx_r : cx ^ r = 1)
    (hQgen : Subgroup.closure { y : Q | ∃ g : Q, y = cx g * g⁻¹ } = ⊤)
    (hQmin : ∀ Q₁ : Subgroup Q, Q₁ ≠ ⊤ → (∀ g ∈ Q₁, cx g ∈ Q₁) → ∀ g ∈ Q₁, cx g = g) :
    commutator Q ≤ Subgroup.center Q ∧
      (∀ g : Q, cx g = g ↔ g ∈ Subgroup.center Q) ∧
      (∀ g : Q, g⁻¹ * cx g ∈ Subgroup.center Q → g ∈ Subgroup.center Q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hQnil : Group.IsNilpotent Q := hQp.isNilpotent
  -- commutator Q < ⊤ (since Q is finite nilpotent, hence solvable)
  have hcomm_ne_top : commutator Q ≠ ⊤ := by
    intro htop
    have hQne : (⊤ : Subgroup Q) ≠ ⊥ := by
      intro hbot
      apply hQnonab
      refine ⟨⟨fun a b => ?_⟩⟩
      have ha : a = 1 := mem_bot.mp (hbot ▸ mem_top a)
      have hb : b = 1 := mem_bot.mp (hbot ▸ mem_top b)
      rw [ha, hb]
    have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hQne
    rw [← _root_.commutator_def, htop] at hlt
    exact lt_irrefl ⊤ hlt
  have hcomm_inv : ∀ g ∈ commutator Q, cx g ∈ commutator Q := by
    intro g hg
    have hchar : (commutator Q).Characteristic := inferInstance
    have hmap := Subgroup.characteristic_iff_map_eq.mp hchar cx
    rw [← hmap]
    exact Subgroup.mem_map_of_mem cx.toMonoidHom hg
  have hcomm_fix : ∀ g ∈ commutator Q, cx g = g := hQmin _ hcomm_ne_top hcomm_inv
  -- center Q < ⊤ and cx-invariant, so cx fixes center Q
  have hZ_ne_top : Subgroup.center Q ≠ ⊤ := by
    intro htop
    apply hQnonab
    refine ⟨⟨fun a b => ?_⟩⟩
    exact (Subgroup.mem_center_iff.mp (htop ▸ mem_top a) b).symm
  have hZ_inv : ∀ g ∈ Subgroup.center Q, cx g ∈ Subgroup.center Q := by
    intro g hg
    have hchar : (Subgroup.center Q).Characteristic := inferInstance
    have hmap := Subgroup.characteristic_iff_map_eq.mp hchar cx
    rw [← hmap]
    exact Subgroup.mem_map_of_mem cx.toMonoidHom hg
  have hZ_fix : ∀ g ∈ Subgroup.center Q, cx g = g := hQmin _ hZ_ne_top hZ_inv
  -- Fixed subgroup C = { g : Q | cx g = g } contains commutator Q, hence is normal in Q!
  let C : Subgroup Q :=
    { carrier := { g : Q | cx g = g }
      one_mem' := map_one cx
      mul_mem' := fun {a b} ha hb => by change cx (a * b) = a * b; rw [map_mul, ha, hb]
      inv_mem' := fun {a} ha => by change cx a⁻¹ = a⁻¹; rw [map_inv, ha] }
  have hcomm_le_C : commutator Q ≤ C := hcomm_fix
  have hC_norm : C.Normal := by
    constructor
    intro c hc g
    have h1 : g * c * g⁻¹ * c⁻¹ ∈ commutator Q :=
      Subgroup.commutator_mem_commutator (mem_top g) (mem_top c)
    have h2 : g * c * g⁻¹ = (g * c * g⁻¹ * c⁻¹) * c := by group
    rw [h2]
    exact C.mul_mem (hcomm_le_C h1) hc
  -- Every generator cx g * g⁻¹ of Q commutes with every c ∈ C, so C ≤ center Q!
  have hC_le_Z : C ≤ Subgroup.center Q := by
    intro c hc
    rw [Subgroup.mem_center_iff]
    intro y
    have hy : y ∈ Subgroup.closure { z : Q | ∃ g : Q, z = cx g * g⁻¹ } := hQgen ▸ mem_top y
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨g, rfl⟩ := hz
      have hgc : g⁻¹ * c * g ∈ C := hC_norm.conj_mem' c hc g
      have hfix1 : cx (g⁻¹ * c * g) = g⁻¹ * c * g := hgc
      have hfix2 : cx c = c := hc
      have h1 : (cx g * g⁻¹) * c * (cx g * g⁻¹)⁻¹ = c := by
        calc (cx g * g⁻¹) * c * (cx g * g⁻¹)⁻¹
            = cx g * (g⁻¹ * c * g) * (cx g)⁻¹ := by group
          _ = cx g * cx (g⁻¹ * c * g) * (cx g)⁻¹ := by rw [hfix1]
          _ = cx (g * (g⁻¹ * c * g) * g⁻¹) := by simp [map_mul, map_inv]
          _ = cx c := by congr 1; group
          _ = c := hfix2
      calc cx g * g⁻¹ * c = ((cx g * g⁻¹) * c * (cx g * g⁻¹)⁻¹) * (cx g * g⁻¹) := by group
        _ = c * (cx g * g⁻¹) := by rw [h1]
    | one => simp
    | mul a b _ _ ha hb =>
      calc a * b * c = a * (b * c) := by group
        _ = a * (c * b) := by rw [hb]
        _ = (a * c) * b := by group
        _ = (c * a) * b := by rw [ha]
        _ = c * (a * b) := by group
    | inv a _ ha =>
      calc a⁻¹ * c = a⁻¹ * (c * a) * a⁻¹ := by group
        _ = a⁻¹ * (a * c) * a⁻¹ := by rw [ha]
        _ = c * a⁻¹ := by group
  have hC_eq_Z : ∀ g : Q, cx g = g ↔ g ∈ Subgroup.center Q :=
    fun g => ⟨fun h => hC_le_Z h, fun h => hZ_fix g h⟩
  refine ⟨hcomm_le_C.trans hC_le_Z, hC_eq_Z, ?_⟩
  -- Coprime lift on Q mod center Q
  intro g hg
  have hrZ : ¬ r ∣ Nat.card (Subgroup.center Q) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
    intro hd
    have hdq : r ∣ q ^ k := hd.trans (hk ▸ card_subgroup_dvd_card (Subgroup.center Q))
    exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdq)).symm
  obtain ⟨z, hzZ, hfix⟩ := coprime_lift cx hr hcx_r (Subgroup.center Q) hZ_inv hrZ g hg
  have hgzZ : g * z ∈ Subgroup.center Q := (hC_eq_Z (g * z)).mp hfix
  have h1 := (Subgroup.center Q).mul_mem hgzZ ((Subgroup.center Q).inv_mem hzZ)
  simpa [mul_assoc] using h1

/-- Base-change obstruction over `AlgebraicClosure (ZMod p)` for an abstract `ZMod p`-module `V0`. -/
private theorem pqx_linear_obstruction_aux {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hqodd : Odd q)
    (hr : r.Prime) (hrodd : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {H : Type} [Group H] [Finite H]
    (Q : Subgroup H) (x : H) (hxord : orderOf x = r)
    (hQp : IsPGroup q Q) (hQne : Q ≠ ⊥) (hxQ : x ∈ normalizer (Q : Set H))
    (cx : MulAut Q) (hcx_r : cx ^ r = 1) (hcx_apply : ∀ g : Q, (cx g : H) = x * g.1 * x⁻¹)
    (hQmin' : ∀ R : Subgroup Q, R ≠ ⊤ → (∀ g ∈ R, cx g ∈ R) → ∀ g ∈ R, cx g = g)
    (hQgen : Subgroup.closure { y : Q | ∃ u : Q, y = cx u * u⁻¹ } = ⊤)
    {V0 : Type*} [AddCommGroup V0] [Module (ZMod p) V0] [Finite V0] [Nontrivial V0]
    (f : (Q ⊔ Subgroup.zpowers x : Subgroup H) → V0 → V0)
    (hf1 : ∀ v, f 1 v = v) (hfm : ∀ a b v, f (a * b) v = f a (f b v))
    (hfa : ∀ a v v', f a (v + v') = f a v + f a v')
    (hf_faith : ∀ g : Q, (∀ v : V0, f (Subgroup.inclusion le_sup_left g) v = v) → g = 1)
    (hf_fix : ∀ a : V0, f ⟨x, (le_sup_right : Subgroup.zpowers x ≤ Q ⊔ Subgroup.zpowers x) (Subgroup.mem_zpowers x)⟩ a = a → a = 0) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  let actP : (Q ⊔ Subgroup.zpowers x : Subgroup H) →* Module.End (ZMod p) V0 :=
    { toFun := fun g => AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' (f g) (hfa g))
      map_one' := LinearMap.ext hf1
      map_mul' := fun a b => LinearMap.ext (hfm a b) }
  have hactP_faith : ∀ g : Q, actP (Subgroup.inclusion le_sup_left g) = 1 → g = 1 :=
    fun g hg => hf_faith g fun v => LinearMap.congr_fun hg v
  have hactP_fix : ∀ a : V0, actP ⟨x, (le_sup_right : Subgroup.zpowers x ≤ Q ⊔ Subgroup.zpowers x) (Subgroup.mem_zpowers x)⟩ a = a → a = 0 :=
    hf_fix
  have : Module.Finite (ZMod p) V0 := Module.Finite.of_finite
  let K := AlgebraicClosure (ZMod p)
  let V := TensorProduct (ZMod p) K V0
  let bP := Module.Basis.ofVectorSpace (ZMod p) V0
  have : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod p) V0) :=
    Fintype.ofFinite _
  let bV := bP.baseChange K
  have : FiniteDimensional K V := Module.Finite.base_change (ZMod p) K V0
  have : Nontrivial V := by
    have hpos : 0 < Module.finrank (ZMod p) V0 := Module.finrank_pos
    exact Module.finrank_pos_iff.mp (by
      rw [Module.finrank_eq_card_basis bV, ← Module.finrank_eq_card_basis bP]; exact hpos)
  let Γ : Subgroup H := Q ⊔ Subgroup.zpowers x
  let ρΓ : Γ →* Module.End K V :=
    { toFun := fun g => (actP g).baseChange K
      map_one' := by rw [map_one]; exact LinearMap.baseChange_one (ZMod p) V0
      map_mul' := fun g1 g2 => by rw [map_mul]; exact LinearMap.baseChange_mul _ _ }
  let ιQ : Q →* Γ := Subgroup.inclusion le_sup_left
  let xΓ : Γ := ⟨x, (le_sup_right : Subgroup.zpowers x ≤ Γ) (Subgroup.mem_zpowers x)⟩
  let ρV : Q →* Module.End K V := ρΓ.comp ιQ
  let Tx : Module.End K V := ρΓ xΓ
  have hTx_r : Tx ^ r = 1 := by
    rw [← map_pow]
    have hxΓr : xΓ ^ r = 1 := Subtype.ext (by change x ^ r = 1; rw [← hxord, pow_orderOf_eq_one])
    rw [hxΓr, map_one]
  have hTx_conj : ∀ g : Q, Tx * ρV g = ρV (cx g) * Tx := by
    intro g
    change ρΓ xΓ * ρΓ (ιQ g) = ρΓ (ιQ (cx g)) * ρΓ xΓ
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    change x * g.1 = (cx g : H) * x
    rw [hcx_apply g]
    group
  -- Injectivity of a ↦ 1 ⊗ₜ a on V0 via basis bV
  have htmul_inj : Function.Injective (fun a : V0 => TensorProduct.tmul (ZMod p) (1 : K) a) := by
    intro a1 a2 h
    apply bP.repr.injective
    ext i
    have h2 := congrArg (fun v : V => bV.repr v i) h
    simp only [bV, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one] at h2
    exact (algebraMap (ZMod p) K).injective h2
  have hρV_inj : Function.Injective ρV := by
    intro g1 g2 h
    have h1 : ρV (g1 * g2⁻¹) = 1 := by
      calc ρV (g1 * g2⁻¹) = ρV g1 * ρV g2⁻¹ := map_mul ρV g1 g2⁻¹
        _ = ρV g2 * ρV g2⁻¹ := by rw [h]
        _ = ρV (g2 * g2⁻¹) := (map_mul ρV g2 g2⁻¹).symm
        _ = 1 := by rw [mul_inv_cancel, map_one]
    have h2 : actP (ιQ (g1 * g2⁻¹)) = 1 := by
      ext a
      have h3 := congrArg (fun f : Module.End K V => f (TensorProduct.tmul (ZMod p) (1 : K) a)) h1
      change TensorProduct.tmul (ZMod p) (1 : K) (actP (ιQ (g1 * g2⁻¹)) a) =
        TensorProduct.tmul (ZMod p) (1 : K) a at h3
      exact htmul_inj h3
    exact eq_of_mul_inv_eq_one (hactP_faith (g1 * g2⁻¹) h2)
  have hTx_fix : ∀ v : V, Tx v = v → v = 0 := by
    let fP : Module.End (ZMod p) V0 := actP xΓ - 1
    have hfP_inj : Function.Injective fP := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      exact hactP_fix a (sub_eq_zero.mp ha)
    have hfP_bij : Function.Bijective fP := ⟨hfP_inj, Finite.injective_iff_surjective.mp hfP_inj⟩
    let gP : Module.End (ZMod p) V0 := (LinearEquiv.ofBijective fP hfP_bij).symm.toLinearMap
    have hgf : gP * fP = 1 := by
      ext a
      exact (LinearEquiv.ofBijective fP hfP_bij).symm_apply_apply a
    have hfV : fP.baseChange K = Tx - 1 := by
      dsimp only [fP]
      rw [LinearMap.baseChange_sub, LinearMap.baseChange_one]
      rfl
    intro v hv
    have h0 : fP.baseChange K v = 0 := by
      rw [hfV, LinearMap.sub_apply, Module.End.one_apply, hv, sub_self]
    have h1 : (gP.baseChange K * fP.baseChange K) v = v := by
      rw [← LinearMap.baseChange_mul, hgf, LinearMap.baseChange_one, Module.End.one_apply]
    rw [← h1, Module.End.mul_apply, h0, map_zero]
  -- Step C: Split on whether Q is abelian or nonabelian
  by_cases hQab : IsMulCommutative Q
  · have : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot Q).mpr hQne
    have hQgen_char : ∀ χ : Q →* Kˣ, (∀ g : Q, χ (cx g) = χ g) → χ = 1 := by
      intro χ hχ
      apply MonoidHom.ext
      intro g
      have hg : g ∈ Subgroup.closure { y : Q | ∃ u : Q, y = cx u * u⁻¹ } := hQgen ▸ mem_top g
      induction hg using Subgroup.closure_induction with
      | mem z hz =>
        obtain ⟨u, rfl⟩ := hz
        simp [map_mul, map_inv, hχ u]
      | one => exact map_one χ
      | mul a b _ _ ha hb => simp [map_mul, ha, hb]
      | inv a _ ha => simp [map_inv, ha]
    exact case1_obstruction hq hr hpq hQp this (fun a b => hQab.is_comm.comm a b)
      cx hcx_r hQgen_char ρV hρV_inj Tx hTx_r hTx_conj hTx_fix
  · -- Nonabelian Q: use Maschke to find a simple Γ-submodule W ≤ V with [Q, Q] nontrivial on W
    obtain ⟨hcommZ, hCeqZ, hcx_free⟩ := pqx_nonabelian_Q_structure hq hr hqr hQp hQab cx hcx_r hQgen hQmin'
    have hΓ_mul : ∀ u ∈ Q ⊔ Subgroup.zpowers x, ∃ a ∈ Q, ∃ b ∈ Subgroup.zpowers x, a * b = u := by
      intro u hu
      rw [Subgroup.sup_eq_closure] at hu
      induction hu using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with ha | hb
        · exact ⟨y, ha, 1, one_mem _, mul_one y⟩
        · exact ⟨1, one_mem _, y, hb, one_mul y⟩
      | one => exact ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩
      | mul u1 u2 _ _ h1 h2 =>
        obtain ⟨a1, ha1, b1, hb1, rfl⟩ := h1
        obtain ⟨a2, ha2, b2, hb2, rfl⟩ := h2
        have hb1n : b1 ∈ normalizer (Q : Set H) := Subgroup.zpowers_le.mpr hxQ hb1
        have ha2' : b1 * a2 * b1⁻¹ ∈ Q := (mem_normalizer_iff.mp hb1n a2).mp ha2
        refine ⟨a1 * (b1 * a2 * b1⁻¹), Q.mul_mem ha1 ha2', b1 * b2, mul_mem hb1 hb2, ?_⟩
        group
      | inv u _ h1 =>
        obtain ⟨a, ha, b, hb, rfl⟩ := h1
        have hbn : b⁻¹ ∈ normalizer (Q : Set H) := Subgroup.zpowers_le.mpr hxQ (inv_mem hb)
        have ha' : b⁻¹ * a⁻¹ * b ∈ Q := by
          have := (mem_normalizer_iff.mp hbn a⁻¹).mp (Q.inv_mem ha)
          simpa using this
        refine ⟨b⁻¹ * a⁻¹ * b, ha', b⁻¹, inv_mem hb, ?_⟩
        group
    have hΓcard : ¬ p ∣ Nat.card Γ := by
      have hdisj : Disjoint Q (Subgroup.zpowers x) :=
        Subgroup.disjoint_of_coprime_natCard (by
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
          rw [hk, Nat.card_zpowers, hxord]
          exact ((Nat.Prime.coprime_iff_not_dvd hr).mpr (fun hd =>
            hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm)).symm.pow_left k)
      have hcard_eq : Nat.card Γ = Nat.card Q * r := by
        let f : Q × Subgroup.zpowers x → Γ := fun p =>
          ⟨p.1.1 * p.2.1, mul_mem ((le_sup_left : Q ≤ Γ) p.1.2) ((le_sup_right : Subgroup.zpowers x ≤ Γ) p.2.2)⟩
        have hf_bij : Function.Bijective f := by
          constructor
          · intro a b hab
            have h1 : a.1.1 * a.2.1 = b.1.1 * b.2.1 := congrArg Subtype.val hab
            have h2 : b.1.1⁻¹ * a.1.1 = b.2.1 * a.2.1⁻¹ := by
              calc b.1.1⁻¹ * a.1.1 = b.1.1⁻¹ * (a.1.1 * a.2.1) * a.2.1⁻¹ := by group
                _ = b.1.1⁻¹ * (b.1.1 * b.2.1) * a.2.1⁻¹ := by rw [h1]
                _ = b.2.1 * a.2.1⁻¹ := by group
            have hQmem : b.1.1⁻¹ * a.1.1 ∈ Q := Q.mul_mem (Q.inv_mem b.1.2) a.1.2
            have hzmem : b.1.1⁻¹ * a.1.1 ∈ Subgroup.zpowers x := h2 ▸ (Subgroup.zpowers x).mul_mem b.2.2 ((Subgroup.zpowers x).inv_mem a.2.2)
            have hbot : b.1.1⁻¹ * a.1.1 = 1 := mem_bot.mp (hdisj.eq_bot ▸ ⟨hQmem, hzmem⟩)
            exact Prod.ext (Subtype.ext (eq_of_inv_mul_eq_one hbot).symm)
              (Subtype.ext (eq_of_mul_inv_eq_one (h2.symm.trans hbot)).symm)
          · rintro ⟨g, hg⟩
            obtain ⟨a, ha, b, hb, hab⟩ := hΓ_mul g hg
            exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, Subtype.ext hab⟩
        have heq := Nat.card_congr (Equiv.ofBijective f hf_bij)
        rw [Nat.card_prod, Nat.card_zpowers, hxord] at heq
        exact heq.symm
      rw [hcard_eq]
      intro hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
        rw [hk] at h1
        exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1))
      · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h2)
    have hΓne0 : (Nat.card Γ : K) ≠ 0 := by
      intro h0
      exact hΓcard ((CharP.cast_eq_zero_iff K p (Nat.card Γ)).mp h0)
    have : NeZero (Nat.card Γ : K) := ⟨hΓne0⟩
    let φΓ : MonoidAlgebra K Γ →ₐ[K] Module.End K V := MonoidAlgebra.lift K (Module.End K V) Γ ρΓ
    let : Module (MonoidAlgebra K Γ) V := Module.compHom V φΓ.toRingHom
    have hsmulΓ : ∀ (a : MonoidAlgebra K Γ) (v : V), a • v = φΓ a v := fun _ _ => rfl
    have : IsScalarTower K (MonoidAlgebra K Γ) V :=
      ⟨fun c a v => by simp only [hsmulΓ, map_smul]; rfl⟩
    -- Pick a nontrivial element c ∈ commutator Q
    have hcomm_ne : commutator Q ≠ ⊥ := by
      intro hbot
      apply hQab
      refine ⟨⟨fun a b => ?_⟩⟩
      have h1 : a * b * a⁻¹ * b⁻¹ = 1 :=
        mem_bot.mp (hbot ▸ Subgroup.commutator_mem_commutator (mem_top a) (mem_top b))
      calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = 1 * (b * a) := by rw [h1]
        _ = b * a := one_mul _
    obtain ⟨c0, hc0mem, hc0ne1⟩ : ∃ c0 ∈ commutator Q, c0 ≠ 1 := by
      by_contra h; push Not at h
      exact hcomm_ne (eq_bot_iff.mpr h)
    have hρc0_ne1 : ρV c0 ≠ 1 := fun h => hc0ne1 (hρV_inj (h.trans (map_one ρV).symm))
    obtain ⟨v0, hv0⟩ : ∃ v0 : V, ρV c0 v0 ≠ v0 := by
      by_contra h; push Not at h
      exact hρc0_ne1 (LinearMap.ext h)
    -- By Maschke, V = sSup of simple K[Γ]-submodules, so some simple W has ρV c0 nontrivial on W
    have hexW : ∃ W : Submodule (MonoidAlgebra K Γ) V, IsSimpleModule (MonoidAlgebra K Γ) W ∧
        ∃ w ∈ W, ρV c0 w ≠ w := by
      by_contra hall
      push Not at hall
      have htop : sSup { m : Submodule (MonoidAlgebra K Γ) V | IsSimpleModule (MonoidAlgebra K Γ) m } = ⊤ :=
        IsSemisimpleModule.sSup_simples_eq_top (MonoidAlgebra K Γ) V
      have hv0mem : v0 ∈ ⨆ m : { m : Submodule (MonoidAlgebra K Γ) V | IsSimpleModule (MonoidAlgebra K Γ) m }, m.1 := by
        rw [← sSup_eq_iSup', htop]
        exact Submodule.mem_top
      have hfix : ρV c0 v0 = v0 := by
        clear hv0
        induction hv0mem using Submodule.iSup_induction' with
        | mem m w hw => exact hall m.1 m.2 w hw
        | zero => simp
        | add a b _ _ ha hb => rw [map_add, ha, hb]
      exact hv0 hfix
    obtain ⟨W, hWsimp, w0, hw0W, hw0ne⟩ := hexW
    let WK : Submodule K V := W.restrictScalars K
    have : Nontrivial WK := by
      refine nontrivial_iff.mpr ⟨⟨w0, hw0W⟩, 0, fun h => hw0ne ?_⟩
      have hw00 : w0 = 0 := congrArg Subtype.val h
      rw [hw00, map_zero]
    have hW_inv_Γ : ∀ g : Γ, ∀ w ∈ WK, ρΓ g w ∈ WK := by
      intro g w hw
      have h1 : MonoidAlgebra.single g (1 : K) • w ∈ W := W.smul_mem _ hw
      have h2 : φΓ (MonoidAlgebra.single g (1 : K)) = ρΓ g := by simp [φΓ, MonoidAlgebra.lift_single]
      simpa [WK, hsmulΓ, h2] using h1
    let ρW : Q →* Module.End K WK :=
      { toFun := fun g => (ρV g).restrict (hW_inv_Γ (ιQ g))
        map_one' := by ext w; simp
        map_mul' := fun a b => by ext w; simp }
    let TxW : Module.End K WK := Tx.restrict (hW_inv_Γ xΓ)
    have hTxW_r : TxW ^ r = 1 := by
      ext w
      have hpow : ∀ k : ℕ, ((TxW ^ k) w : V) = (Tx ^ k) w.1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          change Tx ((TxW ^ k) w : V) = Tx ((Tx ^ k) w.1)
          rw [ih]
      change ((TxW ^ r) w : V) = w.1
      rw [hpow r, hTx_r]; rfl
    have hTxW_conj : ∀ g : Q, TxW * ρW g = ρW (cx g) * TxW := by
      intro g; ext w
      exact congrArg (fun f : Module.End K V => f w.1) (hTx_conj g)
    have hTxW_fix : ∀ w : WK, TxW w = w → w = 0 := fun w hw =>
      Subtype.ext (hTx_fix w.1 (congrArg Subtype.val hw))
    have hWK_simple : ∀ S : Submodule K WK, (∀ g : Q, ∀ v ∈ S, ρW g v ∈ S) →
        (∀ v ∈ S, TxW v ∈ S) → S = ⊥ ∨ S = ⊤ := by
      intro S hSQ hSTx
      -- Lift S to a MonoidAlgebra K Γ-submodule of W
      let SV : Submodule K V := S.map WK.subtype
      have hSV_Γ : ∀ g : Γ, ∀ v ∈ SV, ρΓ g v ∈ SV := by
        have hnat : ∀ m : ℕ, ∀ v ∈ SV, ρΓ ⟨x ^ m, (le_sup_right : Subgroup.zpowers x ≤ Γ) ⟨(m : ℤ), zpow_natCast x m⟩⟩ v ∈ SV := by
          intro m
          induction m with
          | zero =>
            intro v hv
            have h1 : (⟨x ^ 0, (le_sup_right : Subgroup.zpowers x ≤ Γ) ⟨(0 : ℤ), zpow_natCast x 0⟩⟩ : Γ) = 1 :=
              Subtype.ext (pow_zero x)
            rw [h1, map_one]
            exact hv
          | succ m ih =>
            intro v hv
            have h1 : (⟨x ^ (m + 1), (le_sup_right : Subgroup.zpowers x ≤ Γ) ⟨((m + 1 : ℕ) : ℤ), zpow_natCast x (m + 1)⟩⟩ : Γ) =
                xΓ * ⟨x ^ m, (le_sup_right : Subgroup.zpowers x ≤ Γ) ⟨(m : ℤ), zpow_natCast x m⟩⟩ := Subtype.ext (pow_succ' x m)
            rw [h1, map_mul, Module.End.mul_apply]
            obtain ⟨u, huS, hvu⟩ := ih v hv
            rw [← hvu]
            exact ⟨TxW u, hSTx u huS, rfl⟩
        have hzpow : ∀ k : ℤ, ∀ v ∈ SV, ρΓ ⟨x ^ k, (le_sup_right : Subgroup.zpowers x ≤ Γ) ⟨k, rfl⟩⟩ v ∈ SV := by
          intro k
          cases k with
          | ofNat m =>
            have heq : (⟨x ^ Int.ofNat m, (le_sup_right : Subgroup.zpowers x ≤ Γ) ⟨Int.ofNat m, rfl⟩⟩ : Γ) =
                ⟨x ^ m, (le_sup_right : Subgroup.zpowers x ≤ Γ) ⟨(m : ℤ), zpow_natCast x m⟩⟩ :=
              Subtype.ext (zpow_natCast x m)
            rw [heq]
            exact hnat m
          | negSucc m =>
            have hpow_neg : (⟨x ^ Int.negSucc m, (le_sup_right : Subgroup.zpowers x ≤ Γ) ⟨Int.negSucc m, rfl⟩⟩ : Γ) =
                ⟨x ^ ((m + 1) * (r - 1)), (le_sup_right : Subgroup.zpowers x ≤ Γ)
                  ⟨(((m + 1) * (r - 1) : ℕ) : ℤ), zpow_natCast x ((m + 1) * (r - 1))⟩⟩ := by
              apply Subtype.ext
              change x ^ Int.negSucc m = x ^ ((m + 1) * (r - 1))
              rw [zpow_negSucc, ← inv_pow, mul_comm, pow_mul]
              have hxr : x ^ (r - 1) * x = 1 := by
                rw [← pow_succ, show r - 1 + 1 = r by have := hr.pos; omega, ← hxord, pow_orderOf_eq_one]
              rw [eq_inv_of_mul_eq_one_left hxr]
            rw [hpow_neg]
            exact hnat ((m + 1) * (r - 1))
        intro g v hv
        obtain ⟨a, ha, b, hb, hab⟩ := hΓ_mul g.1 g.2
        obtain ⟨k, rfl⟩ := hb
        have hg_eq : g = ιQ ⟨a, ha⟩ * ⟨x ^ k, (le_sup_right : Subgroup.zpowers x ≤ Γ) ⟨k, rfl⟩⟩ :=
          Subtype.ext hab.symm
        rw [hg_eq, map_mul, Module.End.mul_apply]
        obtain ⟨u, huS, hvu⟩ := hzpow k v hv
        rw [← hvu]
        exact ⟨ρW ⟨a, ha⟩ u, hSQ ⟨a, ha⟩ u huS, rfl⟩
      let SΓ : Submodule (MonoidAlgebra K Γ) W :=
        { carrier := { w : W | (w : V) ∈ SV }
          add_mem' := fun ha hb => SV.add_mem ha hb
          zero_mem' := SV.zero_mem
          smul_mem' := fun a {w} hw => by
            change φΓ a w.1 ∈ SV
            refine MonoidAlgebra.induction_linear a (by simp)
              (fun f g hf hg => by rw [map_add, LinearMap.add_apply]; exact SV.add_mem hf hg)
              (fun g c => ?_)
            rw [MonoidAlgebra.lift_single, LinearMap.smul_apply]
            exact SV.smul_mem c (hSV_Γ g w.1 hw) }
      rcases (isSimpleModule_iff _ _).mp hWsimp |>.eq_bot_or_eq_top SΓ with hbot | htop
      · left
        rw [Submodule.eq_bot_iff]
        intro u hu
        have huSΓ : (⟨u.1, u.2⟩ : W) ∈ SΓ := ⟨u, hu, rfl⟩
        have h0 : (⟨u.1, u.2⟩ : W) = 0 := (Submodule.mem_bot _).mp (hbot ▸ huSΓ)
        exact Subtype.ext (congrArg Subtype.val h0)
      · right
        rw [eq_top_iff]
        intro u _
        have huSΓ : (⟨u.1, u.2⟩ : W) ∈ SΓ := htop ▸ Submodule.mem_top
        obtain ⟨u', hu'S, hu'eq⟩ := huSΓ
        have : u' = u := Subtype.ext hu'eq
        exact this ▸ hu'S
    -- Quotient Q by N0 := ρW.ker
    let N0 : Subgroup Q := ρW.ker
    have hN0_norm : N0.Normal := inferInstance
    have hN0_inv : ∀ g ∈ N0, cx g ∈ N0 := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      have h1 := hTxW_conj g
      rw [hg, mul_one] at h1
      have hTxW_mul : TxW * TxW ^ (r - 1) = 1 := by
        rw [← pow_succ', show r - 1 + 1 = r by have := hr.pos; omega, hTxW_r]
      calc ρW (cx g) = ρW (cx g) * (TxW * TxW ^ (r - 1)) := by rw [hTxW_mul, mul_one]
        _ = (ρW (cx g) * TxW) * TxW ^ (r - 1) := by rw [mul_assoc]
        _ = TxW * TxW ^ (r - 1) := by rw [← h1]
        _ = 1 := hTxW_mul
    have hc0_not_N0 : c0 ∉ N0 := by
      intro hc0ker
      have h1 := congrArg (fun f : Module.End K WK => (f ⟨w0, hw0W⟩).1) (MonoidHom.mem_ker.mp hc0ker)
      exact hw0ne h1
    have hN0_ne_top : N0 ≠ ⊤ := fun h => hc0_not_N0 (h ▸ mem_top c0)
    have hN0_le_Z : N0 ≤ Subgroup.center Q := fun g hg => (hCeqZ g).mp (hQmin' N0 hN0_ne_top hN0_inv g hg)
    let Qbar := Q ⧸ N0
    let π0 := QuotientGroup.mk' N0
    have hQbar_p : IsPGroup q Qbar := hQp.to_quotient N0
    have hQbar_nonab : ¬ IsMulCommutative Qbar := by
      intro hcomm
      have hle : commutator Q ≤ N0 := by
        change ⁅(⊤ : Subgroup Q), ⊤⁆ ≤ N0
        rw [Subgroup.commutator_le]
        intro a _ b _
        apply (QuotientGroup.eq_one_iff _).mp
        change π0 (a * b * a⁻¹ * b⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [hcomm.is_comm.comm (π0 a) (π0 b)]; group
      exact hc0_not_N0 (hle hc0mem)
    -- Center of Qbar is the image of center Q
    have hZbar_eq : (Subgroup.center Qbar).comap π0 = Subgroup.center Q := by
      refine le_antisymm ?_ ?_
      · let HZ : Subgroup Q := (Subgroup.center Qbar).comap π0
        have hHZ_ne_top : HZ ≠ ⊤ := by
          intro htop
          apply hQbar_nonab
          refine ⟨⟨fun a b => ?_⟩⟩
          obtain ⟨a', rfl⟩ := QuotientGroup.mk'_surjective N0 a
          have ha' : a' ∈ HZ := htop ▸ mem_top a'
          exact (Subgroup.mem_center_iff.mp ha' b).symm
        have hHZ_inv : ∀ g ∈ HZ, cx g ∈ HZ := by
          intro g hg
          change π0 (cx g) ∈ Subgroup.center Qbar
          rw [Subgroup.mem_center_iff]
          intro y
          obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N0 y
          have h1 : π0 (cx⁻¹ u) * π0 g = π0 g * π0 (cx⁻¹ u) := Subgroup.mem_center_iff.mp hg (π0 (cx⁻¹ u))
          have h2 : (cx⁻¹ u) * g * (cx⁻¹ u)⁻¹ * g⁻¹ ∈ N0 := (QuotientGroup.eq_one_iff _).mp (by
            change π0 ((cx⁻¹ u) * g * (cx⁻¹ u)⁻¹ * g⁻¹) = 1
            simp only [map_mul, map_inv]; rw [h1]; group)
          have h3 : u * cx g * u⁻¹ * (cx g)⁻¹ ∈ N0 := by
            have h4 := hN0_inv _ h2
            simpa [map_mul, map_inv] using h4
          have h5 : π0 (u * cx g * u⁻¹ * (cx g)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr h3
          simp only [map_mul, map_inv] at h5
          calc π0 u * π0 (cx g) = (π0 u * π0 (cx g) * (π0 u)⁻¹ * (π0 (cx g))⁻¹) * (π0 (cx g) * π0 u) := by group
            _ = 1 * (π0 (cx g) * π0 u) := by rw [h5]
            _ = π0 (cx g) * π0 u := one_mul _
        exact fun g hg => (hCeqZ g).mp (hQmin' HZ hHZ_ne_top hHZ_inv g hg)
      · intro z hz
        change π0 z ∈ Subgroup.center Qbar
        rw [Subgroup.mem_center_iff]
        intro y
        obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective N0 y
        rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz u]
    have hcommZbar : commutator Qbar ≤ Subgroup.center Qbar := by
      change ⁅(⊤ : Subgroup Qbar), ⊤⁆ ≤ Subgroup.center Qbar
      rw [Subgroup.commutator_le]
      intro a _ b _
      obtain ⟨a', rfl⟩ := QuotientGroup.mk'_surjective N0 a
      obtain ⟨b', rfl⟩ := QuotientGroup.mk'_surjective N0 b
      have h1 : a' * b' * a'⁻¹ * b'⁻¹ ∈ Subgroup.center Q :=
        hcommZ (Subgroup.commutator_mem_commutator (mem_top a') (mem_top b'))
      have h2 : π0 (a' * b' * a'⁻¹ * b'⁻¹) ∈ Subgroup.center Qbar := by
        rw [← hZbar_eq] at h1; exact h1
      rw [commutatorElement_def]
      change π0 a' * π0 b' * (π0 a')⁻¹ * (π0 b')⁻¹ ∈ Subgroup.center Qbar
      simpa only [map_mul, map_inv] using h2
    -- Descend cx and ρW to Qbar
    have hcx_N0_map : N0 ≤ N0.comap cx.toMonoidHom := fun z hz => hN0_inv z hz
    have hmap_mk0 : ∀ g : Q, QuotientGroup.map N0 N0 cx.toMonoidHom hcx_N0_map (π0 g) = π0 (cx g) :=
      fun _ => rfl
    let cxbar : MulAut Qbar :=
      MulEquiv.ofBijective (QuotientGroup.map N0 N0 cx.toMonoidHom hcx_N0_map)
        (by
          constructor
          · intro a b hab
            obtain ⟨a', rfl⟩ := QuotientGroup.mk'_surjective N0 a
            obtain ⟨b', rfl⟩ := QuotientGroup.mk'_surjective N0 b
            rw [hmap_mk0, hmap_mk0] at hab
            have h1 : cx (a'⁻¹ * b') ∈ N0 := (QuotientGroup.eq_one_iff _).mp (by
              change π0 (cx (a'⁻¹ * b')) = 1
              simp only [map_mul, map_inv]
              rw [hab]; simp)
            have h2 : cx (a'⁻¹ * b') = a'⁻¹ * b' := cx.injective (hQmin' N0 hN0_ne_top hN0_inv _ h1)
            have h3 : a'⁻¹ * b' ∈ N0 := h2 ▸ h1
            exact QuotientGroup.eq.mpr h3
          · intro b
            obtain ⟨b', rfl⟩ := QuotientGroup.mk'_surjective N0 b
            exact ⟨π0 (cx⁻¹ b'), by rw [hmap_mk0]; simp; rfl⟩)
    have hcxbar_mk : ∀ g : Q, cxbar (π0 g) = π0 (cx g) := fun _ => rfl
    have hcxbar_r : cxbar ^ r = 1 := by
      apply MulEquiv.ext
      intro a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N0 a
      have hpow : ∀ k : ℕ, (cxbar ^ k) (π0 g) = π0 ((cx ^ k) g) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih, hcxbar_mk]
      rw [hpow r, hcx_r]; rfl
    have hcxbar_Z : ∀ z ∈ Subgroup.center Qbar, cxbar z = z := by
      intro z hz
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N0 z
      have hgZ : g ∈ Subgroup.center Q := hZbar_eq ▸ hz
      rw [hcxbar_mk, (hCeqZ g).mpr hgZ]
    have hcxbar_free : ∀ g : Qbar, g⁻¹ * cxbar g ∈ Subgroup.center Qbar → g ∈ Subgroup.center Qbar := by
      intro g hg
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N0 g
      have h1 : π0 (a⁻¹ * cx a) ∈ Subgroup.center Qbar := by
        rw [map_mul, map_inv, ← hcxbar_mk]
        exact hg
      have h2 : a⁻¹ * cx a ∈ Subgroup.center Q := hZbar_eq ▸ h1
      have h3 : a ∈ Subgroup.center Q := hcx_free a h2
      rw [← hZbar_eq] at h3; exact h3
    let ρWbar : Qbar →* Module.End K WK := QuotientGroup.lift N0 ρW (fun g hg => hg)
    have hρWbar_mk : ∀ g : Q, ρWbar (π0 g) = ρW g := fun _ => rfl
    have hρWbar_inj : Function.Injective ρWbar := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro a ha
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N0 a
      have hg : g ∈ N0 := by
        change ρW g = 1
        rw [← hρWbar_mk]
        exact MonoidHom.mem_ker.mp ha
      exact mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hg)
    have hTxW_conj_bar : ∀ g : Qbar, TxW * ρWbar g = ρWbar (cxbar g) * TxW := by
      intro g
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N0 g
      rw [hρWbar_mk, hcxbar_mk, hρWbar_mk]
      exact hTxW_conj a
    have hWK_simple_bar : ∀ S : Submodule K WK, (∀ g : Qbar, ∀ v ∈ S, ρWbar g v ∈ S) →
        (∀ v ∈ S, TxW v ∈ S) → S = ⊥ ∨ S = ⊤ := fun S hSQ hSTx =>
      hWK_simple S (fun g v hv => hρWbar_mk g ▸ hSQ (π0 g) v hv) hSTx
    exact case2_obstruction (K := K) (W := WK) hq hqodd hr hrodd hpr hQbar_p hQbar_nonab hcommZbar
      cxbar hcxbar_r hcxbar_Z hcxbar_free ρWbar hρWbar_inj TxW hTxW_r hTxW_conj_bar
      hWK_simple_bar hTxW_fix

/-- Linear algebra bridge for a minimal `(P, Q, x)` counterexample: base-changes `Additive P` to
`AlgebraicClosure (ZMod p)` and discharges both abelian and nonabelian `Q`. -/
private theorem pqx_linear_obstruction {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hqodd : Odd q)
    (hr : r.Prime) (hrodd : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {H : Type} [Group H] [Finite H]
    (P Q : Subgroup H) (x : H) (hxord : orderOf x = r)
    (hPne : P ≠ ⊥) (hPcomm : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hPexp : ∀ a ∈ P, a ^ p = 1)
    (hQp : IsPGroup q Q) (hQne : Q ≠ ⊥)
    (hQP : Q ≤ normalizer (P : Set H)) (hxP : x ∈ normalizer (P : Set H))
    (hxQ : x ∈ normalizer (Q : Set H))
    (hPfix : ∀ a ∈ P, x * a = a * x → a = 1)
    (hQfaith : Q ⊓ centralizer (P : Set H) = ⊥)
    (hQmin : ∀ Q₁ : Subgroup H, Q₁ < Q → x ∈ normalizer (Q₁ : Set H) → ∀ y ∈ Q₁, x * y = y * x)
    (hQnt : ∃ y ∈ Q, x * y ≠ y * x) : False := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  -- Step A: Conjugation automorphism cx of Q and generation Q = [Q, x]
  let cx : MulAut Q :=
    { toFun := fun g => ⟨x * g.1 * x⁻¹, (mem_normalizer_iff.mp hxQ g.1).mp g.2⟩
      invFun := fun g => ⟨x⁻¹ * g.1 * x, by
        have h1 := (mem_normalizer_iff.mp hxQ (x⁻¹ * g.1 * x)).mpr (by simp [mul_assoc, g.2])
        exact h1⟩
      left_inv := fun g => Subtype.ext (by group)
      right_inv := fun g => Subtype.ext (by group)
      map_mul' := fun a b => Subtype.ext (by
        change x * (a.1 * b.1) * x⁻¹ = (x * a.1 * x⁻¹) * (x * b.1 * x⁻¹); group) }
  have hcx_pow : ∀ (k : ℕ) (g : Q), ((cx ^ k) g : H) = x ^ k * g.1 * (x ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [pow_succ', MulAut.mul_apply]
      change x * ((cx ^ k) g : H) * x⁻¹ = _
      rw [ih, pow_succ']; group
  have hcx_r : cx ^ r = 1 := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    rw [hcx_pow r g, ← hxord, pow_orderOf_eq_one]; simp
  have hQmin' : ∀ Q₁ : Subgroup Q, Q₁ ≠ ⊤ → (∀ g ∈ Q₁, cx g ∈ Q₁) → ∀ g ∈ Q₁, cx g = g := by
    intro Q₁ hne hinv g hg
    let Q₁H : Subgroup H := Q₁.map Q.subtype
    have hlt : Q₁H < Q := by
      refine lt_of_le_of_ne (Subgroup.map_subtype_le Q₁) fun heq => hne ?_
      rw [eq_top_iff]
      intro y _
      have hy1 : y.1 ∈ Q₁H := heq.symm ▸ y.2
      obtain ⟨z, hz, hzy⟩ := hy1
      exact (Subtype.ext hzy) ▸ hz
    have hxQ₁H : x ∈ normalizer (Q₁H : Set H) := by
      rw [mem_normalizer_iff]
      intro h
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨cx z, hinv z hz, rfl⟩
      · intro hxmem
        have h1 : ∀ k : ℕ, x ^ k * h * (x ^ k)⁻¹ ∈ Q₁H → h ∈ Q₁H := fun k hk => by
          exact (by
            have : ∀ m : ℕ, ∀ u ∈ Q₁H, x ^ m * u * (x ^ m)⁻¹ ∈ Q₁H := by
              intro m
              induction m with
              | zero => intro u hu; simpa using hu
              | succ m ih =>
                intro u hu
                obtain ⟨z, hz, hzu⟩ := ih u hu
                have heq : x ^ (m + 1) * u * (x ^ (m + 1))⁻¹ = x * (x ^ m * u * (x ^ m)⁻¹) * x⁻¹ := by
                  rw [pow_succ']; group
                rw [heq, ← hzu]
                exact ⟨cx z, hinv z hz, rfl⟩
            have hpow := this (r - 1) (x * h * x⁻¹) hxmem
            have heq : x ^ (r - 1) * (x * h * x⁻¹) * (x ^ (r - 1))⁻¹ = h := by
              have hxr : x ^ (r - 1) * x = 1 := by
                rw [← pow_succ, show r - 1 + 1 = r by have := hr.pos; omega, ← hxord, pow_orderOf_eq_one]
              calc x ^ (r - 1) * (x * h * x⁻¹) * (x ^ (r - 1))⁻¹
                  = (x ^ (r - 1) * x) * h * (x ^ (r - 1) * x)⁻¹ := by group
                _ = 1 * h * 1⁻¹ := by rw [hxr]
                _ = h := by group
            rwa [heq] at hpow)
        exact h1 1 (by simpa using hxmem)
    have hcomm := hQmin Q₁H hlt hxQ₁H g.1 ⟨g, hg, rfl⟩
    apply Subtype.ext
    change x * g.1 * x⁻¹ = g.1
    rw [hcomm]; group
  have hQgen : Subgroup.closure { y : Q | ∃ g : Q, y = cx g * g⁻¹ } = ⊤ := by
    set L : Subgroup Q := Subgroup.closure { y : Q | ∃ g : Q, y = cx g * g⁻¹ }
    by_contra hne
    have hLinv : ∀ g ∈ L, cx g ∈ L := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem z hz =>
        obtain ⟨u, rfl⟩ := hz
        have h1 : cx (cx u * u⁻¹) = cx (cx u) * (cx u)⁻¹ := by simp [map_mul, map_inv]
        rw [h1]
        exact Subgroup.subset_closure ⟨cx u, rfl⟩
      | one => rw [map_one]; exact L.one_mem
      | mul a b _ _ ha hb => rw [map_mul]; exact L.mul_mem ha hb
      | inv a _ ha => rw [map_inv]; exact L.inv_mem ha
    have hLfix : ∀ g ∈ L, cx g = g := hQmin' L hne hLinv
    have hrL : ¬ r ∣ Nat.card L := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
      intro hd
      have hdq : r ∣ q ^ k := hd.trans (hk ▸ card_subgroup_dvd_card L)
      exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hdq)).symm
    obtain ⟨y, hyQ, hxy⟩ := hQnt
    have hmem : (⟨y, hyQ⟩ : Q)⁻¹ * cx ⟨y, hyQ⟩ ∈ L := by
      have h1 : cx (⟨y, hyQ⟩ : Q)⁻¹ * ((⟨y, hyQ⟩ : Q)⁻¹)⁻¹ ∈ L :=
        Subgroup.subset_closure ⟨⟨y, hyQ⟩⁻¹, rfl⟩
      have h2 := L.inv_mem h1
      have heq : (cx (⟨y, hyQ⟩ : Q)⁻¹ * ((⟨y, hyQ⟩ : Q)⁻¹)⁻¹)⁻¹ = (⟨y, hyQ⟩ : Q)⁻¹ * cx ⟨y, hyQ⟩ := by
        rw [map_inv]; group
      rwa [heq] at h2
    obtain ⟨l, hlL, hfix⟩ := coprime_lift cx hr hcx_r L hLinv hrL ⟨y, hyQ⟩ hmem
    rw [map_mul, hLfix l hlL] at hfix
    have hyfix : cx ⟨y, hyQ⟩ = ⟨y, hyQ⟩ := mul_right_cancel hfix
    have h1 : x * y * x⁻¹ = y := congrArg Subtype.val hyfix
    exact hxy (mul_inv_eq_iff_eq_mul.mp h1)
  -- Step B: Build ZMod p vector space Additive P and delegate to pqx_linear_obstruction_aux
  let : CommGroup P := { (inferInstance : Group P) with mul_comm := fun a b => Subtype.ext (hPcomm a a.2 b b.2) }
  let : Module (ZMod p) (Additive P) :=
    AddCommGroup.zmodModule (fun a => Additive.toMul.injective (Subtype.ext (hPexp _ (Additive.toMul a).2)))
  have : Nontrivial (Additive P) := by
    have : Nontrivial P := (Subgroup.nontrivial_iff_ne_bot P).mpr hPne
    exact Additive.toMul.nontrivial
  let Γ : Subgroup H := Q ⊔ Subgroup.zpowers x
  have hΓP : Γ ≤ normalizer (P : Set H) := sup_le hQP (Subgroup.zpowers_le.mpr hxP)
  let actP_fn : Γ → Additive P → Additive P := fun g a =>
    Additive.ofMul ⟨g.1 * (Additive.toMul a : P).1 * g.1⁻¹,
      (mem_normalizer_iff.mp (hΓP g.2) _).mp (Additive.toMul a).2⟩
  exact pqx_linear_obstruction_aux hp hq hqodd hr hrodd hpq hpr hqr Q x hxord hQp hQne hxQ
    cx hcx_r (fun _ => rfl) hQmin' hQgen (V0 := Additive P) actP_fn
    (fun a => Additive.toMul.injective (Subtype.ext (by
      change (1 : Γ).1 * (Additive.toMul a : P).1 * (1 : Γ).1⁻¹ = (Additive.toMul a : P).1; simp)))
    (fun g1 g2 a => Additive.toMul.injective (Subtype.ext (by
      change (g1 * g2).1 * (Additive.toMul a : P).1 * (g1 * g2).1⁻¹ =
        g1.1 * (g2.1 * (Additive.toMul a : P).1 * g2.1⁻¹) * g1.1⁻¹
      simp only [Subgroup.coe_mul]; group)))
    (fun g a b => Additive.toMul.injective (Subtype.ext (by
      change g.1 * ((Additive.toMul a : P).1 * (Additive.toMul b : P).1) * g.1⁻¹ =
        g.1 * (Additive.toMul a : P).1 * g.1⁻¹ * (g.1 * (Additive.toMul b : P).1 * g.1⁻¹)
      group)))
    (fun g hg => Subtype.ext (mem_bot.mp (hQfaith ▸ ⟨g.2, mem_centralizer_iff.mpr fun a ha => by
      have h2 := congrArg (fun z : Additive P => ((Additive.toMul z : P) : H)) (hg (Additive.ofMul ⟨a, ha⟩))
      exact (mul_inv_eq_iff_eq_mul.mp h2).symm⟩)))
    (fun a ha => Additive.toMul.injective (Subtype.ext (by
      have h2 := congrArg (fun z : Additive P => ((Additive.toMul z : P) : H)) ha
      exact hPfix _ (Additive.toMul a).2 (mul_inv_eq_iff_eq_mul.mp h2))))

/-- Main `(P, Q, x)` theorem: if distinct odd primes `p, q, r` have a `p`-group `P`, a `q`-group `Q`,
and an element `x` of order `r` normalizing `P` and `Q` with `Q ≤ N(P)` and `C_P(x) = 1`, then
`[Q, x]` centralizes `P`. -/
private theorem pqx_theorem {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hqodd : Odd q)
    (hr : r.Prime) (hrodd : Odd r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∀ (n : ℕ) (H : Type) [Group H] [Finite H] (P Q : Subgroup H) (x : H),
      Nat.card P + Nat.card Q = n →
      IsPGroup p P → IsPGroup q Q → orderOf x = r →
      Q ≤ normalizer (P : Set H) → x ∈ normalizer (P : Set H) → x ∈ normalizer (Q : Set H) →
      (∀ a ∈ P, x * a = a * x → a = 1) →
      ∀ y ∈ Q, ∀ a ∈ P, (x * y * x⁻¹ * y⁻¹) * a = a * (x * y * x⁻¹ * y⁻¹) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H _ _ P Q x hcard hPp hQp hxord hQP hxP hxQ hPfix
    by_contra hnot
    push Not at hnot
    obtain ⟨y0, hy0Q, a0, ha0P, hne0⟩ := hnot
    have hPne : P ≠ ⊥ := by
      intro hbot
      have ha01 : a0 = 1 := mem_bot.mp (hbot ▸ ha0P)
      rw [ha01, mul_one, one_mul] at hne0
      exact hne0 rfl
    have hQnt : ∃ y ∈ Q, x * y ≠ y * x := by
      refine ⟨y0, hy0Q, fun h => hne0 ?_⟩
      have h1 : x * y0 * x⁻¹ * y0⁻¹ = 1 := by rw [h]; group
      rw [h1, one_mul, mul_one]
    have hQne : Q ≠ ⊥ := by
      intro hbot
      have hy01 : y0 = 1 := mem_bot.mp (hbot ▸ hy0Q)
      rw [hy01, mul_one, inv_one, mul_one, mul_inv_cancel, one_mul, mul_one] at hne0
      exact hne0 rfl
    -- Helper: normalizer subgroup A = Q ⊔ zpowers x
    let A : Subgroup H := Q ⊔ Subgroup.zpowers x
    have hAP : A ≤ normalizer (P : Set H) := sup_le hQP (Subgroup.zpowers_le.mpr hxP)
    let H0 : Subgroup H := P ⊔ A
    have hPH0 : P ≤ H0 := le_sup_left
    have hQH0 : Q ≤ H0 := le_sup_left.trans le_sup_right
    have hxH0 : x ∈ H0 := Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
    -- Helper for strict subgroup cardinality
    have hlt_card : ∀ {K L : Subgroup H}, K < L → Nat.card K < Nat.card L := by
      intro K L hKL
      have hdvd : Nat.card K ∣ Nat.card L := card_dvd_of_le hKL.le
      have hle : Nat.card K ≤ Nat.card L := Nat.le_of_dvd Nat.card_pos hdvd
      refine lt_of_le_of_ne hle fun heq => hKL.ne ?_
      classical
      have : Fintype H := Fintype.ofFinite H
      have : Fintype K := Fintype.ofFinite K
      have : Fintype L := Fintype.ofFinite L
      have hsub : (K : Set H).toFinset ⊆ (L : Set H).toFinset := fun z hz => by
        simp only [Set.mem_toFinset, SetLike.mem_coe] at hz ⊢; exact hKL.le hz
      have hcle : (L : Set H).toFinset.card ≤ (K : Set H).toFinset.card := by
        rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
        exact heq.ge
      have hfeq := Finset.eq_of_subset_of_card_le hsub hcle
      ext z
      simpa only [Set.mem_toFinset, SetLike.mem_coe] using Finset.ext_iff.mp hfeq z
    -- Step 1: P has no proper nontrivial A-invariant normal subgroup
    have hPmin : ∀ P₁ : Subgroup H, P₁ ≤ P → (P₁.subgroupOf P).Normal → A ≤ normalizer (P₁ : Set H) →
        P₁ = ⊥ ∨ P₁ = P := by
      intro P₁ hP₁P hP₁norm hP₁A
      by_cases hbot : P₁ = ⊥
      · exact Or.inl hbot
      by_cases htop : P₁ = P
      · exact Or.inr htop
      exfalso
      have hP₁lt : P₁ < P := lt_of_le_of_ne hP₁P htop
      have hP₁card : Nat.card P₁ < Nat.card P := hlt_card hP₁lt
      have hP₁p : IsPGroup p P₁ := isPGroup_of_le hPp hP₁P
      -- By IH on (P₁, Q, x), [Q, x] centralizes P₁
      have hcentP₁ : ∀ y ∈ Q, ∀ a ∈ P₁, (x * y * x⁻¹ * y⁻¹) * a = a * (x * y * x⁻¹ * y⁻¹) :=
        ih (Nat.card P₁ + Nat.card Q) (by omega) H P₁ Q x rfl hP₁p hQp hxord
          (le_sup_left.trans hP₁A) (hP₁A (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))) hxQ
          (fun a ha => hPfix a (hP₁P ha))
      -- Quotient H0 by P₁0 := P₁.subgroupOf H0
      let P₁0 : Subgroup H0 := P₁.subgroupOf H0
      have hP₁0_norm : P₁0.Normal := by
        have hH0norm : H0 ≤ normalizer (P₁ : Set H) := by
          refine sup_le ?_ hP₁A
          intro g hg
          rw [mem_normalizer_iff]
          intro z
          constructor
          · intro hz
            have h1 := hP₁norm.conj_mem ⟨z, hP₁P hz⟩ hz ⟨g, hg⟩
            exact h1
          · intro hz
            have hgz : g * z * g⁻¹ ∈ P := hP₁P hz
            have hzP : z ∈ P := by
              have h1 : g⁻¹ * (g * z * g⁻¹) * g ∈ P := P.mul_mem (P.mul_mem (P.inv_mem hg) hgz) hg
              simpa [mul_assoc] using h1
            have h1 := hP₁norm.conj_mem' ⟨g * z * g⁻¹, hgz⟩ hz ⟨g, hg⟩
            change g⁻¹ * (g * z * g⁻¹) * g ∈ P₁ at h1
            simpa [mul_assoc] using h1
        constructor
        intro a ha g
        exact (mem_normalizer_iff.mp (hH0norm g.2) a.1).mp ha
      let π := QuotientGroup.mk' P₁0
      let P0 : Subgroup H0 := P.subgroupOf H0
      let Q0 : Subgroup H0 := Q.subgroupOf H0
      let x0 : H0 := ⟨x, hxH0⟩
      let Pbar : Subgroup (H0 ⧸ P₁0) := P0.map π
      let Qbar : Subgroup (H0 ⧸ P₁0) := Q0.map π
      let xbar : H0 ⧸ P₁0 := π x0
      have hP0card : Nat.card P0 = Nat.card P :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH0).toEquiv
      have hQ0card : Nat.card Q0 = Nat.card Q :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQH0).toEquiv
      have hP₁0card : Nat.card P₁0 = Nat.card P₁ :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hP₁P.trans hPH0)).toEquiv
      have hPbar_lt : Nat.card Pbar < Nat.card P := by
        let φ : P0 →* Pbar :=
          { toFun := fun a => ⟨π a.1, Subgroup.mem_map_of_mem π a.2⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
        have hφ_surj : Function.Surjective φ := by
          rintro ⟨_, ⟨a, ha, rfl⟩⟩; exact ⟨⟨a, ha⟩, rfl⟩
        have hker_card : Nat.card φ.ker = Nat.card P₁ := by
          let e : φ.ker ≃ P₁ :=
            { toFun := fun a => ⟨a.1.1.1, by
                have h1 : π a.1.1 = 1 := congrArg Subtype.val a.2
                exact (QuotientGroup.eq_one_iff a.1.1).mp h1⟩
              invFun := fun a => ⟨⟨⟨a.1, hPH0 (hP₁P a.2)⟩, hP₁P a.2⟩,
                Subtype.ext ((QuotientGroup.eq_one_iff _).mpr a.2)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Nat.card_congr e
        have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
        rw [← Subgroup.index_eq_card] at h1
        have h2 := φ.ker.index_mul_card
        rw [h1, hker_card, hP0card] at h2
        have hP₁gt1 : 1 < Nat.card P₁ := by
          by_contra hle
          have hpos : 0 < Nat.card P₁ := Nat.card_pos
          exact hbot (Subgroup.card_eq_one.mp (by omega))
        have hposbar : 0 < Nat.card Pbar := Nat.card_pos
        nlinarith
      have hQbar_le : Nat.card Qbar ≤ Nat.card Q :=
        hQ0card ▸ Nat.le_of_dvd Nat.card_pos (Q0.card_map_dvd π)
      have hP0_p : IsPGroup p P0 := fun a => by
        obtain ⟨k, hk⟩ := hPp ⟨a.1.1, a.2⟩
        refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
        simpa using congrArg Subtype.val hk
      have hQ0_q : IsPGroup q Q0 := fun a => by
        obtain ⟨k, hk⟩ := hQp ⟨a.1.1, a.2⟩
        refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
        simpa using congrArg Subtype.val hk
      have hPbar_p : IsPGroup p Pbar := hP0_p.map π
      have hQbar_q : IsPGroup q Qbar := hQ0_q.map π
      have hxbar_ord : orderOf xbar = r := by
        have hx0ord : orderOf x0 = r := by simpa [x0] using hxord
        have hd : orderOf xbar ∣ r := hx0ord ▸ orderOf_map_dvd π x0
        rcases (Nat.dvd_prime hr).mp hd with h1 | h1
        · exfalso
          have hxP₁ : x ∈ P₁ := (QuotientGroup.eq_one_iff x0).mp (orderOf_eq_one_iff.mp h1)
          have hrx : r ∣ Nat.card P₁ := hxord ▸ Subgroup.orderOf_dvd_natCard P₁ hxP₁
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP₁p
          rw [hk] at hrx
          exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrx)).symm
        · exact h1
      have hQbarPbar : Qbar ≤ normalizer (Pbar : Set (H0 ⧸ P₁0)) := by
        rintro _ ⟨b, hb, rfl⟩
        rw [mem_normalizer_iff]
        intro u
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P₁0 u
        constructor
        · rintro ⟨a, ha, haeq⟩
          have h1 : b * a * b⁻¹ ∈ P0 := (mem_normalizer_iff.mp (hQP hb) a.1).mp ha
          refine ⟨b * a * b⁻¹, h1, ?_⟩
          simp only [map_mul, map_inv, haeq]
        · rintro ⟨a, ha, haeq⟩
          have h1 : b⁻¹ * a * b ∈ P0 := by
            change b.1⁻¹ * a.1 * b.1 ∈ P
            simpa using (mem_normalizer_iff.mp (hQP (Q.inv_mem hb)) a.1).mp ha
          refine ⟨b⁻¹ * a * b, h1, ?_⟩
          simp only [map_mul, map_inv, haeq]; group
      have hxbarPbar : xbar ∈ normalizer (Pbar : Set (H0 ⧸ P₁0)) := by
        rw [mem_normalizer_iff]
        intro u
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P₁0 u
        constructor
        · rintro ⟨a, ha, haeq⟩
          refine ⟨x0 * a * x0⁻¹, (mem_normalizer_iff.mp hxP a.1).mp ha, ?_⟩
          simp only [map_mul, map_inv, haeq]; rfl
        · rintro ⟨a, ha, haeq⟩
          have h1 : x0⁻¹ * a * x0 ∈ P0 := by
            have ha' : a.1 ∈ P := ha
            change x⁻¹ * a.1 * x ∈ P
            exact (mem_normalizer_iff.mp hxP (x⁻¹ * a.1 * x)).mpr (by simpa [mul_assoc] using ha')
          refine ⟨x0⁻¹ * a * x0, h1, ?_⟩
          simp only [map_mul, map_inv, haeq]; change (π x0)⁻¹ * (π x0 * π g * (π x0)⁻¹) * π x0 = π g; group
      have hxbarQbar : xbar ∈ normalizer (Qbar : Set (H0 ⧸ P₁0)) := by
        rw [mem_normalizer_iff]
        intro u
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P₁0 u
        constructor
        · rintro ⟨a, ha, haeq⟩
          refine ⟨x0 * a * x0⁻¹, (mem_normalizer_iff.mp hxQ a.1).mp ha, ?_⟩
          simp only [map_mul, map_inv, haeq]; rfl
        · rintro ⟨a, ha, haeq⟩
          have h1 : x0⁻¹ * a * x0 ∈ Q0 := by
            have ha' : a.1 ∈ Q := ha
            change x⁻¹ * a.1 * x ∈ Q
            exact (mem_normalizer_iff.mp hxQ (x⁻¹ * a.1 * x)).mpr (by simpa [mul_assoc] using ha')
          refine ⟨x0⁻¹ * a * x0, h1, ?_⟩
          simp only [map_mul, map_inv, haeq]; change (π x0)⁻¹ * (π x0 * π g * (π x0)⁻¹) * π x0 = π g; group
      have hPbar_fix : ∀ u ∈ Pbar, xbar * u = u * xbar → u = 1 := by
        rintro _ ⟨a, haP, rfl⟩ hcomm
        have hP₁mem : x * a.1 * x⁻¹ * a.1⁻¹ ∈ P₁ := by
          have h1 : π (x0 * a * x0⁻¹ * a⁻¹) = 1 := by
            simp only [map_mul, map_inv]
            change xbar * π a * xbar⁻¹ * (π a)⁻¹ = 1
            rw [hcomm]; group
          change x0 * a * x0⁻¹ * a⁻¹ ∈ P₁0
          exact (QuotientGroup.eq_one_iff _).mp h1
        let cP : MulAut P :=
          { toFun := fun u => ⟨x * u.1 * x⁻¹, (mem_normalizer_iff.mp hxP u.1).mp u.2⟩
            invFun := fun u => ⟨x⁻¹ * u.1 * x, (mem_normalizer_iff.mp hxP _).mpr (by simp [mul_assoc, u.2])⟩
            left_inv := fun u => Subtype.ext (by group)
            right_inv := fun u => Subtype.ext (by group)
            map_mul' := fun u v => Subtype.ext (by
              change x * (u.1 * v.1) * x⁻¹ = (x * u.1 * x⁻¹) * (x * v.1 * x⁻¹); group) }
        have hcP_r : cP ^ r = 1 := by
          apply MulEquiv.ext
          intro u
          apply Subtype.ext
          have hpow : ∀ k : ℕ, ((cP ^ k) u : H) = x ^ k * u.1 * (x ^ k)⁻¹ := by
            intro k
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', MulAut.mul_apply]; change x * ((cP ^ k) u : H) * x⁻¹ = _; rw [ih, pow_succ']; group
          rw [hpow r, ← hxord, pow_orderOf_eq_one]; simp
        have hP₁sub_inv : ∀ u ∈ P₁.subgroupOf P, cP u ∈ P₁.subgroupOf P := fun u hu =>
          (mem_normalizer_iff.mp (hP₁A (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))) u.1).mp hu
        have hrP₁ : ¬ r ∣ Nat.card (P₁.subgroupOf P) := by
          have hcard_eq : Nat.card (P₁.subgroupOf P) = Nat.card P₁ :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP₁P).toEquiv
          rw [hcard_eq]
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP₁p
          rw [hk]
          intro hd
          exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd)).symm
        have hmem : (⟨a.1, haP⟩ : P)⁻¹ * cP ⟨a.1, haP⟩ ∈ P₁.subgroupOf P := by
          change a.1⁻¹ * (x * a.1 * x⁻¹) ∈ P₁
          have h1 := hP₁norm.conj_mem' ⟨x * a.1 * x⁻¹ * a.1⁻¹, hP₁P hP₁mem⟩ hP₁mem ⟨a.1, haP⟩
          change a.1⁻¹ * (x * a.1 * x⁻¹ * a.1⁻¹) * a.1 ∈ P₁ at h1
          have heq : a.1⁻¹ * (x * a.1 * x⁻¹ * a.1⁻¹) * a.1 = a.1⁻¹ * (x * a.1 * x⁻¹) := by group
          rwa [heq] at h1
        obtain ⟨u, huP₁, hfix⟩ := coprime_lift cP hr hcP_r (P₁.subgroupOf P) hP₁sub_inv hrP₁ ⟨a.1, haP⟩ hmem
        have hfix' : x * (a.1 * u.1) * x⁻¹ = a.1 * u.1 := congrArg Subtype.val hfix
        have hau1 : a.1 * u.1 = 1 := hPfix (a.1 * u.1) (P.mul_mem haP u.2) (mul_inv_eq_iff_eq_mul.mp hfix')
        have haP₁ : a.1 ∈ P₁ := by
          have : a.1 = u.1⁻¹ := eq_inv_of_mul_eq_one_left hau1
          rw [this]; exact P₁.inv_mem huP₁
        exact (QuotientGroup.eq_one_iff a).mpr haP₁
      have hihbar := ih (Nat.card Pbar + Nat.card Qbar) (by omega) (H0 ⧸ P₁0) Pbar Qbar xbar rfl
        hPbar_p hQbar_q hxbar_ord hQbarPbar hxbarPbar hxbarQbar hPbar_fix
      have hcommQ : ∀ a ∈ P, (x * y0 * x⁻¹ * y0⁻¹) * a * (x * y0 * x⁻¹ * y0⁻¹)⁻¹ * a⁻¹ ∈ P₁ := by
        intro a ha
        have h1 := hihbar (π ⟨y0, hQH0 hy0Q⟩) ⟨⟨y0, hQH0 hy0Q⟩, hy0Q, rfl⟩
          (π ⟨a, hPH0 ha⟩) ⟨⟨a, hPH0 ha⟩, ha, rfl⟩
        have h2 : π (x0 * ⟨y0, hQH0 hy0Q⟩ * x0⁻¹ * ⟨y0, hQH0 hy0Q⟩⁻¹ * ⟨a, hPH0 ha⟩ *
            (x0 * ⟨y0, hQH0 hy0Q⟩ * x0⁻¹ * ⟨y0, hQH0 hy0Q⟩⁻¹)⁻¹ * ⟨a, hPH0 ha⟩⁻¹) = 1 := by
          simp only [map_mul, map_inv]
          change (xbar * π ⟨y0, hQH0 hy0Q⟩ * xbar⁻¹ * (π ⟨y0, hQH0 hy0Q⟩)⁻¹) * π ⟨a, hPH0 ha⟩ *
            (xbar * π ⟨y0, hQH0 hy0Q⟩ * xbar⁻¹ * (π ⟨y0, hQH0 hy0Q⟩)⁻¹)⁻¹ * (π ⟨a, hPH0 ha⟩)⁻¹ = 1
          rw [h1]; group
        change x0 * ⟨y0, hQH0 hy0Q⟩ * x0⁻¹ * ⟨y0, hQH0 hy0Q⟩⁻¹ * ⟨a, hPH0 ha⟩ *
          (x0 * ⟨y0, hQH0 hy0Q⟩ * x0⁻¹ * ⟨y0, hQH0 hy0Q⟩⁻¹)⁻¹ * ⟨a, hPH0 ha⟩⁻¹ ∈ P₁0
        exact (QuotientGroup.eq_one_iff _).mp h2
      have hgy0Q : x * y0 * x⁻¹ * y0⁻¹ ∈ Q :=
        Q.mul_mem ((mem_normalizer_iff.mp hxQ y0).mp hy0Q) (Q.inv_mem hy0Q)
      have hcop_g : Nat.Coprime (orderOf (x * y0 * x⁻¹ * y0⁻¹)) p := by
        obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hQp) ⟨x * y0 * x⁻¹ * y0⁻¹, hgy0Q⟩
        have hord : orderOf (x * y0 * x⁻¹ * y0⁻¹) = q ^ k := by
          rw [← hk]; exact Subgroup.orderOf_coe (⟨x * y0 * x⁻¹ * y0⁻¹, hgy0Q⟩ : Q)
        rw [hord]
        exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hd =>
          hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd))).symm.pow_left k
      exact hne0 (stability_coprime hp hPp hP₁P hP₁norm hcop_g (hcentP₁ y0 hy0Q) hcommQ a0 ha0P)
    -- Step 2: P is elementary abelian
    obtain ⟨hPcomm, hPexp⟩ := elem_abelian_of_minimal_normal hp hPp hPne hAP hPmin
    -- Step 3: Q acts faithfully on P (K0 := Q ⊓ centralizer P = ⊥)
    have hQfaith : Q ⊓ centralizer (P : Set H) = ⊥ := by
      set K0 : Subgroup H := Q ⊓ centralizer (P : Set H)
      by_contra hK0ne
      let K0' : Subgroup H0 := K0.subgroupOf H0
      have hK0_norm : K0'.Normal := by
        have hH0norm : H0 ≤ normalizer (K0 : Set H) := by
          refine sup_le ?_ (sup_le ?_ (Subgroup.zpowers_le.mpr ?_))
          · intro a ha
            rw [mem_normalizer_iff]
            intro z
            constructor
            · intro hz
              have hcomm : a * z = z * a := mem_centralizer_iff.mp hz.2 a ha
              rw [hcomm, mul_inv_cancel_right]; exact hz
            · intro hz
              have hcomm : a * (a * z * a⁻¹) = (a * z * a⁻¹) * a := mem_centralizer_iff.mp hz.2 a ha
              have heq : a * z * a⁻¹ = z := by
                calc a * z * a⁻¹ = a⁻¹ * (a * (a * z * a⁻¹)) := by group
                  _ = a⁻¹ * ((a * z * a⁻¹) * a) := by rw [hcomm]
                  _ = z := by group
              rwa [heq] at hz
          · intro b hb
            rw [mem_normalizer_iff]
            intro z
            constructor
            · intro hz
              refine ⟨Q.mul_mem (Q.mul_mem hb hz.1) (Q.inv_mem hb), mem_centralizer_iff.mpr fun a ha => ?_⟩
              have hba : b⁻¹ * a * b ∈ P := by
                have := (mem_normalizer_iff.mp (hQP (Q.inv_mem hb)) a).mp ha
                simpa using this
              have hcomm := mem_centralizer_iff.mp hz.2 (b⁻¹ * a * b) hba
              calc a * (b * z * b⁻¹) = b * ((b⁻¹ * a * b) * z) * b⁻¹ := by group
                _ = b * (z * (b⁻¹ * a * b)) * b⁻¹ := by rw [hcomm]
                _ = (b * z * b⁻¹) * a := by group
            · intro hz
              have hzQ : z ∈ Q := by
                have := Q.mul_mem (Q.mul_mem (Q.inv_mem hb) hz.1) hb
                simpa [mul_assoc] using this
              refine ⟨hzQ, mem_centralizer_iff.mpr fun a ha => ?_⟩
              have hba : b * a * b⁻¹ ∈ P := (mem_normalizer_iff.mp (hQP hb) a).mp ha
              have hcomm := mem_centralizer_iff.mp hz.2 (b * a * b⁻¹) hba
              calc a * z = b⁻¹ * ((b * a * b⁻¹) * (b * z * b⁻¹)) * b := by group
                _ = b⁻¹ * ((b * z * b⁻¹) * (b * a * b⁻¹)) * b := by rw [hcomm]
                _ = z * a := by group
          · rw [mem_normalizer_iff]
            intro z
            constructor
            · intro hz
              refine ⟨(mem_normalizer_iff.mp hxQ z).mp hz.1, mem_centralizer_iff.mpr fun a ha => ?_⟩
              have hxa : x⁻¹ * a * x ∈ P := (mem_normalizer_iff.mp hxP _).mpr (by simpa [mul_assoc] using ha)
              have hcomm := mem_centralizer_iff.mp hz.2 (x⁻¹ * a * x) hxa
              calc a * (x * z * x⁻¹) = x * ((x⁻¹ * a * x) * z) * x⁻¹ := by group
                _ = x * (z * (x⁻¹ * a * x)) * x⁻¹ := by rw [hcomm]
                _ = (x * z * x⁻¹) * a := by group
            · intro hz
              refine ⟨(mem_normalizer_iff.mp hxQ z).mpr hz.1, mem_centralizer_iff.mpr fun a ha => ?_⟩
              have hxa : x * a * x⁻¹ ∈ P := (mem_normalizer_iff.mp hxP a).mp ha
              have hcomm := mem_centralizer_iff.mp hz.2 (x * a * x⁻¹) hxa
              calc a * z = x⁻¹ * ((x * a * x⁻¹) * (x * z * x⁻¹)) * x := by group
                _ = x⁻¹ * ((x * z * x⁻¹) * (x * a * x⁻¹)) * x := by rw [hcomm]
                _ = z * a := by group
        constructor
        intro a ha g
        exact (mem_normalizer_iff.mp (hH0norm g.2) a.1).mp ha
      let π := QuotientGroup.mk' K0'
      let P0 : Subgroup H0 := P.subgroupOf H0
      let Q0 : Subgroup H0 := Q.subgroupOf H0
      let x0 : H0 := ⟨x, hxH0⟩
      let Pbar : Subgroup (H0 ⧸ K0') := P0.map π
      let Qbar : Subgroup (H0 ⧸ K0') := Q0.map π
      let xbar : H0 ⧸ K0' := π x0
      have hP0card : Nat.card P0 = Nat.card P :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH0).toEquiv
      have hQ0card : Nat.card Q0 = Nat.card Q :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQH0).toEquiv
      have hPbar_le : Nat.card Pbar ≤ Nat.card P :=
        hP0card ▸ Nat.le_of_dvd Nat.card_pos (P0.card_map_dvd π)
      have hQbar_lt : Nat.card Qbar < Nat.card Q := by
        let φ : Q0 →* Qbar :=
          { toFun := fun a => ⟨π a.1, Subgroup.mem_map_of_mem π a.2⟩
            map_one' := Subtype.ext (map_one π)
            map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
        have hφ_surj : Function.Surjective φ := by
          rintro ⟨_, ⟨a, ha, rfl⟩⟩; exact ⟨⟨a, ha⟩, rfl⟩
        have hker_card : Nat.card φ.ker = Nat.card K0 := by
          let e : φ.ker ≃ K0 :=
            { toFun := fun a => ⟨a.1.1.1, (QuotientGroup.eq_one_iff a.1.1).mp (congrArg Subtype.val a.2)⟩
              invFun := fun a => ⟨⟨⟨a.1, hQH0 a.2.1⟩, a.2.1⟩, Subtype.ext ((QuotientGroup.eq_one_iff _).mpr a.2)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Nat.card_congr e
        have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
        rw [← Subgroup.index_eq_card] at h1
        have h2 := φ.ker.index_mul_card
        rw [h1, hker_card, hQ0card] at h2
        have hK0gt1 : 1 < Nat.card K0 := by
          by_contra hle
          have hpos : 0 < Nat.card K0 := Nat.card_pos
          exact hK0ne (Subgroup.card_eq_one.mp (by omega))
        have hposbar : 0 < Nat.card Qbar := Nat.card_pos
        nlinarith
      have hP0_p : IsPGroup p P0 := fun a => by
        obtain ⟨k, hk⟩ := hPp ⟨a.1.1, a.2⟩
        refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
        simpa using congrArg Subtype.val hk
      have hQ0_q : IsPGroup q Q0 := fun a => by
        obtain ⟨k, hk⟩ := hQp ⟨a.1.1, a.2⟩
        refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
        simpa using congrArg Subtype.val hk
      have hPbar_p : IsPGroup p Pbar := hP0_p.map π
      have hQbar_q : IsPGroup q Qbar := hQ0_q.map π
      have hK0q : IsPGroup q K0 := isPGroup_of_le hQp inf_le_left
      have hxbar_ord : orderOf xbar = r := by
        have hx0ord : orderOf x0 = r := by simpa [x0] using hxord
        have hd : orderOf xbar ∣ r := hx0ord ▸ orderOf_map_dvd π x0
        rcases (Nat.dvd_prime hr).mp hd with h1 | h1
        · exfalso
          have hxK0 : x ∈ K0 := (QuotientGroup.eq_one_iff x0).mp (orderOf_eq_one_iff.mp h1)
          have hrx : r ∣ Nat.card K0 := hxord ▸ Subgroup.orderOf_dvd_natCard K0 hxK0
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hK0q
          rw [hk] at hrx
          exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrx)).symm
        · exact h1
      have hK0P_bot : K0 ⊓ P = ⊥ := by
        have hcop : (Nat.card K0).Coprime (Nat.card P) := by
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hK0q
          obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hPp
          rw [hk, hm]
          exact ((Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hd =>
            hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm)).pow_left k |>.pow_right m
        exact (disjoint_of_coprime_natCard hcop).eq_bot
      have hQbarPbar : Qbar ≤ normalizer (Pbar : Set (H0 ⧸ K0')) := by
        rintro _ ⟨b, hb, rfl⟩
        rw [mem_normalizer_iff]
        intro u
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K0' u
        constructor
        · rintro ⟨a, ha, haeq⟩
          refine ⟨b * a * b⁻¹, (mem_normalizer_iff.mp (hQP hb) a.1).mp ha, ?_⟩
          simp only [map_mul, map_inv, haeq]
        · rintro ⟨a, ha, haeq⟩
          have h1 : b⁻¹ * a * b ∈ P0 := by
            change b.1⁻¹ * a.1 * b.1 ∈ P
            simpa using (mem_normalizer_iff.mp (hQP (Q.inv_mem hb)) a.1).mp ha
          refine ⟨b⁻¹ * a * b, h1, ?_⟩
          simp only [map_mul, map_inv, haeq]; group
      have hxbarPbar : xbar ∈ normalizer (Pbar : Set (H0 ⧸ K0')) := by
        rw [mem_normalizer_iff]
        intro u
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K0' u
        constructor
        · rintro ⟨a, ha, haeq⟩
          refine ⟨x0 * a * x0⁻¹, (mem_normalizer_iff.mp hxP a.1).mp ha, ?_⟩
          simp only [map_mul, map_inv, haeq]; rfl
        · rintro ⟨a, ha, haeq⟩
          have h1 : x0⁻¹ * a * x0 ∈ P0 := by
            have ha' : a.1 ∈ P := ha
            change x⁻¹ * a.1 * x ∈ P
            exact (mem_normalizer_iff.mp hxP (x⁻¹ * a.1 * x)).mpr (by simpa [mul_assoc] using ha')
          refine ⟨x0⁻¹ * a * x0, h1, ?_⟩
          simp only [map_mul, map_inv, haeq]; change (π x0)⁻¹ * (π x0 * π g * (π x0)⁻¹) * π x0 = π g; group
      have hxbarQbar : xbar ∈ normalizer (Qbar : Set (H0 ⧸ K0')) := by
        rw [mem_normalizer_iff]
        intro u
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K0' u
        constructor
        · rintro ⟨a, ha, haeq⟩
          refine ⟨x0 * a * x0⁻¹, (mem_normalizer_iff.mp hxQ a.1).mp ha, ?_⟩
          simp only [map_mul, map_inv, haeq]; rfl
        · rintro ⟨a, ha, haeq⟩
          have h1 : x0⁻¹ * a * x0 ∈ Q0 := by
            have ha' : a.1 ∈ Q := ha
            change x⁻¹ * a.1 * x ∈ Q
            exact (mem_normalizer_iff.mp hxQ (x⁻¹ * a.1 * x)).mpr (by simpa [mul_assoc] using ha')
          refine ⟨x0⁻¹ * a * x0, h1, ?_⟩
          simp only [map_mul, map_inv, haeq]; change (π x0)⁻¹ * (π x0 * π g * (π x0)⁻¹) * π x0 = π g; group
      have hPbar_fix : ∀ u ∈ Pbar, xbar * u = u * xbar → u = 1 := by
        rintro _ ⟨a, haP, rfl⟩ hcomm
        have hK0mem : x * a.1 * x⁻¹ * a.1⁻¹ ∈ K0 := by
          have h1 : π (x0 * a * x0⁻¹ * a⁻¹) = 1 := by
            simp only [map_mul, map_inv]
            change xbar * π a * xbar⁻¹ * (π a)⁻¹ = 1
            rw [hcomm]; group
          change x0 * a * x0⁻¹ * a⁻¹ ∈ K0'
          exact (QuotientGroup.eq_one_iff _).mp h1
        have hPmem : x * a.1 * x⁻¹ * a.1⁻¹ ∈ P :=
          P.mul_mem ((mem_normalizer_iff.mp hxP a.1).mp haP) (P.inv_mem haP)
        have h1 : x * a.1 * x⁻¹ * a.1⁻¹ = 1 := mem_bot.mp (hK0P_bot ▸ ⟨hK0mem, hPmem⟩)
        have ha1 : a.1 = 1 := hPfix a.1 haP (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1))
        rw [show a = 1 from Subtype.ext ha1, map_one]
      have hihbar := ih (Nat.card Pbar + Nat.card Qbar) (by omega) (H0 ⧸ K0') Pbar Qbar xbar rfl
        hPbar_p hQbar_q hxbar_ord hQbarPbar hxbarPbar hxbarQbar hPbar_fix
      have h1 := hihbar (π ⟨y0, hQH0 hy0Q⟩) ⟨⟨y0, hQH0 hy0Q⟩, hy0Q, rfl⟩
        (π ⟨a0, hPH0 ha0P⟩) ⟨⟨a0, hPH0 ha0P⟩, ha0P, rfl⟩
      have hK0mem : (x * y0 * x⁻¹ * y0⁻¹) * a0 * (x * y0 * x⁻¹ * y0⁻¹)⁻¹ * a0⁻¹ ∈ K0 := by
        have h2 : π (x0 * ⟨y0, hQH0 hy0Q⟩ * x0⁻¹ * ⟨y0, hQH0 hy0Q⟩⁻¹ * ⟨a0, hPH0 ha0P⟩ *
            (x0 * ⟨y0, hQH0 hy0Q⟩ * x0⁻¹ * ⟨y0, hQH0 hy0Q⟩⁻¹)⁻¹ * ⟨a0, hPH0 ha0P⟩⁻¹) = 1 := by
          simp only [map_mul, map_inv]
          change (xbar * π ⟨y0, hQH0 hy0Q⟩ * xbar⁻¹ * (π ⟨y0, hQH0 hy0Q⟩)⁻¹) * π ⟨a0, hPH0 ha0P⟩ *
            (xbar * π ⟨y0, hQH0 hy0Q⟩ * xbar⁻¹ * (π ⟨y0, hQH0 hy0Q⟩)⁻¹)⁻¹ * (π ⟨a0, hPH0 ha0P⟩)⁻¹ = 1
          rw [h1]; group
        change x0 * ⟨y0, hQH0 hy0Q⟩ * x0⁻¹ * ⟨y0, hQH0 hy0Q⟩⁻¹ * ⟨a0, hPH0 ha0P⟩ *
          (x0 * ⟨y0, hQH0 hy0Q⟩ * x0⁻¹ * ⟨y0, hQH0 hy0Q⟩⁻¹)⁻¹ * ⟨a0, hPH0 ha0P⟩⁻¹ ∈ K0'
        exact (QuotientGroup.eq_one_iff _).mp h2
      have hgy0Q : x * y0 * x⁻¹ * y0⁻¹ ∈ Q :=
        Q.mul_mem ((mem_normalizer_iff.mp hxQ y0).mp hy0Q) (Q.inv_mem hy0Q)
      have hPmem : (x * y0 * x⁻¹ * y0⁻¹) * a0 * (x * y0 * x⁻¹ * y0⁻¹)⁻¹ * a0⁻¹ ∈ P :=
        P.mul_mem ((mem_normalizer_iff.mp (hQP hgy0Q) a0).mp ha0P) (P.inv_mem ha0P)
      have hbot : (x * y0 * x⁻¹ * y0⁻¹) * a0 * (x * y0 * x⁻¹ * y0⁻¹)⁻¹ * a0⁻¹ = 1 :=
        mem_bot.mp (hK0P_bot ▸ ⟨hK0mem, hPmem⟩)
      exact hne0 (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hbot))
    -- Step 4: Every proper x-invariant subgroup Q₁ < Q is centralized by x
    have hQmin : ∀ Q₁ : Subgroup H, Q₁ < Q → x ∈ normalizer (Q₁ : Set H) → ∀ y ∈ Q₁, x * y = y * x := by
      intro Q₁ hQ₁lt hxQ₁ y hy
      have hQ₁card : Nat.card Q₁ < Nat.card Q := hlt_card hQ₁lt
      have hQ₁q : IsPGroup q Q₁ := isPGroup_of_le hQp hQ₁lt.le
      have hcent := ih (Nat.card P + Nat.card Q₁) (by omega) H P Q₁ x rfl hPp hQ₁q hxord
        (hQ₁lt.le.trans hQP) hxP hxQ₁ hPfix y hy
      have hcommQ : x * y * x⁻¹ * y⁻¹ ∈ Q :=
        Q.mul_mem ((mem_normalizer_iff.mp hxQ y).mp (hQ₁lt.le hy)) (Q.inv_mem (hQ₁lt.le hy))
      have hcommC : x * y * x⁻¹ * y⁻¹ ∈ centralizer (P : Set H) :=
        mem_centralizer_iff.mpr fun a ha => (hcent a ha).symm
      have h1 : x * y * x⁻¹ * y⁻¹ = 1 := mem_bot.mp (hQfaith ▸ ⟨hcommQ, hcommC⟩)
      exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
    -- Step 5: Discharge by linear algebra obstruction!
    exact pqx_linear_obstruction hp hq hqodd hr hrodd hpq hpr hqr P Q x hxord
      hPne hPcomm hPexp hQp hQne hQP hxP hxQ hPfix hQfaith hQmin hQnt

/- Part 3: Reduction from H2 (Fitting Subgroup of Solvable Odd-Order Group) to `pqx_theorem` -/

private lemma isNilpotent_of_surjective {G H : Type*} [Group G] [Group H] [Group.IsNilpotent G]
    (f : G →* H) (hf : Function.Surjective f) : Group.IsNilpotent H := by
  have : Group.IsNilpotent (G ⧸ f.ker) := inferInstance
  exact Group.nilpotent_of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)

private lemma normal_map_of_characteristic {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (K : Subgroup N) [hK : K.Characteristic] :
    (K.map N.subtype).Normal := by
  constructor
  intro x hx g
  obtain ⟨y, hy, rfl⟩ := hx
  let e : MulAut N := MulAut.conjNormal g
  have hmem : e y ∈ K := by
    have hmap := Subgroup.characteristic_iff_map_eq.mp hK e
    rw [← hmap]
    exact Subgroup.mem_map_of_mem e.toMonoidHom hy
  exact ⟨e y, hmem, MulAut.conjNormal_apply g y⟩

private lemma sup_nilpotent_of_disjoint_normal {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [hA : A.Normal] [hB : B.Normal]
    (hdisj : A ⊓ B = ⊥) (hAnil : Group.IsNilpotent A) (hBnil : Group.IsNilpotent B) :
    Group.IsNilpotent (A ⊔ B : Subgroup G) ∧ Nat.card (A ⊔ B : Subgroup G) = Nat.card A * Nat.card B := by
  have hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
    intro a ha b hb
    have h1 : a * b * a⁻¹ * b⁻¹ ∈ A := by
      have : a * (b * a⁻¹ * b⁻¹) ∈ A := A.mul_mem ha (hA.conj_mem a⁻¹ (A.inv_mem ha) b)
      simpa [mul_assoc] using this
    have h2 : a * b * a⁻¹ * b⁻¹ ∈ B := by
      have : (a * b * a⁻¹) * b⁻¹ ∈ B := B.mul_mem (hB.conj_mem b hb a) (B.inv_mem hb)
      simpa [mul_assoc] using this
    have h3 : a * b * a⁻¹ * b⁻¹ = 1 := mem_bot.mp (hdisj ▸ ⟨h1, h2⟩)
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [h3]
      _ = b * a := one_mul _
  let φ : A × B →* (A ⊔ B : Subgroup G) :=
    { toFun := fun p => ⟨(p.1 : G) * p.2, mul_mem ((le_sup_left : A ≤ A ⊔ B) p.1.2)
        ((le_sup_right : B ≤ A ⊔ B) p.2.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun p q => Subtype.ext (by
        have hc := hcomm q.1.1 q.1.2 p.2.1 p.2.2
        change (p.1 : G) * q.1 * ((p.2 : G) * q.2) = (p.1 : G) * p.2 * ((q.1 : G) * q.2)
        calc (p.1 : G) * q.1 * ((p.2 : G) * q.2) = (p.1 : G) * (q.1 * p.2) * q.2 := by group
          _ = (p.1 : G) * (p.2 * q.1) * q.2 := by rw [hc]
          _ = (p.1 : G) * p.2 * ((q.1 : G) * q.2) := by group) }
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have h1 : (p.1 : G) * p.2 = (q.1 : G) * q.2 := congrArg Subtype.val hpq
    have h2 : (q.1 : G)⁻¹ * p.1 = (q.2 : G) * (p.2 : G)⁻¹ := by
      calc (q.1 : G)⁻¹ * p.1 = (q.1 : G)⁻¹ * ((p.1 : G) * p.2) * (p.2 : G)⁻¹ := by group
        _ = (q.1 : G)⁻¹ * ((q.1 : G) * q.2) * (p.2 : G)⁻¹ := by rw [h1]
        _ = (q.2 : G) * (p.2 : G)⁻¹ := by group
    have hA' : (q.1 : G)⁻¹ * p.1 ∈ A := A.mul_mem (A.inv_mem q.1.2) p.1.2
    have hB' : (q.1 : G)⁻¹ * p.1 ∈ B := h2 ▸ B.mul_mem q.2.2 (B.inv_mem p.2.2)
    have hbot : (q.1 : G)⁻¹ * p.1 = 1 := mem_bot.mp (hdisj ▸ ⟨hA', hB'⟩)
    exact Prod.ext (Subtype.ext (eq_of_inv_mul_eq_one hbot).symm)
      (Subtype.ext (eq_of_mul_inv_eq_one (h2.symm.trans hbot)).symm)
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    rw [Subgroup.mem_sup_of_normal_left] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := hg
    exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
  refine ⟨isNilpotent_of_surjective φ hφ_surj, ?_⟩
  have heq := Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  rw [Nat.card_prod] at heq
  exact heq.symm

private def pCore (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  sSup { H : Subgroup G | H.Normal ∧ IsPGroup p H }

private lemma pCore_normal (G : Type*) [Group G] (p : ℕ) : (pCore G p).Normal :=
  Subgroup.sSup_normal _ (fun _ h => h.1)

private lemma pCore_isPGroup (G : Type*) [Group G] (p : ℕ) : IsPGroup p (pCore G p) :=
  Sylow.sSup_of_normal _ (fun _ h => h.2) (fun _ h => h.1)

private lemma le_pCore {G : Type*} [Group G] {p : ℕ} {H : Subgroup G}
    (hN : H.Normal) (hP : IsPGroup p H) : H ≤ pCore G p :=
  le_sSup ⟨hN, hP⟩

private lemma pCore_characteristic (G : Type*) [Group G] (p : ℕ) : (pCore G p).Characteristic := by
  rw [characteristic_iff_map_le]
  intro e
  have : (pCore G p).Normal := pCore_normal G p
  have hN : ((pCore G p).map e.toMonoidHom).Normal := Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
  have hP : IsPGroup p ((pCore G p).map e.toMonoidHom) := (pCore_isPGroup G p).map e.toMonoidHom
  exact le_pCore hN hP

/-- Existence of the Fitting subgroup of a finite group `N`, plus `q`-complement decomposition of
any finite nilpotent group. -/
private lemma exists_fitting_max (N : Type*) [Group N] [Finite N] :
    ∃ F : Subgroup N, F.Characteristic ∧ Group.IsNilpotent F ∧
      (∀ L : Subgroup N, L.Normal → Group.IsNilpotent L → L ≤ F) ∧
      ∀ (q : ℕ), q.Prime →
        ∃ F' : Subgroup N, F'.Characteristic ∧ F = pCore N q ⊔ F' ∧ ¬ q ∣ Nat.card F' := by
  classical
  have hstep : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      let Fs : Subgroup N := ⨆ p ∈ s, pCore N p
      Fs.Characteristic ∧ Group.IsNilpotent Fs ∧
        ∀ r : ℕ, r.Prime → r ∉ s → ¬ r ∣ Nat.card Fs := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have hbot : (⨆ p ∈ (∅ : Finset ℕ), pCore N p) = ⊥ := by simp
      dsimp only
      rw [hbot]
      refine ⟨inferInstance, inferInstance, fun r hr _ => ?_⟩
      rw [card_bot]; exact hr.not_dvd_one
    | @insert p s hps ih =>
      intro hall
      have hp : p.Prime := hall p (Finset.mem_insert_self p s)
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨hschar, hsnil, hscard⟩ := ih (fun q hq => hall q (Finset.mem_insert_of_mem hq))
      have hEq : (⨆ q ∈ insert p s, pCore N q) = pCore N p ⊔ ⨆ q ∈ s, pCore N q := by
        refine le_antisymm ?_ ?_
        · refine iSup₂_le fun q hq => ?_
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · exact le_sup_left
          · exact (le_iSup₂ (f := fun q _ => pCore N q) q hqs).trans le_sup_right
        · refine sup_le (le_iSup₂ (f := fun q _ => pCore N q) p (Finset.mem_insert_self p s)) ?_
          exact iSup₂_le fun q hq => le_iSup₂ (f := fun q _ => pCore N q) q (Finset.mem_insert_of_mem hq)
      dsimp only
      rw [hEq]
      have : (pCore N p).Characteristic := pCore_characteristic N p
      have : (⨆ q ∈ s, pCore N q).Characteristic := hschar
      have hPnil : Group.IsNilpotent (pCore N p) := (pCore_isPGroup N p).isNilpotent
      have hcop : (Nat.card (pCore N p)).Coprime (Nat.card (⨆ q ∈ s, pCore N q : Subgroup N)) := by
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (pCore_isPGroup N p)
        rw [hk]
        exact (hp.coprime_pow_of_not_dvd (hscard p hp hps)).symm
      have hdisj : pCore N p ⊓ (⨆ q ∈ s, pCore N q) = ⊥ := (disjoint_of_coprime_natCard hcop).eq_bot
      obtain ⟨hnil, hcard⟩ := sup_nilpotent_of_disjoint_normal hdisj hPnil hsnil
      have hchar_sup : (pCore N p ⊔ ⨆ q ∈ s, pCore N q).Characteristic := by
        rw [characteristic_iff_map_le]
        intro e
        rw [Subgroup.map_sup]
        exact sup_le (characteristic_iff_map_le.mp (pCore_characteristic N p) e |>.trans le_sup_left)
          (characteristic_iff_map_le.mp hschar e |>.trans le_sup_right)
      refine ⟨hchar_sup, hnil, fun r hr hrins => ?_⟩
      rw [hcard]
      intro hdvd
      rcases hr.dvd_mul.mp hdvd with h1 | h2
      · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (pCore_isPGroup N p)
        rw [hk] at h1
        have hrp := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h1)
        exact hrins (hrp ▸ Finset.mem_insert_self p s)
      · exact hscard r hr (fun h => hrins (Finset.mem_insert_of_mem h)) h2
  let s : Finset ℕ := (Nat.card N).primeFactors
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨hFchar, hFnil, _⟩ := hstep s hs_prime
  let F : Subgroup N := ⨆ p ∈ s, pCore N p
  have hFmax : ∀ L : Subgroup N, L.Normal → Group.IsNilpotent L → L ≤ F := by
    intro L hLnorm hLnil
    have hLsylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p L),
        (P : Subgroup L).map L.subtype ≤ pCore N p := by
      intro p hp P
      have hPnorm_all : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p L), (P : Subgroup L).Normal :=
        ((Group.isNilpotent_of_finite_tfae (G := L)).out 0 3).mp hLnil
      have hPnormL : (P : Subgroup L).Normal := hPnorm_all p P
      have hPcharL : (P : Subgroup L).Characteristic := P.characteristic_of_normal hPnormL
      have := hLnorm
      have := hPcharL
      exact le_pCore (normal_map_of_characteristic L P) (P.isPGroup'.map L.subtype)
    have hFL : F.subgroupOf L = ⊤ := by
      rw [← index_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p L))
      have hpN : p ∣ Nat.card N := hpd.trans ((index_dvd_card _).trans (card_subgroup_dvd_card L))
      have hps : p ∈ s := Nat.mem_primeFactors.mpr ⟨hp, hpN, Nat.card_pos.ne'⟩
      have hPF : (P : Subgroup L) ≤ F.subgroupOf L := by
        intro x hx
        change (x : N) ∈ F
        exact le_iSup₂ (f := fun p _ => pCore N p) p hps (hLsylow p P ⟨x, hx, rfl⟩)
      exact P.not_dvd_index (hpd.trans (index_dvd_of_le hPF))
    intro x hx
    have h1 : (⟨x, hx⟩ : L) ∈ F.subgroupOf L := hFL ▸ mem_top _
    exact h1
  refine ⟨F, hFchar, hFnil, hFmax, ?_⟩
  intro q hq
  have : Fact q.Prime := ⟨hq⟩
  let s' := s.erase q
  have hs'_prime : ∀ p ∈ s', p.Prime := fun p hp => hs_prime p (Finset.mem_of_mem_erase hp)
  obtain ⟨hs'char, _, hs'card⟩ := hstep s' hs'_prime
  let F' : Subgroup N := ⨆ p ∈ s', pCore N p
  have hle : pCore N q ≤ F := hFmax (pCore N q) (pCore_normal N q) (pCore_isPGroup N q).isNilpotent
  have hF_eq : F ≤ pCore N q ⊔ F' := by
    refine iSup₂_le fun p hp => ?_
    by_cases hpq : p = q
    · rw [hpq]; exact le_sup_left
    · exact le_trans (le_iSup₂ (f := fun p _ => pCore N p) p (Finset.mem_erase.mpr ⟨hpq, hp⟩)) le_sup_right
  have hF_ge : pCore N q ⊔ F' ≤ F := sup_le hle (iSup₂_le fun p hp =>
    le_iSup₂ (f := fun p _ => pCore N p) p (Finset.mem_of_mem_erase hp))
  exact ⟨F', hs'char, le_antisymm hF_eq hF_ge, hs'card q hq (Finset.notMem_erase q s)⟩

/-- In a finite solvable group `N`, the centralizer of its Fitting subgroup `F` lies inside `F`. -/
private lemma centralizer_fitting_le {N : Type*} [Group N] [Finite N] [Group.IsSolvable N]
    {F : Subgroup N} [hFn : F.Normal]
    (hFmax : ∀ L : Subgroup N, L.Normal → Group.IsNilpotent L → L ≤ F) :
    centralizer (F : Set N) ≤ F := by
  let C : Subgroup N := centralizer (F : Set N)
  have hCn : C.Normal := normal_centralizer hFn
  by_contra hnot
  let K : Subgroup C := F.subgroupOf C
  have hKn : K.Normal := Subgroup.Normal.comap hFn C.subtype
  let Q := C ⧸ K
  have hQne : (⊤ : Subgroup Q) ≠ ⊥ := by
    intro hbot
    apply hnot
    intro c hc
    have h1 : QuotientGroup.mk' K ⟨c, hc⟩ = 1 := mem_bot.mp (hbot ▸ mem_top _)
    exact (QuotientGroup.eq_one_iff (⟨c, hc⟩ : C)).mp h1
  -- Find the last nontrivial term of the derived series of Q
  have hex : ∃ k : ℕ, derivedSeries Q k = ⊥ := Group.IsSolvable.solvable
  classical
  have hk0 : Nat.find hex ≠ 0 := fun h => hQne (by simpa [h] using Nat.find_spec hex)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  let Abar : Subgroup Q := derivedSeries Q m
  have hAbar_ne : Abar ≠ ⊥ := Nat.find_min hex (by omega)
  have hAbar_ab : ⁅Abar, Abar⁆ = ⊥ := by
    have h1 : derivedSeries Q (m + 1) = ⊥ := by
      rw [← Nat.succ_eq_add_one, ← hm]; exact Nat.find_spec hex
    simpa [Abar, derivedSeries_succ] using h1
  have hAbar_char : Abar.Characteristic := derivedSeries_characteristic Q m
  -- Pull Abar back to a normal subgroup A of N inside C
  let A0 : Subgroup C := Abar.comap (QuotientGroup.mk' K)
  let A : Subgroup N := A0.map C.subtype
  have hAC : A ≤ C := Subgroup.map_subtype_le A0
  have hAnorm' : A.Normal := by
    constructor
    intro a ha g
    obtain ⟨c, hcA0, rfl⟩ := ha
    let eC : MulAut C := MulAut.conjNormal g
    have heK : K ≤ K.comap eC.toMonoidHom := fun z hz => hFn.conj_mem z.1 hz g
    let eQ : MulAut Q :=
      MulEquiv.ofBijective (QuotientGroup.map K K eC.toMonoidHom heK)
        (by
          constructor
          · intro u v huv
            obtain ⟨u', rfl⟩ := QuotientGroup.mk'_surjective K u
            obtain ⟨v', rfl⟩ := QuotientGroup.mk'_surjective K v
            change QuotientGroup.mk' K (eC u') = QuotientGroup.mk' K (eC v') at huv
            rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at huv
            rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
            have h1 : g * (u'.1⁻¹ * v'.1) * g⁻¹ ∈ F := by
              change (g * u'.1 * g⁻¹)⁻¹ * (g * v'.1 * g⁻¹) ∈ F at huv
              have heq : g * (u'.1⁻¹ * v'.1) * g⁻¹ = (g * u'.1 * g⁻¹)⁻¹ * (g * v'.1 * g⁻¹) := by group
              rwa [heq]
            have h2 := hFn.conj_mem' _ h1 g
            change u'.1⁻¹ * v'.1 ∈ F
            simpa [mul_assoc] using h2
          · intro v
            obtain ⟨v', rfl⟩ := QuotientGroup.mk'_surjective K v
            exact ⟨QuotientGroup.mk' K (eC⁻¹ v'), by
              change QuotientGroup.mk' K (eC (eC⁻¹ v')) = _; simp⟩)
    have hmem : eQ (QuotientGroup.mk' K c) ∈ Abar := by
      have hmap := Subgroup.characteristic_iff_map_eq.mp hAbar_char eQ
      rw [← hmap]
      exact Subgroup.mem_map_of_mem eQ.toMonoidHom hcA0
    exact ⟨eC c, hmem, MulAut.conjNormal_apply g c⟩
  -- Show A is nilpotent (class ≤ 2): commutator A ≤ F ⊓ C ≤ center A!
  have hAnil : Group.IsNilpotent A := by
    have hcomm_le : commutator A ≤ Subgroup.center A := by
      change ⁅(⊤ : Subgroup A), ⊤⁆ ≤ Subgroup.center A
      rw [Subgroup.commutator_le]
      intro u _ v _
      have huC : u.1 ∈ C := hAC u.2
      have hvC : v.1 ∈ C := hAC v.2
      obtain ⟨u0, hu0A0, hu0eq⟩ := u.2
      obtain ⟨v0, hv0A0, hv0eq⟩ := v.2
      have hcommQ : QuotientGroup.mk' K (u0 * v0 * u0⁻¹ * v0⁻¹) = 1 := by
        have h1 : ⁅QuotientGroup.mk' K u0, QuotientGroup.mk' K v0⁆ ∈ (⊥ : Subgroup Q) :=
          hAbar_ab ▸ Subgroup.commutator_mem_commutator hu0A0 hv0A0
        simpa [commutatorElement_def, map_mul, map_inv] using mem_bot.mp h1
      have hcommF : (u0 * v0 * u0⁻¹ * v0⁻¹ : C).1 ∈ F := (QuotientGroup.eq_one_iff (u0 * v0 * u0⁻¹ * v0⁻¹)).mp hcommQ
      have hcommF' : (u * v * u⁻¹ * v⁻¹ : A).1 ∈ F := by
        have : (u * v * u⁻¹ * v⁻¹ : A).1 = (u0 * v0 * u0⁻¹ * v0⁻¹ : C).1 := by
          change u.1 * v.1 * u.1⁻¹ * v.1⁻¹ = u0.1 * v0.1 * u0.1⁻¹ * v0.1⁻¹
          rw [← hu0eq, ← hv0eq]; rfl
        rwa [this]
      rw [commutatorElement_def, Subgroup.mem_center_iff]
      intro w
      apply Subtype.ext
      exact (mem_centralizer_iff.mp (hAC w.2) _ hcommF').symm
    have hq_comm : IsMulCommutative (A ⧸ Subgroup.center A) := by
      refine ⟨⟨fun a b => ?_⟩⟩
      obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center A) a
      obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center A) b
      have h1 : u * v * u⁻¹ * v⁻¹ ∈ Subgroup.center A :=
        hcomm_le (Subgroup.commutator_mem_commutator (mem_top u) (mem_top v))
      have h2 : QuotientGroup.mk' (Subgroup.center A) (u * v * u⁻¹ * v⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr h1
      simp only [map_mul, map_inv] at h2
      calc QuotientGroup.mk' (Subgroup.center A) u * QuotientGroup.mk' (Subgroup.center A) v
          = (QuotientGroup.mk' (Subgroup.center A) u * QuotientGroup.mk' (Subgroup.center A) v *
              (QuotientGroup.mk' (Subgroup.center A) u)⁻¹ * (QuotientGroup.mk' (Subgroup.center A) v)⁻¹) *
            (QuotientGroup.mk' (Subgroup.center A) v * QuotientGroup.mk' (Subgroup.center A) u) := by group
        _ = 1 * (QuotientGroup.mk' (Subgroup.center A) v * QuotientGroup.mk' (Subgroup.center A) u) := by rw [h2]
        _ = QuotientGroup.mk' (Subgroup.center A) v * QuotientGroup.mk' (Subgroup.center A) u := one_mul _
    let : CommGroup (A ⧸ Subgroup.center A) :=
      { (inferInstance : Group (A ⧸ Subgroup.center A)) with mul_comm := hq_comm.is_comm.comm }
    exact Group.of_quotient_center_nilpotent CommGroup.isNilpotent
  have hAleF : A ≤ F := hFmax A hAnorm' hAnil
  apply hAbar_ne
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective K q
  exact mem_bot.mpr ((QuotientGroup.eq_one_iff c).mpr (hAleF ⟨c, hq, rfl⟩))

/-- If `x` of prime order `r` normalizes a finite group `M` with `r ∤ |M|`, then for any prime `q`,
`x` normalizes some Sylow `q`-subgroup of `M`. -/
private lemma exists_fixed_sylow {G : Type*} [Group G] [Finite G] {M : Subgroup G}
    {x : G} {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hxord : orderOf x = r)
    (hxM : x ∈ normalizer (M : Set G)) (hrM : ¬ r ∣ Nat.card M) :
    ∃ Q : Subgroup G, Q ≤ M ∧ IsPGroup q Q ∧ ¬ q ∣ Q.relIndex M ∧ x ∈ normalizer (Q : Set G) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : Fact q.Prime := ⟨hq⟩
  let cx : MulAut M :=
    { toFun := fun m => ⟨x * m.1 * x⁻¹, (mem_normalizer_iff.mp hxM m.1).mp m.2⟩
      invFun := fun m => ⟨x⁻¹ * m.1 * x, (mem_normalizer_iff.mp hxM _).mpr (by simp [mul_assoc, m.2])⟩
      left_inv := fun m => Subtype.ext (by group)
      right_inv := fun m => Subtype.ext (by group)
      map_mul' := fun a b => Subtype.ext (by
        change x * (a.1 * b.1) * x⁻¹ = (x * a.1 * x⁻¹) * (x * b.1 * x⁻¹); group) }
  have hcx_pow : ∀ (k : ℕ) (m : M), ((cx ^ k) m : G) = x ^ k * m.1 * (x ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih => intro m; rw [pow_succ', MulAut.mul_apply]; change x * ((cx ^ k) m : G) * x⁻¹ = _; rw [ih, pow_succ']; group
  have hcx_r : cx ^ r = 1 := by
    apply MulEquiv.ext; intro m; apply Subtype.ext
    rw [hcx_pow r m, ← hxord, pow_orderOf_eq_one]; simp
  have : Fintype (Sylow q M) := Fintype.ofFinite _
  let f : Function.End (Sylow q M) := fun P => P.mapSurjective (f := cx.toMonoidHom) cx.surjective
  have hf_pow : ∀ (k : ℕ) (P : Sylow q M), ((f ^ k) P : Subgroup M) = (P : Subgroup M).map (cx ^ k).toMonoidHom := by
    intro k
    induction k with
    | zero => intro P; exact (Subgroup.map_id _).symm
    | succ k ih =>
      intro P
      have h1 : (f ^ (k + 1)) P = f ((f ^ k) P) := by rw [pow_succ']; rfl
      rw [h1]
      change ((f ^ k) P : Subgroup M).map cx.toMonoidHom = _
      rw [ih, Subgroup.map_map, pow_succ']
      rfl
  have hfr : f ^ r ^ 1 = 1 := by
    rw [pow_one]
    funext P
    apply Sylow.ext
    rw [hf_pow r P, hcx_r]
    exact Subgroup.map_id _
  have hmod := Equiv.Perm.card_fixedPoints_modEq hfr
  -- Number of Sylow q-subgroups of M divides |M|, hence is not divisible by r!
  have hrSyl : ¬ r ∣ Fintype.card (Sylow q M) := by
    intro hd
    obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow q M))
    have hdM : Fintype.card (Sylow q M) ∣ Nat.card M := by
      rw [← Nat.card_eq_fintype_card, Sylow.card_eq_index_normalizer P0]
      exact Subgroup.index_dvd_card _
    exact hrM (hd.trans hdM)
  have hfix_ne0 : Fintype.card f.fixedPoints ≠ 0 := by
    intro h0
    rw [h0] at hmod
    exact hrSyl (Nat.modEq_zero_iff_dvd.mp hmod)
  have : Nonempty f.fixedPoints := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hfix_ne0)
  obtain ⟨⟨P, hPfix⟩⟩ := this
  let Q : Subgroup G := (P : Subgroup M).map M.subtype
  have hQM : Q ≤ M := Subgroup.map_subtype_le _
  have hQq : IsPGroup q Q := P.isPGroup'.map M.subtype
  have hQrel : ¬ q ∣ Q.relIndex M := by
    have h1 : Q.relIndex M = (P : Subgroup M).index := by
      have h2 : Q.subgroupOf M = (P : Subgroup M) := by ext m; simp [Q, Subgroup.mem_subgroupOf, Subgroup.mem_map]
      rw [← h2]; rfl
    rw [h1]
    exact P.not_dvd_index
  have hxQ : x ∈ normalizer (Q : Set G) := by
    have hPeq : (P : Subgroup M).map cx.toMonoidHom = (P : Subgroup M) := congrArg (fun S : Sylow q M => (S : Subgroup M)) hPfix
    rw [mem_normalizer_iff]
    intro g
    constructor
    · rintro ⟨m, hmP, rfl⟩
      have h1 : cx m ∈ (P : Subgroup M) := hPeq ▸ Subgroup.mem_map_of_mem cx.toMonoidHom hmP
      exact ⟨cx m, h1, rfl⟩
    · intro hgx
      have hgM : g ∈ M := (mem_normalizer_iff.mp hxM g).mpr (hQM hgx)
      obtain ⟨m, hmP, hmeq⟩ := hgx
      have h1 : cx ⟨g, hgM⟩ = m := Subtype.ext hmeq.symm
      have h2 : cx ⟨g, hgM⟩ ∈ (P : Subgroup M).map cx.toMonoidHom := hPeq.symm ▸ (h1 ▸ hmP)
      obtain ⟨u, huP, hu⟩ := h2
      have hgu : u = ⟨g, hgM⟩ := cx.injective hu
      exact ⟨⟨g, hgM⟩, hgu ▸ huP, rfl⟩
  exact ⟨Q, hQM, hQq, hQrel, hxQ⟩

/-- Complete proof of `H2` (Bender-Glauberman Theorem 3.8, prime-order case). -/
private theorem main_H2 :
    OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  intro G _ _ hGodd hGsol N F hNnorm hFN hFnorm hFnil hFmax x hr hrN hFfix
  have : Group.IsSolvable G := hGsol
  have := hNnorm
  have := hFnorm
  have : Group.IsNilpotent F := hFnil
  have : Fact (orderOf x).Prime := ⟨hr⟩
  set r : ℕ := orderOf x with hr_def
  have hrodd : Odd r := by
    have : Fintype G := Fintype.ofFinite G
    exact (Nat.card_eq_fintype_card (α := G) ▸ hGodd).of_dvd_nat orderOf_dvd_card
  have hNodd : Odd (Nat.card N) := hGodd.of_dvd_nat (card_subgroup_dvd_card N)
  have hNsol : Group.IsSolvable N := inferInstance
  -- Step 1: Pass to Gbar = G ⧸ F, Nbar = N.map πF, xbar = πF x
  by_contra hnot
  push Not at hnot
  obtain ⟨n0, hn0N, hn0notF⟩ := hnot
  let πF := QuotientGroup.mk' F
  let Gbar := G ⧸ F
  let Nbar : Subgroup Gbar := N.map πF
  let xbar : Gbar := πF x
  have hNbar_norm : Nbar.Normal := Subgroup.Normal.map hNnorm πF (QuotientGroup.mk'_surjective F)
  have hNbar_sol : Group.IsSolvable Nbar := inferInstance
  have hrNbar : ¬ r ∣ Nat.card Nbar := fun h => hrN (h.trans (N.card_map_dvd πF))
  have hxbar_ord : orderOf xbar = r := by
    have hd : orderOf xbar ∣ r := orderOf_map_dvd πF x
    rcases (Nat.dvd_prime hr).mp hd with h1 | h1
    · exfalso
      have hxF : x ∈ F := (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp h1)
      have hxN : x ∈ N := hFN hxF
      exact hrN (Subgroup.orderOf_dvd_natCard N hxN)
    · exact h1
  -- Fitting subgroup Mbar0 of Nbar
  obtain ⟨Mbar0, hMbar0_char, hMbar0_nil, hMbar0_max, _⟩ := exists_fitting_max Nbar
  have := hNbar_norm
  have := hMbar0_char
  have : Mbar0.Normal := ⟨fun a ha g => by
    have hmap := Subgroup.characteristic_iff_map_eq.mp hMbar0_char (MulAut.conj g)
    rw [← hmap]; exact Subgroup.mem_map_of_mem (MulAut.conj g).toMonoidHom ha⟩
  let Mbar : Subgroup Gbar := Mbar0.map Nbar.subtype
  have hMbar_le : Mbar ≤ Nbar := Subgroup.map_subtype_le Mbar0
  have hMbar_norm : Mbar.Normal := normal_map_of_characteristic Nbar Mbar0
  -- Claim: xbar does NOT centralize Mbar
  have hxbar_Mbar : ∃ y ∈ Mbar, xbar * y ≠ y * xbar := by
    by_contra hcent
    push Not at hcent
    have hcomm_Mbar : ∀ z ∈ Nbar, xbar * z * xbar⁻¹ * z⁻¹ ∈ Mbar := by
      intro z hz
      have hmemC : (⟨xbar * z * xbar⁻¹ * z⁻¹, by
          exact Nbar.mul_mem (hNbar_norm.conj_mem z hz xbar) (Nbar.inv_mem hz)⟩ : Nbar) ∈
          centralizer (Mbar0 : Set Nbar) := by
        rw [mem_centralizer_iff]
        intro m hm
        apply Subtype.ext
        have hm' : m.1 ∈ Mbar := ⟨m, hm, rfl⟩
        have hz' : z⁻¹ * m.1 * z ∈ Mbar := hMbar_norm.conj_mem' m.1 hm' z
        have hfix1 : xbar * m.1 = m.1 * xbar := hcent m.1 hm'
        have hfix2 : xbar * (z⁻¹ * m.1 * z) = (z⁻¹ * m.1 * z) * xbar := hcent _ hz'
        have hfix2' : xbar⁻¹ * (z⁻¹ * m.1 * z) * xbar = z⁻¹ * m.1 * z := by
          calc xbar⁻¹ * (z⁻¹ * m.1 * z) * xbar = xbar⁻¹ * ((z⁻¹ * m.1 * z) * xbar) := by group
            _ = xbar⁻¹ * (xbar * (z⁻¹ * m.1 * z)) := by rw [← hfix2]
            _ = z⁻¹ * m.1 * z := by group
        have hconj : (xbar * z * xbar⁻¹ * z⁻¹) * m.1 * (xbar * z * xbar⁻¹ * z⁻¹)⁻¹ = m.1 := by
          calc (xbar * z * xbar⁻¹ * z⁻¹) * m.1 * (xbar * z * xbar⁻¹ * z⁻¹)⁻¹
              = xbar * z * (xbar⁻¹ * (z⁻¹ * m.1 * z) * xbar) * z⁻¹ * xbar⁻¹ := by group
            _ = xbar * z * (z⁻¹ * m.1 * z) * z⁻¹ * xbar⁻¹ := by rw [hfix2']
            _ = xbar * m.1 * xbar⁻¹ := by group
            _ = m.1 := by rw [hfix1]; group
        calc m.1 * (xbar * z * xbar⁻¹ * z⁻¹)
            = ((xbar * z * xbar⁻¹ * z⁻¹) * m.1 * (xbar * z * xbar⁻¹ * z⁻¹)⁻¹) * (xbar * z * xbar⁻¹ * z⁻¹) := by rw [hconj]
          _ = (xbar * z * xbar⁻¹ * z⁻¹) * m.1 := by group
      have hle := centralizer_fitting_le hMbar0_max hmemC
      exact ⟨_, hle, rfl⟩
    -- Coprime lift on Nbar mod Mbar0 gives xbar commutes with πF n0
    let cN : MulAut Nbar := MulAut.conjNormal xbar
    have hcN_r : cN ^ r = 1 := by
      apply MulEquiv.ext; intro u; apply Subtype.ext
      have hpow : ∀ k : ℕ, ((cN ^ k) u : Gbar) = xbar ^ k * u.1 * (xbar ^ k)⁻¹ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', MulAut.mul_apply]; change xbar * ((cN ^ k) u : Gbar) * xbar⁻¹ = _; rw [ih, pow_succ']; group
      rw [hpow r, ← hxbar_ord, pow_orderOf_eq_one]; simp
    have hMbar0_inv : ∀ u ∈ Mbar0, cN u ∈ Mbar0 := by
      intro u hu
      have hmap := Subgroup.characteristic_iff_map_eq.mp hMbar0_char cN
      rw [← hmap]; exact Subgroup.mem_map_of_mem cN.toMonoidHom hu
    have hrMbar0 : ¬ r ∣ Nat.card Mbar0 := fun h => hrNbar (h.trans (card_subgroup_dvd_card Mbar0))
    let z0 : Nbar := ⟨πF n0, Subgroup.mem_map_of_mem πF hn0N⟩
    have hz0mem : z0⁻¹ * cN z0 ∈ Mbar0 := by
      have h1 : (πF n0)⁻¹ * (xbar * πF n0 * xbar⁻¹) ∈ Mbar := by
        have h2 := hMbar_norm.conj_mem' (xbar * πF n0 * xbar⁻¹ * (πF n0)⁻¹) (hcomm_Mbar z0.1 z0.2) z0.1
        have heq : (πF n0)⁻¹ * (xbar * πF n0 * xbar⁻¹ * (πF n0)⁻¹) * πF n0 = (πF n0)⁻¹ * (xbar * πF n0 * xbar⁻¹) := by group
        rwa [heq] at h2
      obtain ⟨w, hw, hwz⟩ := h1
      have : z0⁻¹ * cN z0 = w := Subtype.ext hwz.symm
      exact this ▸ hw
    obtain ⟨m, hmM0, hfix⟩ := coprime_lift cN hr hcN_r Mbar0 hMbar0_inv hrMbar0 z0 hz0mem
    have hfix' : xbar * (πF n0 * m.1) * xbar⁻¹ = πF n0 * m.1 := congrArg Subtype.val hfix
    have hmfix : xbar * m.1 * xbar⁻¹ = m.1 := by rw [hcent m.1 ⟨m, hmM0, rfl⟩]; group
    have hn0fix : xbar * πF n0 * xbar⁻¹ = πF n0 := by
      have h1 : (xbar * πF n0 * xbar⁻¹) * m.1 = πF n0 * m.1 := by
        calc (xbar * πF n0 * xbar⁻¹) * m.1 = (xbar * πF n0 * xbar⁻¹) * (xbar * m.1 * xbar⁻¹) := by rw [hmfix]
          _ = xbar * (πF n0 * m.1) * xbar⁻¹ := by group
          _ = πF n0 * m.1 := hfix'
      exact mul_right_cancel h1
    have h1 : πF (x * n0 * x⁻¹ * n0⁻¹) = 1 := by
      simp only [map_mul, map_inv]
      change xbar * πF n0 * xbar⁻¹ * (πF n0)⁻¹ = 1
      rw [hn0fix]; group
    exact hn0notF ((QuotientGroup.eq_one_iff _).mp h1)
  -- Step 2: Since Mbar0 is nilpotent, xbar does not centralize some Sylow q-subgroup Qbar0 = pCore Nbar q
  have hex_q : ∃ q : ℕ, q.Prime ∧ ∃ y ∈ (pCore Nbar q).map Nbar.subtype, xbar * y ≠ y * xbar := by
    by_contra hall
    push Not at hall
    obtain ⟨y, ⟨u, huM0, rfl⟩, hxy⟩ := hxbar_Mbar
    -- Every Sylow q-subgroup of Mbar0 lies in pCore Nbar q, so xbar commutes with all of Mbar0
    let Cbar : Subgroup Mbar0 :=
      { carrier := { a : Mbar0 | xbar * a.1.1 = a.1.1 * xbar }
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change xbar * (a.1.1 * b.1.1) = (a.1.1 * b.1.1) * xbar
          calc xbar * (a.1.1 * b.1.1) = (xbar * a.1.1) * b.1.1 := by group
            _ = (a.1.1 * xbar) * b.1.1 := by rw [ha]
            _ = a.1.1 * (xbar * b.1.1) := by group
            _ = a.1.1 * (b.1.1 * xbar) := by rw [hb]
            _ = (a.1.1 * b.1.1) * xbar := by group
        inv_mem' := fun {a} ha => by
          change xbar * a.1.1⁻¹ = a.1.1⁻¹ * xbar
          calc xbar * a.1.1⁻¹ = a.1.1⁻¹ * (a.1.1 * xbar) * a.1.1⁻¹ := by group
            _ = a.1.1⁻¹ * (xbar * a.1.1) * a.1.1⁻¹ := by rw [← ha]
            _ = a.1.1⁻¹ * xbar := by group }
    have hCbar_top : Cbar = ⊤ := by
      rw [← Subgroup.index_eq_one]
      by_contra hne
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
      have : Fact q.Prime := ⟨hq⟩
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow q Mbar0))
      have hPnorm_all : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p Mbar0), (P : Subgroup Mbar0).Normal :=
        ((Group.isNilpotent_of_finite_tfae (G := Mbar0)).out 0 3).mp hMbar0_nil
      have hPnorm : (P : Subgroup Mbar0).Normal := hPnorm_all q P
      have hPchar : (P : Subgroup Mbar0).Characteristic := P.characteristic_of_normal hPnorm
      have := hPchar
      have hP_le_core : (P : Subgroup Mbar0).map Mbar0.subtype ≤ pCore Nbar q :=
        le_pCore (normal_map_of_characteristic Mbar0 P) (P.isPGroup'.map Mbar0.subtype)
      have hP_le_C : (P : Subgroup Mbar0) ≤ Cbar := fun a ha =>
        hall q hq a.1.1 ⟨a.1, hP_le_core ⟨a, ha, rfl⟩, rfl⟩
      exact P.not_dvd_index (hqd.trans (index_dvd_of_le hP_le_C))
    have h1 : (⟨u, huM0⟩ : Mbar0) ∈ Cbar := hCbar_top ▸ mem_top _
    exact hxy h1
  obtain ⟨q, hq, ybar, hybar, hxybar⟩ := hex_q
  have : Fact q.Prime := ⟨hq⟩
  have hqN : q ∣ Nat.card Nbar := by
    have hne : pCore Nbar q ≠ ⊥ := by
      intro hbot
      obtain ⟨u, hu, rfl⟩ := hybar
      have hu1 : u = 1 := mem_bot.mp (hbot ▸ hu)
      rw [hu1, map_one, mul_one, one_mul] at hxybar; exact hxybar rfl
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (pCore_isPGroup Nbar q)
    have hk0 : k ≠ 0 := by rintro rfl; rw [pow_zero] at hk; exact hne (Subgroup.card_eq_one.mp hk)
    exact (dvd_pow_self q hk0).trans (hk ▸ card_subgroup_dvd_card (pCore Nbar q))
  have hqodd : Odd q := (hNodd.of_dvd_nat (N.card_map_dvd πF)).of_dvd_nat hqN
  have hqr : q ≠ r := fun h => hrNbar (h ▸ hqN)
  -- Step 3: Pull Qbar = (pCore Nbar q).map Nbar.subtype back to M ≤ N
  let Qbar : Subgroup Gbar := (pCore Nbar q).map Nbar.subtype
  have hQbar_char : (pCore Nbar q).Characteristic := pCore_characteristic Nbar q
  have := hQbar_char
  have hQbar_norm : Qbar.Normal := normal_map_of_characteristic Nbar (pCore Nbar q)
  have hQbar_le_Nbar : Qbar ≤ Nbar := Subgroup.map_subtype_le _
  let M : Subgroup G := Qbar.comap πF
  have hMnorm : M.Normal := Subgroup.Normal.comap hQbar_norm πF
  have hFM : F ≤ M := fun f hf => by
    change πF f ∈ Qbar
    have h1 : πF f = 1 := (QuotientGroup.eq_one_iff f).mpr hf
    rw [h1]; exact Qbar.one_mem
  have hMN : M ≤ N := by
    intro m hm
    obtain ⟨a, haN, haeq⟩ := hQbar_le_Nbar hm
    have h1 : a⁻¹ * m ∈ F := QuotientGroup.eq.mp haeq
    have h2 : m = a * (a⁻¹ * m) := by group
    rw [h2]; exact N.mul_mem haN (hFN h1)
  have hrM : ¬ r ∣ Nat.card M := fun h => hrN (h.trans (card_dvd_of_le hMN))
  -- Step 4: Decompose nilpotent F = O_q(F) ⊔ F_{q'} with F_{q'} normal in G
  obtain ⟨FF, _, _, hFFmax, hFFsplit⟩ := exists_fitting_max F
  have hFFtop : FF = ⊤ := eq_top_iff.mpr (hFFmax ⊤ inferInstance inferInstance)
  obtain ⟨Fq'0, hFq'0_char, hFsplit, hqFq'0⟩ := hFFsplit q hq
  rw [hFFtop] at hFsplit
  let Fq' : Subgroup G := Fq'0.map F.subtype
  have hFq'F : Fq' ≤ F := Subgroup.map_subtype_le Fq'0
  have hFq'M : Fq' ≤ M := hFq'F.trans hFM
  have := hFq'0_char
  have hFq'norm : Fq'.Normal := normal_map_of_characteristic F Fq'0
  have hqFq' : ¬ q ∣ Nat.card Fq' := by
    rwa [Subgroup.card_map_of_injective F.subtype_injective]
  -- M / Fq' is a q-group!
  have hMq : IsPGroup q (M ⧸ Fq'.subgroupOf M) := by
    have : (Fq'.subgroupOf M).Normal := Subgroup.Normal.comap hFq'norm M.subtype
    have hFrel : IsPGroup q (F ⧸ Fq'.subgroupOf F) := by
      have : (Fq'.subgroupOf F).Normal := Subgroup.Normal.comap hFq'norm F.subtype
      have hcard_dvd : Nat.card (F ⧸ Fq'.subgroupOf F) ∣ Nat.card (pCore F q) := by
        let f : pCore F q →* F ⧸ Fq'.subgroupOf F := (QuotientGroup.mk' (Fq'.subgroupOf F)).comp (pCore F q).subtype
        have hfsurj : Function.Surjective f := by
          intro u
          obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Fq'.subgroupOf F) u
          have ha : a ∈ pCore F q ⊔ Fq'0 := hFsplit ▸ mem_top a
          have : (pCore F q).Normal := pCore_normal F q
          rw [Subgroup.mem_sup_of_normal_left] at ha
          obtain ⟨b, hb, c, hc, rfl⟩ := ha
          refine ⟨⟨b, hb⟩, ?_⟩
          change QuotientGroup.mk' (Fq'.subgroupOf F) b = QuotientGroup.mk' (Fq'.subgroupOf F) (b * c)
          have hc1 : QuotientGroup.mk' (Fq'.subgroupOf F) c = 1 :=
            (QuotientGroup.eq_one_iff c).mpr ⟨c, hc, rfl⟩
          rw [map_mul, hc1, mul_one]
        have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfsurj).toEquiv
        rw [← Subgroup.index_eq_card] at h1
        rw [← h1]
        exact Subgroup.index_dvd_card _
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (pCore_isPGroup F q)
      rw [hk] at hcard_dvd
      obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hq).mp hcard_dvd
      exact IsPGroup.of_card hm
    have hMF_q : IsPGroup q (M ⧸ F.subgroupOf M) := by
      have : (F.subgroupOf M).Normal := Subgroup.Normal.comap hFnorm M.subtype
      have hQbar_q : IsPGroup q Qbar := (pCore_isPGroup Nbar q).map Nbar.subtype
      intro u
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (F.subgroupOf M) u
      obtain ⟨k, hk⟩ := hQbar_q ⟨πF m.1, m.2⟩
      refine ⟨k, ?_⟩
      have h1 : πF (m.1 ^ q ^ k) = 1 := by
        rw [map_pow]; exact congrArg Subtype.val hk
      have h2 : m ^ q ^ k ∈ F.subgroupOf M := (QuotientGroup.eq_one_iff (m.1 ^ q ^ k)).mp h1
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (m ^ q ^ k)).mpr h2
    have hmul : Nat.card (M ⧸ Fq'.subgroupOf M) =
        Nat.card (M ⧸ F.subgroupOf M) * Nat.card (F ⧸ Fq'.subgroupOf F) := by
      have h1 : (Fq'.subgroupOf M).index = (F.subgroupOf M).index * (Fq'.subgroupOf F).index := by
        have hle : Fq'.subgroupOf M ≤ F.subgroupOf M := fun m hm => hFq'F hm
        have hrel := Subgroup.relIndex_mul_index hle
        have hrel_eq : (Fq'.subgroupOf M).relIndex (F.subgroupOf M) = (Fq'.subgroupOf F).index := by
          have ha := (Fq'.subgroupOf M).subgroupOf (F.subgroupOf M)
          have h2 : Nat.card ((F.subgroupOf M) ⧸ (Fq'.subgroupOf M).subgroupOf (F.subgroupOf M)) =
              Nat.card (F ⧸ Fq'.subgroupOf F) := by
            let e : F.subgroupOf M ≃* F := Subgroup.subgroupOfEquivOfLe hFM
            let ψ : F.subgroupOf M →* F ⧸ Fq'.subgroupOf F := (QuotientGroup.mk' (Fq'.subgroupOf F)).comp e.toMonoidHom
            have hψsurj : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp e.surjective
            have hψker : ψ.ker = (Fq'.subgroupOf M).subgroupOf (F.subgroupOf M) := by
              ext ⟨m, hm⟩; exact QuotientGroup.eq_one_iff (⟨m.1, hm⟩ : F)
            have h3 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψsurj).toEquiv
            rwa [hψker] at h3
          rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card] at h2
          exact h2
        rw [← hrel, hrel_eq, mul_comm]
      simpa only [Subgroup.index_eq_card] using h1
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hMF_q
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hFrel
    exact IsPGroup.of_card (n := a + b) (by rw [hmul, ha, hb, pow_add])
  -- Step 5: Pick an x-invariant Sylow q-subgroup Q of M
  have hxM : x ∈ normalizer (M : Set G) := mem_normalizer_iff.mpr fun g =>
    ⟨fun hg => hMnorm.conj_mem g hg x, fun hg => by simpa [mul_assoc] using hMnorm.conj_mem' _ hg x⟩
  obtain ⟨Q, hQM, hQq, hQrel, hxQ⟩ := exists_fixed_sylow hr hq rfl hxM hrM
  -- Show M = Fq' ⊔ Q (hence M = F ⊔ Q)
  have hM_eq_Fq'Q : M = Fq' ⊔ Q := by
    refine le_antisymm ?_ (sup_le hFq'M hQM)
    have hle : Fq' ⊔ Q ≤ M := sup_le hFq'M hQM
    have hcop : (Nat.card Fq').Coprime (Nat.card Q) := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQq
      rw [hk]
      exact hq.coprime_pow_of_not_dvd hqFq'
    have hdisj : Fq' ⊓ Q = ⊥ := (disjoint_of_coprime_natCard hcop).eq_bot
    have hcard_sup : Nat.card (Fq' ⊔ Q : Subgroup G) = Nat.card Fq' * Nat.card Q := by
      have : Fq'.Normal := hFq'norm
      let f : Fq' × Q → (Fq' ⊔ Q : Subgroup G) := fun p => ⟨p.1.1 * p.2.1, mul_mem (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
      have hf_bij : Function.Bijective f := by
        constructor
        · intro a b hab
          have h1 : a.1.1 * a.2.1 = b.1.1 * b.2.1 := congrArg Subtype.val hab
          have h2 : b.1.1⁻¹ * a.1.1 = b.2.1 * a.2.1⁻¹ := by
            calc b.1.1⁻¹ * a.1.1 = b.1.1⁻¹ * (a.1.1 * a.2.1) * a.2.1⁻¹ := by group
              _ = b.1.1⁻¹ * (b.1.1 * b.2.1) * a.2.1⁻¹ := by rw [h1]
              _ = b.2.1 * a.2.1⁻¹ := by group
          have hbot : b.1.1⁻¹ * a.1.1 = 1 :=
            mem_bot.mp (hdisj ▸ ⟨Fq'.mul_mem (Fq'.inv_mem b.1.2) a.1.2, h2 ▸ Q.mul_mem b.2.2 (Q.inv_mem a.2.2)⟩)
          exact Prod.ext (Subtype.ext (eq_of_inv_mul_eq_one hbot).symm)
            (Subtype.ext (eq_of_mul_inv_eq_one (h2.symm.trans hbot)).symm)
        · rintro ⟨g, hg⟩
          rw [Subgroup.mem_sup_of_normal_left] at hg
          obtain ⟨a, ha, b, hb, rfl⟩ := hg
          exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
      have heq := Nat.card_congr (Equiv.ofBijective f hf_bij)
      rw [Nat.card_prod] at heq; exact heq.symm
    have hMcard : Nat.card M = Nat.card Fq' * Nat.card Q := by
      have : (Fq'.subgroupOf M).Normal := Subgroup.Normal.comap hFq'norm M.subtype
      have h1 : Nat.card M = Nat.card (M ⧸ Fq'.subgroupOf M) * Nat.card Fq' := by
        have h2 := (Fq'.subgroupOf M).index_mul_card
        rw [Subgroup.index_eq_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hFq'M).toEquiv] at h2
        exact h2.symm
      have h2 : Nat.card M = Q.relIndex M * Nat.card Q := by
        have h3 := (Q.subgroupOf M).index_mul_card
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQM).toEquiv] at h3
        exact h3.symm
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hMq
      obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hQq
      rw [ha] at h1; rw [hb] at h2
      have hqa : q ^ a = q ^ b := by
        have h1' : q ^ a ∣ Q.relIndex M * q ^ b := ⟨Nat.card Fq', by rw [← h2, h1, mul_comm]⟩
        have h2' : q ^ b ∣ q ^ a * Nat.card Fq' := ⟨Q.relIndex M, by rw [← h1, h2, mul_comm]⟩
        have hle1 : q ^ a ∣ q ^ b := (hq.coprime_pow_of_not_dvd hQrel).symm.dvd_of_dvd_mul_left h1'
        have hle2 : q ^ b ∣ q ^ a := (hq.coprime_pow_of_not_dvd hqFq').symm.dvd_of_dvd_mul_right h2'
        exact Nat.dvd_antisymm hle1 hle2
      rw [h1, hqa, ← hb, mul_comm]
    have hcard_eq : Nat.card (Fq' ⊔ Q : Subgroup G) = Nat.card M := hcard_sup.trans hMcard.symm
    have : Fintype G := Fintype.ofFinite G
    have : Fintype M := Fintype.ofFinite M
    have : Fintype (Fq' ⊔ Q : Subgroup G) := Fintype.ofFinite _
    have hsub : ((Fq' ⊔ Q : Subgroup G) : Set G).toFinset ⊆ (M : Set G).toFinset := fun z hz => by
      simp only [Set.mem_toFinset, SetLike.mem_coe] at hz ⊢; exact hle hz
    have hcle : (M : Set G).toFinset.card ≤ ((Fq' ⊔ Q : Subgroup G) : Set G).toFinset.card := by
      rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact hcard_eq.ge
    have hfeq := Finset.eq_of_subset_of_card_le hsub hcle
    intro z hz
    have := Finset.ext_iff.mp hfeq z
    simpa only [Set.mem_toFinset, SetLike.mem_coe] using this.mpr (Set.mem_toFinset.mpr hz)
  -- Step 6: C := M ⊓ centralizer Fq' is nilpotent and normal in N, so C ≤ F!
  let C : Subgroup G := M ⊓ centralizer (Fq' : Set G)
  have hC_le_F : C ≤ F := by
    have hCnorm : C.Normal := ⟨fun a ha g =>
      ⟨hMnorm.conj_mem a ha.1 g, (normal_centralizer hFq'norm).conj_mem a ha.2 g⟩⟩
    have hCnil : Group.IsNilpotent C := by
      have : (Fq'.subgroupOf M).Normal := Subgroup.Normal.comap hFq'norm M.subtype
      let φ : C →* M ⧸ Fq'.subgroupOf M := (QuotientGroup.mk' (Fq'.subgroupOf M)).comp (Subgroup.inclusion inf_le_left)
      have hker_le_center : φ.ker ≤ Subgroup.center C := by
        intro c hc
        have hcFq' : c.1 ∈ Fq' := (QuotientGroup.eq_one_iff (⟨c.1, c.2.1⟩ : M)).mp hc
        rw [Subgroup.mem_center_iff]
        intro w
        apply Subtype.ext
        exact (mem_centralizer_iff.mp w.2.2 c.1 hcFq').symm
      have hrange_q : IsPGroup q φ.range := by
        intro u
        obtain ⟨k, hk⟩ := hMq u.1
        exact ⟨k, Subtype.ext hk⟩
      have : Group.IsNilpotent φ.range := hrange_q.isNilpotent
      have hquot_nil : Group.IsNilpotent (C ⧸ Subgroup.center C) := by
        have h1 : Group.IsNilpotent (C ⧸ φ.ker) :=
          Group.nilpotent_of_mulEquiv (QuotientGroup.quotientKerEquivRange φ).symm
        let ψ : C ⧸ φ.ker →* C ⧸ Subgroup.center C :=
          QuotientGroup.map φ.ker (Subgroup.center C) (MonoidHom.id C) hker_le_center
        have hψsurj : Function.Surjective ψ := by
          intro u
          obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center C) u
          exact ⟨QuotientGroup.mk' φ.ker c, rfl⟩
        exact isNilpotent_of_surjective ψ hψsurj
      exact Group.of_quotient_center_nilpotent hquot_nil
    exact hFmax C (inf_le_left.trans hMN) (Subgroup.Normal.comap hCnorm N.subtype) hCnil
  -- Step 7: [Q, x] does NOT centralize Fq'!
  have hQx_not_cent : ∃ y ∈ Q, ∃ a ∈ Fq', (x * y * x⁻¹ * y⁻¹) * a ≠ a * (x * y * x⁻¹ * y⁻¹) := by
    by_contra hcent
    push Not at hcent
    have hQx_le_F : ∀ y ∈ Q, x * y * x⁻¹ * y⁻¹ ∈ F := by
      intro y hy
      have hMmem : x * y * x⁻¹ * y⁻¹ ∈ M := M.mul_mem (hMnorm.conj_mem y (hQM hy) x) (M.inv_mem (hQM hy))
      have hCmem : x * y * x⁻¹ * y⁻¹ ∈ centralizer (Fq' : Set G) :=
        mem_centralizer_iff.mpr fun a ha => (hcent y hy a ha).symm
      exact hC_le_F ⟨hMmem, hCmem⟩
    -- Since M = Fq' ⊔ Q and Fq' ≤ F, xbar centralizes Qbar = M / F, contradicting hxybar!
    obtain ⟨m, hmM, hmeq⟩ : ∃ m ∈ M, πF m = ybar := by
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective F ybar
      exact ⟨m, hybar, rfl⟩
    have := hFq'norm
    have hmSup : m ∈ Fq' ⊔ Q := hM_eq_Fq'Q ▸ hmM
    rw [Subgroup.mem_sup_of_normal_left] at hmSup
    obtain ⟨f, hf, y, hyQ, rfl⟩ := hmSup
    have hcommF : x * (f * y) * x⁻¹ * (f * y)⁻¹ ∈ F := by
      have heq : x * (f * y) * x⁻¹ * (f * y)⁻¹ = (x * f * x⁻¹) * (x * y * x⁻¹ * y⁻¹) * f⁻¹ := by group
      rw [heq]
      exact F.mul_mem (F.mul_mem (hFnorm.conj_mem f (hFq'F hf) x) (hQx_le_F y hyQ)) (F.inv_mem (hFq'F hf))
    have h1 : πF (x * (f * y) * x⁻¹ * (f * y)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hcommF
    simp only [map_mul, map_inv, hmeq] at h1
    change xbar * ybar * xbar⁻¹ * ybar⁻¹ = 1 at h1
    exact hxybar (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1))
  -- Step 8: Since Fq' is nilpotent, [Q, x] does NOT centralize some Sylow p-subgroup P = (pCore Fq' p).map Fq'.subtype
  obtain ⟨y0, hy0Q, a0, ha0Fq', hne0⟩ := hQx_not_cent
  have hFq'nil : Group.IsNilpotent Fq' :=
    (Group.isNilpotent_congr (Fq'0.equivMapOfInjective F.subtype F.subtype_injective)).mp inferInstance
  have hex_p : ∃ p : ℕ, p.Prime ∧ ∃ a ∈ (pCore Fq' p).map Fq'.subtype,
      (x * y0 * x⁻¹ * y0⁻¹) * a ≠ a * (x * y0 * x⁻¹ * y0⁻¹) := by
    by_contra hall
    push Not at hall
    set g : G := x * y0 * x⁻¹ * y0⁻¹
    let C0 : Subgroup Fq' :=
      { carrier := { a : Fq' | g * a.1 = a.1 * g }
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change g * (a.1 * b.1) = (a.1 * b.1) * g
          calc g * (a.1 * b.1) = (g * a.1) * b.1 := by group
            _ = (a.1 * g) * b.1 := by rw [ha]
            _ = a.1 * (g * b.1) := by group
            _ = a.1 * (b.1 * g) := by rw [hb]
            _ = (a.1 * b.1) * g := by group
        inv_mem' := fun {a} ha => by
          change g * a.1⁻¹ = a.1⁻¹ * g
          calc g * a.1⁻¹ = a.1⁻¹ * (a.1 * g) * a.1⁻¹ := by group
            _ = a.1⁻¹ * (g * a.1) * a.1⁻¹ := by rw [← ha]
            _ = a.1⁻¹ * g := by group }
    have hC0top : C0 = ⊤ := by
      rw [← Subgroup.index_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p Fq'))
      have hPnorm_all : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p Fq'), (P : Subgroup Fq').Normal :=
        ((Group.isNilpotent_of_finite_tfae (G := Fq')).out 0 3).mp hFq'nil
      have hP_le_core : (P : Subgroup Fq') ≤ pCore Fq' p := le_pCore (hPnorm_all p P) P.isPGroup'
      have hP_le_C0 : (P : Subgroup Fq') ≤ C0 := fun a ha => hall p hp a.1 ⟨a, hP_le_core ha, rfl⟩
      exact P.not_dvd_index (hpd.trans (index_dvd_of_le hP_le_C0))
    have h1 : (⟨a0, ha0Fq'⟩ : Fq') ∈ C0 := hC0top ▸ mem_top _
    exact hne0 h1
  obtain ⟨p, hp, a1, ha1P, hne1⟩ := hex_p
  have : Fact p.Prime := ⟨hp⟩
  let P : Subgroup G := (pCore Fq' p).map Fq'.subtype
  have hPchar : (pCore Fq' p).Characteristic := pCore_characteristic Fq' p
  have := hFq'norm
  have := hPchar
  have hPnorm : P.Normal := normal_map_of_characteristic Fq' (pCore Fq' p)
  have hPp : IsPGroup p P := (pCore_isPGroup Fq' p).map Fq'.subtype
  have hPF : P ≤ F := (Subgroup.map_subtype_le _).trans hFq'F
  have hPne : P ≠ ⊥ := by
    intro hbot
    have ha11 : a1 = 1 := mem_bot.mp (hbot ▸ ha1P)
    rw [ha11, mul_one, one_mul] at hne1; exact hne1 rfl
  have hpP : p ∣ Nat.card P := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hPp
    have hk0 : k ≠ 0 := by rintro rfl; rw [pow_zero] at hk; exact hPne (Subgroup.card_eq_one.mp hk)
    exact hk ▸ dvd_pow_self p hk0
  have hpq : p ≠ q := by
    rintro rfl
    exact hqFq' (hpP.trans (card_dvd_of_le (Subgroup.map_subtype_le _)))
  have hpr : p ≠ r := by
    rintro rfl
    exact hrN (hpP.trans (card_dvd_of_le (hPF.trans hFN)))
  -- Step 9: Apply pqx_theorem to (G, P, Q, x)!
  have hPnorm_mem : ∀ g : G, g ∈ normalizer (P : Set G) := fun g =>
    mem_normalizer_iff.mpr fun a =>
      ⟨fun ha => hPnorm.conj_mem a ha g, fun ha => by simpa [mul_assoc] using hPnorm.conj_mem' _ ha g⟩
  exact hne1 (pqx_theorem hp hq hqodd hr hrodd hpq hpr hqr (Nat.card P + Nat.card Q) G P Q x rfl
    hPp hQq rfl (fun g _ => hPnorm_mem g) (hPnorm_mem x) hxQ
    (fun a ha => hFfix a (hPF ha)) y0 hy0Q a1 ha1P)


private theorem thompson_fpf :
    OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro G _ _ hGodd hGsol N hNnorm hNnotnil k hkp hkN hbot
  have := hNnorm
  obtain ⟨F0, hF0char, hF0nil, hF0max, _⟩ := exists_fitting_max N
  have := hF0char
  let F : Subgroup G := F0.map N.subtype
  have hFN : F ≤ N := Subgroup.map_subtype_le F0
  have hFnorm : F.Normal := normal_map_of_characteristic N F0
  have := hFnorm
  have hFnil : Group.IsNilpotent F :=
    (Group.isNilpotent_congr (F0.equivMapOfInjective N.subtype N.subtype_injective)).mp hF0nil
  have hFmax : ∀ L : Subgroup G, L ≤ N → (L.subgroupOf N).Normal → Group.IsNilpotent L → L ≤ F := by
    intro L hLN hLnorm hLnil
    have hLnil' : Group.IsNilpotent (L.subgroupOf N) :=
      (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hLN).symm).mp hLnil
    have hle := hF0max (L.subgroupOf N) hLnorm hLnil'
    intro x hx
    exact ⟨⟨x, hLN hx⟩, hle hx, rfl⟩
  have hFfix : ∀ y ∈ F, k * y = y * k → y = 1 := by
    intro y hyF hky
    have hy : y ∈ N ⊓ centralizer {k} := ⟨hFN hyF, mem_centralizer_singleton_iff.mpr hky.symm⟩
    exact mem_bot.mp (hbot ▸ hy)
  have hcomm_k : ∀ n ∈ N, k * n * k⁻¹ * n⁻¹ ∈ F :=
    main_H2 G hGodd hGsol N F hNnorm hFN hFnorm hFnil hFmax k hkp hkN hFfix
  set r : ℕ := orderOf k
  let c : MulAut N := MulAut.conjNormal k
  have hcr : c ^ r = 1 := by
    apply MulEquiv.ext
    rintro ⟨n, hn⟩
    apply Subtype.ext
    have hpow : ∀ m : ℕ, ((c ^ m) ⟨n, hn⟩ : G) = k ^ m * n * (k ^ m)⁻¹ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', MulAut.mul_apply]
        change k * ((c ^ m) ⟨n, hn⟩ : G) * k⁻¹ = _
        rw [ih, pow_succ']; group
    change ((c ^ r) ⟨n, hn⟩ : G) = n
    rw [hpow r, pow_orderOf_eq_one]; simp
  have hF0inv : ∀ x ∈ F0, c x ∈ F0 := by
    intro x hx
    have h1 : k * (x : G) * k⁻¹ ∈ F := hFnorm.conj_mem x.1 ⟨x, hx, rfl⟩ k
    obtain ⟨y, hy, hyx⟩ := h1
    have : c x = y := Subtype.ext hyx.symm
    exact this ▸ hy
  have hrF0 : ¬ r ∣ Nat.card F0 := fun h => hkN (h.trans (card_subgroup_dvd_card F0))
  have hNleF : N ≤ F := by
    intro n hn
    have hx : (⟨n, hn⟩ : N)⁻¹ * c ⟨n, hn⟩ ∈ F0 := by
      have h1 : n⁻¹ * (k * n * k⁻¹) ∈ F := by
        have h2 := hFnorm.conj_mem' (k * n * k⁻¹ * n⁻¹) (hcomm_k n hn) n
        have heq : n⁻¹ * (k * n * k⁻¹ * n⁻¹) * n = n⁻¹ * (k * n * k⁻¹) := by group
        rwa [heq] at h2
      obtain ⟨y, hy, hyx⟩ := h1
      have : (⟨n, hn⟩ : N)⁻¹ * c ⟨n, hn⟩ = y := Subtype.ext hyx.symm
      exact this ▸ hy
    obtain ⟨f, hfF0, hfix⟩ := coprime_lift c hkp hcr F0 hF0inv hrF0 ⟨n, hn⟩ hx
    have hfix' : k * (n * f.1) * k⁻¹ = n * f.1 := congrArg Subtype.val hfix
    have hnf1 : n * f.1 = 1 := by
      have hmem : n * f.1 ∈ N ⊓ centralizer {k} :=
        ⟨N.mul_mem hn f.2, mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hfix').symm⟩
      exact mem_bot.mp (hbot ▸ hmem)
    have hnf : n = f.1⁻¹ := eq_inv_of_mul_eq_one_left hnf1
    rw [hnf]
    exact F.inv_mem ⟨f, hfF0, rfl⟩
  exact hNnotnil ((le_antisymm hFN hNleF) ▸ hFnil)

end OMA.P_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2.thompson_fpf
