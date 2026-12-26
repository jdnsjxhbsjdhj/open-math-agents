import OMAStatements.S_heisenberg_spin_rings_odd_k_rule
import Mathlib

/-!
# Fourier-block reduction for the odd Heisenberg spin ring

Bärwinkel, Hage, Schmidt and Schnack, cond-mat/0303386, section IV A (the known one-magnon case).
This file proves the zero- and one-magnon cases against the supplied Hamiltonian, and proves
translation commutation, sector preservation and the complete finite-order momentum decomposition
of each energy eigenspace. The remaining statements concern the minima and simplicity of the
predicted momentum blocks, and strictly separating those from all other blocks.
-/
open Matrix BigOperators
open OMA.S_heisenberg_spin_rings_odd_k_rule

open BigOperators
open ZMod
namespace SpinFourier
variable {N : ℕ} [NeZero N]

/-- Fourier transform of a cyclic translation (a group-indexed sequence). -/
theorem dft_translate (v : ZMod N → ℂ) (t k : ZMod N) :
    ZMod.dft (fun j => v (j - t)) k = stdAddChar (-(t*k)) * ZMod.dft v k := by
  classical
  rw [ZMod.dft_apply, ZMod.dft_apply, Finset.mul_sum]
  simp only [smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.addRight t)]
  apply Finset.sum_congr rfl
  intro j _
  change stdAddChar (-((j+t)*k)) * v (j+t-t) = _
  simp only [add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul]
  ring

private noncomputable def circ (A s : ℂ) (v : ZMod N → ℂ) : ZMod N → ℂ :=
  fun j => A * v j + s * (v (j-1) + v (j+1))

theorem dft_circ (A s : ℂ) (v : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (circ A s v) k =
        (A + s * (stdAddChar (-k) + stdAddChar k)) * ZMod.dft v k := by
  classical
  have he : circ A s v = A • v + s • ((fun j => v (j-(1:ZMod N))) + (fun j => v (j-(-1:ZMod N)))) := by
    funext j; simp [circ]; ring
  rw [he, map_add, _root_.map_smul, _root_.map_smul, map_add]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,dft_translate, one_mul, neg_mul, neg_neg]
  ring

/-- The character and inverse character are the cosine dispersion relation. -/
theorem char_sum (k : ZMod N) :
    stdAddChar (-k) + stdAddChar k = (2 * Real.cos (2*Real.pi*(k.val : ℝ)/(N : ℝ)) : ℝ) := by
  have hk : (k.val : ZMod N) = k := ZMod.natCast_zmod_val k
  have h1 := ZMod.stdAddChar_coe (N:=N) (-(k.val : ℤ))
  have h2 := ZMod.stdAddChar_coe (N:=N) (k.val : ℤ)
  simp only [Int.cast_neg, Int.cast_natCast, hk] at h1 h2
  rw [h1,h2]
  push_cast
  rw [Complex.cos]
  ring_nf

/-- On an odd ring the two nearest Fourier frequencies to π are exactly the minimizers. -/
theorem cos_min_odd {n k : ℕ} (hn : 3 ≤ n) (ho : Odd n) (hk : k < n) :
    Real.cos (2*Real.pi*(n/2 : ℕ)/(n : ℝ)) ≤ Real.cos (2*Real.pi*k/(n : ℝ)) ∧
    (Real.cos (2*Real.pi*(n/2 : ℕ)/(n : ℝ)) = Real.cos (2*Real.pi*k/(n : ℝ)) ↔
      k = n/2 ∨ k = n/2+1) := by
  obtain ⟨b,hb⟩ := ho
  let m := min k (n-k)
  have hm : m ≤ n/2 := by dsimp [m]; omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hπ := Real.pi_pos
  have he : Real.cos (2*Real.pi*k/(n : ℝ)) = Real.cos (2*Real.pi*m/(n : ℝ)) := by
    by_cases h : k ≤ n-k
    · simp [m,min_eq_left h]
    · have h' : n-k ≤ k := by omega
      have hc : (↑(n-k) : ℝ) = (n : ℝ) - (k : ℝ) := by exact_mod_cast (Nat.cast_sub (by omega : k ≤ n) : ((n-k:ℕ):ℝ) = _)
      rw [show m = n-k by exact min_eq_right h',hc]
      rw [show 2*Real.pi*((n:ℝ)-(k:ℝ))/(n:ℝ) = 2*Real.pi - 2*Real.pi*k/(n:ℝ) by field_simp <;> ring, Real.cos_two_pi_sub]
  rw [he]
  have hnon : 0 ≤ 2*Real.pi*(m : ℝ)/(n:ℝ) := by positivity
  have htop : 2*Real.pi*(n/2 : ℕ)/(n:ℝ) ≤ Real.pi := by
    apply (div_le_iff₀ hn').2
    have h2 : (2:ℝ)*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    nlinarith only [mul_le_mul_of_nonneg_left h2 hπ.le]
  have hle : 2*Real.pi*(m : ℝ)/(n:ℝ) ≤ 2*Real.pi*(n/2 : ℕ)/(n:ℝ) := by
    gcongr
  refine ⟨Real.cos_le_cos_of_nonneg_of_le_pi hnon htop hle, ?_⟩
  constructor
  · intro hcos
    have hm' : m = n/2 := by
      by_contra hh
      have hmLt : m < n/2 := lt_of_le_of_ne hm hh
      have hlt : 2*Real.pi*(m : ℝ)/(n:ℝ) < 2*Real.pi*(n/2 : ℕ)/(n:ℝ) := by gcongr
      exact (Real.cos_lt_cos_of_nonneg_of_le_pi hnon htop hlt).ne hcos
    dsimp [m] at hm'
    omega
  · intro h
    have hm' : m = n/2 := by rcases h with h | h <;> dsimp [m] <;> omega
    rw [hm']

/-- Finite sequences supported on a prescribed set of Fourier modes. -/
private noncomputable def supported {ι : Type*} (S : Set ι) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ k ∉ S, v k = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb k hk; simp [ha k hk,hb k hk]
  smul_mem' := by intro c v hv k hk; simp [hv k hk]

private noncomputable def supportedEquiv {ι : Type*} (S : Set ι) :
    supported S ≃ₗ[ℂ] (S → ℂ) := by
  classical
  exact {
  toFun v k := v.val k.val
  invFun f := ⟨fun k => if h : k ∈ S then f ⟨k,h⟩ else 0, fun k hk => dif_neg hk⟩
  left_inv v := by
    ext k
    by_cases h : k ∈ S
    · exact dif_pos h
    · change (if h : k ∈ S then v.val k else 0) = v.val k
      exact (dif_neg h).trans (v.property k h).symm
  right_inv f := by funext k; exact dif_pos k.property
  map_add' a b := rfl
  map_smul' c a := rfl }

theorem dim_supported {ι : Type*} (S : Set ι) [Fintype S] :
    Module.finrank ℂ (supported S) = Fintype.card S := by
  rw [(supportedEquiv S).finrank_eq, Module.finrank_pi_fintype]
  simp


end SpinFourier

namespace OMA.R_heisenberg_spin_rings_odd_k_rule_R1

private theorem site_apply {N d : ℕ} (i : Fin N) (M : Matrix (Fin d) (Fin d) ℂ)
    (σ τ : Fin N → Fin d) :
  atSite i M σ τ = if ∀ k, k ≠ i → σ k = τ k then M (σ i) (τ i) else 0 := rfl

theorem site_prod {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (M L : Matrix (Fin d) (Fin d) ℂ) (σ τ : Fin N → Fin d) :
    (atSite i M * atSite j L) σ τ =
    if ∀ k, k ≠ i → k ≠ j → σ k = τ k then M (σ i) (τ i) * L (σ j) (τ j) else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · rw [if_pos h]
    let ρ := Function.update σ i (τ i)
    rw [Finset.sum_eq_single ρ]
    · rw [site_apply, site_apply, if_pos, if_pos]
      · simp [ρ, Function.update_of_ne hij.symm]
      · intro k hkj
        by_cases hki : k = i
        · subst k; simp [ρ]
        · simp [ρ, Function.update_of_ne hki, h k hki hkj]
      · intro k hki
        simp [ρ, Function.update_of_ne hki]
    · intro w _ hw
      rw [site_apply, site_apply]
      split_ifs with h1 h2 <;> try simp
      · exfalso; apply hw
        funext k
        by_cases hk : k = i
        · subst k
          simp [ρ, h2 i hij]
        · simp [ρ, Function.update_of_ne hk, ← h1 k hk]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    rw [site_apply, site_apply]
    split_ifs with h1 h2 <;> try simp
    · exfalso; exact h (fun k hki hkj => (h1 k hki).trans (h2 k hkj))

private theorem site_sz {N d : ℕ} (i : Fin N) (σ τ : Fin N → Fin d) :
    atSite i (sz d) σ τ = if σ = τ then ((d : ℂ)-1)/2 - (σ i : ℕ) else 0 := by
  classical
  rw [site_apply]
  unfold sz
  by_cases h : σ = τ
  · subst τ; simp
  · rw [if_neg h]
    split_ifs with h₁ <;> try rfl
    simp only [Matrix.diagonal_apply]
    rw [if_neg]
    intro he
    apply h
    funext k
    by_cases hk : k = i
    · subst k; exact he
    · exact h₁ k hk

theorem totalSz_apply {N d : ℕ} (σ τ : Fin N → Fin d) :
    totalSz N d σ τ = if σ = τ then (N : ℂ) * (((d : ℂ)-1)/2) - ∑ i, ((σ i : ℕ) : ℂ) else 0 := by
  classical
  simp only [totalSz, Matrix.sum_apply, site_sz]
  by_cases h : σ = τ
  · simp [h, Finset.sum_sub_distrib]
  · simp [h]

theorem totalSz_mulVec {N d : ℕ} (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (totalSz N d).mulVec v σ =
    ((N : ℂ) * (((d : ℂ)-1)/2) - ∑ i, ((σ i : ℕ) : ℂ)) * v σ := by
  classical
  simp only [Matrix.mulVec, dotProduct, totalSz_apply]
  rw [Finset.sum_eq_single σ]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

theorem sector_iff {N d a : ℕ} (v : (Fin N → Fin d) → ℂ) :
    v ∈ sector N d a ↔ ∀ σ, (∑ i, (σ i : ℕ)) ≠ a → v σ = 0 := by
  classical
  rw [sector, Module.End.mem_eigenspace_iff]
  change (totalSz N d).mulVec v = _ • v ↔ _
  constructor
  · intro h σ hσ
    have he := congrFun h σ
    rw [totalSz_mulVec] at he
    simp only [Pi.smul_apply, smul_eq_mul] at he
    have hh : ((a : ℂ) - ∑ i, ((σ i : ℕ) : ℂ)) * v σ = 0 := by linear_combination he
    rcases mul_eq_zero.mp hh with hh | hv
    · exfalso; apply hσ
      exact_mod_cast (sub_eq_zero.mp hh).symm
    · exact hv
  · intro h
    funext σ
    rw [totalSz_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hh : (∑ i, (σ i : ℕ)) = a
    · have hh' : ∑ i, ((σ i : ℕ) : ℂ) = (a : ℂ) := by exact_mod_cast hh
      rw [hh']; ring
    · simp [h σ hh]

theorem exchange_apply {N d : ℕ} (i j : Fin N) (hij : i ≠ j) (σ τ : Fin N → Fin d) :
    exchange d i j σ τ =
    (if σ = τ then (((d : ℂ)-1)/2 - (σ i : ℕ)) * (((d : ℂ)-1)/2 - (σ j : ℕ)) else 0) +
    (if ∀ k, k ≠ i → k ≠ j → σ k = τ k then
      (2 : ℂ)⁻¹ * (sp d (σ i) (τ i) * sm d (σ j) (τ j) +
                     sm d (σ i) (τ i) * sp d (σ j) (τ j)) else 0) := by
  classical
  simp only [exchange, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, site_prod i j hij]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · simp only [if_pos h]
    congr 1
    unfold sz
    simp only [Matrix.diagonal_apply]
    by_cases hσ : σ = τ
    · subst τ; simp
    · rw [if_neg hσ]
      by_cases hi : σ i = τ i
      · have hj : σ j ≠ τ j := by
          intro he; apply hσ; funext k
          by_cases hik : k = i
          · subst k; exact hi
          by_cases hjk : k = j
          · subst k; exact he
          exact h k hik hjk
        simp [hi, hj]
      · simp [hi]
  · have hσ : σ ≠ τ := fun he => h (by subst τ; simp)
    simp [h, hσ]

private theorem sp_zero_col {d : ℕ} (a b : Fin d) (hb : (b : ℕ) = 0) :
    sp d a b = 0 := by
  simp [sp, hb]

private theorem sp_one_col {d : ℕ} (a b : Fin d) (hb : (b : ℕ) = 1) :
    sp d a b = if (a : ℕ) = 0 then (Real.sqrt ((d : ℝ)-1) : ℂ) else 0 := by
  have he : (1 = (a : ℕ) + 1) ↔ (a : ℕ) = 0 := by omega
  simp [sp, hb, he]

private theorem sm_zero_col {d : ℕ} (a b : Fin d) (hb : (b : ℕ) = 0) :
    sm d a b = if (a : ℕ) = 1 then (Real.sqrt ((d : ℝ)-1) : ℂ) else 0 := by
  unfold sm sp
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, hb, zero_add]
  split_ifs with h <;> simp [h]

theorem exchange_vacuum {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) (hτ : ∀ k, (τ k : ℕ) = 0) :
    exchange d i j σ τ = if σ = τ then (((d : ℂ)-1)/2)^2 else 0 := by
  rw [exchange_apply i j hij]
  simp only [sp_zero_col _ _ (hτ i), sp_zero_col _ _ (hτ j), zero_mul, mul_zero, add_zero]
  by_cases h : σ = τ
  · subst σ; simp [hτ, pow_two]
  · simp [h]

private theorem ring_nofix {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : i ≠ finRotate N i := by
  haveI : NeZero N := ⟨by omega⟩
  rw [finRotate_apply]
  intro he
  have hh := congrArg Fin.val he
  simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega)] at hh
  have hi := i.isLt
  by_cases h : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt h] at hh; omega
  · have hs : i.val + 1 = N := by omega
    rw [hs, Nat.mod_self] at hh; omega

theorem hamiltonian_vacuum_col {N d : ℕ} (hN : 2 ≤ N) (σ τ : Fin N → Fin d)
    (hτ : ∀ k, (τ k : ℕ) = 0) :
    hamiltonian N d σ τ = if σ = τ then (N : ℂ) * (((d : ℂ)-1)/2)^2 else 0 := by
  classical
  simp only [hamiltonian, Matrix.sum_apply, exchange_vacuum _ _ (ring_nofix hN _) _ _ hτ]
  by_cases h : σ = τ <;> simp [h]

private def vacuum {N d : ℕ} (hd : 2 ≤ d) : Fin N → Fin d := fun _ => ⟨0, by omega⟩

private theorem vacuum_sum_eq {N d : ℕ} (hd : 2 ≤ d) (σ : Fin N → Fin d) :
    (∑ i, (σ i : ℕ)) = 0 ↔ σ = vacuum hd := by
  constructor
  · intro h; funext i; apply Fin.ext
    have hh : (σ i : ℕ) ≤ ∑ j, (σ j : ℕ) := Finset.single_le_sum (f := fun j : Fin N => (σ j).val) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    change (σ i : ℕ) = 0
    omega
  · intro h; subst σ; simp [vacuum]

private noncomputable def vacuumVector {N d : ℕ} (hd : 2 ≤ d) : (Fin N → Fin d) → ℂ :=
  fun σ => if σ = vacuum hd then 1 else 0

private theorem vacuumVector_ne {N d : ℕ} (hd : 2 ≤ d) :
    (vacuumVector hd : (Fin N → Fin d) → ℂ) ≠ 0 := by
  intro h
  have hh := congrFun h (vacuum hd)
  simp [vacuumVector] at hh

theorem vacuum_sector_span {N d : ℕ} (hd : 2 ≤ d) :
    sector N d 0 = ℂ ∙ (vacuumVector hd) := by
  ext v
  rw [sector_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    use v (vacuum hd)
    funext σ
    by_cases he : σ = vacuum hd
    · subst σ; simp [vacuumVector]
    · have hs : (∑ i, (σ i : ℕ)) ≠ 0 := fun h0 => he ((vacuum_sum_eq hd σ).mp h0)
      simp [vacuumVector, he, h σ hs]
  · rintro ⟨c, rfl⟩ σ hσ
    have hne : σ ≠ vacuum hd := fun he => hσ ((vacuum_sum_eq hd σ).mpr he)
    simp [vacuumVector, hne]

private theorem vacuumH {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) :
    (hamiltonian N d).mulVec (vacuumVector hd) =
       ((N : ℂ) * (((d : ℂ)-1)/2)^2) • (vacuumVector hd) := by
  classical
  funext σ
  simp only [Matrix.mulVec, dotProduct, vacuumVector, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (vacuum hd)]
  · rw [if_pos rfl, mul_one, hamiltonian_vacuum_col hN _ _ (fun _ => rfl)]
    split_ifs <;> simp
  · intro b _ hb; simp [hb]
  · simp

private theorem vacuumT {N d : ℕ} (hd : 2 ≤ d) :
    (shift N d).mulVec (vacuumVector hd) = vacuumVector hd := by
  classical
  funext σ
  simp only [Matrix.mulVec, dotProduct, vacuumVector, shift, Matrix.of_apply]
  rw [Finset.sum_eq_single (vacuum hd)]
  · have he : (vacuum hd : Fin N → Fin d) ∘ (finRotate N).symm = vacuum hd := rfl
    rw [he]
    simp
  · intro b _ hb; simp [hb]
  · simp

theorem vacuum_case {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) :
    ∃ E : ℝ, IsLeast (sectorLevels N d 0) E ∧
      Module.finrank ℂ (lowestSpace N d 0 E) = 1 ∧
      ∀ v ∈ lowestSpace N d 0 E, (shift N d).mulVec v = v := by
  let E : ℝ := (N : ℝ) * (((d : ℝ)-1)/2)^2
  have hEv : (hamiltonian N d).mulVec (vacuumVector hd) = (E : ℂ) • vacuumVector hd := by
    simpa [E] using vacuumH hN hd
  have hmem : vacuumVector hd ∈ sector N d 0 := by
    rw [vacuum_sector_span hd]
    exact Submodule.mem_span_singleton_self _
  have hspan := vacuum_sector_span (N := N) hd
  have allH : ∀ v ∈ sector N d 0, (hamiltonian N d).mulVec v = (E : ℂ) • v := by
    intro v hv
    rw [hspan, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    rw [Matrix.mulVec_smul, hEv, smul_comm]
  have heq : lowestSpace N d 0 E = sector N d 0 := by
    ext v
    change (v ∈ sector N d 0 ∧ v ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E : ℂ)) ↔ _
    rw [Module.End.mem_eigenspace_iff]
    change (v ∈ sector N d 0 ∧ (hamiltonian N d).mulVec v = (E : ℂ) • v) ↔ _
    exact ⟨And.left, fun hv => ⟨hv, allH v hv⟩⟩
  refine ⟨E, ⟨⟨vacuumVector hd, hmem, vacuumVector_ne hd, hEv⟩, ?_⟩, ?_, ?_⟩
  · rintro e ⟨v,hv,hne,hev⟩
    have he := (allH v hv).symm.trans hev
    have hc := smul_left_injective ℂ hne he
    exact le_of_eq (by exact_mod_cast hc)
  · rw [heq,hspan,finrank_span_singleton (vacuumVector_ne hd)]
  · intro v hv
    rw [heq,hspan,Submodule.mem_span_singleton] at hv
    obtain ⟨c,rfl⟩ := hv
    rw [Matrix.mulVec_smul, vacuumT hd]


private def magnon {N d : ℕ} (hd : 2 ≤ d) (i : Fin N) : Fin N → Fin d :=
  fun k => if k = i then ⟨1, by omega⟩ else ⟨0, by omega⟩

private theorem magnon_val {N d : ℕ} (hd : 2 ≤ d) (i k : Fin N) :
    (magnon hd i k : ℕ) = if k = i then 1 else 0 := by
  unfold magnon
  split_ifs <;> rfl

private theorem magnon_injective {N d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (magnon (N := N) hd) := by
  intro i j h
  have hh := congrArg (fun f : Fin N → Fin d => (f i : ℕ)) h
  simp [magnon_val] at hh
  by_contra he
  simp [he] at hh

private theorem magnon_sum_eq {N d : ℕ} (hd : 2 ≤ d) (σ : Fin N → Fin d) :
    (∑ i, (σ i : ℕ)) = 1 ↔ ∃ j, σ = magnon hd j := by
  classical
  constructor
  · intro h
    have hex : ∃ j, (σ j : ℕ) ≠ 0 := by
      by_contra! hh
      simp [hh] at h
    obtain ⟨j,hj⟩ := hex
    have hjle : (σ j : ℕ) ≤ ∑ i, (σ i : ℕ) := Finset.single_le_sum (f := fun i : Fin N => (σ i).val) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    have hj1 : (σ j : ℕ) = 1 := by omega
    have hs : (∑ i ∈ Finset.univ.erase j, (σ i : ℕ)) = 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at h
      omega
    refine ⟨j, ?_⟩
    funext i; apply Fin.ext
    rw [magnon_val]
    by_cases hi : i = j
    · subst i; simp [hj1]
    · rw [if_neg hi]
      have hh : (σ i : ℕ) ≤ ∑ i ∈ Finset.univ.erase j, (σ i : ℕ) :=
        Finset.single_le_sum (f := fun k : Fin N => (σ k).val) (fun k _ => Nat.zero_le _) (by simp [hi])
      omega
  · rintro ⟨j,rfl⟩
    simp [magnon_val]

private theorem magnon_val_eq {N d : ℕ} (hd : 2 ≤ d) (i k : Fin N) :
    ((magnon hd i k : ℕ) : ℂ) = if k = i then 1 else 0 := by
  rw [magnon_val]; split_ifs <;> simp

private noncomputable def insertMagnon {N d : ℕ} (hd : 2 ≤ d) (v : Fin N → ℂ) :
    (Fin N → Fin d) → ℂ := fun σ => ∑ i, if σ = magnon hd i then v i else 0

private theorem insertMagnon_at {N d : ℕ} (hd : 2 ≤ d) (v : Fin N → ℂ) (i : Fin N) :
    insertMagnon hd v (magnon hd i) = v i := by
  unfold insertMagnon
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [show magnon hd i ≠ magnon hd b from (magnon_injective hd).ne (Ne.symm hb)]
  · simp

private theorem insertMagnon_zero {N d : ℕ} (hd : 2 ≤ d) (v : Fin N → ℂ)
    (σ : Fin N → Fin d) (hσ : ¬∃ j, σ = magnon hd j) :
    insertMagnon hd v σ = 0 := by
  unfold insertMagnon
  apply Finset.sum_eq_zero
  intro i _; exact if_neg (fun h => hσ ⟨i,h⟩)

private theorem insertMagnon_mem {N d : ℕ} (hd : 2 ≤ d) (v : Fin N → ℂ) :
    insertMagnon hd v ∈ sector N d 1 := by
  rw [sector_iff]; intro σ hσ; apply insertMagnon_zero
  simpa only [← magnon_sum_eq hd] using hσ

private theorem insertMagnon_surj {N d : ℕ} (hd : 2 ≤ d) (v : (Fin N → Fin d) → ℂ)
    (hv : v ∈ sector N d 1) :
    insertMagnon hd (fun i => v (magnon hd i)) = v := by
  funext σ
  by_cases hσ : ∃ j, σ = magnon hd j
  · obtain ⟨j,rfl⟩ := hσ; simp [insertMagnon_at]
  · rw [insertMagnon_zero hd _ _ hσ]
    exact ((sector_iff v).mp hv σ (fun h => hσ ((magnon_sum_eq hd σ).mp h))).symm

private theorem magnon_shift {N d : ℕ} (hd : 2 ≤ d) (i : Fin N) :
    magnon hd i ∘ (finRotate N).symm = magnon hd (finRotate N i) := by
  funext k; apply Fin.ext
  simp only [Function.comp_apply,magnon_val,Equiv.symm_apply_eq]

private theorem insertMagnon_shift {N d : ℕ} (hd : 2 ≤ d) (v : Fin N → ℂ) :
    (shift N d).mulVec (insertMagnon hd v) = insertMagnon hd (v ∘ (finRotate N).symm) := by
  classical
  funext σ
  simp only [Matrix.mulVec, dotProduct, shift, Matrix.of_apply]
  let τ := σ ∘ finRotate N
  have he : σ = τ ∘ (finRotate N).symm := by
    funext k; simp only [τ,Function.comp_apply,Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single τ]
  · rw [if_pos he, one_mul]
    by_cases hσ : ∃ j, σ = magnon hd j
    · obtain ⟨j,rfl⟩ := hσ
      have hτ : τ = magnon hd ((finRotate N).symm j) := by
        funext k; apply Fin.ext; simp only [τ,Function.comp_apply,magnon_val,Equiv.eq_symm_apply]
      rw [hτ,insertMagnon_at,insertMagnon_at]; rfl
    · rw [insertMagnon_zero hd _ _ hσ, insertMagnon_zero hd _ _]
      intro ⟨j,hj⟩
      exact hσ ⟨finRotate N j, by rw [he,hj,magnon_shift]⟩
  · intro b _ hb; rw [if_neg]
    · simp
    · intro h; apply hb
      funext k
      change b k = σ (finRotate N k)
      rw [h]
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
  · simp


private theorem magnon_exchange {N d : ℕ} (hd : 2 ≤ d)
    (i j : Fin N) (hij : i ≠ j) (σ : Fin N → Fin d) (k : Fin N) :
    exchange d i j σ (magnon hd k) =
    (if σ = magnon hd k then
      (((d : ℂ)-1)/2 - (if i=k then 1 else 0)) *
      (((d : ℂ)-1)/2 - (if j=k then 1 else 0)) else 0) +
    (if i=k ∧ σ = magnon hd j then ((d : ℂ)-1)/2 else 0) +
    (if j=k ∧ σ = magnon hd i then ((d : ℂ)-1)/2 else 0) := by
  classical
  rw [exchange_apply i j hij]
  have diag : (if σ = magnon hd k then
      (((d : ℂ)-1)/2 - (σ i : ℕ)) * (((d : ℂ)-1)/2 - (σ j : ℕ)) else 0) =
    (if σ = magnon hd k then
      (((d : ℂ)-1)/2 - (if i=k then 1 else 0)) *
      (((d : ℂ)-1)/2 - (if j=k then 1 else 0)) else 0) := by
    by_cases h : σ = magnon hd k
    · subst σ; simp only [if_pos rfl, magnon_val_eq]
    · simp only [if_neg h]
  rw [diag, add_assoc]
  congr 1
  have hsq : (Real.sqrt ((d : ℝ)-1) : ℂ) * (Real.sqrt ((d : ℝ)-1) : ℂ) = (d : ℂ)-1 := by
    have h : 0 ≤ (d : ℝ)-1 := by
      have hx : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      linarith
    exact_mod_cast (Real.mul_self_sqrt h)
  by_cases hi : i = k
  · subst k
    have hj : j ≠ i := Ne.symm hij
    rw [sp_one_col (σ i) (magnon hd i i) (by simp [magnon_val]),
      sm_zero_col (σ j) (magnon hd i j) (by simp [magnon_val,hj]),
      sp_zero_col (σ j) (magnon hd i j) (by simp [magnon_val,hj])]
    have he : (∀ l, l ≠ i → l ≠ j → σ l = magnon hd i l) ∧
      (σ i : ℕ) = 0 ∧ (σ j : ℕ) = 1 ↔ σ = magnon hd j := by
      constructor
      · rintro ⟨h,h1,h2⟩
        funext l; apply Fin.ext
        rw [magnon_val]
        by_cases hli : l=i
        · subst l; simp [hij,h1]
        by_cases hlj : l=j
        · subst l; simp [h2]
        rw [h l hli hlj,magnon_val,if_neg hli,if_neg hlj]
      · intro h; subst σ
        simp [magnon_val,hij]
        intro l hli hlj; apply Fin.ext; simp [magnon_val,hli,hlj]
    simp only [mul_zero,add_zero, true_and, hj, false_and, if_false, add_zero]
    by_cases hh : σ = magnon hd j
    · obtain ⟨h0,h1,h2⟩ := he.mpr hh
      rw [if_pos h0, if_pos h1, if_pos h2, if_pos hh, hsq]; ring
    · rw [if_neg hh]
      by_cases h0 : ∀ l, l ≠ i → l ≠ j → σ l = magnon hd i l
      · rw [if_pos h0]
        by_cases h1 : (σ i : ℕ) = 0
        · have h2 : (σ j : ℕ) ≠ 1 := fun h2 => hh (he.mp ⟨h0,h1,h2⟩)
          simp [h1,h2]
        · simp [h1]
      · rw [if_neg h0]
  · by_cases hj : j=k
    · subst k
      rw [sm_zero_col (σ i) (magnon hd j i) (by simp [magnon_val,hi]),
        sp_one_col (σ j) (magnon hd j j) (by simp [magnon_val]),
        sp_zero_col (σ i) (magnon hd j i) (by simp [magnon_val,hi])]
      have he : (∀ l, l ≠ i → l ≠ j → σ l = magnon hd j l) ∧
        (σ i : ℕ) = 1 ∧ (σ j : ℕ) = 0 ↔ σ = magnon hd i := by
        constructor
        · rintro ⟨h,h1,h2⟩
          funext l; apply Fin.ext
          rw [magnon_val]
          by_cases hli : l=i
          · subst l; simp [h1]
          by_cases hlj : l=j
          · subst l; simp [Ne.symm hij,h2]
          rw [h l hli hlj,magnon_val,if_neg hli,if_neg hlj]
        · intro h; subst σ
          simp [magnon_val,Ne.symm hij]
          intro l hli hlj; apply Fin.ext; simp [magnon_val,hli,hlj]
      simp only [zero_mul,zero_add, hi, false_and, if_false, true_and]
      by_cases hh : σ = magnon hd i
      · obtain ⟨h0,h1,h2⟩ := he.mpr hh
        rw [if_pos h0, if_pos h1, if_pos h2, if_pos hh, hsq]; ring
      · rw [if_neg hh]
        by_cases h0 : ∀ l, l ≠ i → l ≠ j → σ l = magnon hd j l
        · rw [if_pos h0]
          by_cases h1 : (σ i : ℕ) = 1
          · have h2 : (σ j : ℕ) ≠ 0 := fun h2 => hh (he.mp ⟨h0,h1,h2⟩)
            simp [h1,h2]
          · simp [h1]
        · rw [if_neg h0]
    · rw [sp_zero_col (σ i) (magnon hd k i) (by simp [magnon_val,hi]),
          sp_zero_col (σ j) (magnon hd k j) (by simp [magnon_val,hj])]
      simp [hi,hj]

private theorem hamiltonian_magnon_col {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d)
    (σ : Fin N → Fin d) (k : Fin N) :
    hamiltonian N d σ (magnon hd k) =
      (if σ = magnon hd k then (N : ℂ)*(((d : ℂ)-1)/2)^2 - ((d : ℂ)-1) else 0) +
      (if σ = magnon hd (finRotate N k) then ((d : ℂ)-1)/2 else 0) +
      (if σ = magnon hd ((finRotate N).symm k) then ((d : ℂ)-1)/2 else 0) := by
  classical
  simp only [hamiltonian,Matrix.sum_apply,magnon_exchange hd _ _ (ring_nofix hN _) _ _,Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases hσ : σ = magnon hd k
      · simp only [if_pos hσ]
        let s : ℂ := ((d : ℂ)-1)/2
        change ∑ i : Fin N, (s - (if i=k then 1 else 0)) * (s - (if finRotate N i=k then 1 else 0)) = _
        have hsplit (i : Fin N) :
            (s - (if i=k then 1 else 0)) * (s - (if finRotate N i=k then 1 else 0)) =
            s^2 - (if i=k then s else 0) - (if finRotate N i=k then s else 0) := by
          have hn := ring_nofix hN i
          split_ifs with h1 h2 <;> try ring
          exfalso; exact hn (h1.trans h2.symm)
        simp_rw [hsplit, Finset.sum_sub_distrib]
        have hsum : (∑ i : Fin N, if finRotate N i = k then s else 0) = s := by
          simpa using (Equiv.sum_comp (finRotate N) (fun i : Fin N => if i=k then s else 0))
        rw [hsum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        dsimp [s]; ring
      · simp [hσ]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb]
      · simp
  · rw [Finset.sum_eq_single ((finRotate N).symm k)]
    · simp only [Equiv.apply_symm_apply, true_and]
    · intro b _ hb; rw [if_neg]
      intro hh; exact hb ((finRotate N).eq_symm_apply.mpr hh.1)
    · simp


private theorem insertMagnon_H {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) (v : Fin N → ℂ) :
    (hamiltonian N d).mulVec (insertMagnon hd v) =
    insertMagnon hd (fun j => ((N : ℂ)*(((d : ℂ)-1)/2)^2 - ((d : ℂ)-1))*v j +
      (((d : ℂ)-1)/2) * (v ((finRotate N).symm j) + v (finRotate N j))) := by
  classical
  funext σ
  simp only [Matrix.mulVec, dotProduct, insertMagnon, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsum (k : Fin N) : ∑ τ : Fin N → Fin d,
    hamiltonian N d σ τ * (if τ = magnon hd k then v k else 0) =
      hamiltonian N d σ (magnon hd k) * v k := by
    rw [Finset.sum_eq_single (magnon hd k)]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp_rw [hsum, hamiltonian_magnon_col hN hd, add_mul, Finset.sum_add_distrib]
  conv_lhs =>
    enter [1,2]
    rw [← Equiv.sum_comp (finRotate N).symm]
  conv_lhs =>
    enter [2]
    rw [← Equiv.sum_comp (finRotate N)]
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

private noncomputable def magnonEquiv {N d : ℕ} (hd : 2 ≤ d) :
    (Fin N → ℂ) ≃ₗ[ℂ] sector N d 1 where
  toFun v := ⟨insertMagnon hd v,insertMagnon_mem hd v⟩
  invFun w i := w.val (magnon hd i)
  left_inv v := funext (insertMagnon_at hd v)
  right_inv w := Subtype.ext (insertMagnon_surj hd w.val w.property)
  map_add' v w := by
    apply Subtype.ext; funext σ
    change insertMagnon hd (v+w) σ = insertMagnon hd v σ + insertMagnon hd w σ
    simp only [insertMagnon, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _; split_ifs <;> simp
  map_smul' c v := by
    apply Subtype.ext; funext σ
    change insertMagnon hd (c • v) σ = c * insertMagnon hd v σ
    simp only [insertMagnon, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _; split_ifs <;> simp


private noncomputable def magnonFourier {N d : ℕ} [NeZero N] (hd : 2 ≤ d) :
    (ZMod N → ℂ) ≃ₗ[ℂ] sector N d 1 :=
  (ZMod.dft (N:=N) (E:=ℂ)).symm ≪≫ₗ
    (LinearEquiv.funCongrLeft ℂ ℂ (ZMod.finEquiv N).toEquiv) ≪≫ₗ magnonEquiv hd

private theorem finEquiv_rotate {N : ℕ} [NeZero N] (i : Fin N) :
    ZMod.finEquiv N (finRotate N i) = ZMod.finEquiv N i + 1 := by
  rw [finRotate_apply, map_add, map_one]

private theorem finEquiv_rotate_symm {N : ℕ} [NeZero N] (i : Fin N) :
    ZMod.finEquiv N ((finRotate N).symm i) = ZMod.finEquiv N i - 1 := by
  rw [finRotate_symm_apply, map_sub, map_one]

private theorem magnonFourier_apply {N d : ℕ} [NeZero N] (hd : 2 ≤ d) (f : ZMod N → ℂ) :
    (magnonFourier hd f).val = insertMagnon hd (fun i => (ZMod.dft (N:=N) (E:=ℂ)).symm f (ZMod.finEquiv N i)) := rfl

private noncomputable def dispersion (N d : ℕ) [NeZero N] (k : ZMod N) : ℝ :=
  (N : ℝ)*(((d : ℝ)-1)/2)^2 - ((d : ℝ)-1) +
    ((d : ℝ)-1) * Real.cos (2*Real.pi*(k.val : ℝ)/(N : ℝ))

private theorem fourierDiag_H {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 2 ≤ d)
    (f : ZMod N → ℂ) :
    (hamiltonian N d).mulVec (magnonFourier hd f).val =
      (magnonFourier hd (fun k => (dispersion N d k : ℂ) * f k)).val := by
  let v := (ZMod.dft (N:=N) (E:=ℂ)).symm f
  let A : ℂ := (N : ℂ)*(((d : ℂ)-1)/2)^2 - ((d : ℂ)-1)
  let s : ℂ := ((d : ℂ)-1)/2
  rw [magnonFourier_apply,insertMagnon_H hN hd,magnonFourier_apply]
  have hcir : (ZMod.dft (N:=N) (E:=ℂ)).symm (fun k => (dispersion N d k : ℂ) * f k) =
      SpinFourier.circ A s v := by
    apply (ZMod.dft (N:=N) (E:=ℂ)).injective
    rw [LinearEquiv.apply_symm_apply]
    funext k; rw [SpinFourier.dft_circ,SpinFourier.char_sum]
    have he : ZMod.dft v = f := LinearEquiv.apply_symm_apply _ _
    rw [he]
    simp only [dispersion, A, s, Complex.ofReal_add, Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_one]
    ring
  rw [hcir]
  congr 1; funext j
  rw [finEquiv_rotate,finEquiv_rotate_symm]
  rfl

private theorem fourierDiag_T {N d : ℕ} [NeZero N] (hd : 2 ≤ d) (f : ZMod N → ℂ) :
    (shift N d).mulVec (magnonFourier hd f).val =
      (magnonFourier hd (fun k => ZMod.stdAddChar (-k)*f k)).val := by
  let v := (ZMod.dft (N:=N) (E:=ℂ)).symm f
  rw [magnonFourier_apply,insertMagnon_shift,magnonFourier_apply]
  have htr : (ZMod.dft (N:=N) (E:=ℂ)).symm (fun k => ZMod.stdAddChar (-k)*f k) =
      fun j => v (j-1) := by
    apply (ZMod.dft (N:=N) (E:=ℂ)).injective
    rw [LinearEquiv.apply_symm_apply]
    funext k; rw [SpinFourier.dft_translate]
    simp [v]
  rw [htr]
  congr 1; funext j
  simp only [Function.comp_apply,finEquiv_rotate_symm]
  rfl


private theorem magnonH_iff {N d : ℕ} [NeZero N] (hN : 2 ≤ N) (hd : 2 ≤ d)
    (f : ZMod N → ℂ) (E : ℝ) :
    (hamiltonian N d).mulVec (magnonFourier hd f).val = (E : ℂ) • (magnonFourier hd f).val ↔
      ∀ k, dispersion N d k ≠ E → f k = 0 := by
  rw [fourierDiag_H hN hd]
  have he : (E : ℂ) • (magnonFourier hd f).val = (magnonFourier hd ((E : ℂ) • f)).val := by
    rw [_root_.map_smul]; rfl
  rw [he,Subtype.coe_inj,(magnonFourier hd).injective.eq_iff]
  constructor
  · intro h k hk
    have hh := congrFun h k
    change (dispersion N d k : ℂ) * f k = (E : ℂ) * f k at hh
    have hz : ((dispersion N d k : ℂ) - (E : ℂ)) * f k = 0 := by linear_combination hh
    exact (mul_eq_zero.mp hz).resolve_left (by simpa [sub_eq_zero] using hk)
  · intro h; funext k
    change (dispersion N d k : ℂ) * f k = (E : ℂ) * f k
    by_cases hk : dispersion N d k = E
    · simp [hk]
    · simp [h k hk]

private theorem magnonT_iff {N d : ℕ} [NeZero N] (hd : 2 ≤ d)
    (f : ZMod N → ℂ) (q : ℤ) :
    (shift N d).mulVec (magnonFourier hd f).val =
      Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (N : ℂ)) • (magnonFourier hd f).val ↔
      ∀ k, -k ≠ (q : ZMod N) → f k = 0 := by
  rw [fourierDiag_T hd]
  rw [← ZMod.stdAddChar_coe]
  have he : ZMod.stdAddChar (q : ZMod N) • (magnonFourier hd f).val =
      (magnonFourier hd (ZMod.stdAddChar (q : ZMod N) • f)).val := by rw [_root_.map_smul]; rfl
  rw [he,Subtype.coe_inj,(magnonFourier hd).injective.eq_iff]
  have hinj : Function.Injective (ZMod.stdAddChar (N:=N)) := by
    intro a b h; apply ZMod.injective_toCircle
    exact Subtype.ext h
  constructor
  · intro h k hk
    have hh := congrFun h k
    change ZMod.stdAddChar (-k) * f k = ZMod.stdAddChar (q : ZMod N) * f k at hh
    have hz : (ZMod.stdAddChar (-k) - ZMod.stdAddChar (q : ZMod N)) * f k = 0 := by linear_combination hh
    exact (mul_eq_zero.mp hz).resolve_left (fun h0 => hk (hinj (sub_eq_zero.mp h0)))
  · intro h; funext k
    change ZMod.stdAddChar (-k) * f k = ZMod.stdAddChar (q : ZMod N) * f k
    by_cases hk : -k = (q : ZMod N)
    · rw [hk]
    · simp [h k hk]

private theorem least_dispersion {N d : ℕ} [NeZero N] (hN : 3 ≤ N) (hd : 2 ≤ d) (ho : Odd N)
    (k : ZMod N) : dispersion N d (↑(N/2) : ZMod N) ≤ dispersion N d k ∧
      (dispersion N d (↑(N/2) : ZMod N) = dispersion N d k ↔
       k = ↑(N/2) ∨ k = ↑(N/2+1)) := by
  have h1 : N/2 < N := by omega
  have h2 : N/2+1 < N := by omega
  have hlim := SpinFourier.cos_min_odd hN ho (ZMod.val_lt k)
  have hv1 : (↑(N/2) : ZMod N).val = N/2 := ZMod.val_natCast_of_lt h1
  have hv2 : (↑(N/2+1) : ZMod N).val = N/2+1 := ZMod.val_natCast_of_lt h2
  have hpos : 0 < (d:ℝ)-1 := by
    have h' : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold dispersion
  rw [hv1]
  refine ⟨?_, ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hlim.1 hpos.le]
  · constructor
    · intro h
      have hh : Real.cos (2 * Real.pi * (N/2:ℕ) / (N:ℝ)) =
          Real.cos (2 * Real.pi * k.val / (N:ℝ)) := by
        have hh := (mul_left_cancel₀ hpos.ne' (show ((d:ℝ)-1) * Real.cos (2*Real.pi*(N/2:ℕ)/(N:ℝ)) =
          ((d:ℝ)-1)*Real.cos (2*Real.pi*k.val/(N:ℝ)) by linarith only [h]))
        exact hh
      rcases hlim.2.mp hh with hh | hh
      · left; exact (ZMod.val_injective N (hh.trans hv1.symm))
      · right; exact (ZMod.val_injective N (hh.trans hv2.symm))
    · intro h
      rcases h with h | h
      · subst k; rw [hv1]
      · subst k
        have hc := hlim.2.mpr (Or.inr hv2)
        rw [hv2] at hc
        rw [hv2, hc]


private noncomputable def modeEquiv {N d : ℕ} [NeZero N] (hd : 2 ≤ d)
    (U : Submodule ℂ ((Fin N → Fin d) → ℂ)) (hu : U ≤ sector N d 1)
    (S : Set (ZMod N))
    (hiff : ∀ f, (magnonFourier hd f).val ∈ U ↔ ∀ k ∉ S, f k = 0) :
    SpinFourier.supported S ≃ₗ[ℂ] U where
  toFun f := ⟨(magnonFourier hd f.val).val,(hiff _).2 f.property⟩
  invFun v := ⟨(magnonFourier hd).symm ⟨v.val,hu v.property⟩, (hiff _).1 (by
     rw [LinearEquiv.apply_symm_apply]; exact v.property)⟩
  left_inv f := by
    apply Subtype.ext
    exact LinearEquiv.symm_apply_apply _ _
  right_inv v := by
    apply Subtype.ext
    change ((magnonFourier hd) ((magnonFourier hd).symm ⟨v.val,hu v.property⟩)).val = v.val
    rw [LinearEquiv.apply_symm_apply]
  map_add' a b := by
    apply Subtype.ext
    change (magnonFourier hd (a.val+b.val)).val = (magnonFourier hd a.val).val+(magnonFourier hd b.val).val
    rw [map_add]; rfl
  map_smul' c a := by
    apply Subtype.ext
    change (magnonFourier hd (c • a.val)).val = c • (magnonFourier hd a.val).val
    rw [_root_.map_smul]; rfl

theorem magnon_case {N d : ℕ} (hN : 5 ≤ N) (ho : Odd N) (hd : 2 ≤ d) :
    ∃ E : ℝ, IsLeast (sectorLevels N d 1) E ∧
      Module.finrank ℂ (lowestSpace N d 1 E) = 2 ∧
      Module.finrank ℂ (↥(lowestSpace N d 1 E ⊓ shiftSpace N d ((N+1)/2 : ℕ))) = 1 ∧
      Module.finrank ℂ (↥(lowestSpace N d 1 E ⊓ shiftSpace N d (-((N+1)/2 : ℕ) : ℤ))) = 1 := by
  classical
  haveI : NeZero N := ⟨by omega⟩
  let p : ZMod N := (N/2 : ℕ)
  let q : ZMod N := (N/2+1 : ℕ)
  let S : Set (ZMod N) := {p,q}
  let E : ℝ := dispersion N d p
  have hmin (k : ZMod N) : E ≤ dispersion N d k := (least_dispersion (by omega) hd ho k).1
  have hset (k : ZMod N) : dispersion N d k = E ↔ k ∈ S := by
    rw [eq_comm]; simpa [E,S,p,q] using (least_dispersion (by omega) hd ho k).2
  have heq (f : ZMod N → ℂ) : (magnonFourier hd f).val ∈ lowestSpace N d 1 E ↔
      ∀ k ∉ S, f k = 0 := by
    change (magnonFourier hd f).val ∈ sector N d 1 ∧
      (magnonFourier hd f).val ∈ Module.End.eigenspace (Matrix.toLin' (hamiltonian N d)) (E : ℂ) ↔ _
    rw [and_iff_right (magnonFourier hd f).property, Module.End.mem_eigenspace_iff]
    change (hamiltonian N d).mulVec (magnonFourier hd f).val = (E : ℂ) • (magnonFourier hd f).val ↔ _
    rw [magnonH_iff (by omega) hd]
    simp only [ne_eq,hset]
  have hleast : IsLeast (sectorLevels N d 1) E := by
    let f : ZMod N → ℂ := fun k => if k=p then 1 else 0
    have hf : f ≠ 0 := by
      intro h; have hh := congrFun h p; simp [f] at hh
    have hmem : (magnonFourier hd f).val ∈ lowestSpace N d 1 E := (heq f).2 (by
      intro k hk; apply if_neg; intro he; apply hk; simp [S,he])
    have hne : (magnonFourier hd f).val ≠ 0 := by
      intro h; apply hf
      apply (magnonFourier hd).injective
      apply Subtype.ext
      simpa using h
    refine ⟨⟨_,hmem.1,hne, ?_⟩,?_⟩
    · exact Module.End.mem_eigenspace_iff.mp hmem.2
    · rintro e ⟨v,hv,hne',hev⟩
      let g := (magnonFourier hd).symm ⟨v,hv⟩
      have hg : (magnonFourier hd g).val = v := by simp [g]
      have hg' : g ≠ 0 := by
        intro h; apply hne'; rw [← hg,h,map_zero]; rfl
      have hall : ∀ k, dispersion N d k ≠ e → g k = 0 :=
        (magnonH_iff (by omega) hd g e).mp (by simpa [hg] using hev)
      by_contra! hh
      apply hg'
      funext k; apply hall; exact ne_of_gt (hh.trans_le (hmin k))
  have hpval : p.val = N/2 := ZMod.val_natCast_of_lt (by omega)
  have hqval : q.val = N/2+1 := ZMod.val_natCast_of_lt (by omega)
  have hpq : p ≠ q := by intro h; have hh := congrArg ZMod.val h; omega
  have hneg : -p = q := by
    obtain ⟨n,hn⟩ := ho
    apply neg_eq_iff_add_eq_zero.mpr
    change (N/2:ℕ) + ((N/2+1:ℕ) : ZMod N) = 0
    rw [← Nat.cast_add,show N/2+(N/2+1)=N by omega,ZMod.natCast_self]
  have hplus : ((N+1)/2 : ℕ) = N/2+1 := by obtain ⟨n,hn⟩ := ho; omega
  have dimS : Fintype.card S = 2 := by
    rw [Set.fintypeCard_eq_ncard]
    exact Set.ncard_pair hpq
  refine ⟨E,hleast,?_,?_,?_⟩
  · rw [← (modeEquiv hd (lowestSpace N d 1 E) inf_le_left S heq).finrank_eq,SpinFourier.dim_supported,dimS]
  · have hq' : (((N+1)/2:ℕ):ZMod N) = q := by simp [hplus,q]
    have hiff (f : ZMod N → ℂ) :
        (magnonFourier hd f).val ∈ lowestSpace N d 1 E ⊓ shiftSpace N d ((N+1)/2 : ℕ) ↔
        ∀ k ∉ ({p}:Set (ZMod N)), f k = 0 := by
      change (magnonFourier hd f).val ∈ lowestSpace N d 1 E ∧
        (magnonFourier hd f).val ∈ Module.End.eigenspace (Matrix.toLin' (shift N d)) _ ↔ _
      rw [heq, Module.End.mem_eigenspace_iff]
      change _ ∧ (shift N d).mulVec (magnonFourier hd f).val = _ ↔ _
      rw [magnonT_iff hd]
      simp only [Int.cast_natCast]
      rw [hq']
      have hk (k : ZMod N) : -k = q ↔ k = p := by rw [← hneg,neg_inj]
      simp only [ne_eq,hk,Set.mem_singleton_iff]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      intro k hk'; apply h; intro hkp; apply hk'; simp [S,hkp]
    let U := lowestSpace N d 1 E ⊓ shiftSpace N d ((N+1)/2 : ℕ)
    have hu : U ≤ sector N d 1 := inf_le_left.trans (show lowestSpace N d 1 E ≤ _ from inf_le_left)
    calc
      Module.finrank ℂ U = Module.finrank ℂ (SpinFourier.supported {p}) := (modeEquiv hd U hu {p} hiff).finrank_eq.symm
      _ = 1 := by rw [SpinFourier.dim_supported, Set.fintypeCard_eq_ncard,Set.ncard_singleton]
  · have hq' : -(((N+1)/2:ℕ):ZMod N) = p := by
      rw [hplus]; change -q = p; rw [← hneg,neg_neg]
    have hiff (f : ZMod N → ℂ) :
        (magnonFourier hd f).val ∈ lowestSpace N d 1 E ⊓ shiftSpace N d (-((N+1)/2 : ℕ) : ℤ) ↔
        ∀ k ∉ ({q}:Set (ZMod N)), f k = 0 := by
      change (magnonFourier hd f).val ∈ lowestSpace N d 1 E ∧
        (magnonFourier hd f).val ∈ Module.End.eigenspace (Matrix.toLin' (shift N d)) _ ↔ _
      rw [heq, Module.End.mem_eigenspace_iff]
      change _ ∧ (shift N d).mulVec (magnonFourier hd f).val = _ ↔ _
      rw [magnonT_iff hd]
      simp only [Int.cast_neg,Int.cast_natCast]
      rw [hq']
      have hk (k : ZMod N) : -k = p ↔ k = q := by rw [← neg_neg p,neg_inj, hneg]
      simp only [ne_eq,hk,Set.mem_singleton_iff]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      intro k hk'; apply h; intro hkq; apply hk'; simp [S,hkq]
    let U := lowestSpace N d 1 E ⊓ shiftSpace N d (-(((N+1)/2 : ℕ):ℤ))
    have hu : U ≤ sector N d 1 := inf_le_left.trans (show lowestSpace N d 1 E ≤ _ from inf_le_left)
    calc
      Module.finrank ℂ U = Module.finrank ℂ (SpinFourier.supported {q}) := (modeEquiv hd U hu {q} hiff).finrank_eq.symm
      _ = 1 := by rw [SpinFourier.dim_supported, Set.fintypeCard_eq_ncard,Set.ncard_singleton]



private theorem sm_transpose {d : ℕ} (a b : Fin d) : sm d a b = sp d b a := by
  simp only [sm,Matrix.conjTranspose_apply,sp,Matrix.of_apply]
  split_ifs <;> simp

private theorem sp_conj {d : ℕ} (a b : Fin d) : star (sp d a b) = sp d a b := by
  simp only [sp, Matrix.of_apply]
  split_ifs <;> simp

private theorem exchange_symm {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) : exchange d i j σ τ = star (exchange d i j τ σ) := by
  classical
  have heq : (∀ k, k ≠ i → k ≠ j → σ k = τ k) ↔ (∀ k, k ≠ i → k ≠ j → τ k = σ k) :=
    ⟨fun h k hki hkj => (h k hki hkj).symm,fun h k hki hkj => (h k hki hkj).symm⟩
  rw [exchange_apply i j hij,exchange_apply i j hij]
  by_cases h : σ = τ
  · subst τ
    simp [sm_transpose,sp_conj,star_add,star_mul]
    ring
  · have h' := Ne.symm h
    by_cases hh : ∀ k, k ≠ i → k ≠ j → σ k = τ k
    · simp only [if_neg h, if_neg h', if_pos hh, if_pos (heq.mp hh),zero_add,sm_transpose,
        star_mul, star_add,sp_conj]
      norm_num
      ring
    · simp [h,h',hh,heq.not.mp hh]

theorem hamiltonian_hermitian {N d : ℕ} (hN : 2 ≤ N) : (hamiltonian N d).IsHermitian := by
  change (hamiltonian N d)ᴴ = hamiltonian N d
  ext σ τ
  simp only [Matrix.conjTranspose_apply,hamiltonian,Matrix.sum_apply]
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (exchange_symm i _ (ring_nofix hN i) σ τ).symm

private theorem exchange_relabel {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (e : Equiv.Perm (Fin N)) (σ τ : Fin N → Fin d) :
    exchange d i j (σ ∘ e) (τ ∘ e) = exchange d (e i) (e j) σ τ := by
  classical
  rw [exchange_apply i j hij,exchange_apply (e i) (e j) (e.injective.ne hij)]
  have he : σ ∘ e = τ ∘ e ↔ σ = τ :=
    ⟨fun h => funext fun k => by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h (e.symm k),
      fun h => by rw [h]⟩
  have h2 : (∀ k, k ≠ i → k ≠ j → (σ ∘ e) k = (τ ∘ e) k) ↔
      ∀ k, k ≠ e i → k ≠ e j → σ k = τ k := by
    constructor
    · intro h k hi hj
      have h1 : e.symm k ≠ i := fun hh => hi (by rw [← hh,Equiv.apply_symm_apply])
      have h2 : e.symm k ≠ j := fun hh => hj (by rw [← hh,Equiv.apply_symm_apply])
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h _ h1 h2
    · intro h k hi hj; exact h _ (e.injective.ne hi) (e.injective.ne hj)
  simp only [Function.comp_apply] at h2
  simp only [he,h2,Function.comp_apply]

theorem hamiltonian_relabel {N d : ℕ} (hN : 2 ≤ N) (σ τ : Fin N → Fin d) :
    hamiltonian N d (σ ∘ finRotate N) (τ ∘ finRotate N) = hamiltonian N d σ τ := by
  simp only [hamiltonian,Matrix.sum_apply,exchange_relabel _ _ (ring_nofix hN _) (finRotate N)]
  exact Equiv.sum_comp (finRotate N) (fun i => exchange d i (finRotate N i) σ τ)

theorem shift_action {N d : ℕ} (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (shift N d).mulVec v σ = v (σ ∘ finRotate N) := by
  classical
  simp only [shift,Matrix.mulVec,dotProduct,Matrix.of_apply]
  let τ := σ ∘ finRotate N
  have he : σ = τ ∘ (finRotate N).symm := by
    funext k; simp only [τ,Function.comp_apply,Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single τ]
  · rw [if_pos he,one_mul]
  · intro b _ hb; rw [if_neg]
    · simp
    · intro h; apply hb; funext k
      change b k = σ (finRotate N k)
      rw [h]
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
  · simp

theorem commute_shift {N d : ℕ} (hN : 2 ≤ N) (v : (Fin N → Fin d) → ℂ) :
    (hamiltonian N d).mulVec ((shift N d).mulVec v) =
      (shift N d).mulVec ((hamiltonian N d).mulVec v) := by
  classical
  funext σ
  rw [shift_action]
  change (∑ τ, hamiltonian N d σ τ * (shift N d).mulVec v τ) =
      ∑ τ, hamiltonian N d (σ ∘ finRotate N) τ * v τ
  simp_rw [shift_action]
  let rot : Equiv.Perm (Fin N → Fin d) := Equiv.arrowCongr (finRotate N).symm (Equiv.refl _)
  conv_rhs => rw [← Equiv.sum_comp rot]
  apply Finset.sum_congr rfl
  intro τ _
  have hrot : rot τ = τ ∘ finRotate N := rfl
  rw [hrot,hamiltonian_relabel hN]

private theorem sp_nonzero {d : ℕ} (a b : Fin d) (h : sp d a b ≠ 0) : (b : ℕ) = (a : ℕ)+1 := by
  by_contra hh; apply h; simp [sp,hh]

private theorem config_sum_eq {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) (h : ∀ k, k ≠ i → k ≠ j → σ k = τ k)
    (hij' : (σ i : ℕ) + (σ j : ℕ) = (τ i : ℕ)+(τ j : ℕ)) :
    ∑ k, (σ k : ℕ) = ∑ k, (τ k : ℕ) := by
  classical
  have he : ∑ k ∈ (Finset.univ.erase i).erase j, (σ k : ℕ) =
      ∑ k ∈ (Finset.univ.erase i).erase j, (τ k : ℕ) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hk
    rw [h k hk.2 hk.1]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add _ _ (show j ∈ Finset.univ.erase i by simp [Ne.symm hij]),
      ← Finset.sum_erase_add _ _ (show j ∈ Finset.univ.erase i by simp [Ne.symm hij])]
  omega

private theorem exchange_preserves {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) (h : (∑ k, (σ k : ℕ)) ≠ ∑ k, (τ k : ℕ)) :
    exchange d i j σ τ = 0 := by
  classical
  have hne : σ ≠ τ := fun hh => h (by rw [hh])
  rw [exchange_apply i j hij,if_neg hne,zero_add]
  by_cases he : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · rw [if_pos he,sm_transpose,sm_transpose]
    have h1 : sp d (σ i) (τ i) * sp d (τ j) (σ j) = 0 := by
      by_contra hh
      have h1 := sp_nonzero _ _ (left_ne_zero_of_mul hh)
      have h2 := sp_nonzero _ _ (right_ne_zero_of_mul hh)
      exact h (config_sum_eq i j hij σ τ he (by omega))
    have h2 : sp d (τ i) (σ i) * sp d (σ j) (τ j) = 0 := by
      by_contra hh
      have h1 := sp_nonzero _ _ (left_ne_zero_of_mul hh)
      have h2 := sp_nonzero _ _ (right_ne_zero_of_mul hh)
      exact h (config_sum_eq i j hij σ τ he (by omega))
    rw [h1,h2,add_zero,mul_zero]
  · rw [if_neg he]

theorem sector_invariant_H {N d a : ℕ} (hN : 2 ≤ N) (v : (Fin N → Fin d) → ℂ)
    (hv : v ∈ sector N d a) : (hamiltonian N d).mulVec v ∈ sector N d a := by
  rw [sector_iff] at hv ⊢
  intro σ hσ
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro τ _
  by_cases ht : (∑ k, (τ k : ℕ)) = a
  · have hne : (∑ k, (σ k : ℕ)) ≠ ∑ k, (τ k : ℕ) := by rwa [ht]
    have hz : hamiltonian N d σ τ = 0 := by
      simp only [hamiltonian,Matrix.sum_apply,exchange_preserves _ _ (ring_nofix hN _) _ _ hne,Finset.sum_const_zero]
    rw [hz,zero_mul]
  · rw [hv τ ht,mul_zero]

theorem sector_invariant_T {N d a : ℕ} (v : (Fin N → Fin d) → ℂ)
    (hv : v ∈ sector N d a) : (shift N d).mulVec v ∈ sector N d a := by
  rw [sector_iff] at hv ⊢
  intro σ hσ
  rw [shift_action]
  apply hv
  have he := Equiv.sum_comp (finRotate N) (fun i : Fin N => (σ i : ℕ))
  change (∑ i, (σ (finRotate N i) : ℕ)) ≠ a
  rw [he]; exact hσ

private theorem shift_pow_action {N d : ℕ} (v : (Fin N → Fin d) → ℂ) (n : ℕ)
    (σ : Fin N → Fin d) :
    (((Matrix.toLin' (shift N d)) ^ n) v) σ = v (fun k => σ (((finRotate N) ^ n : Equiv.Perm (Fin N)) k)) := by
  induction n generalizing σ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((shift N d).mulVec (((Matrix.toLin' (shift N d)) ^ n) v)) σ = _
    rw [shift_action,ih]
    congr 1
    funext k
    simp only [Function.comp_apply,pow_succ',Equiv.Perm.mul_apply]

theorem shift_pow_N {N d : ℕ} (hN : 2 ≤ N) :
    (Matrix.toLin' (shift N d)) ^ N = 1 := by
  have horder := (isCycle_finRotate_of_le hN).orderOf
  rw [support_finRotate_of_le hN,Finset.card_univ,Fintype.card_fin] at horder
  have hp := pow_orderOf_eq_one (finRotate N)
  rw [horder] at hp
  apply LinearMap.ext; intro v; funext σ
  rw [shift_pow_action,hp]
  rfl

private theorem lowestSpace_invariant_T {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ)
    (v : (Fin N → Fin d) → ℂ) (hv : v ∈ lowestSpace N d a E) :
    (shift N d).mulVec v ∈ lowestSpace N d a E := by
  refine ⟨sector_invariant_T v hv.1,?_⟩
  have he : (hamiltonian N d).mulVec v = (E : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv.2
  apply Module.End.mem_eigenspace_iff.mpr
  change (hamiltonian N d).mulVec ((shift N d).mulVec v) = _
  rw [commute_shift hN,he,Matrix.mulVec_smul]

private noncomputable def Tenergy {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) :
    Module.End ℂ (lowestSpace N d a E) :=
  (Matrix.toLin' (shift N d)).restrict (fun v hv => lowestSpace_invariant_T hN E v hv)

private theorem Tenergy_pow {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) (n : ℕ)
    (v : lowestSpace N d a E) :
    (((Tenergy hN E) ^ n) v).val = ((Matrix.toLin' (shift N d)) ^ n) v.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    change (Matrix.toLin' (shift N d)) (((Tenergy hN E)^n) v).val = _
    rw [ih]

private theorem Tenergy_semisimple {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) :
    (Tenergy (d:=d) (a:=a) hN E).IsSemisimple := by
  have hp : (Tenergy (d:=d) (a:=a) hN E)^N = 1 := by
    apply LinearMap.ext; intro v
    apply Subtype.ext
    rw [Tenergy_pow,shift_pow_N hN]
    rfl
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X^N-Polynomial.C (1:ℂ))
  · exact (Polynomial.separable_X_pow_sub_C 1 (by exact_mod_cast (show N ≠ 0 by omega)) one_ne_zero).squarefree
  · simp [hp]

private theorem Tenergy_root {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) (μ : ℂ)
    (hμ : (Tenergy (d:=d) (a:=a) hN E).HasEigenvalue μ) : μ^N = 1 := by
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp hμ
  have hv' := Module.End.mem_eigenspace_iff.mp hv
  have hf (n : ℕ) : ((Tenergy hN E)^n) v = μ^n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply,ih,_root_.map_smul,hv',smul_smul,pow_succ]
  have hh := hf N
  have hp := Tenergy_pow hN E N v
  rw [hh,shift_pow_N hN] at hp
  change (μ^N) • v.val = v.val at hp
  apply smul_left_injective ℂ (show v.val ≠ 0 by intro h; apply hne; exact Subtype.ext h)
  simpa using hp

private noncomputable def omegaMode (N : ℕ) (q : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)/(N : ℂ))

private noncomputable def modeSet (N a : ℕ) : Set ℂ :=
  if N ∣ a then {1} else {omegaMode N (a*(N+1)/2 : ℕ),omegaMode N (-((a*(N+1)/2 : ℕ):ℤ))}

private noncomputable def block (N d a : ℕ) (E : ℝ) (μ : ℂ) : Submodule ℂ ((Fin N → Fin d) → ℂ) :=
  lowestSpace N d a E ⊓ Module.End.eigenspace (Matrix.toLin' (shift N d)) μ

private theorem modeSet_nonempty (N a : ℕ) : (modeSet N a).Nonempty := by
  unfold modeSet; split_ifs <;> simp

private theorem mode_distinct {N a : ℕ} (hN : 2 ≤ N) (ho : Odd N) (hdiv : ¬N ∣ a) :
    omegaMode N (a*(N+1)/2 : ℕ) ≠ omegaMode N (-((a*(N+1)/2 : ℕ):ℤ)) := by
  haveI : NeZero N := ⟨by omega⟩
  let q := a*(N+1)/2
  intro h
  have hp : ZMod.stdAddChar (q : ZMod N) = omegaMode N (q : ℤ) := by
    simpa only [Int.cast_natCast,omegaMode] using (ZMod.stdAddChar_coe (N:=N) (q:ℤ))
  have hm : ZMod.stdAddChar (-(q : ZMod N)) = omegaMode N (-(q : ℤ)) := by
    simpa only [Int.cast_neg,Int.cast_natCast,omegaMode] using (ZMod.stdAddChar_coe (N:=N) (-(q:ℤ)))
  have hh : ZMod.stdAddChar (q : ZMod N) = ZMod.stdAddChar (-(q : ZMod N)) := by
    rw [hp,hm]; exact h
  have hinj : Function.Injective (ZMod.stdAddChar (N:=N)) := by
    intro i j h; exact ZMod.injective_toCircle (Subtype.ext h)
  have hq := hinj hh
  have htwo : (q : ZMod N) + (q : ZMod N) = 0 := by
    calc
      (q : ZMod N) + (q : ZMod N) = (q : ZMod N) + (-(q : ZMod N)) := congrArg ((q : ZMod N) + ·) hq
      _ = 0 := add_neg_cancel _
  have hn : 2*q = a*(N+1) := by
    obtain ⟨b,hb⟩ := ho
    have he : N+1 = 2*(b+1) := by omega
    dsimp [q]; rw [he,Nat.mul_left_comm a 2 (b+1),Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have ha : (a : ZMod N) = 0 := by
    have hcast := congrArg (fun n : ℕ => (n : ZMod N)) hn
    push_cast at hcast
    rw [ZMod.natCast_self,zero_add,mul_one] at hcast
    rw [two_mul,htwo] at hcast
    exact hcast.symm
  exact hdiv ((ZMod.natCast_eq_zero_iff a N).mp ha)

private theorem block_mem_equiv {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) (μ : ℂ)
    (v : lowestSpace N d a E) :
    v ∈ Module.End.eigenspace (Tenergy hN E) μ ↔ v.val ∈ block N d a E μ := by
  rw [Module.End.mem_eigenspace_iff]
  change Tenergy hN E v = μ • v ↔ v.val ∈ lowestSpace N d a E ∧
    v.val ∈ Module.End.eigenspace (Matrix.toLin' (shift N d)) μ
  rw [and_iff_right v.property,Module.End.mem_eigenspace_iff]
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

private theorem block_exists_of_level {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ)
    (he : E ∈ sectorLevels N d a) :
    ∃ μ : ℂ, μ^N = 1 ∧ block N d a E μ ≠ ⊥ := by
  obtain ⟨v,hv,hne,hHv⟩ := he
  have hv' : v ∈ lowestSpace N d a E := ⟨hv,Module.End.mem_eigenspace_iff.mpr hHv⟩
  let w : lowestSpace N d a E := ⟨v,hv'⟩
  have hw : w ≠ 0 := fun h => hne (congrArg Subtype.val h)
  let T := Tenergy (d:=d) (a:=a) hN E
  have hs := (Tenergy_semisimple (d:=d) (a:=a) hN E).iSup_eigenspace_eq_top
  by_contra! h
  have hz (μ : ℂ) : Module.End.eigenspace T μ = ⊥ := by
    by_contra hm
    have hr := Tenergy_root (d:=d) (a:=a) hN E μ hm
    have hb := h μ hr
    apply hm
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' := (block_mem_equiv hN E μ x).mp hx
    rw [hb,Submodule.mem_bot] at hx'
    exact Subtype.ext hx'
  apply hw
  have ht : (⊤ : Submodule ℂ (lowestSpace N d a E)) = ⊥ := by rw [← hs]; simp [T,hz]
  have hw' : w ∈ (⊤ : Submodule ℂ (lowestSpace N d a E)) := Submodule.mem_top
  rwa [ht,Submodule.mem_bot] at hw'

private theorem block_disjoint {N d a : ℕ} (E : ℝ) {μ ν : ℂ} (hne : μ ≠ ν) :
    Disjoint (block N d a E μ) (block N d a E ν) := by
  rw [Submodule.disjoint_def]
  intro v h1 h2
  have hμ := Module.End.mem_eigenspace_iff.mp h1.2
  have hν := Module.End.mem_eigenspace_iff.mp h2.2
  by_contra hv
  exact hne (smul_left_injective ℂ hv (hμ.symm.trans hν))

private theorem span_expected {N d a : ℕ} (hN : 2 ≤ N) (E : ℝ) (S : Set ℂ)
    (hout : ∀ μ, μ^N = 1 → μ ∉ S → block N d a E μ = ⊥) :
    lowestSpace N d a E = ⨆ μ ∈ S, block N d a E μ := by
  let U : Submodule ℂ ((Fin N → Fin d) → ℂ) := ⨆ μ ∈ S, block N d a E μ
  let T := Tenergy (d:=d) (a:=a) hN E
  have htop := (Tenergy_semisimple (d:=d) (a:=a) hN E).iSup_eigenspace_eq_top
  have hle : ∀ μ : ℂ, Module.End.eigenspace T μ ≤ U.comap (lowestSpace N d a E).subtype := by
    intro μ v hv
    have hx := (block_mem_equiv hN E μ v).mp hv
    change v.val ∈ U
    by_cases hm : μ ∈ S
    · exact (le_iSup_of_le μ (le_iSup_of_le hm le_rfl) : block N d a E μ ≤ U) hx
    · by_cases hv0 : v = 0
      · subst v; exact U.zero_mem
      · have hev : T.HasEigenvalue μ := (Submodule.ne_bot_iff _).mpr ⟨v,hv,hv0⟩
        have he := hout μ (Tenergy_root hN E μ hev) hm
        rw [he,Submodule.mem_bot] at hx
        rw [hx]; exact U.zero_mem
  apply le_antisymm
  · intro v hv
    have hh : (⊤ : Submodule ℂ (lowestSpace N d a E)) ≤ U.comap (lowestSpace N d a E).subtype := by
      rw [← htop]; exact iSup_le hle
    exact hh (show (⟨v,hv⟩ : lowestSpace N d a E) ∈ (⊤ : Submodule ℂ (lowestSpace N d a E)) from Submodule.mem_top)
  · exact iSup_le fun μ => iSup_le fun _ => inf_le_left


/-- The proposed lowest momentum blocks have a common lowest energy and a simple eigenspace
in each predicted momentum sector, checked independently of all other momenta. -/
def H1 : Prop := ∀ N d a : ℕ, 5 ≤ N → Odd N → 2 ≤ d → 2 ≤ a → 2*a ≤ N*(d-1) →
  ∃ E : ℝ, (∀ μ ∈ modeSet N a, Module.finrank ℂ (block N d a E μ) = 1) ∧
    ∀ e < E, ∀ μ ∈ modeSet N a, block N d a e μ = ⊥

/-- The minimum energy of the predicted blocks is strictly below every energy in any other
momentum block. This is the remaining comparison of distinct momentum sectors. -/
def H2 : Prop := ∀ N d a : ℕ, 5 ≤ N → Odd N → 2 ≤ d → 2 ≤ a → 2*a ≤ N*(d-1) →
  ∀ E : ℝ, (∀ μ ∈ modeSet N a, Module.finrank ℂ (block N d a E μ) = 1) →
    (∀ e < E, ∀ μ ∈ modeSet N a, block N d a e μ = ⊥) →
    ∀ μ, μ^N = 1 → μ ∉ modeSet N a → ∀ e ≤ E, block N d a e μ = ⊥

theorem main : H1 → H2 → type_of% @OMA.S_heisenberg_spin_rings_odd_k_rule.main := by
  intro h1 h2 N d a hN ho hd ha
  by_cases ha0 : a = 0
  · subst a
    obtain ⟨E,hE,hfin,hT⟩ := vacuum_case (by omega : 2 ≤ N) hd
    exact ⟨E,hE,fun _ => ⟨hfin,hT⟩,fun h => False.elim (h (dvd_zero _))⟩
  by_cases ha1 : a = 1
  · subst a
    obtain ⟨E,hE,hfin,hT1,hT2⟩ := magnon_case hN ho hd
    refine ⟨E,hE,fun hh => ?_,fun _ => ?_⟩
    · have h := Nat.le_of_dvd (by decide : 0 < 1) hh
      omega
    · refine ⟨hfin, ?_, ?_⟩
      · change Module.finrank ℂ (↥(lowestSpace N d 1 E ⊓ shiftSpace N d ((1*(N+1)/2 : ℕ):ℤ))) = 1
        rw [show 1*(N+1)/2 = (N+1)/2 by omega]
        exact hT1
      · change Module.finrank ℂ ↥(lowestSpace N d 1 E ⊓ shiftSpace N d (-((1*(N+1)/2 : ℕ):ℤ))) = 1
        rw [show 1*(N+1)/2 = (N+1)/2 by omega]
        exact hT2
  have h2a : 2 ≤ a := by omega
  obtain ⟨E,hsimple,hwithin⟩ := h1 N d a hN ho hd h2a ha
  have hout := h2 N d a hN ho hd h2a ha E hsimple hwithin
  obtain ⟨μ,hμ⟩ := modeSet_nonempty N a
  have hne : block N d a E μ ≠ ⊥ := by
    intro h
    have hh := hsimple μ hμ
    rw [h,finrank_bot] at hh
    omega
  obtain ⟨v,hv,hvne⟩ := (Submodule.ne_bot_iff _).mp hne
  have hE : E ∈ sectorLevels N d a := ⟨v,hv.1.1,hvne,Module.End.mem_eigenspace_iff.mp hv.1.2⟩
  have hleast : IsLeast (sectorLevels N d a) E := ⟨hE,by
    intro e he
    by_contra! hlt
    obtain ⟨ν,hν,hne⟩ := block_exists_of_level (by omega : 2 ≤ N) e he
    by_cases hmem : ν ∈ modeSet N a
    · exact hne (hwithin e hlt ν hmem)
    · exact hne (hout ν hν hmem e hlt.le)⟩
  have hspan := span_expected (by omega : 2 ≤ N) E (modeSet N a) (fun μ hμ hm => hout μ hμ hm E le_rfl)
  refine ⟨E,hleast,?_ ,?_⟩
  · intro hdiv
    have hmode : modeSet N a = {1} := by simp [modeSet,hdiv]
    rw [hmode] at hspan
    have hs : lowestSpace N d a E = block N d a E 1 := by
      simpa only [iSup_singleton] using hspan
    have hdim := hsimple 1 (by simp [hmode])
    refine ⟨by rw [hs]; exact hdim,?_⟩
    intro w hw
    rw [hs] at hw
    have he := Module.End.mem_eigenspace_iff.mp hw.2
    simpa using he
  · intro hdiv
    let p := omegaMode N (a*(N+1)/2 : ℕ)
    let q := omegaMode N (-((a*(N+1)/2 : ℕ):ℤ))
    have hmode : modeSet N a = {p,q} := by simp [modeSet,hdiv,p,q]
    rw [hmode] at hspan
    have hs : lowestSpace N d a E = block N d a E p ⊔ block N d a E q := by
      simpa only [iSup_pair] using hspan
    have hp := hsimple p (by simp [hmode])
    have hq := hsimple q (by simp [hmode])
    have hdis := block_disjoint (N:=N) (d:=d) (a:=a) E (mode_distinct (by omega) ho hdiv)
    have hfin : Module.finrank ℂ (lowestSpace N d a E) = 2 := by
      rw [hs]
      have he := Submodule.finrank_sup_add_finrank_inf_eq (block N d a E p) (block N d a E q)
      rw [hdis.eq_bot,finrank_bot,add_zero,hp,hq] at he
      exact he
    exact ⟨hfin,hp,hq⟩


end OMA.R_heisenberg_spin_rings_odd_k_rule_R1
